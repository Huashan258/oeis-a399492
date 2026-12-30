import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sigma

/-
Divisibility of sums over complete cycles. Partial results only.
The sequence definition below is from lefttosolve2/open-math-agents,
statements/oeis-a399492.lean (credit @gblacher2).
The adjacent sum counting argument is related to the work of @Mikurox,
Left to Solve notes #3237079 and #3240401.
Extends the sequence setup of Excursion.lean (1ddc7e7). Author account: Huashan258. Developed with Codex.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith

/-!
# OEIS A399492: growth of the step-echo sequence

Source: https://oeis.org/A399492
Credit: @gblacher2
-/




namespace OMA.S_oeis_a399492

/-- The terms from index zero through the given index, inclusive. -/
def termsThrough : ℕ → Array ℕ
  | 0 => #[0]
  | 1 => #[0, 1]
  | n + 2 =>
      let previous := termsThrough (n + 1)
      let last := previous[n + 1]!
      let gap := last - previous[n]!
      let indices := Finset.range (n + 2)
      let pairs := (indices ×ˢ indices).filter fun (i, j) =>
        i < j ∧ previous[j]! - previous[i]! = gap
      previous.push (last + 1 + pairs.card)

def a (n : ℕ) : ℕ := (termsThrough n)[n]!


open Finset

def gap (i : ℕ) := a (i+1) - a i
def hits (n d : ℕ) := ((range (n+1)) ×ˢ (range (n+1))).filter
  fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = d

lemma sizeT (n : ℕ) : (termsThrough n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => rw [termsThrough, Array.size_push, ih]

lemma prefixT (n i : ℕ) (hi : i ≤ n) : (termsThrough n)[i]! = a i := by
  induction n with
  | zero => have : i = 0 := by omega
            subst i; rfl
  | succ n ih =>
    by_cases he : i = n+1
    · subst i; rfl
    have h : i < (termsThrough n).size := by rw [sizeT]; omega
    rw [← ih (by omega)]
    cases n with
    | zero => have : i = 0 := by omega
              subst i; rfl
    | succ n =>
      rw [termsThrough, getElem!_pos _ _ (by rw [Array.size_push]; omega),
          Array.getElem_push_lt h, getElem!_pos (termsThrough (n+1)) i h]


lemma atEnd (xs : Array ℕ) (x j : ℕ) (hj : xs.size = j) :
    (xs.push x)[j]! = x := by
  subst j
  rw [getElem!_pos _ _ (by simp), Array.getElem_push_eq]

lemma step (n : ℕ) : a (n+2) = a (n+1) + 1 + (hits (n+1) (gap n)).card := by
  rw [a]
  rw [termsThrough, atEnd _ _ _ (sizeT (n+1))]
  simp only [prefixT (n+1) (n+1) (le_refl _), prefixT (n+1) n (by omega)]
  unfold hits gap
  congr 2
  apply filter_congr
  intro z hz
  simp only [mem_product, mem_range] at hz
  rw [prefixT _ z.2 (by omega), prefixT _ z.1 (by omega)]

lemma row (i j : ℕ) (lt : i < j) (eq : gap i = gap j) :
    gap (i+1) < gap (j+1) := by
  have sub : hits (i+1) (gap i) ⊂ hits (j+1) (gap j) := by
    rw [eq]
    constructor
    · intro z hz
      simp only [hits, mem_filter, mem_product, mem_range] at *
      exact ⟨⟨by omega, by omega⟩, hz.2⟩
    · intro h
      have h1 : (j,j+1) ∈ hits (j+1) (gap j) := by exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, Nat.lt_succ_self _, rfl⟩
      have h2 := h h1
      simp only [hits, mem_filter, mem_product, mem_range] at h2
      omega
  have hc := card_lt_card sub
  unfold gap at *
  rw [step i, step j]
  unfold gap
  omega


lemma adjacent_unique : Function.Injective (fun i => (gap i, gap (i+1))) := by
  intro i j he
  have e : gap i = gap j := congrArg Prod.fst he
  have e' : gap (i+1) = gap (j+1) := congrArg Prod.snd he
  rcases lt_trichotomy i j with h|h|h
  · exact absurd e' (row i j h e).ne
  · exact h
  · exact absurd e'.symm (row j i h e.symm).ne

lemma monoA : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => exact Nat.zero_lt_one
  | succ n => rw [step]; omega



def height (i : ℕ) := gap (i+1)
def loc (a k : ℕ) := a + 2*k
def low (a k : ℕ) := gap (loc a k)
def peak (a k : ℕ) := height (loc a k)
def distinct (a l d : ℕ) := ∀ u v, l ≤ u → u < v → v < l+d → low a u ≠ low a v

def translates (a l d H : ℕ) :=
  distinct a l d ∧ ∀ j, l ≤ j → j < l+H →
     low a (j+d) = low a j ∧ peak a (j+d) = peak a j + 1

def prior : ℕ → ℕ
  | 0 => 0
  | i+1 => gap i

lemma gap_rec (n : ℕ) : gap n = 1 + (hits n (prior n)).card := by
  cases n with
  | zero => simp [hits,prior,show gap 0 = 1 from rfl]
  | succ i =>
    unfold gap
    rw [step,prior]
    unfold gap
    omega


theorem progression_zero (b d m : ℕ) (hm : 0 < m) (cop : Nat.Coprime m d) :
    ∃ t < m, m ∣ b+d*t := by
  let f := fun i => (b+d*i)%m
  have inj : Set.InjOn f ↑(range m) := by
    intro i hi j hj e
    have u : b+d*i ≡ b+d*j [MOD m] := e
    have v : d*i ≡ d*j [MOD m] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) u
    have w : i%m = j%m := Nat.ModEq.cancel_left_of_coprime cop v
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] at w
  have sub : (range m).image f ⊆ range m := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.mod_lt _ hm)
  have h := eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj])
  have e : 0 ∈ (range m).image f := by rw [h]; exact mem_range.mpr hm
  obtain ⟨i,hi,u⟩ := mem_image.mp e
  exact ⟨i,mem_range.mp hi,Nat.dvd_of_mod_eq_zero u⟩

def vertex (i j : ℕ) := a (loc i j)
def spanW (i j l : ℕ) := vertex i (j+l) - vertex i j

lemma vertex_mono (i : ℕ) : Monotone (vertex i) := by
  intro j k h
  exact monoA.monotone (by unfold loc; omega : loc i j ≤ loc i k)

lemma span_eq (i j l : ℕ) : vertex i (j+l) = vertex i j + spanW i j l := by
  unfold spanW
  have := vertex_mono i (Nat.le_add_right j l)
  omega

lemma slot_sum (i j : ℕ) : vertex i (j+1) = vertex i j + low i j + peak i j := by
  unfold vertex low peak height
  rw [show loc i (j+1) = loc i j+1+1 by unfold loc; omega]
  unfold gap
  have u : a (loc i j) < a (loc i j+1) := monoA (Nat.lt_succ_self _)
  have v : a (loc i j+1) < a (loc i j+1+1) := monoA (Nat.lt_succ_self _)
  omega

lemma shift_span {i d H : ℕ} (h : translates i 0 d H)
    (j l : ℕ) (end0 : j+l ≤ H) : spanW i (j+d) l = spanW i j l + l := by
  induction l with
  | zero => simp [spanW]
  | succ l ih =>
    have e := ih (by omega)
    have s := h.2 (j+l) (by omega) (by omega)
    rw [show j+l+d = j+d+l by omega] at s
    have u := span_eq i (j+d) l
    have v := span_eq i j l
    have w := span_eq i (j+d) (l+1)
    have x := span_eq i j (l+1)
    rw [← add_assoc,slot_sum] at w x
    omega

lemma cycle_sum {i d H : ℕ} (h : translates i 0 d H)
    (t : ℕ) (ht : t*d ≤ H) : spanW i (t*d) d = spanW i 0 d + d*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul] at ht ⊢
    rw [shift_span h _ _ ht,ih (by omega),Nat.mul_succ,add_assoc]

lemma cycle_width {i d H : ℕ} (h : translates i 0 d H)
    (t k : ℕ) (end0 : (t+k)*d ≤ H) :
    2*spanW i (t*d) (k*d) + d*k =
      2*k*(spanW i 0 d + d*t) + d*k*k := by
  induction k with
  | zero => simp [spanW]
  | succ k ih =>
    have z : (t+k)*d ≤ H := by rw [← add_assoc,Nat.succ_mul] at end0; omega
    have u := span_eq i (t*d) (k*d)
    have v := span_eq i ((t+k)*d) d
    have w := span_eq i (t*d) ((k+1)*d)
    rw [Nat.succ_mul,← add_assoc] at w
    rw [cycle_sum h _ z,add_mul] at v
    rw [Nat.succ_mul k d]
    linarith only [u,v,w,ih z]

theorem masked_cycle {i d H k m : ℕ} (h : translates i 0 d H)
    (end0 : (m+k)*d ≤ H) (hm : 0 < m) (cop : Nat.Coprime m d) (odd : Odd k) :
    ∃ t < m, k*m ∣ spanW i (t*d) (k*d) := by
  obtain ⟨r,eq⟩ := odd
  obtain ⟨t,ht,u⟩ := progression_zero (spanW i 0 d+d*r) d m hm cop
  have e := cycle_width h t k ((Nat.mul_le_mul_right d (Nat.add_le_add_right ht.le k)).trans end0)
  refine ⟨t,ht,?_⟩
  have w : spanW i (t*d) (k*d) = k*(spanW i 0 d + d*r + d*t) := by
    rw [eq] at e ⊢
    linarith only [e]
  rw [w]
  exact Nat.mul_dvd_mul_left _ u

#print axioms masked_cycle


def freq (n d : ℕ) := ((range n).filter fun i => gap i = d).card

lemma freqSucc (n d : ℕ) :
    freq (n+1) d = freq n d + if gap n = d then 1 else 0 := by
  unfold freq
  rw [range_add_one, filter_insert]
  have hn : n ∉ (range n).filter (fun i => gap i = d) :=
    fun h => (Nat.lt_irrefl n) (mem_range.mp (mem_filter.mp h).1)
  split <;> simp [hn]

lemma freq_mono (m n p : ℕ) (hm : m ≤ n) : freq m p ≤ freq n p :=
  card_le_card (filter_subset_filter _ (range_mono hm))
lemma rank_step {i j : ℕ} (ij : i < j) (e : gap i = gap j)
    (h : height j = height i + 1) : freq j (gap i) = freq i (gap i)+1 := by
  have no (k : ℕ) (ik : i < k) (kj : k < j) (q : gap k = gap i) : False := by
    have u := row _ _ ik q.symm
    have v := row _ _ kj (q.trans e)
    unfold height at h
    omega
  have count (k : ℕ) (ik : i < k) (kj : k ≤ j) : freq k (gap i) = freq i (gap i)+1 := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [freqSucc]
      by_cases eq : k = i
      · simp [eq]
      rw [if_neg (no k (by omega) (by omega)),ih (by omega) (by omega),add_zero]
  exact count j ij le_rfl

lemma cycle_rank {i d H : ℕ} (hd : 1 ≤ d) (tr : translates i 0 d H)
    (k : ℕ) (hk : k*d ≤ H) :
    gap (loc i (k*d)) = gap i ∧ freq (loc i (k*d)) (gap i) = freq i (gap i)+k := by
  induction k with
  | zero => simp [loc]
  | succ k ih =>
    rw [Nat.succ_mul] at hk ⊢
    obtain ⟨g,u⟩ := ih (by omega)
    obtain ⟨w,v⟩ := tr.2 (k*d) (by omega) (by omega)
    unfold low at w
    unfold peak at v
    have r := rank_step (i := loc i (k*d)) (j := loc i (k*d+d))
      (by unfold loc; omega) w.symm v
    rw [g] at r
    exact ⟨w.trans g, by omega⟩

lemma span_box {i H r E : ℕ}
    (box : ∀ u < H, r ≤ low i u + peak i u + E ∧ low i u + peak i u ≤ r+E)
    (j l : ℕ) (end0 : j+l ≤ H) :
    l*r ≤ spanW i j l + l*E ∧ spanW i j l ≤ l*r + l*E := by
  induction l with
  | zero => simp [spanW]
  | succ l ih =>
    have v := ih (by omega)
    have w := box (j+l) (by omega)
    have x := span_eq i j l
    have y := span_eq i j (l+1)
    rw [← add_assoc,slot_sum] at y
    rw [Nat.succ_mul,Nat.succ_mul]
    omega

/-- A sample of k complete returns with starting rank in bucket s of length m. -/
structure Sample (p m k s u v : ℕ) : Prop where
  lt : u < v
  start : gap u = p
  rank : freq u p / m = s
  visits : freq v p = freq u p + k

theorem masked_return {i d H k m r E : ℕ} (h : translates i 0 d H)
    (hd : 0 < d) (end0 : (m+k)*d ≤ H) (hm : 0 < m) (cop : Nat.Coprime m d)
    (hk : 0 < k) (odd : Odd k) (rank : freq i (gap i) = r)
    (box : ∀ j < H, r ≤ low i j + peak i j + E ∧ low i j + peak i j ≤ r+E) :
    ∃ s u v q, Sample (gap i) m k s u v ∧ v ≤ loc i H ∧ a v - a u = k*m*q ∧
      m*s ≤ r+m ∧ r ≤ m*s+m ∧
      k*d*r ≤ k*m*q+k*d*E ∧ k*m*q ≤ k*d*r+k*d*E ∧
      d*s ≤ q+d*(E+m) ∧ q ≤ d*s+d*(E+m) := by
  obtain ⟨t,ht,q,e⟩ := masked_cycle h end0 hm cop odd
  have w := (Nat.mul_le_mul_right d (Nat.add_le_add_right ht.le k)).trans end0
  have x : t*d+k*d ≤ H := by rwa [add_mul] at w
  obtain ⟨g,r0⟩ := cycle_rank hd h t (by omega)
  have y := (cycle_rank hd h (t+k) w).2
  let s := (r+t)/m
  have lo : m*s ≤ r+m := (Nat.mul_div_le (r+t) m).trans (by omega)
  have hi : r ≤ m*s+m := by
    have v := Nat.mod_add_div (r+t) m
    have u := Nat.mod_lt (r+t) hm
    unfold s
    omega
  have z := span_box box (t*d) (k*d) x
  rw [e] at z
  refine ⟨s,loc i (t*d),loc i ((t+k)*d),q,⟨?_,g,?_,by omega⟩,?_,?_,lo,hi,z.1,z.2,?_⟩
  · have zz : 0 < k*d := Nat.mul_pos hk hd
    unfold loc
    rw [add_mul]
    omega
  · rw [r0,rank]
  · unfold loc; omega
  · rw [add_mul]
    exact e
  · have u : k*d*E ≤ k*m*(d*E) := by
      have := Nat.mul_le_mul_left (k*d*E) hm
      linarith only [this]
    constructor
    · apply le_of_mul_le_mul_left _ (Nat.mul_pos hk hm)
      linarith only [z.1,u,Nat.mul_le_mul_left (k*d*m) hm,Nat.mul_le_mul_left (k*d) lo]
    · apply le_of_mul_le_mul_left _ (Nat.mul_pos hk hm)
      linarith only [z.2,u,Nat.mul_le_mul_left (k*d*m) hm,Nat.mul_le_mul_left (k*d) hi]

#print axioms masked_return


abbrev Code := ℕ × ℕ × ℕ

def encode (A : ℕ) (z : ℕ × ℕ) : Code :=
  let x := gap z.1
  let k := freq z.2 x - freq z.1 x
  (k,x,freq z.1 x / (A/k))

lemma recovers {x k s A u v : ℕ} (h : Sample x (A/k) k s u v) :
    encode A (u,v) = (k,x,s) := by
  simp only [encode,h.start,h.visits,Nat.add_sub_cancel_left,h.rank]

def seen (n p w : ℕ) := (range n).filter fun j => gap j = p ∧ prior j = w
open Classical
noncomputable def cutoff (n p w : ℕ) :=
  if h : (seen n p w).Nonempty then (seen n p w).max' h else 0

lemma cutoff_count (n p w : ℕ) : (hits (cutoff n p w) w).card ≤ p := by
  unfold cutoff
  split
  next h =>
    obtain ⟨_,g,e⟩ := mem_filter.mp (max'_mem (seen n p w) h)
    have u := gap_rec ((seen n p w).max' h)
    rw [g,e] at u
    omega
  next => simp [hits,filter_singleton]

lemma cutoff_after {n p w j : ℕ} (hj : j < n) (g : gap j = p) (e : prior j = w) :
    j ≤ cutoff n p w := by
  have u : j ∈ seen n p w := mem_filter.mpr ⟨mem_range.mpr hj,g,e⟩
  have h : (seen n p w).Nonempty := ⟨j,u⟩
  rw [cutoff,dif_pos h]
  exact le_max' _ _ u

noncomputable def charged (n p A q : ℕ) :=
  (hits (cutoff n p (A*q)) (A*q)).image (encode A)

lemma charge {n p A q x k s u v : ℕ} (h : Sample x (A/k) k s u v)
    (late : v ≤ cutoff n p (A*q)) (width : a v-a u = A*q) :
    (k,x,s) ∈ charged n p A q := by
  refine mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,h.lt,width⟩,recovers h⟩
  · exact mem_range.mpr (Nat.lt_succ_of_le (h.lt.le.trans late))
  · exact mem_range.mpr (Nat.lt_succ_of_le late)

def bands (D E q : ℕ) :=
  (Icc 1 D).biUnion fun d => Icc (q/d-E) (q/d+E)

lemma in_band {D E q d s : ℕ} (hd : 0 < d) (dm : d ≤ D)
    (lo : d*s ≤ q+d*E) (hi : q ≤ d*s+d*E) : s ∈ bands D E q := by
  refine mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd,dm⟩,mem_Icc.mpr ⟨?_,?_⟩⟩
  · have w : q/d ≤ s+E := by
      apply le_of_mul_le_mul_left _ hd
      rw [mul_add]
      exact (Nat.mul_div_le q d).trans hi
    omega
  · have w : s ≤ (q+d*E)/d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])
    rwa [Nat.add_mul_div_left _ _ hd] at w

lemma bands_count (D E q : ℕ) : (bands D E q).card ≤ D*(2*E+1) := by
  unfold bands
  refine card_biUnion_le.trans ?_
  have w := sum_le_sum (s := Icc 1 D) (f := fun d => (Icc (q/d-E) (q/d+E)).card)
    (g := fun _ => 2*E+1) (fun d _ => by rw [Nat.card_Icc]; omega)
  simpa using w

theorem sieve_count (n p A D E : ℕ) (K X U W : Finset ℕ) (S : Finset Code)
    (cover : ∀ z ∈ S, ∃ q ∈ W, z ∈ charged n p A q ∨
      (q ∈ U ∧ z.1 ∈ K ∧ z.2.1 ∈ X ∧ z.2.2 ∈ bands D E q)) :
    S.card ≤ W.card*p + U.card*(K.card*(X.card*(D*(2*E+1)))) := by
  let B := fun q => K ×ˢ (X ×ˢ bands D E q)
  have sub : S ⊆ W.biUnion (charged n p A) ∪ U.biUnion B := by
    intro z hz
    obtain ⟨q,hq,h|⟨u,k,x,s⟩⟩ := cover z hz
    · exact mem_union_left _ (mem_biUnion.mpr ⟨q,hq,h⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨q,u,mem_product.mpr ⟨k,mem_product.mpr ⟨x,s⟩⟩⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · have w := sum_le_sum (s := W) (f := fun q => (charged n p A q).card)
      (g := fun _ => p) (fun q _ => card_image_le.trans (cutoff_count n p (A*q)))
    simpa using (card_biUnion_le.trans w)
  · have w := sum_le_sum (s := U) (f := fun q => (B q).card)
      (g := fun _ => K.card*(X.card*(D*(2*E+1)))) (fun q _ => by
        unfold B
        rw [card_product,card_product]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bands_count _ _ _)))
    simpa using (card_biUnion_le.trans w)

#print axioms sieve_count


lemma rank_unique {i j : ℕ} (g : gap i = gap j) (e : freq i (gap i) = freq j (gap j)) :
    i = j := by
  have aux (u v : ℕ) (hu : u < v) (q : gap u = gap v) :
      freq u (gap u) < freq v (gap v) := by
    have w := freq_mono (u+1) v (gap u) hu
    rw [freqSucc,if_pos rfl,q] at w
    rw [q]
    omega
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((aux i j h g).ne e)
  · exact h
  exact False.elim ((aux j i h g.symm).ne e.symm)

def unpack (A M : ℕ) (z : Code) : Finset Code :=
  let r := (A/z.1)*z.2.2
  (Icc (r-M) (r+M)).image fun t => (z.1,z.2.1,t)

noncomputable def coupons (n p A D E : ℕ) (K X U W : Finset ℕ) : Finset Code := by
  classical
  exact W.biUnion (charged n p A) ∪ U.biUnion (fun q => K ×ˢ (X ×ˢ bands D E q))

theorem coupon_count (n p A D E : ℕ) (K X U W : Finset ℕ) (sub : U ⊆ W) :
    (coupons n p A D E K X U W).card ≤
      W.card*p + U.card*(K.card*(X.card*(D*(2*E+1)))) := by
  apply sieve_count
  intro z hz
  rcases mem_union.mp hz with hu|hv
  · obtain ⟨q,hq,h⟩ := mem_biUnion.mp hu
    exact ⟨q,hq,Or.inl h⟩
  obtain ⟨q,hq,h⟩ := mem_biUnion.mp hv
  obtain ⟨k,w⟩ := mem_product.mp h
  exact ⟨q,sub hq,Or.inr ⟨hq,k,mem_product.mp w⟩⟩

theorem unpack_count (A M : ℕ) (G K : Finset ℕ) (S : Finset Code)
    (cover : ∀ k ∈ K, ∀ i ∈ G, ∃ s, (k,gap i,s) ∈ S ∧
      (A/k)*s ≤ freq i (gap i)+M ∧ freq i (gap i) ≤ (A/k)*s+M) :
    K.card * G.card ≤ S.card * (2*M+1) := by
  let f := fun z : ℕ × ℕ => (z.1, gap z.2, freq z.2 (gap z.2))
  have h : (K ×ˢ G).card ≤ (S.biUnion (unpack A M)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨k,i⟩ hz
      obtain ⟨u,v⟩ := mem_product.mp hz
      obtain ⟨s,hs,lo,hi⟩ := cover k u i v
      refine mem_biUnion.mpr ⟨(k,gap i,s),hs,?_⟩
      exact mem_image.mpr ⟨freq i (gap i),mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr lo,hi⟩,rfl⟩
    · rintro ⟨k,i⟩ _ ⟨l,j⟩ _ e
      simp only [f,Prod.mk.injEq] at e
      exact Prod.ext e.1 (rank_unique e.2.1 e.2.2)
  rw [card_product] at h
  refine h.trans (card_biUnion_le.trans ?_)
  have w := sum_le_sum (s := S) (f := fun z => (unpack A M z).card)
    (g := fun _ => 2*M+1) (fun z _ => by
      unfold unpack
      refine card_image_le.trans ?_
      rw [Nat.card_Icc]
      omega)
  simpa using w

#print axioms unpack_count


/-- Conditions at one position for a length of k cycles. The window uses
unscaled widths A*q. Only the masks in U may lack a sufficiently late query. -/
structure Ready (n p N A D E M : ℕ) (U W : Finset ℕ) (k i d H : ℕ) : Prop where
  dp : 0 < d
  small : d ≤ D
  kp : 0 < k
  odd : Odd k
  mp : 0 < A/k
  bound : A/k ≤ M
  factor : k*(A/k) = A
  cop : Nat.Coprime (A/k) d
  stretch : translates i 0 d H
  long : (A/k+k)*d ≤ H
  early : loc i H ≤ N
  box : ∀ j < H, freq i (gap i) ≤ low i j + peak i j + E ∧
    low i j + peak i j ≤ freq i (gap i)+E
  window : ∀ q, k*d*freq i (gap i) ≤ A*q+k*d*E →
    A*q ≤ k*d*freq i (gap i)+k*d*E →
    q ∈ W ∧ (q ∈ U ∨ N ≤ cutoff n p (A*q))

theorem cycle_sieve (n p N A D E M : ℕ) (K X G U W : Finset ℕ)
    (sub : U ⊆ W) (labels : ∀ i ∈ G, gap i ∈ X)
    (good : ∀ k ∈ K, ∀ i ∈ G, ∃ d H, Ready n p N A D E M U W k i d H) :
    K.card * G.card ≤ (W.card*p +
      U.card*(K.card*(X.card*(D*(2*(E+M)+1))))) * (2*M+1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (coupon_count n p A D (E+M) K X U W sub))
  apply unpack_count A
  intro k hk i hi
  obtain ⟨d,H,h⟩ := good k hk i hi
  obtain ⟨s,u,v,q,z,t,w,lo,up,a1,a2,b1,b2⟩ :=
    masked_return h.stretch h.dp h.long h.mp h.cop h.kp h.odd rfl h.box
  rw [h.factor] at w a1 a2
  have m := h.bound
  refine ⟨s,?_,by omega,by omega⟩
  obtain ⟨hq,e|e⟩ := h.window q a1 a2
  · have b := Nat.mul_le_mul_left d (Nat.add_le_add_left m E)
    have v0 := in_band (E := E+M) (q := q) (s := s) h.dp h.small (by omega) (by omega)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨q,e,mem_product.mpr ⟨hk,mem_product.mpr ⟨labels i hi,v0⟩⟩⟩)
  · exact mem_union_left _ (mem_biUnion.mpr ⟨q,hq,charge z (t.trans (h.early.trans e)) w⟩)

#print axioms cycle_sieve


/-- Select factors after choosing the common prefix and its stretches.
Each period is forbidden by at most b factors from the pool. -/
theorem select_factors (P G : Finset ℕ) (d : ℕ → ℕ) (b h : ℕ) (hp : 0 < h)
    (pos : 0 < G.card) (many : 2*h*b+h ≤ P.card)
    (bad : ∀ i ∈ G, (P.filter fun r => r ∣ d i).card ≤ b) :
    ∃ R ⊆ P, R.card = h ∧ ∃ T ⊆ G, G.card ≤ 2*T.card ∧
      ∀ i ∈ T, ∀ r ∈ R, ¬ r ∣ d i := by
  let B := fun r => G.filter fun i => r ∣ d i
  have count : (∑ r ∈ P, (B r).card) ≤ G.card*b := by
    have e : (∑ r ∈ P, (B r).card) = ∑ i ∈ G, (P.filter fun r => r ∣ d i).card := by
      simp only [B,card_filter]
      rw [sum_comm]
    rw [e]
    simpa using (sum_le_sum bad)
  let A := P.filter fun r => G.card < 2*h*(B r).card
  have small : A.card ≤ 2*h*b := by
    have u := sum_le_sum (s := A) (f := fun _ => G.card)
      (g := fun r => 2*h*(B r).card) (fun r hr => (mem_filter.mp hr).2.le)
    rw [sum_const,smul_eq_mul,← mul_sum] at u
    have w := (sum_le_sum_of_subset (f := fun r => (B r).card)
      (show A ⊆ P from filter_subset _ _)).trans count
    apply le_of_mul_le_mul_right _ pos
    linarith only [u,Nat.mul_le_mul_left (2*h) w]
  have enough : h ≤ (P \ A).card := by
    rw [card_sdiff_of_subset (show A ⊆ P from filter_subset _ _)]
    omega
  obtain ⟨R,sub,e⟩ := exists_subset_card_eq enough
  let U := R.biUnion B
  have w : 2*h*U.card ≤ h*G.card := by
    have v := sum_le_sum (s := R) (f := fun r => 2*h*(B r).card)
      (g := fun _ => G.card) (fun r hr => by
        obtain ⟨u,y⟩ := mem_sdiff.mp (sub hr)
        exact le_of_not_gt fun t => y (mem_filter.mpr ⟨u,t⟩))
    rw [← mul_sum,sum_const,smul_eq_mul,e] at v
    exact (Nat.mul_le_mul_left _ card_biUnion_le).trans v
  have z : 2*U.card ≤ G.card := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [w]
  refine ⟨R,sub.trans sdiff_subset,e,G \ U,sdiff_subset,?_,?_⟩
  · have := le_card_sdiff U G
    omega
  intro i hi r hr c
  obtain ⟨x,y⟩ := mem_sdiff.mp hi
  exact y (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨x,c⟩⟩)

#print axioms select_factors


def extra (i : ℕ) := (hits (i+1) (gap i)).card - freq (i+1) (gap i)

lemma singleHits (n d : ℕ) : freq n d ≤ (hits n d).card := by
  unfold freq
  apply card_le_card_of_injOn (fun i => (i,i+1))
  · intro i hi
    obtain ⟨hl,he⟩ := mem_filter.mp hi
    have hi2 := mem_range.mp hl
    change (i,i+1) ∈ hits n d
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (by omega)⟩, Nat.lt_succ_self _, he⟩
  · intro i _ j _ he
    exact congrArg Prod.fst he

lemma response_eq (i : ℕ) : gap (i+1) = freq i (gap i)+2+extra i := by
  change a (i+2) - a (i+1) = _
  rw [step]
  have h := singleHits (i+1) (gap i)
  unfold extra
  rw [freqSucc,if_pos rfl] at h ⊢
  omega

def incomingSet (n p : ℕ) :=
  ((range n).filter fun j => gap j = p).image prior


def vacancy (n t p : ℕ) := range (freq n p - t) \ incomingSet n p
def delta (x y : ℕ) := (x-y)+(y-x)
def change2 (i : ℕ) := (delta (prior i) (gap (i+1)))^2
def L (n : ℕ) := ∑ i ∈ range n, extra i

theorem late_price (n N p A t b : ℕ) (U : Finset ℕ) (ha : 0 < A)
    (h : ∀ q ∈ U, freq N p + 2 + 2*b ≤ A*q ∧ A*q < freq n p - t ∧ cutoff n p (A*q) < N) :
    b^2 * U.card ≤ b^2 * (vacancy n t p).card + b*L n + ∑ i ∈ range n, change2 i := by
  let B := (range n).filter fun i => b ≤ extra i
  let C := (range n).filter fun i => b ≤ delta (prior i) (gap (i+1))
  have sub : U.card ≤ (vacancy n t p).card + (B.card + C.card) := by
    have w : U.card ≤ (vacancy n t p ∪ (B ∪ C).image prior).card := by
      apply card_le_card_of_injOn (fun q => A*q)
      · intro q hq
        obtain ⟨u,v,g⟩ := h q hq
        by_cases z : A*q ∈ incomingSet n p
        swap
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_range.mpr v,z⟩)
        obtain ⟨i,hi,eq⟩ := mem_image.mp z
        obtain ⟨i0,i1⟩ := mem_filter.mp hi
        have lt := (cutoff_after (mem_range.mp i0) i1 eq).trans_lt g
        have f := freq_mono i N p lt.le
        have r := response_eq i
        rw [i1] at r
        refine mem_union_right _ (mem_image.mpr ⟨i,?_,eq⟩)
        by_cases c : b ≤ extra i
        · exact mem_union_left _ (mem_filter.mpr ⟨i0,c⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨i0,by unfold delta; omega⟩)
      · intro i _ j _ e
        exact Nat.eq_of_mul_eq_mul_left ha e
    exact w.trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le.trans (card_union_le B C)) _))
  have u : b*B.card ≤ L n := by
    have w : (∑ _ ∈ B, b) ≤ ∑ i ∈ B, extra i :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2
    rw [sum_const,smul_eq_mul,mul_comm] at w
    exact w.trans (sum_le_sum_of_subset (filter_subset _ _))
  have v : b^2*C.card ≤ ∑ i ∈ range n, change2 i := by
    have w : (∑ _ ∈ C, b^2) ≤ ∑ i ∈ C, change2 i :=
      sum_le_sum fun _ hi => Nat.pow_le_pow_left (mem_filter.mp hi).2 2
    rw [sum_const,smul_eq_mul,mul_comm] at w
    exact w.trans (sum_le_sum_of_subset (filter_subset _ _))
  linarith only [Nat.mul_le_mul_left (b^2) sub,Nat.mul_le_mul_left b u,v]

theorem cycle_mass (N i d r E : ℕ) (h : distinct i 0 d)
    (ranks : ∀ j < d, r ≤ freq N (low i j) + E) : d*r ≤ N+d*E := by
  have bound : (∑ j ∈ range d, freq N (low i j)) ≤ N := by
    let V := fun j => (range N).filter fun u => gap u = low i j
    have dis : Set.PairwiseDisjoint (↑(range d)) V := by
      intro j hj k hk jk
      apply disjoint_left.mpr
      intro u hu hv
      have q := (mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2
      have j0 := mem_range.mp hj
      have k0 := mem_range.mp hk
      rcases lt_or_gt_of_ne jk with e|e
      · exact h j k (by omega) e (by omega) q
      exact h k j (by omega) e (by omega) q.symm
    have sub : (range d).biUnion V ⊆ range N := by
      intro u hu
      obtain ⟨j,_,w⟩ := mem_biUnion.mp hu
      exact (mem_filter.mp w).1
    have w := card_le_card sub
    rw [card_biUnion dis,card_range] at w
    exact w
  have w := sum_le_sum (s := range d) (f := fun _ => r)
    (g := fun j => freq N (low i j)+E) (fun j hj => ranks j (mem_range.mp hj))
  rw [sum_const,smul_eq_mul,card_range,sum_add_distrib,sum_const,smul_eq_mul,card_range] at w
  omega

#print axioms late_price
#print axioms cycle_mass


/-- Control of each slot in a short interval without large local costs. -/
theorem local_box (i H N B E : ℕ) (end0 : loc i H ≤ N)
    (small : ∀ j < H, extra (loc i j) ≤ B ∧
      min (low i j) (peak i j) ≤ B ∧
      delta (prior (loc i j)) (peak i j) ≤ B)
    (large : H*B+B < freq i (gap i)) (margin : H*B+2*B+2 ≤ E) :
    ∀ j < H, (freq i (gap i) ≤ low i j + peak i j + E ∧
      low i j + peak i j ≤ freq i (gap i)+E) ∧
      freq i (gap i) ≤ freq N (low i j)+E := by
  intro j hj
  have u : ∀ k < H, freq i (gap i) ≤ peak i k+k*B ∧
      peak i k ≤ freq i (gap i)+2+B+k*B := by
    intro k hk
    induction k with
    | zero =>
      have e := (small 0 hk).1
      simp only [peak,loc,zero_mul,mul_zero,add_zero,height] at e ⊢
      have := response_eq i
      omega
    | succ k ih =>
      have w := ih (by omega)
      have t := (small (k+1) hk).2.2
      rw [show prior (loc i (k+1)) = peak i k by
        rw [show loc i (k+1) = loc i k+1+1 by unfold loc; omega]; rfl] at t
      unfold delta at t
      rw [Nat.succ_mul]
      omega
  have v := u j hj
  have t := Nat.mul_le_mul_right B hj.le
  obtain ⟨b,c,_⟩ := small j hj
  have r : peak i j = freq (loc i j) (low i j)+2+extra (loc i j) := response_eq _
  have w := freq_mono (loc i j) N (low i j) (by unfold loc at *; omega)
  omega

def visits (N : ℕ) (X : Finset ℕ) := (range N).filter fun i => gap i ∈ X
def later (N r : ℕ) (X : Finset ℕ) :=
  (visits N X).filter fun i => r ≤ freq i (gap i)

lemma later_count (N r : ℕ) (X : Finset ℕ) :
    (visits N X).card ≤ (later N r X).card + X.card*r := by
  have u : (visits N X \ later N r X).card ≤ (X ×ˢ range r).card := by
    apply card_le_card_of_injOn (fun i => (gap i,freq i (gap i)))
    · intro i hi
      obtain ⟨v,q⟩ := mem_sdiff.mp hi
      exact mem_product.mpr ⟨(mem_filter.mp v).2,mem_range.mpr
        (lt_of_not_ge fun g => q (mem_filter.mpr ⟨v,g⟩))⟩
    · intro i _ j _ e
      exact rank_unique (congrArg Prod.fst e) (congrArg Prod.snd e)
  rw [card_product,card_range] at u
  have := le_card_sdiff (later N r X) (visits N X)
  omega

/-- Either a single heavy source or the given set supplies many starts. -/
theorem source_choice (N r K Y V : ℕ) (X : Finset ℕ)
    (enough : V + X.card*r ≤ (visits N X).card)
    (big : ∃ x, freq N x = Y) (scale : 6*V ≤ K*r) (margin : 3 ≤ K) :
    (∃ Z : Finset ℕ, Z.card ≤ X.card+1 ∧
      V ≤ ((visits N Z).filter fun i =>
        r ≤ freq i (gap i) ∧ 2*Y ≤ K*freq i (gap i)).card) ∨
    ∃ z, V ≤ ((visits N {z}).filter fun i =>
        V ≤ freq i (gap i) ∧ 2*Y ≤ K*freq i (gap i)).card := by
  by_cases e : 2*Y ≤ K*r
  · refine Or.inl ⟨X,by omega,?_⟩
    have sub : later N r X ⊆ (visits N X).filter fun i =>
        r ≤ freq i (gap i) ∧ 2*Y ≤ K*freq i (gap i) := by
      intro i hi
      obtain ⟨u,v⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨u,v,e.trans (Nat.mul_le_mul_left _ v)⟩
    have := later_count N r X
    exact le_trans (by omega) (card_le_card sub)
  obtain ⟨z,hz⟩ := big
  refine Or.inr ⟨z,?_⟩
  let t := Y-V
  have u : (visits N {z}).card = Y := by simpa [visits,freq] using hz
  have b := later_count N t {z}
  rw [card_singleton,one_mul,u] at b
  have sub : later N t {z} ⊆ (visits N {z}).filter fun i =>
      V ≤ freq i (gap i) ∧ 2*Y ≤ K*freq i (gap i) := by
    intro i hi
    obtain ⟨v,w⟩ := mem_filter.mp hi
    unfold t at w
    refine mem_filter.mpr ⟨v,by omega,?_⟩
    have := Nat.mul_le_mul_right (freq i (gap i)) margin
    omega
  exact le_trans (by unfold t at b ⊢; omega) (card_le_card sub)

#print axioms local_box
#print axioms source_choice

end OMA.S_oeis_a399492
