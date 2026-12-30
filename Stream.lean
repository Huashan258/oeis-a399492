import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sigma

/-
Periodic stretches in saturated height bands for OEIS A399492. Finite estimates, not a proof of the conjecture.
The sequence definition below is from lefttosolve2/open-math-agents,
statements/oeis-a399492.lean (credit @gblacher2).
The adjacent sum counting argument is related to the work of @Mikurox,
Left to Solve notes #3237079 and #3240401.
Extends the sequence setup of ReturnBand.lean (d3996a4). Author account: Huashan258. Developed with Codex.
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
def dest (i : ℕ) := gap (i+2)
def events (n x : ℕ) := (range n).filter fun i => height i = x
def src (n x : ℕ) := (events n x).image gap
def dst (n x : ℕ) := (events n x).image dest
def full (n : ℕ) (S : Finset ℕ) (x : ℕ) := src n x = S ∧ dst n x = S

lemma src_mem {n x p : ℕ} :
    p ∈ src n x ↔ ∃ j, j < n ∧ height j = x ∧ gap j = p := by
  simp only [src,events,mem_image,mem_filter,mem_range,and_assoc]

lemma src_size (n x : ℕ) : (src n x).card = (events n x).card := by
  apply card_image_of_injOn
  intro i hi j hj e
  exact adjacent_unique (Prod.ext e ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))

lemma dest_order {i j : ℕ} (h : height i = height j) :
    dest i < dest j ↔ i < j := by
  constructor
  · intro e
    by_contra bad
    rcases lt_or_eq_of_le (le_of_not_gt bad) with lt|eq
    · exact (not_lt_of_ge (show dest j ≤ dest i from
        (row (j+1) (i+1) (by omega) h.symm).le)) e
    · subst j; omega
  · intro e
    exact row (i+1) (j+1) (by omega) h

lemma dst_size (n x : ℕ) : (dst n x).card = (events n x).card := by
  apply card_image_of_injOn
  intro i hi j hj e
  have t := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have := dest_order t
  have := dest_order t.symm
  omega

lemma rank_eq {n i : ℕ} {S : Finset ℕ} (hn : i < n)
    (h : full n S (height i)) :
    (src i (height i)).card = (S.filter fun q => q < dest i).card := by
  rw [src_size,← dst_size,← h.2]
  congr 1
  ext q
  simp only [dst,events,mem_filter,mem_image,mem_range]
  constructor
  · rintro ⟨j,⟨a,b⟩,rfl⟩
    exact ⟨⟨j,⟨by omega,b⟩,rfl⟩,(dest_order b).mpr a⟩
  · rintro ⟨⟨j,⟨_,b⟩,rfl⟩,t⟩
    exact ⟨j,⟨(dest_order b).mp t,b⟩,rfl⟩

lemma before_of_lower {i j : ℕ} (h : gap i = gap j)
    (t : height i < height j) : i < j := by
  by_contra bad
  rcases lt_or_eq_of_le (le_of_not_gt bad) with lt|eq
  · exact t.not_ge (row j i lt h.symm).le
  · subst j; omega

lemma new_src (i : ℕ) :
    (src (i+1) (height i)).card = (src i (height i)).card + 1 := by
  rw [src_size,src_size]
  unfold events
  rw [range_add_one,filter_insert,if_pos rfl,card_insert_of_notMem (by simp)]

lemma rank_collision {n i j : ℕ} {S : Finset ℕ} (hi : i < j) (hj : j < n)
    (fi : full n S (height i)) (fj : full n S (height j))
    (e : dest i = dest j) :
    height i < height j ∧ ∃ u v, i ≤ u ∧ u < v ∧ v ≤ j ∧
      height u = height i ∧ height v = height j ∧ gap u = gap v := by
  have eq : (src i (height i)).card = (src j (height j)).card := by
    rw [rank_eq (hi.trans hj) fi,rank_eq hj fj,e]
  have lt : height i < height j := by
    rcases lt_trichotomy (height i) (height j) with l|l|l
    · exact l
    · exact False.elim ((dest_order l).mpr hi |>.ne <| e)
    have sub : src (i+1) (height i) ⊆ src j (height j) := by
      intro p hp
      obtain ⟨u,hu,a,b⟩ := src_mem.mp hp
      have m : p ∈ src n (height j) := by
        rw [fj.1,← fi.1]
        exact src_mem.mpr ⟨u,by omega,a,b⟩
      obtain ⟨v,_,c,d⟩ := src_mem.mp m
      have := before_of_lower (d.trans b.symm) (by rw [c,a]; exact l)
      exact src_mem.mpr ⟨v,by omega,c,d⟩
    have := card_le_card sub
    have := new_src i
    omega
  refine ⟨lt,?_⟩
  by_contra bad
  have sub : src (j+1) (height j) ⊆ src i (height i) := by
    intro p hp
    obtain ⟨v,hv,a,b⟩ := src_mem.mp hp
    have m : p ∈ src n (height i) := by
      rw [fi.1,← fj.1]
      exact src_mem.mpr ⟨v,by omega,a,b⟩
    obtain ⟨u,_,c,d⟩ := src_mem.mp m
    have t := before_of_lower (d.trans b.symm) (by rw [c,a]; exact lt)
    have u0 : u < i := by
      by_contra h
      exact bad ⟨u,v,by omega,t,by omega,c,a,d.trans b.symm⟩
    exact src_mem.mpr ⟨u,u0,c,d⟩
  have := card_le_card sub
  have := new_src j
  omega

#print axioms rank_collision

def loc (a k : ℕ) := a + 2*k
def low (a k : ℕ) := gap (loc a k)
def peak (a k : ℕ) := height (loc a k)
lemma nextLow (a k : ℕ) : low a (k+1) = dest (loc a k) := by
  unfold low loc dest
  rw [show a+2*(k+1)=a+2*k+2 by omega]

structure Run (n a T D : ℕ) (S : Finset ℕ) : Prop where
  small : ∀ k ≤ T, low a k ≤ D
  high : ∀ k < T, D < peak a k
  limit : ∀ k < T, loc a k < n
  complete : ∀ k < T, full n S (peak a k)

def distinct (a l d : ℕ) := ∀ u v, l ≤ u → u < v → v < l+d → low a u ≠ low a v

section Runs
variable {n a T D : ℕ} {S : Finset ℕ}

lemma toSlot (h : Run n a T D S) {s i j : ℕ}
    (lo : loc a i ≤ s) (hi : s ≤ loc a j) (hj : j < T) (ht : D < height s) :
    ∃ t, i ≤ t ∧ t ≤ j ∧ loc a t = s := by
  unfold loc at lo hi
  let k := (s-a)/2
  by_cases e : a+2*k = s
  · exact ⟨k,by unfold k; omega,by unfold k; omega,e⟩
  have t : s+1 = loc a (k+1) := by unfold loc k; omega
  have w := h.small (k+1) (by unfold k; omega)
  unfold height at ht
  rw [t] at ht
  exact False.elim (ht.not_ge w)

lemma slide (h : Run n a T D S) {l d : ℕ} (hd : l+d ≤ T)
    (f : distinct a l d) : distinct a (l+1) d := by
  rintro (_|i) (_|j) hi ij hj he
  all_goals try omega
  rw [nextLow,nextLow] at he
  have ji : loc a i < loc a j := by unfold loc; omega
  obtain ⟨_,u,v,u0,uv,v0,ue,ve,ee⟩ :=
    rank_collision ji (h.limit j (by omega)) (h.complete i (by omega))
      (h.complete j (by omega)) he
  obtain ⟨r,ri,_,re⟩ := toSlot h u0 (uv.le.trans v0) (by omega)
    (by rw [ue]; exact h.high _ (by omega))
  obtain ⟨s,_,sj,se⟩ := toSlot h (u0.trans uv.le) v0 (by omega)
    (by rw [ve]; exact h.high _ (by omega))
  have rs : r < s := by unfold loc at re se; omega
  exact f r s (by omega) rs (by omega) (by unfold low; rw [re,se,ee])

lemma propagate (h : Run n a T D S) {l d : ℕ} (f : distinct a l d)
    (j : ℕ) (hj : l ≤ j) (he : j+d ≤ T+1) : distinct a j d := by
  induction j, hj using Nat.le_induction with
  | base => exact f
  | succ j _ ih => exact slide h (by omega) (ih (by omega))

lemma low_mem (h : Run n a T D S) {j : ℕ} (hj : j < T) : low a j ∈ S := by
  rw [← (h.complete j hj).1]
  exact src_mem.mpr ⟨loc a j,h.limit j hj,rfl,rfl⟩

lemma length_bound (h : Run n a T D S) {l d : ℕ}
    (hd : l+d ≤ T) (f : distinct a l d) : d ≤ S.card := by
  have q : (Ico l (l+d)).card ≤ S.card := by
    apply card_le_card_of_injOn (low a)
    · intro j hj
      exact low_mem h (lt_of_lt_of_le (mem_Ico.mp hj).2 hd)
    intro i hi j hj e
    obtain ⟨u,v⟩ := mem_Ico.mp hi
    obtain ⟨x,y⟩ := mem_Ico.mp hj
    rcases lt_trichotomy i j with t|t|t
    · exact False.elim (f i j u t y e)
    · exact t
    · exact False.elim (f j i x t v e.symm)
  simpa using q

lemma closeCycle (h : Run n a T D S) {l d : ℕ} (hd : l+d ≤ T)
    (f : distinct a l d) (bad : ¬ distinct a l (d+1)) :
    low a l = low a (l+d) := by
  unfold distinct at bad
  push Not at bad
  obtain ⟨i,j,u,v,w,e⟩ := bad
  have b : j = l+d := by
    by_contra neq
    exact f i j u v (by omega) e
  have c : i = l := by
    by_contra neq
    exact slide h hd f i j (by omega) v (by omega) e
  rw [c,b] at e
  exact e

#print axioms slide
#print axioms closeCycle

lemma wider (h : Run n a T D S) {u v : ℕ} (hu : u < v) (hv : v ≤ T)
    (e : low a u = low a v) (ne : ∀ t, u < t → t < v → low a t ≠ low a u) :
    peak a v = peak a u + 1 := by
  let x := low a u
  let i := loc a u
  let j := loc a v
  have ij : i < j := by unfold i j loc; omega
  have xp : x ≤ D := h.small u (by omega)
  have high : ∀ k, i < k → k < j → gap k ≤ x →
      x < gap (k-1) ∧ gap k ≠ x := by
    intro k l r b
    unfold i at l; unfold j at r; unfold loc at l r
    let t := (k-a)/2
    have kl : loc a t = k := by
      by_contra bad
      unfold loc at bad
      have w : k = loc a t+1 := by unfold loc; unfold t at *; omega
      have s := h.high t (by unfold t; omega)
      change D < gap (loc a t+1) at s
      rw [← w] at s
      omega
    have t1 : u < t := by unfold loc at kl; omega
    have t2 : t < v := by unfold loc at kl; omega
    have s := h.high (t-1) (by omega)
    change D < gap (loc a (t-1)+1) at s
    rw [show loc a (t-1)+1 = k-1 by unfold loc at *; omega] at s
    exact ⟨by omega,by rw [← kl]; exact ne t t1 t2⟩
  have eq : hits (j+1) x = insert (j,j+1) (hits (i+1) x) := by
    ext z
    obtain ⟨s,t⟩ := z
    simp only [hits,mem_filter,mem_product,mem_range,mem_insert,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨b1,b2⟩,st,d⟩
      by_cases ht : t ≤ i+1
      · right; omega
      have as0 := monoA st
      have w : OMA.S_oeis_a399492.a t = OMA.S_oeis_a399492.a s+x := by omega
      by_cases ht2 : t = j+1
      · have a1 : OMA.S_oeis_a399492.a j < OMA.S_oeis_a399492.a (j+1) := monoA (by omega)
        have a2 : OMA.S_oeis_a399492.a (j+1)-OMA.S_oeis_a399492.a j = x := e.symm
        subst t
        exact Or.inl ⟨monoA.injective (by omega),rfl⟩
      let k := t-1
      have kt : t = k+1 := by unfold k; omega
      have c := monoA.monotone (show s ≤ k by omega)
      rw [kt] at d
      obtain ⟨p,q⟩ := high k (by omega) (by omega) (by unfold gap; omega)
      by_cases sk : s = k
      · subst s; exact False.elim (q d)
      have c1 := monoA.monotone (show s ≤ k-1 by omega)
      have c2 : OMA.S_oeis_a399492.a k < OMA.S_oeis_a399492.a (k+1) := monoA (by omega)
      unfold gap at p
      rw [show k-1+1=k by omega] at p
      omega
    · rintro (⟨rfl,rfl⟩|h0)
      · exact ⟨⟨by omega,by omega⟩,by omega,e.symm⟩
      · omega
  have hn : (j,j+1) ∉ hits (i+1) x := by simp [hits]; omega
  have b := step i
  have c := step j
  rw [show gap i = x from rfl] at b
  rw [show gap j = x from e.symm,eq,card_insert_of_notMem hn] at c
  change OMA.S_oeis_a399492.a (j+2) - OMA.S_oeis_a399492.a (j+1) = OMA.S_oeis_a399492.a (i+2) - OMA.S_oeis_a399492.a (i+1) + 1
  omega

def translates (a l d H : ℕ) :=
  distinct a l d ∧ ∀ j, l ≤ j → j < l+H →
     low a (j+d) = low a j ∧ peak a (j+d) = peak a j + 1

lemma block (h : Run n a T D S) (l d H : ℕ) (pos : 0 < d)
    (end0 : l+H+d ≤ T) (f : distinct a l d)
    (b : ∀ j, l ≤ j → j < l+H → ¬ distinct a j (d+1)) :
    translates a l d H := by
  refine ⟨f,?_⟩
  intro j u v
  have y := propagate h f j u (by omega)
  have e := closeCycle h (by omega : j+d ≤ T) y (b j u v)
  refine ⟨e.symm,wider h (by omega) (by omega) e ?_⟩
  intro t t0 t1
  exact (y j t le_rfl t0 t1).symm

theorem periodic (h : Run n a T D S) (H : ℕ) (_hp : 0 < H) (hs : 0 < S.card)
    (ht : S.card*(H+1) ≤ T) :
    ∃ l d, 1 ≤ d ∧ d ≤ S.card ∧ l+H+d ≤ T ∧ translates a l d H := by
  by_contra bad
  have aux : ∀ k, k ≤ S.card → ∃ l, l ≤ k*H ∧ distinct a l (k+1) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0,by simp,by unfold distinct; intros; omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨l,e,f⟩ := ih (by omega)
      have b : l+H+(k+1) ≤ T := by
        have := Nat.mul_le_mul_right (H+1) hk
        rw [Nat.succ_mul,mul_add k H 1] at this
        omega
      by_cases g : ∃ j, l ≤ j ∧ j < l+H ∧ distinct a j (k+1+1)
      · obtain ⟨j,u,v,w⟩ := g
        exact ⟨j,by rw [Nat.succ_mul]; omega,w⟩
      exact False.elim (bad ⟨l,k+1,by omega,hk,b,block h l (k+1) H (by omega) b f
        (fun j u v e => g ⟨j,u,v,e⟩)⟩)
  obtain ⟨l,t,f⟩ := aux S.card le_rfl
  rw [mul_add,mul_one] at ht
  by_cases e : l+S.card+1 ≤ T
  · have := length_bound h (by omega : l+(S.card+1) ≤ T) f
    omega
  have h1 : ∀ k, k < T → low a (k+1) ∈ S := by
    intro k hk
    rw [nextLow,← (h.complete k hk).2]
    exact mem_image.mpr ⟨loc a k,mem_filter.mpr ⟨mem_range.mpr (h.limit k hk),rfl⟩,rfl⟩
  have b : (Ico l (l+(S.card+1))).card ≤ S.card := by
    apply card_le_card_of_injOn (low a)
    · intro j hj
      have := mem_Ico.mp hj
      by_cases u : j < T
      · exact low_mem h u
      rw [show j = (j-1)+1 by omega]
      exact h1 _ (by omega)
    intro i hi j hj eq
    obtain ⟨u,v⟩ := mem_Ico.mp hi
    obtain ⟨x,y⟩ := mem_Ico.mp hj
    rcases lt_trichotomy i j with q|q|q
    · exact False.elim (f i j u q y eq)
    · exact q
    · exact False.elim (f j i x q v eq.symm)
  rw [Nat.card_Ico] at b
  omega

#print axioms wider
#print axioms periodic
end Runs
/- Frequency and slack accounting from ReturnBand.lean. -/
def freq (n d : ℕ) := ((range n).filter fun i => gap i = d).card

lemma regroup (n : ℕ) (F : ℕ → ℕ) :
    (∑ i ∈ range n, F (gap i)) =
      ∑ d ∈ (range n).image gap, freq n d * F d := by
  have hm : ∀ i ∈ range n, gap i ∈ (range n).image gap :=
    fun i hi => mem_image_of_mem gap hi
  rw [← sum_fiberwise_of_maps_to hm (fun i => F (gap i))]
  refine sum_congr rfl ?_
  intro d _
  calc
    _ = ∑ _i ∈ (range n).filter (fun i => gap i = d), F d := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := by simp [freq]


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


lemma square_card (s : Finset ℕ) (hp : ∀ x ∈ s, 0 < x) :
    s.card ^ 2 ≤ 2 * ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert b s h ih =>
    have hn : b ∉ s := fun hh => (lt_irrefl b) (h b hh)
    have hb := hp b (mem_insert_self _ _)
    have hs : ∀ x ∈ s, 0 < x := fun x hx => hp x (mem_insert_of_mem hx)
    have hsub : insert 0 s ⊆ range b := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hm
      · exact mem_range.mpr hb
      · exact mem_range.mpr (h x hm)
    have hcard := card_le_card hsub
    have hz : 0 ∉ s := fun hh => (lt_irrefl 0) (hs 0 hh)
    rw [card_insert_of_notMem hz, card_range] at hcard
    rw [card_insert_of_notMem hn, sum_insert hn]
    nlinarith [ih hs]


def E (n : ℕ) := ∑ i ∈ range n, freq n (gap i)
def extra (i : ℕ) := (hits (i+1) (gap i)).card - freq (i+1) (gap i)

lemma E_sq (n : ℕ) : E n = ∑ d ∈ (range n).image gap, (freq n d)^2 := by
  simpa only [E, sq] using regroup n (freq n)

lemma freqSucc (n d : ℕ) :
    freq (n+1) d = freq n d + if gap n = d then 1 else 0 := by
  unfold freq
  rw [range_add_one, filter_insert]
  have hn : n ∉ (range n).filter (fun i => gap i = d) :=
    fun h => (Nat.lt_irrefl n) (mem_range.mp (mem_filter.mp h).1)
  split <;> simp [hn]

lemma E_succ (n : ℕ) : E (n+1) = E n + 2 * freq n (gap n) + 1 := by
  have hi : (∑ i ∈ range n, if gap n = gap i then 1 else 0 : ℕ) = freq n (gap n) := by
    rw [← sum_filter]
    simp [freq, eq_comm]
  unfold E
  rw [sum_range_succ]
  simp only [freqSucc n, sum_add_distrib, hi, if_true]
  omega

theorem identity (n : ℕ) : 2 * a (n+1) =
    2 + 3*n + E n + 2 * ∑ i ∈ range n, extra i := by
  induction n with
  | zero => simp [E]; rfl
  | succ n ih =>
    rw [step, E_succ, sum_range_succ]
    have h := singleHits (n+1) (gap n)
    unfold extra
    rw [freqSucc n, if_pos rfl] at h ⊢
    unfold extra at ih
    omega





def prior : ℕ → ℕ
  | 0 => 0
  | i+1 => gap i

lemma prior_inj (n p : ℕ) :
    Set.InjOn prior ↑((range n).filter fun i => gap i = p) := by
  intro i hi j hj he
  have h : gap i = gap j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have pos : ∀ k, 0 < gap k := fun k => Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self k))
  cases i <;> cases j <;> simp only [prior] at he
  · rfl
  · exact absurd he (ne_of_lt (pos _))
  · exact absurd he (ne_of_gt (pos _))
  · exact congrArg Nat.succ (adjacent_unique (Prod.ext he h))


def L (n : ℕ) := ∑ i ∈ range n, extra i

lemma total_gap (n : ℕ) : (∑ i ∈ range n, gap i) = a n := by
  have h : ∑ i ∈ range n, gap i = a n - a 0 := sum_range_tsub monoA.monotone _
  simpa only [show a 0 = 0 from rfl, Nat.sub_zero] using h





def income (i p : ℕ) := ∑ j ∈ (range i).filter (fun j => gap j = p), (prior j + 1)
def slack (i p : ℕ) := 2*income i p - (freq i p)^2

lemma slack_eq (i p : ℕ) : slack i p + (freq i p)^2 = 2*income i p := by
  let T := (range i).filter fun j => gap j = p
  let r := fun j => prior j + 1
  have hinj : Set.InjOn r ↑T := by
    intro a ha b hb h
    exact prior_inj i p ha hb (Nat.add_right_cancel h)
  have h := square_card (T.image r) (by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact Nat.succ_pos _)
  rw [card_image_of_injOn hinj,sum_image hinj] at h
  exact Nat.sub_add_cancel h


lemma slack_bound (i p : ℕ) : slack i p ≤ 2*L i+5*i+2 := by
  let T := insert p ((range i).image gap)
  have hm : ∀ j ∈ range i, gap j ∈ T :=
    fun j hj => mem_insert_of_mem (mem_image_of_mem gap hj)
  have hs := sum_congr (s₁ := T) (s₂ := T) rfl (fun d _ => slack_eq i d)
  rw [sum_add_distrib, ← mul_sum] at hs
  have h1 : slack i p ≤ ∑ d ∈ T, slack i d :=
    single_le_sum (f := slack i) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)
  have h2 : E i ≤ ∑ d ∈ T, (freq i d)^2 := by
    rw [E_sq]
    exact sum_le_sum_of_subset (subset_insert _ _)
  have h3 : (∑ d ∈ T, income i d) ≤ a (i+1)+i := by
    unfold income
    rw [sum_fiberwise_of_maps_to hm,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
    have ht : (∑ j ∈ range (i+1), prior j) = a i := by
      rw [sum_range_succ'];simp [prior,total_gap]
    rw [sum_range_succ] at ht
    have hlt : a i < a (i+1) := monoA (Nat.lt_succ_self i)
    omega
  have h4 : 2*a (i+1) = 2 + 3*i + E i + 2*L i := identity i
  omega


def incomingSet (n p : ℕ) :=
  ((range n).filter fun j => gap j = p).image prior


theorem holes_square (n p U : ℕ) (B : Finset ℕ)
    (hm : ∀ x ∈ B, x ≤ U ∧ x ∉ incomingSet n p) :
    B.card^2 + 2*B.card*freq n p ≤ 2*B.card*(U+1) + slack n p := by
  let T := (range n).filter fun j => gap j = p
  let R := incomingSet n p
  have hd : Disjoint R B := disjoint_left.mpr (fun {_} hr hb => (hm _ hb).2 hr)
  have hi : Function.Injective (fun x : ℕ => x+1) := fun _ _ he => Nat.add_right_cancel he
  have h := square_card ((R ∪ B).image (fun x : ℕ => x+1)) (by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact Nat.succ_pos _)
  rw [card_image_of_injective _ hi,sum_image hi.injOn,card_union_of_disjoint hd,
    sum_union hd] at h
  have hr : R.card = freq n p := card_image_of_injOn (prior_inj n p)
  have he : ∑ x ∈ R, (x+1) = income n p := by
    unfold R incomingSet
    rw [sum_image (prior_inj n p)]
    rfl
  rw [hr,he] at h
  have hb : ∑ x ∈ B, (x+1) ≤ B.card*(U+1) := by
    have hh := sum_le_sum (s := B) (fun x hx => Nat.add_le_add_right (hm x hx).1 1)
    simpa only [sum_const,smul_eq_mul] using hh
  nlinarith only [h,hb,slack_eq n p]




lemma arrived {n p x : ℕ} (h : x ∈ incomingSet n p) (hx : 0 < x) :
    ∃ i, i+1 < n ∧ gap i = x ∧ gap (i+1) = p := by
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  obtain ⟨g,t⟩ := mem_filter.mp hi
  cases i with
  | zero => simp [prior] at e; omega
  | succ k => exact ⟨k,mem_range.mp g,e,t⟩


lemma freq_mono (m n p : ℕ) (hm : m ≤ n) : freq m p ≤ freq n p :=
  card_le_card (filter_subset_filter _ (range_mono hm))


lemma response_eq (i : ℕ) : gap (i+1) = freq i (gap i)+2+extra i := by
  change a (i+2) - a (i+1) = _
  rw [step]
  have h := singleHits (i+1) (gap i)
  unfold extra
  rw [freqSucc,if_pos rfl] at h ⊢
  omega


lemma slack_pool (i : ℕ) (P : Finset ℕ) : (∑ p ∈ P, slack i p) ≤ 2*L i+5*i+2 := by
  let T := P ∪ (range i).image gap
  have hm : ∀ j ∈ range i, gap j ∈ T :=
    fun j hj => mem_union_right _ (mem_image_of_mem gap hj)
  have hs := sum_congr (s₁ := T) (s₂ := T) rfl (fun d _ => slack_eq i d)
  rw [sum_add_distrib, ← mul_sum] at hs
  have h1 : (∑ p ∈ P, slack i p) ≤ ∑ d ∈ T, slack i d :=
    sum_le_sum_of_subset subset_union_left
  have h2 : E i ≤ ∑ d ∈ T, (freq i d)^2 := by
    rw [E_sq]
    exact sum_le_sum_of_subset subset_union_right
  have h3 : (∑ d ∈ T, income i d) ≤ a (i+1)+i := by
    unfold income
    rw [sum_fiberwise_of_maps_to hm,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
    have ht : (∑ j ∈ range (i+1), prior j) = a i := by
      rw [sum_range_succ'];simp [prior,total_gap]
    rw [sum_range_succ] at ht
    have hlt : a i < a (i+1) := monoA (Nat.lt_succ_self i)
    omega
  have h4 : 2*a (i+1) = 2 + 3*i + E i + 2*L i := identity i
  omega



def rows (n : ℕ) := (range n).image gap
def costly (n t : ℕ) := (range n).filter fun i => t ≤ extra i
def vacancy (n t p : ℕ) := range (freq n p - t) \ incomingSet n p
def exceptional (n t : ℕ) :=
  (costly n t).image height ∪ (rows n).biUnion (vacancy n t)

lemma vacancy_price (n t p : ℕ) :
    2*t*(vacancy n t p).card ≤ slack n p := by
  by_cases e : t < freq n p
  · have g := holes_square n p (freq n p-t-1) (vacancy n t p) (by
      intro x hx
      obtain ⟨a,b⟩ := mem_sdiff.mp hx
      exact ⟨Nat.le_sub_one_of_lt (mem_range.mp a),b⟩)
    have h : freq n p-t-1+1+t = freq n p := by omega
    linarith only [g,congrArg (fun z => (vacancy n t p).card*z) h,
      Nat.zero_le ((vacancy n t p).card^2)]
  · simp [vacancy,Nat.sub_eq_zero_of_le (le_of_not_gt e)]

theorem exceptional_bound (n t : ℕ) :
    2*t*(exceptional n t).card ≤ 4*L n+5*n+2 := by
  have a : t*(costly n t).card ≤ L n := by
    have h : (∑ _ ∈ costly n t, t) ≤ ∑ i ∈ costly n t, extra i :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2
    rw [sum_const,smul_eq_mul,mul_comm] at h
    exact h.trans (sum_le_sum_of_subset (filter_subset _ _))
  have b := (sum_le_sum (s := rows n) fun p _ => vacancy_price n t p).trans (slack_pool n (rows n))
  rw [← mul_sum] at b
  have h : (exceptional n t).card ≤
      (costly n t).card + ∑ p ∈ rows n, (vacancy n t p).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_biUnion_le)
  linarith only [a,b,Nat.mul_le_mul_left (2*t) h]

def separates (n t x : ℕ) (S : Finset ℕ) :=
  (∀ p ∈ S, p ∈ rows n ∧ x+t < freq n p) ∧
  (∀ p ∈ rows n, p ∉ S → freq n p+t+2 ≤ x)

theorem saturated {n t x : ℕ} {S : Finset ℕ}
    (hx : 1 < x) (good : x ∉ exceptional n t) (hs : separates n t x S) :
    full n S x := by
  have u : src n x ⊆ S := by
    intro p hp
    obtain ⟨i,hi,e,g⟩ := src_mem.mp hp
    have b : extra i < t := by
      by_contra bad
      exact good (mem_union_left _ (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,by omega⟩,e⟩))
    have a := freq_mono i n p hi.le
    unfold height at e
    rw [response_eq,g] at e
    by_contra bad
    have := hs.2 p (mem_image.mpr ⟨i,mem_range.mpr hi,g⟩) bad
    omega
  have v : S ⊆ dst n x := by
    intro p hp
    obtain ⟨m,f⟩ := hs.1 p hp
    have k : x ∈ incomingSet n p := by
      by_contra bad
      exact good (mem_union_right _ (mem_biUnion.mpr
        ⟨p,m,mem_sdiff.mpr ⟨mem_range.mpr (by omega),bad⟩⟩))
    obtain ⟨i,hi,a,b⟩ := arrived k (by omega)
    cases i with
    | zero => have : gap 0 = 1 := rfl; omega
    | succ j => exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩,b⟩
  have eq : (src n x).card = (dst n x).card := (src_size n x).trans (dst_size n x).symm
  exact ⟨eq_of_subset_of_card_le u ((card_le_card v).trans eq.ge),
    (eq_of_subset_of_card_le v (eq.ge.trans (card_le_card u))).symm⟩

#print axioms exceptional_bound
#print axioms saturated

section Count

def follows (a l m H : ℕ) : Prop :=
  ∃ d, 1 ≤ d ∧ d ≤ m ∧ translates a l d H

open Classical

noncomputable def failed (a T m H : ℕ) :=
  (range (T-(H+m))).filter fun l => ¬ follows a l m H

noncomputable def advances (a T m H d : ℕ) :=
  (range (T-(H+m))).filter fun l => ¬ distinct a l (d+1) ∧ distinct a (l+H) (d+1)

variable {n a T D : ℕ} {S : Finset ℕ}

lemma progress (h : Run n a T D S) (H : ℕ) :
    failed a T S.card H ⊆ (Icc 1 S.card).biUnion (advances a T S.card H) := by
  intro l hl
  obtain ⟨ht,bad⟩ := mem_filter.mp hl
  have u := mem_range.mp ht
  let A := (Icc 1 (S.card+1)).filter fun d => distinct a l d
  have t : 1 ∈ A := mem_filter.mpr ⟨mem_Icc.mpr (by omega),by unfold distinct; intros; omega⟩
  have ne : A.Nonempty := ⟨_,t⟩
  let d := A.max' ne
  have b : d ∈ A := max'_mem _ ne
  obtain ⟨m,f⟩ := mem_filter.mp b
  obtain ⟨dp,dm⟩ := mem_Icc.mp m
  have e : d ≤ S.card := length_bound h (by omega) f
  have z : ¬ distinct a l (d+1) := by
    intro x
    have g : d+1 ∈ A := mem_filter.mpr ⟨mem_Icc.mpr (by omega),x⟩
    have : d+1 ≤ d := le_max' A _ g
    omega
  apply mem_biUnion.mpr
  refine ⟨d,mem_Icc.mpr ⟨dp,e⟩,mem_filter.mpr ⟨ht,z,?_⟩⟩
  by_contra q
  apply bad
  refine ⟨d,dp,e,block h l d H dp (by omega) f ?_⟩
  intro j _ hj g
  exact q (propagate h g _ hj.le (by omega))

lemma advance_bound (h : Run n a T D S) (H d : ℕ) (hd : d ≤ S.card) :
    (advances a T S.card H d).card ≤ H := by
  let A := advances a T S.card H d
  by_cases e : A.Nonempty
  · let l := A.min' e
    have hl : l ∈ A := min'_mem _ e
    have sub : A ⊆ Ico l (l+H) := by
      intro i hi
      apply mem_Ico.mpr
      refine ⟨min'_le _ _ hi,?_⟩
      by_contra b
      have t := mem_range.mp (mem_filter.mp hi).1
      exact (mem_filter.mp hi).2.1
        (propagate h (mem_filter.mp hl).2.2 i (by omega) (by omega))
    have t := card_le_card sub
    simpa [A] using t
  · change A.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp e]

theorem few_failed (h : Run n a T D S) (H : ℕ) :
    (failed a T S.card H).card ≤ S.card*H := by
  have e := (card_le_card (progress h H)).trans card_biUnion_le
  have b := sum_le_sum (s := Icc 1 S.card) fun d hd =>
    advance_bound h H d (mem_Icc.mp hd).2
  simpa using e.trans b

#print axioms few_failed
end Count

def common (n b : ℕ) := (rows n).filter fun p => b ≤ freq n p

lemma common_count (n b : ℕ) : (common n b).card*b ≤ n := by
  have h : (∑ _ ∈ common n b, b) ≤ ∑ p ∈ common n b, freq n p :=
    sum_le_sum fun _ hi => (mem_filter.mp hi).2
  rw [sum_const,smul_eq_mul] at h
  have e : (∑ p ∈ rows n, freq n p) = n := by
    simpa [rows] using (regroup n (fun _ => 1)).symm
  exact h.trans ((sum_le_sum_of_subset (filter_subset _ _)).trans e.le)

lemma costly_count (n t : ℕ) : (costly n t).card*t ≤ L n := by
  have h : (∑ _ ∈ costly n t, t) ≤ ∑ i ∈ costly n t, extra i :=
    sum_le_sum fun _ hi => (mem_filter.mp hi).2
  rw [sum_const,smul_eq_mul] at h
  exact h.trans (sum_le_sum_of_subset (filter_subset _ _))

lemma common_before {n t b i : ℕ} (hi : i < n) (he : i ∉ costly n t)
    (h : b+t+1 ≤ height i) : gap i ∈ common n b := by
  have m := freq_mono i n (gap i) hi.le
  have u : extra i < t := by
    by_contra bad
    exact he (mem_filter.mpr ⟨mem_range.mpr hi,by omega⟩)
  unfold height at h
  rw [response_eq] at h
  exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr hi),by omega⟩

lemma stream_price (n t b : ℕ) (U : Finset ℕ)
    (hb : ∀ x ∈ U, b+t+1 ≤ x) :
    ((range n).filter fun i => height i ∈ U).card ≤
      (costly n t).card + (common n b).card*U.card := by
  let J := (range n).filter fun i => height i ∈ U
  have c : (J \ costly n t).card ≤ ((common n b) ×ˢ U).card := by
    apply card_le_card_of_injOn (fun i => (gap i,height i))
    · intro i hi
      obtain ⟨h,e⟩ := mem_sdiff.mp hi
      obtain ⟨v,w⟩ := mem_filter.mp h
      exact mem_product.mpr ⟨common_before (mem_range.mp v) e (hb _ w),w⟩
    · exact adjacent_unique.injOn
  rw [card_product] at c
  have sub : J ⊆ costly n t ∪ (J \ costly n t) := by
    intro i hi
    by_cases h : i ∈ costly n t
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left c _))

def badHeights (n t b : ℕ) := (exceptional n t).filter fun x => b+t+1 ≤ x

theorem bad_slots (n t b : ℕ) :
    2*t*((range n).filter fun i => height i ∈ badHeights n t b).card ≤
      2*L n+(common n b).card*(4*L n+5*n+2) := by
  have h := stream_price n t b (badHeights n t b) fun _ hi => (mem_filter.mp hi).2
  have g : (badHeights n t b).card ≤ (exceptional n t).card := card_filter_le _ _
  linarith only [Nat.mul_le_mul_left (2*t) h,costly_count n t,
    Nat.mul_le_mul_left (common n b).card
      ((Nat.mul_le_mul_left (2*t) g).trans (exceptional_bound n t))]

lemma high_freq (n t b p : ℕ) (hp : b+t+1 ≤ p) :
    freq n p ≤ 1+(costly n t).card+(common n b).card := by
  have h := stream_price n t b {p} (by simp; omega)
  rw [card_singleton,mul_one] at h
  have sub : ((range n).filter fun i => gap i = p) ⊆ insert 0
      (((range n).filter fun i => height i ∈ ({p} : Finset ℕ)).image Nat.succ) := by
    intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp hi
    cases i with
    | zero => exact mem_insert_self _ _
    | succ k =>
      have := mem_range.mp u
      exact mem_insert_of_mem (mem_image.mpr
        ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),mem_singleton.mpr v⟩,rfl⟩)
  have g := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_image_of_injective _ Nat.succ_injective] at g
  unfold freq
  omega

def upperRows (n x : ℕ) := (rows n).filter fun p => x < freq n p

theorem separated_band {n t b x y : ℕ} (ht : 0 < t) (hx : b+3*t+3 ≤ x)
    (hy : y ≤ x+t ∧ x ≤ y+t)
    (sep : ∀ p ∈ common n b, freq n p+2*t+2 ≤ x ∨ x+2*t < freq n p)
    (good : y ∉ exceptional n t) : full n (upperRows n x) y := by
  apply saturated (by omega) good
  constructor
  · intro p hp
    obtain ⟨e,u⟩ := mem_filter.mp hp
    have := sep p (mem_filter.mpr ⟨e,by omega⟩)
    exact ⟨e,by omega⟩
  · intro p e u
    have a : freq n p ≤ x := le_of_not_gt fun k => u (mem_filter.mpr ⟨e,k⟩)
    by_cases h : b ≤ freq n p
    · have := sep p (mem_filter.mpr ⟨e,h⟩)
      omega
    omega

#print axioms bad_slots
#print axioms high_freq
#print axioms separated_band

theorem band_periods {n t b x a T : ℕ} (H : ℕ)
    (ht : 0 < t) (hx : b+3*t+3 ≤ x)
    (sep : ∀ p ∈ common n b, freq n p+2*t+2 ≤ x ∨ x+2*t < freq n p)
    (few : 1+(costly n t).card+(common n b).card ≤ x)
    (end0 : ∀ j < T, loc a j < n)
    (near : ∀ j < T, peak a j ≤ x+t ∧ x ≤ peak a j+t)
    (good : ∀ j < T, peak a j ∉ exceptional n t) :
    (failed a T (upperRows n x).card H).card ≤ (upperRows n x).card * H := by
  by_cases h0 : T = 0
  · simp [failed,h0]
  have full0 : ∀ j < T, full n (upperRows n x) (peak a j) :=
    fun j hj => separated_band ht hx (near j hj) sep (good j hj)
  have small : ∀ p ∈ upperRows n x, p ≤ b+t := by
    intro p hp
    have f := (mem_filter.mp hp).2
    by_contra bad
    have := high_freq n t b p (by omega)
    omega
  have run : Run n a T (b+t) (upperRows n x) := by
    refine ⟨?_,fun k hk => by have := near k hk; omega,end0,full0⟩
    intro k hk
    apply small
    by_cases h : k < T
    · rw [← (full0 k h).1]
      exact src_mem.mpr ⟨loc a k,end0 k h,rfl,rfl⟩
    have e : T-1 < T := by omega
    rw [show k = T-1+1 by omega,nextLow,← (full0 (T-1) e).2]
    exact mem_image.mpr ⟨loc a (T-1),mem_filter.mpr
      ⟨mem_range.mpr (end0 _ e),rfl⟩,rfl⟩
  exact few_failed run H

lemma rank_strict {n i j : ℕ} {S : Finset ℕ} (hi : i < n) (hj : j < n)
    (fi : full n S (height i)) (fj : full n S (height j))
    (g : (src (i+1) (height i)).card ≤ (src j (height j)).card) :
    dest i < dest j := by
  rw [new_src,rank_eq hi fi,rank_eq hj fj] at g
  by_contra bad
  have e : (S.filter fun x => x < dest j) ⊆ S.filter fun x => x < dest i :=
    (by
      intro x hx
      obtain ⟨t,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨t,by omega⟩)
  have := card_le_card e
  omega

theorem height_order {n a T D i j : ℕ} {S : Finset ℕ} (h : Run n a T D S)
    (hi : i < j) (hj : j < T) (f : distinct a i (j+1-i)) :
    low a (i+1) < low a (j+1) ↔ peak a j ≤ peak a i := by
  rw [nextLow,nextLow]
  have t : loc a i < loc a j := by unfold loc; omega
  have ni := h.limit i (hi.trans hj)
  have nj := h.limit j hj
  have fi := h.complete i (hi.trans hj)
  have fj := h.complete j hj
  constructor
  · intro e
    by_contra bad
    have g : peak a i < peak a j := by omega
    apply e.not_ge
    apply le_of_lt
    apply rank_strict nj ni fj fi
    apply card_le_card
    intro p hp
    obtain ⟨v,hv,vx,vg⟩ := src_mem.mp hp
    have m : p ∈ src n (peak a i) := by
      rw [fi.1,← fj.1]
      exact src_mem.mpr ⟨v,by omega,vx,vg⟩
    obtain ⟨u,_,ux,ug⟩ := src_mem.mp m
    have uv := before_of_lower (ug.trans vg.symm) (by rw [ux,vx]; exact g)
    have z : u < loc a i := by
      by_contra ne
      obtain ⟨r,r0,_,re⟩ := toSlot h (by omega : loc a i ≤ u) (by omega) hj
        (by rw [ux]; exact h.high _ (hi.trans hj))
      obtain ⟨s,_,s0,se⟩ := toSlot h (by omega : loc a i ≤ v) (by omega) hj
        (by rw [vx]; exact h.high _ hj)
      have rs : r < s := by unfold loc at re se; omega
      exact f r s r0 rs (by omega) (by unfold low; rw [re,se,ug,vg])
    exact src_mem.mpr ⟨u,z,ux,ug⟩
  · intro g
    rcases g.eq_or_lt with e|e
    · exact (dest_order e.symm).mpr t
    apply rank_strict ni nj fi fj
    apply card_le_card
    intro p hp
    obtain ⟨u,hu,ux,ug⟩ := src_mem.mp hp
    have m : p ∈ src n (peak a j) := by
      rw [fj.1,← fi.1]
      exact src_mem.mpr ⟨u,by omega,ux,ug⟩
    obtain ⟨v,_,vx,vg⟩ := src_mem.mp m
    have := before_of_lower (vg.trans ug.symm) (by rw [vx,ux]; exact e)
    exact src_mem.mpr ⟨v,by omega,vx,vg⟩

#print axioms band_periods
#print axioms height_order

/- Height histograms at the entrance to a translated run. -/
lemma nextA (i : ℕ) : a (i+1) = a i + gap i := by
  have h : a i < a (i+1) := monoA (by omega)
  unfold gap; omega

def freshHits (b e x : ℕ) := hits e x \ hits (b+1) x

lemma fresh_mem {b e x l r : ℕ} :
    (l,r) ∈ freshHits b e x ↔
    l < r ∧ b+1 < r ∧ r ≤ e ∧ a r = a l+x := by
  simp only [freshHits,mem_sdiff,hits,mem_filter,mem_product,mem_range]
  by_cases t : l < r
  · have := monoA t; omega
  · omega

lemma one_peak {b e x D l r : ℕ} (hb : 0 < b) (prev : D < gap (b-1))
    (hx : D < x ∧ x ≤ 2*D)
    (lo : ∀ k, loc b k < e → low b k ≤ D)
    (hi : ∀ k, loc b k + 1 < e → D < peak b k)
    (h : (l,r) ∈ freshHits b e x) :
    ∃ k, (l = loc b k ∨ l = loc b k + 1) ∧
      (r = loc b k + 2 ∨ r = loc b k + 3) := by
  obtain ⟨u,v,w,z⟩ := fresh_mem.mp h
  have bl : b ≤ l := by
    by_contra bad
    have s := monoA.monotone (show l ≤ b-1 by omega)
    have t := monoA.monotone (show b+1+1 ≤ r by omega)
    have e0 : D < gap (b+1) := by
      have q := hi 0 (by simp [loc]; omega)
      simpa [peak,height,loc] using q
    have a0 := nextA (b-1)
    rw [show b-1+1=b by omega] at a0
    have a1 := nextA (b+1)
    have a2 := nextA b
    omega
  let k := (l-b)/2
  have y : l = loc b k ∨ l = loc b k+1 := by unfold loc k; omega
  have t : loc b k + 1 < r := by
    by_contra bad
    have w0 := lo k (by omega)
    unfold low at w0
    rw [show r=loc b k+1 by omega,show l=loc b k by omega,nextA] at z
    omega
  have p : r ≤ loc b k + 3 := by
    by_contra bad
    have w0 := hi k (by omega)
    have j : loc b (k+1) = loc b k+1+1 := by unfold loc; omega
    have w1 := hi (k+1) (by omega)
    unfold peak height at w0 w1
    rw [j] at w1
    have := monoA.monotone (show l ≤ loc b k+1 by omega)
    have := monoA.monotone (show loc b k+1+1+1+1 ≤ r by omega)
    have := nextA (loc b k+1)
    have := nextA (loc b k+1+1)
    have := nextA (loc b k+1+1+1)
    omega
  exact ⟨k,y,by omega⟩

lemma move_gap {l r c : ℕ} (h : l < r) (hl : r ≤ l+3)
    (w : ℕ) (hw : l ≤ w ∧ w < r)
    (eq : ∀ i, l ≤ i → i < r → gap (i+c) = gap i + if i=w then 1 else 0) :
    a (r+c) + a l = a (l+c) + a r + 1 := by
  have f (i : ℕ) (g : l ≤ i) (t : i < r) :
      a (i+1+c) + a i = a (i+c) + a (i+1) + (if i=w then 1 else 0) := by
    rw [show i+1+c=i+c+1 by omega,nextA (i+c),nextA i,eq i g t]
    omega
  have t := f l le_rfl h
  by_cases e : r = l+1
  · rw [e]; split_ifs at t <;> omega
  have u := f (l+1) (by omega) (by omega)
  by_cases e' : r = l+1+1
  · rw [e']; split_ifs at t u <;> omega
  have v := f (l+1+1) (by omega) (by omega)
  rw [show r=l+1+1+1 by omega]
  split_ifs at t u v <;> omega

#print axioms one_peak

theorem new_growth {b e x D c : ℕ} (hb : 0 < b) (prev : D < gap (b-1))
    (hx : D < x ∧ x ≤ 2*D)
    (lo : ∀ k, loc b k < e → low b k ≤ D ∧ low b k = gap (loc b k+c))
    (hi : ∀ k, loc b k+1 < e → D < peak b k ∧ peak b k+1 = gap (loc b k+1+c)) :
    (freshHits b e x).card ≤ (freshHits b (e+c) (x+1)).card := by
  apply card_le_card_of_injOn (fun z : ℕ × ℕ => (z.1+c,z.2+c))
  · rintro ⟨l,r⟩ h
    obtain ⟨k,lk,rk⟩ := one_peak hb prev hx (fun i h => (lo i h).1) (fun i h => (hi i h).1) h
    obtain ⟨p,q,t,g⟩ := fresh_mem.mp h
    have eq : ∀ i, l ≤ i → i < r → gap (i+c) =
        gap i + if i=loc b k+1 then 1 else 0 := by
      intro i u v
      split
      · rename_i w
        subst i
        exact (hi k (by omega)).2.symm
      · rename_i w
        rw [add_zero]
        by_cases y : i = loc b k
        · subst i; exact (lo k (by omega)).2.symm
        have z : loc b (k+1) = i := by unfold loc at *; omega
        have a1 := (lo (k+1) (by omega)).2.symm
        unfold low at a1
        rw [z] at a1
        exact a1
    have := move_gap p (by omega) (loc b k+1) (by omega) eq
    change (l+c,r+c) ∈ freshHits b (e+c) (x+1)
    exact fresh_mem.mpr ⟨by omega,by omega,by omega,by omega⟩
  · intro u _ v _ he
    exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst he))
      (Nat.add_right_cancel (congrArg Prod.snd he))

lemma split_hits (b k : ℕ) :
    (hits (b+1) (peak b k)).card + (freshHits b (loc b k+2) (peak b k)).card + 1 =
      low b (k+1) := by
  have sub : hits (b+1) (peak b k) ⊆ hits (loc b k+2) (peak b k) := by
    intro z hz
    simp only [hits,mem_filter,mem_product,mem_range,loc] at *
    exact ⟨⟨by omega,by omega⟩,hz.2⟩
  unfold freshHits
  rw [add_comm (hits (b+1) (peak b k)).card,card_sdiff_add_card_eq_card sub,nextLow]
  have e := step (loc b k+1)
  change (hits (loc b k+1+1) (gap (loc b k+1))).card + 1 =
    a (loc b k+1+2) - a (loc b k+1+1)
  omega

theorem histogram {b d H D k : ℕ} (hb : 0 < b) (prev : D < gap (b-1))
    (f : translates b 0 d H) (hk : k+1 < H)
    (lo : ∀ j ≤ k, low b j ≤ D)
    (hi : ∀ j ≤ k, D < peak b j) (top : peak b k ≤ 2*D) :
    (hits (b+1) (peak b k+1)).card ≤ (hits (b+1) (peak b k)).card := by
  have sh (j : ℕ) : loc b (j+d) = loc b j+2*d := by unfold loc; omega
  have z := new_growth (e := loc b k+2) (c := 2*d) hb prev ⟨hi k le_rfl,top⟩ (by
    intro j hj
    have w : j ≤ k := by unfold loc at hj; omega
    have eq := (f.2 j (by omega) (by omega)).1
    unfold low at eq
    rw [sh] at eq
    exact ⟨lo j w,eq.symm⟩) (by
    intro j hj
    have w : j ≤ k := by unfold loc at hj; omega
    have eq := (f.2 j (by omega) (by omega)).2
    unfold peak height at eq
    rw [sh,show loc b j+2*d+1=loc b j+1+2*d by omega] at eq
    exact ⟨hi j w,eq.symm⟩)
  have x := split_hits b (k+d)
  rw [(f.2 k (by omega) (by omega)).2,sh,
    show loc b k+2*d+2=loc b k+2+2*d by omega,show k+d+1=k+1+d by omega,
    (f.2 (k+1) (by omega) (by omega)).1] at x
  have := split_hits b k
  omega

#print axioms histogram

lemma residue {b d H : ℕ} (hd : 0 < d) (f : translates b 0 d H)
    (i : ℕ) (hi : i ≤ H) : low b i = low b (i%d) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases e : i < d
    · rw [Nat.mod_eq_of_lt e]
    have t := (f.2 (i-d) (by omega) (by omega)).1
    have w : i-d+d = i := by omega
    rw [w] at t
    rw [t,ih (i-d) (by omega) (by omega),Nat.mod_eq_sub_mod (le_of_not_gt e)]

lemma block_mass {b l r x i : ℕ} (h : a r = a l+x)
    (hl : l = loc b i ∨ l = loc b i+1) (hr : r = loc b i+2 ∨ r = loc b i+3) :
    x = peak b i + (if l-loc b i = 0 then low b i else 0) +
      (if r-(loc b i+2) = 1 then low b (i+1) else 0) := by
  unfold low peak height
  rw [show loc b (i+1)=loc b i+1+1 by unfold loc; omega]
  have t := nextA (loc b i)
  have u := nextA (loc b i+1)
  have v := nextA (loc b i+1+1)
  rcases hl with g|g <;> rcases hr with y|y <;>
    rw [g,y] at h ⊢ <;>
    simp only [show loc b i+3=loc b i+1+1+1 from rfl,show loc b i+2=loc b i+1+1 from rfl] at * <;>
    split_ifs <;> omega

theorem fresh_bound {b d H D k x : ℕ} (hb : 0 < b) (prev : D < gap (b-1))
    (hd : 0 < d) (f : translates b 0 d H) (hk : k < H)
    (lo : ∀ j ≤ k, low b j ≤ D)
    (hi : ∀ j ≤ k, D < peak b j) (hx : D < x ∧ x ≤ 2*D) :
    (freshHits b (loc b k+2) x).card ≤ 4*d := by
  let A := freshHits b (loc b k+2) x
  have h : ∀ z ∈ A, ∃ j, j ≤ k ∧
      (z.1 = loc b j ∨ z.1 = loc b j + 1) ∧
      (z.2 = loc b j + 2 ∨ z.2 = loc b j + 3) := by
    rintro ⟨l,r⟩ hz
    obtain ⟨j,u,v⟩ := one_peak hb prev hx
      (fun i e => lo i (by unfold loc at e; omega))
      (fun i e => hi i (by unfold loc at e; omega)) hz
    have e := (fresh_mem.mp hz).2.2.1
    exact ⟨j,by unfold loc at v e; omega,u,v⟩
  choose! j hj using h
  let p := fun z : ℕ × ℕ => z.1 - loc b (j z)
  let q := fun z : ℕ × ℕ => z.2 - (loc b (j z)+2)
  let code := fun z => (j z%d,p z,q z)
  have u : A.card ≤ (range d ×ˢ range 2 ×ˢ range 2).card := by
    apply card_le_card_of_injOn code
    · intro z hz
      obtain ⟨_,m,n⟩ := hj z hz
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),mem_product.mpr
        ⟨mem_range.mpr (by simp only [code,p]; omega),mem_range.mpr (by simp only [code,q]; omega)⟩⟩
    intro z hz w hw eq
    simp only [code,Prod.mk.injEq] at eq
    obtain ⟨e,g,r⟩ := eq
    obtain ⟨z1,z2,z3⟩ := hj z hz
    obtain ⟨w1,w2,w3⟩ := hj w hw
    have ez : low b (j z) = low b (j w) := by
      rw [residue hd f (j z) (by omega),residue hd f (j w) (by omega),e]
    have en : low b (j z+1) = low b (j w+1) := by
      rw [residue hd f (j z+1) (by omega),residue hd f (j w+1) (by omega),
        Nat.add_mod (j z),Nat.add_mod (j w),e]
    have a1 := block_mass (fresh_mem.mp hz).2.2.2 z2 z3
    have a2 := block_mass (fresh_mem.mp hw).2.2.2 w2 w3
    unfold p at g
    unfold q at r
    rw [ez,en,g,r] at a1
    have pe : peak b (j z) = peak b (j w) := by omega
    have t : loc b (j z) = loc b (j w) := adjacent_unique (Prod.ext ez pe)
    exact Prod.ext (by omega) (by omega)
  rw [card_product,card_product,card_range,card_range] at u
  change A.card ≤ _
  omega

#print axioms fresh_bound
end OMA.S_oeis_a399492
