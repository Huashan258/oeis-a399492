import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sigma

/-
Pairs of ordered widths and clipped gap mass. Partial results only.
The sequence definition below is from lefttosolve2/open-math-agents,
statements/oeis-a399492.lean (credit @gblacher2).
The adjacent sum counting argument is related to the work of @Mikurox,
Left to Solve notes #3237079 and #3240401.
Extends the sequence setup of Sieve.lean (72ccd05). Author account: Huashan258. Developed with Codex.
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


abbrev Edge := ℕ × ℕ
def leftW (z : Edge) := a z.2 - a (z.1+1)
def rightW (z : Edge) := a z.2 - a (z.1+2)
def level (U : Finset ℕ) (x : ℕ) := (U.filter fun y => y ≤ x).card
def toll (U : Finset ℕ) (z : Edge) := level U (leftW z) - level U (rightW z)
def base (n : ℕ) (z : Edge) := freq n (gap z.1)+2
def clipped (D : ℕ) (z : Edge) := min D (gap (z.1+1))

structure Valid (n : ℕ) (U : Finset ℕ) (S : Finset Edge) : Prop where
  bounds : ∀ z ∈ S, z.1 < n ∧ z.2 < n ∧ z.1+2 ≤ z.2
  widths : ∀ z ∈ S, leftW z ∈ U ∧ rightW z ∈ U

lemma level_mono (U : Finset ℕ) : Monotone (level U) := by
  intro x y e
  exact card_le_card fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans e⟩

lemma level_strict (U : Finset ℕ) {x y : ℕ} (hy : y ∈ U) (e : x < y) :
    level U x < level U y := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨u,v.trans e.le⟩
  · intro h
    exact e.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨hy,le_rfl⟩))).2

lemma level_inj (U : Finset ℕ) {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U)
    (e : level U x = level U y) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((level_strict U hy h).ne e)
  · exact h
  exact False.elim ((level_strict U hx h).ne e.symm)

lemma aggregate (S : Finset Edge) (T : Finset α) [DecidableEq α]
    (f : Edge → α) (w : Edge → ℕ) (g : α → ℕ) (maps : ∀ z ∈ S, f z ∈ T)
    (bound : ∀ x ∈ T, (∑ z ∈ S.filter (fun z => f z = x), w z) ≤ g x) :
    (∑ z ∈ S, w z) ≤ ∑ x ∈ T, g x := by
  rw [← sum_fiberwise_of_maps_to maps w]
  exact sum_le_sum bound

section Widths
variable {n : ℕ} {U : Finset ℕ} {S : Finset Edge}

lemma width_eq (h : Valid n U S) {z : Edge} (hz : z ∈ S) :
    leftW z = rightW z + gap (z.1+1) ∧ rightW z < leftW z := by
  have u := monoA.monotone (h.bounds z hz).2.2
  have v : a (z.1+1) < a (z.1+2) := monoA (by omega)
  unfold leftW rightW gap
  rw [show z.1+1+1 = z.1+2 by omega]
  omega

lemma start_inj (h : Valid n U S) {z v : Edge} (hz : z ∈ S) (hv : v ∈ S)
    (i : z.1 = v.1) (x : leftW z = leftW v) : z = v := by
  have u := monoA.monotone (h.bounds z hz).2.2
  have w := monoA.monotone (h.bounds v hv).2.2
  have l : a (z.1+1) < a (z.1+2) := monoA (by omega)
  unfold leftW at x
  rw [← i] at w x
  exact Prod.ext i (monoA.injective (by omega))

lemma toll_sum (h : Valid n U S) : (∑ z ∈ S, toll U z) ≤ n*U.card := by
  have aux (j : ℕ) : (∑ z ∈ S.filter (fun z => z.2 = j), toll U z) ≤ U.card := by
    let f := fun i => level U (a j - a (i+1))
    have dec : Antitone f := fun i k e => level_mono U
      (Nat.sub_le_sub_left (monoA.monotone (Nat.add_le_add_right e 1)) _)
    have telescope (m : ℕ) : (∑ i ∈ range m, (f i - f (i+1))) + f m = f 0 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ]
        have : f (m+1) ≤ f m := dec (Nat.le_succ m)
        omega
    let A := S.filter fun z => z.2 = j
    have sub : A.image Prod.fst ⊆ range n := by
      intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (h.bounds _ (mem_filter.mp hz).1).1
    have inj : Set.InjOn (fun z : Edge => z.1) (A : Set Edge) := by
      intro z hz v hv e
      exact Prod.ext e ((mem_filter.mp hz).2.trans (mem_filter.mp hv).2.symm)
    have b := sum_le_sum_of_subset (f := fun i => f i - f (i+1)) sub
    rw [sum_image inj] at b
    refine le_trans (b := ∑ i ∈ range n, (f i - f (i+1))) ?_ ?_
    · refine le_trans (le_of_eq (sum_congr (s₁ := A) rfl ?_)) b
      intro z hz
      change level U (a z.2 - a (z.1+1)) - level U (a z.2 - a (z.1+2)) = _
      rw [(mem_filter.mp hz).2]
    · have u : f 0 ≤ U.card := card_filter_le _ _
      have := telescope n
      omega
  have v := aggregate S (range n) Prod.snd (toll U) (fun _ => U.card)
    (fun z hz => mem_range.mpr (h.bounds _ hz).2.1) (fun j _ => aux j)
  simpa using v

end Widths

section Account
variable {n : ℕ} {U : Finset ℕ} {S : Finset Edge}

lemma tax_sum (h : Valid n U S) : (∑ z ∈ S, extra z.1) ≤ U.card * L n := by
  have u := aggregate S (range n) Prod.fst (fun z => extra z.1)
    (fun i => U.card*extra i) (fun z hz => mem_range.mpr (h.bounds _ hz).1)
  unfold L
  rw [mul_sum]
  apply u
  intro i _
  let A := S.filter fun z => z.1 = i
  have b : A.card ≤ U.card := by
    apply card_le_card_of_injOn leftW
    · intro z hz; exact (h.widths z (mem_filter.mp hz).1).1
    · intro z hz v hv e
      obtain ⟨a1,a2⟩ := mem_filter.mp hz
      obtain ⟨b1,b2⟩ := mem_filter.mp hv
      exact start_inj h a1 b1 (a2.trans b2.symm) e
  have y : (∑ z ∈ A, extra z.1) = ∑ _ ∈ A, extra i := by
    apply sum_congr rfl
    intro z hz
    rw [(mem_filter.mp hz).2]
  rw [sum_const,smul_eq_mul] at y
  exact y.le.trans (Nat.mul_le_mul_right _ b)

def tag (U : Finset ℕ) (z : Edge) := (leftW z,toll U z)

lemma tag_inj (h : Valid n U S) {z v : Edge} (hz : z ∈ S) (hv : v ∈ S)
    (e : tag U z = tag U v) (g : gap z.1 = gap v.1) : z = v := by
  have x : leftW z = leftW v := congrArg Prod.fst e
  have y : toll U z = toll U v := congrArg Prod.snd e
  obtain ⟨u1,u2⟩ := width_eq h hz
  obtain ⟨v1,v2⟩ := width_eq h hv
  have t1 := level_mono U u2.le
  have t2 := level_mono U v2.le
  unfold toll at y
  rw [x] at y t1
  have r := level_inj U (h.widths _ hz).2 (h.widths _ hv).2 (by omega)
  exact start_inj h hz hv (adjacent_unique (Prod.ext g (by change gap (z.1+1) = gap (v.1+1); omega))) x

lemma same_tag_base (h : Valid n U S) (b : ℕ × ℕ)
    (eq : ∀ z ∈ S, tag U z = b) :
    (∑ z ∈ S, base n z) ≤ 3*n := by
  let f := fun z : Edge => gap z.1
  have inj : Set.InjOn f (S : Set Edge) :=
    fun z hz v hv => tag_inj h hz hv ((eq _ hz).trans (eq _ hv).symm)
  have sub : S.image f ⊆ (range n).image gap := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem gap (mem_range.mpr (h.bounds z hz).1)
  have u := card_le_card sub
  rw [card_image_of_injOn inj] at u
  have v := u.trans (card_image_le.trans (card_range n).le)
  have w := sum_le_sum_of_subset (f := freq n) sub
  have total : (∑ x ∈ (range n).image gap, freq n x) = n := by
    have m : ∀ i ∈ range n, gap i ∈ (range n).image gap :=
      fun i hi => mem_image_of_mem _ hi
    have z := sum_fiberwise_of_maps_to m (fun _ => (1:ℕ))
    simpa [freq] using z
  rw [sum_image inj,total] at w
  unfold base
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  unfold f at w
  omega

lemma small_sum (h : Valid n U S) (R : ℕ) (sm : ∀ z ∈ S, toll U z ≤ R) :
    (∑ z ∈ S, base n z) ≤ U.card * R * (3*n) := by
  have maps (z : Edge) (hz : z ∈ S) : tag U z ∈ U ×ˢ Icc 1 R := by
    have v := level_strict U (h.widths _ hz).1 (width_eq h hz).2
    exact mem_product.mpr ⟨(h.widths _ hz).1,mem_Icc.mpr ⟨by change 1 ≤ toll U z; unfold toll; omega,sm _ hz⟩⟩
  have u := aggregate S _ (tag U) (base n) (fun _ => 3*n) maps
  rw [sum_const,smul_eq_mul,card_product,Nat.card_Icc] at u
  simp only [Nat.add_sub_cancel] at u
  apply u
  intro b _
  exact same_tag_base (U := U) ⟨fun z hz => h.bounds z (mem_filter.mp hz).1,
    fun z hz => h.widths z (mem_filter.mp hz).1⟩ b (fun z hz => (mem_filter.mp hz).2)

theorem ordered_price (h : Valid n U S) (R D : ℕ) :
    R * (∑ z ∈ S, clipped D z) ≤
      R*(U.card*R*(3*n) + U.card*L n) + D*(n*U.card) := by
  let A := S.filter fun z => toll U z ≤ R
  have va : Valid n U A := ⟨fun z hz => h.bounds z (mem_filter.mp hz).1,
    fun z hz => h.widths z (mem_filter.mp hz).1⟩
  have sm := small_sum va R fun _ hz => (mem_filter.mp hz).2
  have e : (∑ z ∈ A, clipped D z) ≤ U.card*R*(3*n)+U.card*L n := by
    refine le_trans ?_ (Nat.add_le_add sm (tax_sum va))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    have w := freq_mono z.1 n (gap z.1) (va.bounds z hz).1.le
    unfold clipped base
    rw [response_eq]
    omega
  have l : R*(∑ z ∈ S \ A, clipped D z) ≤ D*(n*U.card) := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ ((sum_le_sum_of_subset
      (f := toll U) (show S \ A ⊆ S from sdiff_subset)).trans (toll_sum h)))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro z hz
    obtain ⟨q,r⟩ := mem_sdiff.mp hz
    have w : R ≤ toll U z := (lt_of_not_ge fun a => r (mem_filter.mpr ⟨q,a⟩)).le
    rw [mul_comm D]
    exact Nat.mul_le_mul w (min_le_left _ _)
  rw [← sum_sdiff (show A ⊆ S from filter_subset _ _),mul_add,add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ e) l

end Account
#print axioms ordered_price


/-- Length contributed by the gap after index i to cell [c*w,(c+1)*w]. -/
def cap (w c x : ℕ) := min (c*w+w) x - min (c*w) x
def part (w c i : ℕ) := cap w c (a (i+2)) - cap w c (a (i+1))
def excess (n w D c : ℕ) :=
  ∑ i ∈ range n, if D < gap (i+1) then part w c i else 0
def cell (w j : ℕ) := a j / w
def strip (n b w : ℕ) (z : Edge) :=
  z.1 < n ∧ z.2 < n ∧ z.1+2 ≤ z.2 ∧ b ≤ rightW z ∧ leftW z ≤ 5*w
def corridor (n b w : ℕ) :=
  (range n ×ˢ range n).filter fun z => b ≤ rightW z ∧ leftW z ≤ 5*w ∧ z.1+2 ≤ z.2
def loadAt (n b w D j : ℕ) :=
  ∑ i ∈ range n, if b ≤ rightW (i,j) ∧ leftW (i,j) ≤ 5*w ∧ i+2 ≤ j
    then clipped D (i,j) else 0

lemma cap_bound (w c x y : ℕ) (e : x ≤ y) :
    cap w c x ≤ cap w c y ∧ cap w c y ≤ cap w c x + (y-x) := by
  unfold cap
  omega

lemma part_cell (n w c : ℕ) (p : 0 < c) (q : 0 < w) (h : c*w+w ≤ a n) :
    ∑ i ∈ range n, part w c i = w := by
  have u (m : ℕ) : (∑ i ∈ range m, part w c i) + cap w c (a 1) = cap w c (a (m+1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have v := (cap_bound w c (a (m+1)) (a (m+2)) (monoA.monotone (by omega))).1
      rw [show m+1+1 = m+2 by omega]
      unfold part at *
      omega
  have z := u n
  have e : a 1 = 1 := rfl
  have f : 0 < c*w := Nat.mul_pos p q
  have g : a n < a (n+1) := monoA (by omega)
  unfold cap at z
  omega

lemma part_row (w m i : ℕ) :
    (∑ c ∈ range m, part w c i) ≤ gap (i+1) := by
  have z (t : ℕ) : (∑ c ∈ range t, part w c i) =
      min (t*w) (a (i+2)) - min (t*w) (a (i+1)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,ih,Nat.succ_mul]
      unfold part cap
      have e : a (i+1) < a (i+2) := monoA (by omega)
      omega
  rw [z]
  change _ ≤ a (i+2) - a (i+1)
  omega

theorem total_excess (n w D m : ℕ) (small : ∀ i < n, 2*(freq i (gap i)+2) ≤ D) :
    (∑ c ∈ range m, excess n w D c) ≤ 2*L n := by
  unfold excess L
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i hi
  split_ifs with h
  · refine (part_row w m i).trans ?_
    have := small i (mem_range.mp hi)
    rw [response_eq] at h ⊢
    omega
  · simp

theorem load_cell (n b w D c j : ℕ) (hw : 0 < w) (hb : b ≤ w) (hd : D ≤ w)
    (hc : 0 < c) (hj : j < n) (e : cell w j = c+3) :
    w ≤ excess n w D c + loadAt n b w D j := by
  unfold cell at e
  have l := Nat.div_mul_le_self (a j) w
  have r := Nat.mod_add_div (a j) w
  have t := Nat.mod_lt (a j) hw
  rw [e,add_mul] at l
  rw [e,mul_comm w,add_mul] at r
  have z : c*w+w ≤ a n := by have := monoA hj; omega
  conv_lhs => rw [← part_cell n w c hc hw z]
  unfold excess loadAt
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases big : D < gap (i+1)
  · rw [if_pos big]; exact Nat.le_add_right _ _
  rw [if_neg big,zero_add]
  by_cases pos : 0 < part w c i
  swap
  · omega
  have g : a (i+2)-a (i+1) ≤ D := le_of_not_gt big
  have v : a (i+1) < a (i+2) := monoA (by omega)
  have q : a (i+2) ≤ a j := by unfold part cap at pos; omega
  have a0 : i+2 ≤ j := monoA.le_iff_le.mp q
  have in0 : b ≤ rightW (i,j) ∧ leftW (i,j) ≤ 5*w ∧ i+2 ≤ j := by
    change b ≤ a j-a (i+2) ∧ a j-a (i+1) ≤ 5*w ∧ _
    unfold part cap at pos
    omega
  rw [if_pos in0]
  change _ ≤ min D (a (i+2)-a (i+1))
  have y := (cap_bound w c _ _ v.le).2
  unfold part
  omega

#print axioms load_cell
#print axioms total_excess


def sparsePairs (n b w : ℕ) (U : Finset ℕ) := ((range n) ×ˢ (range n)).filter
  fun z => b ≤ a z.2-a z.1 ∧ a z.2-a z.1 ≤ 5*w ∧ a z.2-a z.1 ∉ U

lemma load_sum (n b w D : ℕ) :
    (∑ j ∈ range n, loadAt n b w D j) = ∑ z ∈ corridor n b w, clipped D z := by
  unfold corridor loadAt
  rw [sum_filter,sum_product,sum_comm]

lemma inside {n b w : ℕ} {z : Edge} (hz : z ∈ corridor n b w) :
    z.1 < n ∧ z.2 < n ∧ z.1+2 ≤ z.2 ∧
    b ≤ rightW z ∧ rightW z ≤ leftW z ∧ leftW z ≤ 5*w := by
  obtain ⟨u,g,h,e⟩ := mem_filter.mp hz
  obtain ⟨x,y⟩ := mem_product.mp u
  exact ⟨mem_range.mp x,mem_range.mp y,e,g,Nat.sub_le_sub_left (monoA.monotone (by omega)) _,h⟩

theorem upper_load (n b w D R : ℕ) (U : Finset ℕ) :
    R * (∑ j ∈ range n, loadAt n b w D j) ≤
      R*(U.card*R*(3*n) + U.card*L n) + D*(n*U.card) +
        R*(2*(sparsePairs n b w U).card*D) := by
  let V := corridor n b w
  let S := V.filter fun z => leftW z ∈ U ∧ rightW z ∈ U
  let P := sparsePairs n b w U
  have valid : Valid n U S := by
    refine ⟨?_,fun z hz => (mem_filter.mp hz).2⟩
    intro z hz
    obtain ⟨a1,a2,a3,_⟩ := inside (mem_filter.mp hz).1
    exact ⟨a1,a2,a3⟩
  let f := fun z : Edge =>
    if leftW z ∈ U then (true,z.1+2,z.2) else (false,z.1+1,z.2)
  have inj : Set.InjOn f (↑(V \ S) : Set Edge) := by
    intro x _ y _ e
    unfold f at e
    split_ifs at e <;> simp at e <;> exact Prod.ext e.1 e.2
  have bnd : (V \ S).card ≤ (univ ×ˢ P : Finset (Bool × Edge)).card := by
    apply card_le_card_of_injOn f _ inj
    intro z hz
    obtain ⟨u,v⟩ := mem_sdiff.mp hz
    obtain ⟨_,j0,r,g,x,y⟩ := inside u
    unfold f
    split
    next h =>
      have z0 : rightW z ∉ U := fun q => v (mem_filter.mpr ⟨u,h,q⟩)
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (r.trans_lt j0),mem_range.mpr j0⟩,g,x.trans y,z0⟩⟩
    next h =>
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (show z.1+1 < n by omega),mem_range.mpr j0⟩,g.trans x,y,h⟩⟩
  have c : (V \ S).card ≤ 2*P.card := by simpa using bnd
  have last : (∑ z ∈ V \ S, clipped D z) ≤ 2*P.card*D := by
    have t := sum_le_sum (s := V \ S) (f := clipped D) (g := fun _ => D)
      (fun z _ => min_le_left _ _)
    rw [sum_const,smul_eq_mul] at t
    exact t.trans (Nat.mul_le_mul_right _ c)
  rw [load_sum,← sum_sdiff (show S ⊆ V from filter_subset _ _),mul_add,add_comm]
  exact Nat.add_le_add (ordered_price valid R D) (Nat.mul_le_mul_left _ last)

#print axioms upper_load


def fan (n b w : ℕ) (U : Finset ℕ) (i : ℕ) :=
  (range n).filter fun j => b ≤ a j-a i ∧ a j-a i ≤ 5*w ∧ a j-a i ∉ U

def usable (n b w T P : ℕ) (U : Finset ℕ) := (range n).filter fun i =>
  a i + T ≤ a (i+2) ∧ (fan n b w U i).card ≤ P

theorem usable_count (n b w T P : ℕ) (U : Finset ℕ) :
    P*n ≤ P*((usable n b w T P U).card+T*T) + (sparsePairs n b w U).card := by
  let A := (range n).filter fun i => a (i+2) < a i+T
  let B := (range n).filter fun i => P < (fan n b w U i).card
  have x : A.card ≤ T*T := by
    rw [← card_range T,← card_product]
    apply card_le_card_of_injOn (fun i => (gap i,gap (i+1))) _ adjacent_unique.injOn
    intro i hi
    have e : a (i+2) < a i+T := (mem_filter.mp hi).2
    have g : a i < a (i+1) := monoA (by omega)
    have h : a (i+1) < a (i+2) := monoA (by omega)
    exact mem_product.mpr ⟨mem_range.mpr (show a (i+1)-a i < T by omega),
      mem_range.mpr (show a (i+2)-a (i+1) < T by omega)⟩
  have y : B.card*P ≤ (sparsePairs n b w U).card := by
    have v : (∑ _ ∈ B, P) ≤ ∑ i ∈ B, (fan n b w U i).card :=
      sum_le_sum fun i hi => (mem_filter.mp hi).2.le
    rw [sum_const,smul_eq_mul] at v
    refine v.trans ((sum_le_sum_of_subset (show B ⊆ range n from filter_subset _ _)).trans ?_)
    unfold sparsePairs fan
    simp only [card_filter,sum_product]
    exact le_rfl
  have sub : range n ⊆ usable n b w T P U ∪ A ∪ B := by
    intro i hi
    by_cases u : a (i+2) < a i+T
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,u⟩))
    by_cases v : P < (fan n b w U i).card
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,v⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,by omega,by omega⟩))
  have z := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left x _)) _))
  rw [card_range] at z
  linarith only [Nat.mul_le_mul_left P z,y]

lemma close_vertices (S : Finset ℕ) (l b T : ℕ) (ht : 0 < T)
    (h : ∀ i ∈ S, a l ≤ a i ∧ a i-a l < b ∧ a i+T ≤ a (i+2)) :
    S.card ≤ (b/T+1)*2 := by
  let f := fun i => ((a i-a l)/T,i%2)
  have aux (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (e : f i = f j) : j ≤ i := by
    by_contra bad
    have g : i%2 = j%2 := congrArg Prod.snd e
    have z : (a i-a l)/T = (a j-a l)/T := congrArg Prod.fst e
    obtain ⟨u,_,v⟩ := h i hi
    have t : a (i+2) ≤ a j := monoA.monotone (by omega)
    have w := Nat.div_mul_le_self (a i-a l) T
    have y := Nat.mod_add_div (a j-a l) T
    rw [← z,mul_comm T] at y
    have := Nat.mod_lt (a j-a l) ht
    omega
  have q : S.card ≤ (range (b/T+1) ×ˢ range 2).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (h i hi).2.1.le)),mem_range.mpr (Nat.mod_lt _ (by omega))⟩
    intro i hi j hj e
    exact le_antisymm (aux _ _ hj hi e.symm) (aux _ _ hi hj e)
  simpa using q

theorem occupancy (n b w T P c : ℕ) (U : Finset ℕ) (hw : 0 < w) (ht : 0 < T) :
    ((usable n b w T P U).filter fun i => cell w i = c).card ≤
      (b/T+1)*2 + U.card + P := by
  let S := (usable n b w T P U).filter fun i => cell w i = c
  by_cases ne : S.Nonempty
  swap
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)).trans_le (Nat.zero_le _)
  let l := S.min' ne
  have hl : l ∈ S := min'_mem _ _
  have h (i : ℕ) (hi : i ∈ S) : a l ≤ a i ∧ a i-a l ≤ 5*w := by
    have e : a l/w = a i/w := (mem_filter.mp hl).2.trans (mem_filter.mp hi).2.symm
    have t := Nat.mod_add_div (a i) w
    rw [← e] at t
    have z := Nat.mul_div_le (a l) w
    have := Nat.mod_lt (a i) hw
    exact ⟨monoA.monotone (min'_le _ _ hi),by omega⟩
  let A := S.filter fun i => a i-a l < b
  let B := S.filter fun i => a i-a l ∈ U
  have x : A.card ≤ (b/T+1)*2 := by
    apply close_vertices A l b T ht
    intro i hi
    obtain ⟨v,e⟩ := mem_filter.mp hi
    exact ⟨(h i v).1,e,(mem_filter.mp (mem_filter.mp v).1).2.1⟩
  have y : B.card ≤ U.card := by
    apply card_le_card_of_injOn (fun i => a i-a l)
    · intro i hi; exact (mem_filter.mp hi).2
    intro i hi j hj e
    have s := (h i (mem_filter.mp hi).1).1
    have t := (h j (mem_filter.mp hj).1).1
    change a i-a l = a j-a l at e
    exact monoA.injective (by omega)
  have sub : S ⊆ A ∪ B ∪ fan n b w U l := by
    intro i hi
    by_cases q : a i-a l < b
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,q⟩))
    by_cases r : a i-a l ∈ U
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,r⟩))
    exact mem_union_right _ (mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hi).1).1,le_of_not_gt q,(h i hi).2,r⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add x y))
      (mem_filter.mp (mem_filter.mp hl).1).2.2))

#print axioms occupancy
#print axioms usable_count


theorem lower_load (n b w D T P : ℕ) (U : Finset ℕ)
    (hw : 0 < w) (ht : 0 < T) (hb : b ≤ w) (hd : D ≤ w)
    (small : ∀ i < n, 2*(freq i (gap i)+2) ≤ D) :
    (usable n b w T P U).card*w ≤ (∑ j ∈ range n, loadAt n b w D j) +
      (4*w + 2*L n)*((b/T+1)*2 + U.card + P) := by
  let S := usable n b w T P U
  let C := (b/T+1)*2 + U.card + P
  let m := a n + 1
  let f := fun j => if cell w j < 4 then w else excess n w D (cell w j-3)
  have prices : (∑ j ∈ S, f j) ≤ (4*w+2*L n)*C := by
    let g := fun c => if c < 4 then w else excess n w D (c-3)
    have tot : (∑ c ∈ range m, g c) ≤ 4*w+2*L n := by
      have z (l : ℕ) : (∑ c ∈ range l, g c) ≤ min l 4*w +
          ∑ i ∈ range (l-3), excess n w D i := by
        induction l with
        | zero => simp
        | succ l ih =>
          rw [sum_range_succ]
          by_cases e : l < 4
          · have u : g l = w := if_pos e
            rw [u,show min (l+1) 4 = min l 4+1 by omega,add_mul,one_mul]
            have q := sum_le_sum_of_subset (f := excess n w D)
              (range_mono (by omega : l-3 ≤ l+1-3))
            omega
          have u : g l = excess n w D (l-3) := if_neg e
          rw [u,show min (l+1) 4 = min l 4 by omega,
            show l+1-3 = l-3+1 by omega,sum_range_succ]
          omega
      exact (z m).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (min_le_right _ _))
        (total_excess n w D _ small))
    have maps (j : ℕ) (hj : j ∈ S) : cell w j ∈ range m := by
      have t := monoA (mem_range.mp (mem_filter.mp hj).1)
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans t.le))
    rw [← sum_fiberwise_of_maps_to maps f]
    refine le_trans ?_ (Nat.mul_le_mul_right C tot)
    rw [sum_mul]
    apply sum_le_sum
    intro c _
    have v : (∑ j ∈ S.filter (fun j => cell w j = c), f j) =
        ∑ _ ∈ S.filter (fun j => cell w j = c), g c := by
      apply sum_congr rfl
      intro j hj
      change g (cell w j) = g c
      rw [(mem_filter.mp hj).2]
    rw [v,sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (occupancy n b w T P c U hw ht)
  have p : (∑ _ ∈ S, w) ≤ ∑ j ∈ S, (loadAt n b w D j + f j) := by
    apply sum_le_sum
    intro j hj
    unfold f
    split
    · omega
    next e =>
      rw [add_comm]
      exact load_cell n b w D (cell w j-3) j hw hb hd (by omega)
        (mem_range.mp (mem_filter.mp hj).1) (by omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at p
  exact p.trans (Nat.add_le_add (sum_le_sum_of_subset (filter_subset _ _)) prices)

theorem corridor_bound (n b w D T P R : ℕ) (U : Finset ℕ)
    (hw : 0 < w) (ht : 0 < T) (hb : b ≤ w) (hd : D ≤ w)
    (small : ∀ i < n, 2*(freq i (gap i)+2) ≤ D) :
    R*P*n*w ≤
      P*(R*(U.card*R*(3*n) + U.card*L n) + D*(n*U.card) +
        R*(2*(sparsePairs n b w U).card*D)) +
      P*R*((4*w + 2*L n)*((b/T+1)*2 + U.card + P)) +
      R*w*(P*(T*T)+(sparsePairs n b w U).card) := by
  linarith only [Nat.mul_le_mul_left (R*w) (usable_count n b w T P U),
    Nat.mul_le_mul_left (P*R) (lower_load n b w D T P U hw ht hb hd small),
    Nat.mul_le_mul_left P (upper_load n b w D R U)]

#print axioms corridor_bound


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

theorem early_price (n N p A t b : ℕ) (U : Finset ℕ) (ha : 0 < A)
    (h : ∀ q ∈ U, freq N p + 2 + 2*b ≤ A*q ∧ A*q < freq n p - t ∧ cutoff n p (A*q) < N) :
    b^2 * U.card ≤ b^2 * (vacancy n t p).card + b*L N + ∑ i ∈ range N, change2 i := by
  let B := (range N).filter fun i => b ≤ extra i
  let C := (range N).filter fun i => b ≤ delta (prior i) (gap (i+1))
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
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr lt,c⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr lt,by unfold delta; omega⟩)
      · intro i _ j _ e
        exact Nat.eq_of_mul_eq_mul_left ha e
    exact w.trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le.trans (card_union_le B C)) _))
  have u : b*B.card ≤ L N := by
    have w : (∑ _ ∈ B, b) ≤ ∑ i ∈ B, extra i :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2
    rw [sum_const,smul_eq_mul,mul_comm] at w
    exact w.trans (sum_le_sum_of_subset (filter_subset _ _))
  have v : b^2*C.card ≤ ∑ i ∈ range N, change2 i := by
    have w : (∑ _ ∈ C, b^2) ≤ ∑ i ∈ C, change2 i :=
      sum_le_sum fun _ hi => Nat.pow_le_pow_left (mem_filter.mp hi).2 2
    rw [sum_const,smul_eq_mul,mul_comm] at w
    exact w.trans (sum_le_sum_of_subset (filter_subset _ _))
  linarith only [Nat.mul_le_mul_left (b^2) sub,Nat.mul_le_mul_left b u,v]

def loc (a k : ℕ) := a + 2*k
def low (a k : ℕ) := gap (loc a k)
def peak (a k : ℕ) := height (loc a k)
def distinct (a l d : ℕ) := ∀ u v, l ≤ u → u < v → v < l+d → low a u ≠ low a v

def translates (a l d H : ℕ) :=
  distinct a l d ∧ ∀ j, l ≤ j → j < l+H →
     low a (j+d) = low a j ∧ peak a (j+d) = peak a j + 1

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


/-- Equal widths over k consecutive returns on the same source cannot repeat
while the first stretch still covers the second endpoint. -/
theorem separated_samples {i d H k t j w : ℕ} (h : translates i 0 d H)
    (hd : 0 < d) (hk : 0 < k) (ht : 0 < t)
    (gj : gap j = gap i) (gw : gap w = gap i)
    (rj : freq j (gap i) = freq i (gap i)+t)
    (rw0 : freq w (gap i) = freq j (gap i)+k)
    (eq : a w-a j = a (loc i (k*d))-a i) :
    H < (t+k)*d := by
  by_contra! e
  have a1 := (Nat.mul_le_mul_right d (Nat.le_add_right t k)).trans e
  have a2 := (Nat.mul_le_mul_right d (Nat.le_add_left k t)).trans e
  obtain ⟨g1,r1⟩ := cycle_rank hd h t a1
  obtain ⟨g2,r2⟩ := cycle_rank hd h (t+k) e
  have u : j = loc i (t*d) := rank_unique (gj.trans g1.symm) (by rw [gj,g1,r1,rj])
  have v : w = loc i ((t+k)*d) := rank_unique (gw.trans g2.symm) (by
    rw [gw,g2,r2,rw0,rj,add_assoc])
  rw [u,v,add_mul] at eq
  have z : spanW i (t*d) (k*d) = spanW i (0*d) (k*d) := by
    simp only [spanW,vertex,zero_mul,zero_add]
    rw [show loc i 0 = i by unfold loc; omega]
    exact eq
  have q := cycle_width h t k e
  rw [z] at q
  have p := cycle_width h 0 k (by simpa using a2)
  linarith only [p,q,Nat.mul_pos (Nat.mul_pos hk hd) ht]

#print axioms separated_samples


theorem sparse_count (n N p b w : ℕ) (U : Finset ℕ) (hb : 0 < b)
    (late : ∀ q, b ≤ q → q ≤ 5*w → q ∉ U → N ≤ cutoff n p q) :
    (sparsePairs N b w U).card ≤ (5*w+1)*p := by
  have sub : sparsePairs N b w U ⊆
      (range (5*w+1)).biUnion (fun q => hits (cutoff n p q) q) := by
    rintro ⟨i,j⟩ hz
    obtain ⟨v,g,r,l⟩ := mem_filter.mp hz
    change b ≤ a j-a i at g
    have t := late (a j-a i) g r l
    have ij : i < j := monoA.lt_iff_lt.mp (by omega)
    obtain ⟨x,y⟩ := mem_product.mp v
    exact mem_biUnion.mpr ⟨a j-a i,mem_range.mpr (Nat.lt_succ_of_le r),
      mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr ((mem_range.mp x).trans_le (Nat.le_succ_of_le t)),
         mem_range.mpr ((mem_range.mp y).trans_le (Nat.le_succ_of_le t))⟩,ij,rfl⟩⟩
  have u := sum_le_sum (s := range (5*w+1)) (f := fun q => (hits (cutoff n p q) q).card)
    (g := fun _ => p) (fun q _ => cutoff_count n p q)
  rw [sum_const,smul_eq_mul,card_range] at u
  exact (card_le_card sub).trans (card_biUnion_le.trans u)

#print axioms early_price
#print axioms sparse_count


/-- If all source frequencies in an earlier prefix are small, a later
frequent label must pay through either its value or the exceptional set. -/
theorem prefix_test (n N p b w D T P R t s : ℕ)
    (hw : 0 < w) (ht : 0 < T) (hb : 0 < b) (bw : b ≤ w) (hd : D ≤ w)
    (lo : freq N p + 2 + 2*s ≤ b) (hi : 5*w < freq n p - t)
    (small : ∀ i < N, 2*(freq i (gap i)+2) ≤ D) :
    ∃ C : ℕ, s^2*C ≤ s^2*(vacancy n t p).card + s*L N + (∑ i ∈ range N, change2 i) ∧
    R*P*N*w ≤
      P*(R*(C*R*(3*N) + C*L N) + D*(N*C) + R*(2*((5*w+1)*p)*D)) +
      P*R*((4*w + 2*L N)*((b/T+1)*2 + C + P)) +
      R*w*(P*(T*T)+(5*w+1)*p) := by
  let U := (Icc b (5*w)).filter fun q => cutoff n p q < N
  have h : ∀ q ∈ U, freq N p+2+2*s ≤ 1*q ∧ 1*q < freq n p - t ∧
      cutoff n p (1*q) < N := by
    intro q hq
    obtain ⟨e,v⟩ := mem_filter.mp hq
    obtain ⟨u,z⟩ := mem_Icc.mp e
    rw [one_mul]
    exact ⟨lo.trans u,z.trans_lt hi,v⟩
  have y := sparse_count n N p b w U hb fun q hq qr v => le_of_not_gt fun e =>
    v (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,qr⟩,e⟩)
  refine ⟨U.card,early_price n N p 1 t s U (by decide) h,?_⟩
  refine (corridor_bound N b w D T P R U hw ht bw hd small).trans ?_
  gcongr

/-- Packing bound for ranks with a prescribed width over k returns. -/
theorem width_packing (S : Finset ℕ) (x y k Q l h : ℕ) (hk : 0 < k) (hq : 0 < Q)
    (data : ∀ i ∈ S, gap i = x ∧ l ≤ freq i x ∧ freq i x ≤ l+h ∧
      ∃ d, 0 < d ∧ translates i 0 d ((Q+k)*d) ∧ a (loc i (k*d))-a i = y) :
    S.card ≤ h/Q+1 := by
  let f := fun i => (freq i x-l)/Q
  have aux (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (e : f i = f j) : freq j x ≤ freq i x := by
    by_contra! bad
    obtain ⟨gi,li,ui,d,hd,tr,q⟩ := data i hi
    obtain ⟨gj,lj,uj,b,hb,tr2,q2⟩ := data j hj
    have s := Nat.mod_add_div (freq j x-l) Q
    have c : (freq j x-l)/Q = (freq i x-l)/Q := e.symm
    rw [c] at s
    have u := Nat.mul_div_le (freq i x-l) Q
    have v := Nat.mod_lt (freq j x-l) hq
    have step : freq j x-l < freq i x-l+Q := by omega
    obtain ⟨z,r⟩ := cycle_rank hb tr2 k
      (Nat.mul_le_mul_right _ (Nat.le_add_left k Q))
    rw [gj] at z r
    have w := separated_samples (t := freq j x-freq i x) tr hd hk (by omega)
      (gj.trans gi.symm) (z.trans gi.symm) (by rw [gi]; omega)
      (by rw [gi]; exact r) (q2.trans q.symm)
    exact w.not_ge (Nat.mul_le_mul_right _ (by omega))
  have bound : S.card ≤ (range (h/Q+1)).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have e := (data i hi).2.2.1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : freq i x-l ≤ h)))
    intro i hi j hj e
    have a1 := (data i hi).1
    have a2 := (data j hj).1
    apply rank_unique (a1.trans a2.symm)
    rw [a1,a2]
    exact le_antisymm (aux j i hj hi e.symm) (aux i j hi hj e)
  simpa using bound

#print axioms prefix_test
#print axioms width_packing

end OMA.S_oeis_a399492
