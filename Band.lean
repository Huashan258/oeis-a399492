import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-
Excess outside a two-sided interval for OEIS A399492. The final hypothesis is OPEN.
The sequence definition below is from lefttosolve2/open-math-agents,
statements/oeis-a399492.lean (credit @gblacher2).
The adjacent sum counting argument is related to the work of @Mikurox,
Left to Solve notes #3237079 and #3240401.
Author account: Huashan258. Developed with Codex.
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

lemma boundByHits (n : ℕ) :
    a (n+1) ≤ n+1 + ∑ i ∈ range n, (hits (n+1) (gap i)).card := by
  induction n with
  | zero => rw [sum_range_zero]; exact Nat.le_refl 1
  | succ n ih =>
    have aux : (∑ i ∈ range n, (hits (n+1) (gap i)).card) ≤
               ∑ i ∈ range n, (hits (n+1+1) (gap i)).card := by
      refine sum_le_sum ?_
      intro i _
      apply card_le_card
      intro z hz
      simp only [hits, mem_filter, mem_product, mem_range] at *
      exact ⟨⟨by omega, by omega⟩, hz.2⟩
    have last : (hits (n+1) (gap n)).card ≤ (hits (n+1+1) (gap n)).card := by
      apply card_le_card
      intro z hz
      simp only [hits, mem_filter, mem_product, mem_range] at *
      exact ⟨⟨by omega, by omega⟩, hz.2⟩
    rw [step n, sum_range_succ]
    omega


/-- If r sent p-r and p, the two-step representation of p is already
present by the time that arrival at p needs its next response. -/
lemma forcedHit (i j t r p : ℕ) (hr : gap i = r) (hr' : gap j = r)
    (hs : gap (i+1) = p-r) (hp : gap (j+1) = p) (hj : j+1 ≤ t) :
    i < j ∧ (i,i+2) ∈ hits (t+1) p := by
  have h1 : a i < a (i+1) := monoA (Nat.lt_succ_self i)
  have h2 : a (i+1) < a (i+1+1) := monoA (Nat.lt_succ_self (i+1))
  have pa : 0 < r := by rw [← hr]; unfold gap; omega
  have pb : 0 < p-r := by rw [← hs]; unfold gap; omega
  have hij : i < j := by
    rcases lt_trichotomy i j with h|h|h
    · exact h
    · subst j; omega
    · have := row j i h (hr'.trans hr.symm)
      omega
  refine ⟨hij, mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_range.mpr (by omega)⟩, by omega, ?_⟩⟩
  change a (i+1+1) - a i = p
  unfold gap at hr hs
  omega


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

lemma counted (n : ℕ) : a (n+1) ≤ n+1 +
    ∑ d ∈ (range n).image gap, freq n d * (hits (n+1) d).card := by
  simpa only [regroup n (fun d => (hits (n+1) d).card)] using boundByHits n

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

lemma energy (n : ℕ) :
    ∑ d ∈ (range n).image gap, (freq n d)^2 ≤ 2 * a (n+1) := by
  let g := fun i => gap (i+1)
  have hm : ∀ i ∈ range n, gap i ∈ (range n).image gap :=
    fun i hi => mem_image_of_mem gap hi
  have ht : ∑ i ∈ range n, g i ≤ a (n+1) := by
    have he : ∑ i ∈ range (n+1), gap i = a (n+1) - a 0 :=
      sum_range_tsub monoA.monotone _
    rw [sum_range_succ'] at he
    unfold g
    omega
  apply le_trans _ (Nat.mul_le_mul_left 2 ht)
  rw [← sum_fiberwise_of_maps_to hm g, mul_sum]
  apply sum_le_sum
  intro d _
  let S := (range n).filter (fun i => gap i = d)
  have hg : Set.InjOn g ↑S := by
    intro i hi j hj he
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hj).2
    exact adjacent_unique (Prod.ext (h1.trans h2.symm) he)
  have hp : ∀ x ∈ S.image g, 0 < x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self (i+1)))
  have he := square_card _ hp
  rw [card_image_of_injOn hg, sum_image hg] at he
  exact he


/-- At a row cutoff t, K lists single steps and J lists the earlier
two-step witnesses. The two sets of endpoint pairs are disjoint. -/
lemma rowCost (t p D : ℕ) (K J : Finset ℕ)
    (ht : gap t = p) (hD : p + gap (t+1) ≤ D)
    (hK : ∀ i ∈ K, i ≤ t ∧ gap i = p)
    (hJ : ∀ i ∈ J, ∃ j, j+1 ≤ t ∧ gap j = gap i ∧
      gap (i+1) = p-gap i ∧ gap (j+1) = p) :
    p + 1 + K.card + J.card ≤ D := by
  let L := fun i : ℕ => (i,i+1)
  let R := fun i : ℕ => (i,i+2)
  have hd : Disjoint (K.image L) (J.image R) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨k,_,he⟩ := mem_image.mp hz'
    simp only [L,R, Prod.mk.injEq] at he
    omega
  have sub : (K.image L) ∪ (J.image R) ⊆ hits (t+1) p := by
    intro z hz
    rcases mem_union.mp hz with hx|hx
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hit,he⟩ := hK i hi
      change (i,i+1) ∈ hits (t+1) p
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
        mem_range.mpr (by omega)⟩, Nat.lt_succ_self _, he⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,he,hs,hp⟩ := hJ i hi
      exact (forcedHit i j t (gap i) p rfl he hs hp hj).2
  have hc := card_le_card sub
  have il : Function.Injective L := fun _ _ he => congrArg Prod.fst he
  have ir : Function.Injective R := fun _ _ he => congrArg Prod.fst he
  rw [card_union_of_disjoint hd, card_image_of_injective _ il,
    card_image_of_injective _ ir] at hc
  have hu : gap (t+1) = 1 + (hits (t+1) p).card := by
    change a (t+2) - a (t+1) = _
    rw [step t, ht]
    omega
  omega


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




def dev (i : ℕ) :=
  7 * (gap i - 2 * extra i) + (10 * extra i - 7 * gap i)

def D (n : ℕ) := ∑ i ∈ range n, dev i
def prior : ℕ → ℕ
  | 0 => 0
  | i+1 => gap i
def loss : ℕ → ℕ
  | 0 => 0
  | i+1 => dev i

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

def toll (n i : ℕ) := loss i + 10 * freq n (prior i) + 10

lemma band_cost (i n : ℕ) (hi : i < n) :
    10 * gap i ≤ 7 * prior i + toll n i ∧
    7 * prior i ≤ 14 * gap i + toll n i := by
  unfold toll
  cases i with
  | zero =>
    rw [show gap 0 = 1 from rfl, prior, loss]
    omega
  | succ i =>
    have hf : freq (i+1) (gap i) ≤ freq n (gap i) := by
      apply card_le_card
      intro j hj
      obtain ⟨h1,h2⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h1).trans hi),h2⟩
    have he : gap (i+1) = 1 + freq (i+1) (gap i) + extra i := by
      change a (i+2) - a (i+1) = _
      rw [step i]
      unfold extra
      have := singleHits (i+1) (gap i)
      omega
    rw [prior,loss]
    unfold dev
    constructor <;> omega

lemma freqBudget (n p : ℕ) :
    ∑ i ∈ (range n).filter (fun i => gap i = p), freq n (prior i) ≤ n := by
  let T := ((range n).filter fun i => gap i = p).image prior
  rw [← sum_image (prior_inj n p)]
  have h : ∑ d ∈ ((range n).image gap ∪ T), freq n d = n := by
    have hm : Set.MapsTo gap ↑(range n) ↑((range n).image gap ∪ T) :=
      fun i hi => mem_union_left _ (mem_image_of_mem gap hi)
    simpa [freq] using (card_eq_sum_card_fiberwise hm).symm
  exact le_trans (sum_le_sum_of_subset (subset_union_right (s₁ := (range n).image gap) (s₂ := T))) h.le



lemma narrow (n p : ℕ) :
    let T := (range n).filter fun i => gap i = p
    let U := T.filter fun i => 10 * toll n i ≤ T.card
    35 * U.card ≤ 20*p + T.card + 35 := by
  intro T U
  let b := (100*p + 69 - T.card) / 70
  have hz : ∀ i ∈ U, b ≤ prior i ∧ prior i < b + ((20*p + T.card) / 35 + 1) := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    obtain ⟨h5,h6⟩ := band_cost i n (mem_range.mp h3)
    rw [h4] at h5 h6
    unfold b
    omega
  have hc : U.card ≤ (20*p + T.card) / 35 + 1 := by
    rw [← card_range ((20*p + T.card) / 35 + 1)]
    apply card_le_card_of_injOn (fun i => prior i - b)
    · intro i hi
      have := hz i hi
      apply mem_range.mpr
      dsimp
      omega
    · intro i hi j hj he
      have := hz i hi
      have ht := hz j hj
      apply prior_inj n p (mem_filter.mp hi).1 (mem_filter.mp hj).1
      dsimp at he
      omega
  omega

lemma band_row (n p : ℕ) :
    let T := (range n).filter fun i => gap i = p
    34 * T.card ^ 2 ≤ 20 * p * T.card + 350 * (∑ i ∈ T, loss i) +
      3500 * n + 3535 * T.card := by
  intro T
  let P := fun i => 10 * toll n i ≤ T.card
  have h1 : 35 * (T.filter P).card ≤ 20*p + T.card + 35 := narrow n p
  have h2 : (T.filter (fun i => ¬ P i)).card * T.card ≤ 10 * ∑ i ∈ T, toll n i := by
    have hh : ∀ i ∈ T.filter (fun i => ¬ P i), T.card ≤ 10 * toll n i :=
      fun i hi => le_of_not_ge (mem_filter.mp hi).2
    have h := sum_le_sum hh
    rw [sum_const, ← mul_sum] at h
    exact h.trans (Nat.mul_le_mul_left 10
      (sum_le_sum_of_subset (filter_subset _ _)))
  have h3 := card_filter_add_card_filter_not (s := T) P
  have h4 : ∑ i ∈ T, freq n (prior i) ≤ n := freqBudget n p
  have htoll : (∑ i ∈ T, toll n i) = ∑ i ∈ T, (loss i + 10 * freq n (prior i) + 10) := rfl
  rw [htoll] at h2
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const] at h2
  change _ ≤ 10 * ((∑ i ∈ T, loss i) + 10 * (∑ i ∈ T, freq n (prior i)) + T.card * 10) at h2
  have hm := Nat.mul_le_mul_right T.card h1

  have he : ((T.filter P).card + (T.filter (fun i => ¬ P i)).card) * T.card =
      T.card * T.card := by rw [h3]
  have hsum := Nat.add_le_add hm (Nat.mul_le_mul_left 35 h2)
  rw [mul_assoc, ← mul_add, ← add_mul, he] at hsum
  nlinarith! only [hsum, h4]


lemma group_band (n p S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    34 * (freq n p)^2 ≤
      ∑ i ∈ (range n).filter (fun i => gap i = p), (20 * gap i + 350 * loss i + 7035*S) := by
  let T := (range n).filter fun i => gap i = p
  have hh : ∑ i ∈ T, 20 * gap i = ∑ _i ∈ T, 20 * p :=
    sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
  rw [sum_add_distrib, sum_add_distrib, hh, sum_const, ← mul_sum, sum_const]
  change 34 * T.card^2 ≤ T.card * (20*p) + 350 * (∑ i ∈ T, loss i) + T.card * (7035*S)
  by_cases h : T.card ≤ S
  · nlinarith only [Nat.mul_le_mul_left T.card h, Nat.zero_le (T.card*S),
      Nat.zero_le (T.card*p), Nat.zero_le (∑ i ∈ T, loss i)]
  · have hx : n ≤ T.card*S := hn.trans (by nlinarith)
    have hrow : 34 * T.card^2 ≤ 20*p*T.card + 350 * (∑ i ∈ T, loss i) +
        3500*n + 3535*T.card := band_row n p
    nlinarith only [hx, hrow, Nat.mul_le_mul_left T.card (show 1 ≤ S from hs)]

lemma loss_le (n : ℕ) : ∑ i ∈ range n, loss i ≤ D n := by
  cases n with
  | zero => simp [D]
  | succ n =>
    unfold D
    rw [sum_range_succ', sum_range_succ]
    simp [loss]

theorem energy_band (n S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    34 * E n ≤ 20 * a n + 350 * D n + 7035 * S * n := by
  have hm : ∀ i ∈ range n, gap i ∈ (range n).image gap :=
    fun i hi => mem_image_of_mem gap hi
  have hh := sum_le_sum (s := (range n).image gap)
    (fun p _ => group_band n p S hs hn)
  have he : ∑ i ∈ range n, gap i = a n - a 0 := sum_range_tsub monoA.monotone _
  rw [← mul_sum, ← E_sq, sum_fiberwise_of_maps_to hm, sum_add_distrib,
      sum_add_distrib, ← mul_sum, ← mul_sum, he, show a 0 = 0 from rfl,
      Nat.sub_zero, sum_const, card_range] at hh
  change 34 * E n ≤ 20*a n + 350 * (∑ i ∈ range n, loss i) + n * (7035*S) at hh
  nlinarith [loss_le n]

theorem excess_bound (n S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    2 * a n ≤ 1784 * D n + 35175 * S * n + 510*n + 340 := by
  have hw : ∀ i ∈ range n, 10 * extra i ≤ 7 * gap i + dev i := by
    intro i _
    unfold dev
    omega
  have h := sum_le_sum hw
  have he : ∑ i ∈ range n, gap i = a n - a 0 := sum_range_tsub monoA.monotone _
  rw [← mul_sum, sum_add_distrib, ← mul_sum, he, show a 0 = 0 from rfl, Nat.sub_zero] at h
  have hh := energy_band n S hs hn
  unfold D at *
  have hmono : a n ≤ a (n+1) := monoA.monotone (by omega)
  linarith [identity n]


/-- A converse finite estimate: no frozen counts or record assumptions. -/
theorem excess_reverse (n : ℕ) : D n ≤ 17*a (n+1) := by
  have he : ∑ i ∈ range n, gap i = a n - a 0 := sum_range_tsub monoA.monotone _
  have aux : ∀ i ∈ range n, dev i ≤ 7 * gap i + 10 * extra i := by
    intro i _
    unfold dev
    omega
  have h := sum_le_sum aux
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, he, show a 0 = 0 from rfl, Nat.sub_zero] at h
  have hmono : a n ≤ a (n+1) := monoA.monotone (by omega)
  unfold D
  linarith [identity n, Nat.zero_le (E n)]

def BandTest : Prop := ∃ K : ℕ, ∀ n : ℕ, D n ≤ K * n * (n.sqrt + 1)

lemma band_bound (K n S : ℕ) (ht : D n ≤ K*n*S)
    (hs : 0 < S) (hn : n ≤ S^2) (h : 1 ≤ n) :
    a n ≤ (892*K+18013) * n * S := by
  have he := excess_bound n S hs hn
  have h2 := Nat.mul_le_mul_left n (show 1 ≤ S from hs)
  nlinarith only [ht, he, h2, h, Nat.zero_le (S*n)]
open Filter
open scoped Asymptotics



theorem band_reduction (test : BandTest) :
    (fun n : ℕ => (a n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  apply Asymptotics.isBigO_iff.mpr
  obtain ⟨K,hK⟩ := test
  refine ⟨2 * (892 * (K : ℝ) + 18013), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hs : n ≤ (n.sqrt+1)^2 := by
    rw [sq]
    exact (Nat.lt_succ_sqrt n).le
  have hc := band_bound K n (n.sqrt+1) (hK n) (by omega) hs hn
  have hc' : (a n : ℝ) ≤ (892 * (K : ℝ) + 18013) * (n : ℝ) * ((n.sqrt : ℝ) + 1) := by exact_mod_cast hc
  have hr : (n.sqrt : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have hq : (n.sqrt : ℝ) + 1 ≤ 2 * Real.sqrt n := by
    linarith [Real.one_le_sqrt.mpr h]
  have he : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp,
      Real.rpow_one, Real.sqrt_eq_rpow]
  change ‖(a n : ℝ)‖ ≤ 2 * (892 * (K : ℝ) + 18013) * ‖(n : ℝ) ^ (3 / 2 : ℝ)‖
  rw [he, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hm := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (892*(K : ℝ)+18013)*(n : ℝ))
  nlinarith only [hc', hm]


lemma hit_size (n d : ℕ) : (hits n d).card ≤ n := by
  conv_rhs => rw [← card_range n]
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨h,hl,_⟩ := mem_filter.mp hz
    have hj := mem_range.mp (mem_product.mp h).2
    exact mem_range.mpr (by omega)
  · intro z hz w hw he
    obtain ⟨_,hz1,hz2⟩ := mem_filter.mp hz
    obtain ⟨_,hw1,hw2⟩ := mem_filter.mp hw
    have h1 := monoA hz1
    have h2 := monoA hw1
    apply Prod.ext he
    apply monoA.injective
    rw [he] at hz2 h1
    omega

lemma gap_size (n : ℕ) : gap n ≤ n+1 := by
  cases n with
  | zero => exact Nat.le_refl 1
  | succ n =>
    have hh := hit_size (n+1) (gap n)
    change a (n+2) - a (n+1) ≤ n+1+1
    rw [step]
    omega

def exceptions (n : ℕ) := (range n).filter (fun i => dev i ≠ 0)

lemma sparse_bound (n : ℕ) : D n ≤ (exceptions n).card * (17*n) := by
  have hsub : D n = ∑ i ∈ exceptions n, dev i := by
    unfold D exceptions
    exact (sum_subset (filter_subset _ _) (by
      intro i hi ho
      by_contra h
      exact ho (mem_filter.mpr ⟨hi,h⟩))).symm
  rw [hsub]
  apply sum_le_card_nsmul
  intro i hi
  have hj := mem_range.mp (mem_filter.mp hi).1
  have hg := gap_size i
  have hw : extra i ≤ i+1 := (Nat.sub_le _ _).trans (hit_size _ _)
  unfold dev
  omega

theorem sparse_reduction
    (test : ∃ K : ℕ, ∀ n : ℕ, (exceptions n).card ≤ K * (n.sqrt+1)) :
    (fun n : ℕ => (a n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3/2 : ℝ)) := by
  apply band_reduction
  obtain ⟨K,hK⟩ := test
  refine ⟨17*K, fun n => ?_⟩
  exact (sparse_bound n).trans ((Nat.mul_le_mul_right (17*n) (hK n)).trans (by
    apply le_of_eq; ring))


lemma reverse_local (n : ℕ) : D n ≤ 51*a n := by
  by_cases hn : n = 0
  · subst n; simp [D]
  have hl : n ≤ a n := monoA.id_le n
  have hg := gap_size n
  unfold gap at hg
  have hh := excess_reverse n
  omega

lemma band_upper (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) ≤ 892 * (D n : ℝ) + 36026 * (n : ℝ) ^ (3/2 : ℝ) := by
  have hs : n ≤ (n.sqrt+1)^2 := by
    rw [sq]
    exact (Nat.lt_succ_sqrt n).le
  have hx := excess_bound n (n.sqrt+1) (by omega) hs
  have ha : a n ≤ 892 * D n + 18013 * n * (n.sqrt + 1) := by
    nlinarith [Nat.zero_le (n.sqrt*n)]
  have hc : (a n : ℝ) ≤ 892 * (D n : ℝ) + 18013 * (n : ℝ) * ((n.sqrt : ℝ)+1) :=
    by exact_mod_cast ha
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hr : (n.sqrt : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have hq : (n.sqrt : ℝ) + 1 ≤ 2 * Real.sqrt n := by
    linarith [Real.one_le_sqrt.mpr h]
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  nlinarith [mul_le_mul_of_nonneg_left hq hp.le]

theorem band_iff :
    ((fun n : ℕ => (a n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3/2 : ℝ))) ↔
    ((fun n : ℕ => (D n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3/2 : ℝ))) := by
  rw [Asymptotics.isBigO_iff, Asymptotics.isBigO_iff]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨51*c, ?_⟩
    filter_upwards [h] with n hv
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hv ⊢
    have hr : (D n : ℝ) ≤ 51*(a n : ℝ) := by exact_mod_cast reverse_local n
    linarith
  · rintro ⟨c,h⟩
    refine ⟨892*c+36026, ?_⟩
    filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hv hn
    have hp : 0 ≤ (n : ℝ)^(3/2 : ℝ) := by positivity
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hp] at hv ⊢
    linarith [band_upper n hn]

#print axioms excess_bound
#print axioms band_iff
#print axioms sparse_reduction
end OMA.S_oeis_a399492
