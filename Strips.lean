import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-
Translated interval counts and row spans for OEIS A399492. Partial results, not a proof of the conjecture.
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




def span2 (i : ℕ) := gap i + gap (i+1)

lemma span_eq (i : ℕ) : span2 i = a (i+2) - a i := by
  have h : a i < a (i+1) := monoA (Nat.lt_succ_self _)
  have k : a (i+1) < a (i+1+1) := monoA (Nat.lt_succ_self _)
  change gap i + gap (i+1) = a (i+1+1) - a i
  unfold gap
  omega

lemma span_pos (i : ℕ) : 0 < span2 i := by
  rw [span_eq]
  exact Nat.sub_pos_of_lt (monoA (by omega))


lemma prefixSpan (n : ℕ) :
    (∑ i ∈ range n, span2 i) + a 0 + a 1 = a n + a (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, span_eq]
    have h : a n ≤ a (n+2) := monoA.monotone (by omega)
    change _ = a (n+1) + a (n+2)
    omega

lemma inside (T : Finset ℕ) (M k : ℕ) (hk : 0 < k)
    (len : ∀ i ∈ T, k ≤ span2 i)
    (diam : ∀ i ∈ T, ∀ j ∈ T, a (j+2) ≤ a i + M) :
    T.card ≤ 2*M/k := by
  apply (Nat.le_div_iff_mul_le hk).mpr
  by_cases ht : T.Nonempty
  · let l := T.min' ht
    let r := T.max' ht
    have hl : l ∈ T := min'_mem T ht
    have hr : r ∈ T := max'_mem T ht
    have hs : T ⊆ Ico l (r+1) := fun i hi =>
      mem_Ico.mpr ⟨min'_le T i hi, Nat.lt_succ_of_le (le_max' T i hi)⟩
    have h := sum_range_add_sum_Ico span2 (mem_Ico.mp (hs hl)).2.le
    have hu := sum_le_sum_of_subset (f := span2) hs
    have hd := diam l hl r hr
    have hx : a l ≤ a (l+1) := monoA.monotone (by omega)
    have hy : a (r+1) ≤ a (r+1+1) := monoA.monotone (by omega)
    change a (r+1+1) ≤ _ at hd
    have hv := sum_le_sum len
    rw [sum_const] at hv
    change T.card * k ≤ ∑ i ∈ T, span2 i at hv
    have he := prefixSpan (r+1)
    have hf := prefixSpan l
    omega
  · simp [not_nonempty_iff_eq_empty.mp ht]

lemma costSum (n M S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    (∑ i ∈ range n, 2*M / span2 i) ≤ 4*M*S := by
  let F := fun i => 2*M / span2 i
  let U := (range n).filter fun i => span2 i < S
  have hsmall : (∑ i ∈ U, F i) ≤ S * (2*M) := by
    have hm : ∀ i ∈ U, span2 i ∈ range S :=
      fun i hi => mem_range.mpr (mem_filter.mp hi).2
    rw [← sum_fiberwise_of_maps_to hm F]
    apply le_trans (b := ∑ _i ∈ range S, 2*M) _ (by simp)
    apply sum_le_sum
    intro s _
    let V := U.filter fun i => span2 i = s
    have hc : V.card ≤ s := by
      rw [← card_range s]
      apply card_le_card_of_injOn gap
      · intro i hi
        have he : gap i + gap (i+1) = s := (mem_filter.mp hi).2
        have hp : 0 < gap (i+1) := Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self _))
        exact mem_range.mpr (by omega)
      · intro i hi j hj eq
        have h1 : gap i + gap (i+1) = s := (mem_filter.mp hi).2
        have h2 : gap j + gap (j+1) = s := (mem_filter.mp hj).2
        exact adjacent_unique (Prod.ext eq (by change gap (i+1) = gap (j+1); omega))
    have hc2 : ∑ i ∈ V, F i = ∑ _ ∈ V, 2*M/s :=
      sum_congr rfl (fun i hi => by unfold F; rw [(mem_filter.mp hi).2])
    rw [hc2, sum_const]
    change V.card * (2*M/s) ≤ 2*M
    exact (Nat.mul_le_mul_right _ hc).trans (Nat.mul_div_le _ _)
  have hbig : (∑ i ∈ range n, F i) ≤ (∑ i ∈ U, F i) + n * (2*M/S) := by
    have hx : ∀ i ∈ range n, F i ≤ (if span2 i < S then F i else 0) + 2*M/S := by
      intro i _
      split
      · exact Nat.le_add_right _ _
      · rw [zero_add]; exact Nat.div_le_div_left (by omega) hs
    have hu := sum_le_sum hx
    rw [sum_add_distrib, ← sum_filter, sum_const, card_range] at hu
    exact hu
  have bound : n * (2*M/S) ≤ S * (2*M) := by
    rw [sq] at hn
    apply (Nat.mul_le_mul_right _ hn).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  change (∑ i ∈ range n, F i) ≤ _
  nlinarith

abbrev Edge := ℕ × ℕ

def budget (n d : ℕ) := 1 + (hits n d).card

lemma output_bound (i n : ℕ) (hi : i < n) :
    gap (i+1) ≤ budget n (gap i) := by
  have hsub : hits (i+1) (gap i) ⊆ hits n (gap i) := by
    intro z hz
    simp only [hits, mem_filter, mem_product, mem_range] at *
    exact ⟨⟨by omega, by omega⟩, hz.2⟩
  have hc := card_le_card hsub
  change a (i+2) - a (i+1) ≤ 1 + (hits n (gap i)).card
  rw [step i]
  omega


lemma closed_inside (T : Finset ℕ) (M k : ℕ) (hk : 0 < k)
    (len : ∀ i ∈ T, k ≤ span2 i)
    (diam : ∀ i ∈ T, ∀ j ∈ T, a j ≤ a i + M) :
    T.card ≤ 2*M/k+2 := by
  by_cases ht : T.Nonempty
  · let r := T.max' ht
    let P := fun i => i+2 ≤ r
    have h1 : (T.filter P).card ≤ 2*M/k := by
      apply inside _ M k hk
      · exact fun i hi => len i (mem_filter.mp hi).1
      · intro i hi j hj
        exact (monoA.monotone (mem_filter.mp hj).2).trans
          (diam i (mem_filter.mp hi).1 r (T.max'_mem ht))
    have h2 : (T.filter fun i => ¬P i).card ≤ 2 := by
      have hs : (T.filter fun i => ¬P i) ⊆ ({r,r-1} : Finset ℕ) := by
        intro i hi
        obtain ⟨h,hp⟩ := mem_filter.mp hi
        have hm : i ≤ r := le_max' T i h
        unfold P at hp
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
    have := card_filter_add_card_filter_not (s := T) P
    omega
  · simp [not_nonempty_iff_eq_empty.mp ht]

lemma strip_charge (T : Finset Edge) (x y : Edge → ℕ) (n M S : ℕ)
    (hs : 0 < S) (hn : n ≤ S^2)
    (small : ∀ z ∈ T, x z < n ∧ span2 (x z) ≤ span2 (y z))
    (inj : ∀ z ∈ T, ∀ w ∈ T, x z = x w → y z = y w → z = w)
    (diam : ∀ z ∈ T, ∀ w ∈ T, x z = x w → a (y z) ≤ a (y w) + M) :
    T.card ≤ 4*M*S+2*n := by
  have hm : Set.MapsTo x ↑T ↑(range n) := fun z hz => mem_range.mpr (small z hz).1
  rw [card_eq_sum_card_fiberwise hm]
  have hc : (∑ i ∈ range n, (2*M / span2 i + 2)) ≤ 4*M*S+2*n := by
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_comm n 2]
    exact Nat.add_le_add_right (costSum n M S hs hn) _
  apply le_trans _ hc
  apply sum_le_sum
  intro i _
  let Q := T.filter fun z => x z = i
  have hy : Set.InjOn y ↑Q := by
    intro z hz w hw eq
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    obtain ⟨h3,h4⟩ := mem_filter.mp hw
    exact inj _ h1 _ h3 (h2.trans h4.symm) eq
  change Q.card ≤ _
  rw [← card_image_of_injOn hy]
  apply closed_inside _ _ _ (span_pos i)
  · intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    rw [← h2]
    exact (small _ h1).2
  · intro j hj k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    obtain ⟨h3,h4⟩ := mem_filter.mp hw
    exact diam _ h3 _ h1 (h4.trans h2.symm)



theorem translated (n S D M : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) :
    (∑ d ∈ Icc D (D+M), budget n d) ≤ 4*(n+1)+1+9*M*S := by
  let T := ((range (n+1)) ×ˢ (range (n+1))).filter fun z : Edge =>
    z.1 < z.2 ∧ a z.2 - a z.1 ∈ Icc D (D+M)
  let diff := fun z : Edge => a z.2 - a z.1
  have hm : Set.MapsTo diff ↑T ↑(Icc D (D+M)) := fun _ hz => (mem_filter.mp hz).2.2
  have ct : (∑ d ∈ Icc D (D+M), (hits n d).card) = T.card := by
    rw [card_eq_sum_card_fiberwise hm]
    apply sum_congr rfl
    intro d hd
    congr 1
    ext z
    simp only [T,diff,hits,mem_filter]
    grind
  have info : ∀ z ∈ T, z.1 < n+1 ∧ z.2 < n+1 ∧ a z.1+D ≤ a z.2 ∧ a z.2 ≤ a z.1+D+M := by
    intro z hz
    obtain ⟨hh,h1,h2⟩ := mem_filter.mp hz
    obtain ⟨hl,hu⟩ := mem_Icc.mp h2
    have := monoA h1
    exact ⟨mem_range.mp (mem_product.mp hh).1, mem_range.mp (mem_product.mp hh).2,
      by omega,by omega⟩
  let P := fun z : Edge => span2 z.1 ≤ span2 z.2
  have h1 : (T.filter P).card ≤ 4*M*S+2*(n+1) := by
    apply strip_charge _ Prod.fst Prod.snd _ _ _ hs hn
    · intro z hz
      exact ⟨(info z (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
    · exact fun _ _ _ _ x y => Prod.ext x y
    · intro z hz w hw e
      have hae := congrArg a e
      have := info z (mem_filter.mp hz).1
      have := info w (mem_filter.mp hw).1
      omega
  have h2 : (T.filter fun z => ¬P z).card ≤ 4*M*S+2*(n+1) := by
    apply strip_charge _ Prod.snd Prod.fst _ _ _ hs hn
    · intro z hz
      exact ⟨(info z (mem_filter.mp hz).1).2.1,Nat.le_of_not_ge (mem_filter.mp hz).2⟩
    · exact fun _ _ _ _ x y => Prod.ext y x
    · intro z hz w hw e
      have hae := congrArg a e
      have := info z (mem_filter.mp hz).1
      have := info w (mem_filter.mp hw).1
      omega
  have h3 := card_filter_add_card_filter_not (s := T) P
  unfold budget
  rw [sum_add_distrib,ct,sum_const,smul_eq_mul,mul_one,Nat.card_Icc]
  have h4 : M ≤ M*S := by nlinarith
  rw [mul_assoc 4 M S] at h1 h2
  rw [mul_assoc 9 M S]
  omega



def fiber (n p : ℕ) := (range n).filter fun i => gap i = p

lemma row_strip (n S p D M : ℕ) (hs : 0 < S) (hn : n+2 ≤ S^2)
    (ho : ∀ i ∈ fiber n p, gap (i+1) ∈ Icc D (D+M)) :
    (∑ i ∈ fiber n p, gap (i+2)) ≤ 4*(n+2)+1+9*M*S := by
  let u := fun i => gap (i+1)
  have inj : Set.InjOn u ↑(fiber n p) := by
    intro i hi j hj he
    exact adjacent_unique (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he)
  have sub : (fiber n p).image u ⊆ Icc D (D+M) := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact ho i hi
  have he : ∀ i ∈ fiber n p, gap (i+2) ≤ budget (n+1) (u i) := by
    intro i hi
    exact output_bound (i+1) (n+1) (Nat.succ_lt_succ (mem_range.mp (mem_filter.mp hi).1))
  have hh := sum_le_sum he
  rw [← sum_image inj] at hh
  exact hh.trans ((sum_le_sum_of_subset sub).trans (translated _ S D M hs hn))

def maxExtra (n p : ℕ) := (fiber n p).sup extra
def minExtra (n p : ℕ) := if h : (fiber n p).Nonempty then
    extra ((fiber n p).min' h) else 0
def skips (n p : ℕ) := maxExtra n p - minExtra n p

lemma extra_mono (i j : ℕ) (h : i ≤ j) (he : gap i = gap j) : extra i ≤ extra j := by
  have hh : hits (i+1) (gap j) ⊆ hits (j+1) (gap j) := by
    intro z hz
    simp only [hits,mem_filter,mem_product,mem_range] at *
    exact ⟨⟨by omega,by omega⟩,hz.2⟩
  let fresh := ((range (j+1)).filter fun x => gap x = gap j) \
    ((range (i+1)).filter fun x => gap x = gap j)
  have hnew : fresh.card ≤ (hits (j+1) (gap j) \ hits (i+1) (gap j)).card := by
    apply card_le_card_of_injOn (fun x => (x,x+1))
    · intro x hx
      change x ∈ fresh at hx
      change (x,x+1) ∈ hits (j+1) (gap j) \ hits (i+1) (gap j)
      simp only [fresh,mem_sdiff,mem_filter,mem_range] at hx
      simp only [hits,mem_sdiff,mem_filter,mem_product,mem_range]
      have hg : a (x+1) - a x = gap j := hx.1.2
      exact ⟨⟨⟨by omega,by omega⟩,by omega,hg⟩,by simp only [hg]; grind⟩
    · exact fun _ _ _ _ e => congrArg Prod.fst e
  have hf : ((range (i+1)).filter fun x => gap x = gap j) ⊆
      ((range (j+1)).filter fun x => gap x = gap j) :=
    filter_subset_filter _ (range_mono (by omega))
  unfold fresh at hnew
  rw [card_sdiff_of_subset hf,card_sdiff_of_subset hh] at hnew
  have hc := card_le_card hh
  unfold extra freq
  rw [he]
  omega

lemma skips_row (n p S : ℕ) (hs : 0 < S) (hn : n+2 ≤ S^2) :
    (∑ i ∈ fiber n p, gap (i+2)) ≤ 4*(n+2)+1+9*(freq n p+skips n p)*S := by
  apply row_strip n S p (1+minExtra n p) _ hs hn
  intro i hi
  obtain ⟨hr,hp⟩ := mem_filter.mp hi
  have hmin : minExtra n p ≤ extra i := by
    have h : (fiber n p).Nonempty := ⟨i,hi⟩
    rw [minExtra,dif_pos h]
    exact extra_mono _ _ (min'_le _ _ hi) ((mem_filter.mp (min'_mem _ h)).2.trans hp.symm)
  have hmax : extra i ≤ maxExtra n p := le_sup hi
  have hf : freq (i+1) (gap i) ≤ freq n p := by
    rw [hp]
    exact card_le_card (filter_subset_filter _ (range_mono (mem_range.mp hr)))
  have hg : gap (i+1) = 1 + freq (i+1) (gap i) + extra i := by
    change a (i+2)-a (i+1) = _
    rw [step]
    unfold extra
    have := singleHits (i+1) (gap i)
    omega
  rw [mem_Icc]
  unfold skips
  omega

lemma total_gap (n : ℕ) : (∑ i ∈ range n, gap i) = a n := by
  have h : ∑ i ∈ range n, gap i = a n - a 0 := sum_range_tsub monoA.monotone _
  simpa only [show a 0 = 0 from rfl, Nat.sub_zero] using h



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





lemma shell (n S k M : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) (hm : S ≤ M)
    (F : Finset ℕ) (hh : ∀ p ∈ F, M ≤ p ∧ p ≤ M+M ∧ p ≤ k*budget n p) :
    F.card ≤ 14*k*S := by
  have hq : F ⊆ Icc M (M+M) := by
    intro p hp
    obtain ⟨h1,h2,_⟩ := hh p hp
    exact mem_Icc.mpr ⟨h1,h2⟩
  have ht := (sum_le_sum_of_subset (f := budget n) hq).trans (translated n S M M hs hn)
  have hx : ∀ p ∈ F, M ≤ k*budget n p :=
    fun p hp => (hh p hp).1.trans (hh p hp).2.2
  have hu := sum_le_sum hx
  rw [sum_const,smul_eq_mul,← mul_sum] at hu
  have hv : 4*(n+1)+1+9*M*S ≤ 14*M*S := by
    rw [mul_assoc 9 M S,mul_assoc 14 M S]
    have h1 : n+1 ≤ M*S := hn.trans (by rw [sq];exact Nat.mul_le_mul_right S hm)
    omega
  apply Nat.le_of_mul_le_mul_right _ (hs.trans_le hm)
  nlinarith only [hu,Nat.mul_le_mul_left k (ht.trans hv)]

lemma active_card (n S k d : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2)
    (F : Finset ℕ) (hh : ∀ p ∈ F, p < S*2^d ∧ p ≤ k*budget n p) :
    F.card ≤ S + d*(14*k*S) := by
  induction d generalizing F with
  | zero =>
    have sub : F ⊆ range S := fun p hp => mem_range.mpr (by simpa using (hh p hp).1)
    simpa using card_le_card sub
  | succ d ih =>
    let P := fun p => p < S*2^d
    have h1 := ih (F.filter P) (fun p hp =>
      ⟨(mem_filter.mp hp).2,(hh p (mem_filter.mp hp).1).2⟩)
    have hm : S ≤ S*2^d := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : (F.filter fun p => ¬P p).card ≤ 14*k*S := by
      apply shell n S k _ hs hn hm
      intro p hp
      obtain ⟨h,hp'⟩ := mem_filter.mp hp
      obtain ⟨hl,hr⟩ := hh p h
      rw [pow_succ,← mul_assoc] at hl
      unfold P at hp'
      exact ⟨by omega,by omega,hr⟩
    have he := card_filter_add_card_filter_not (s := F) P
    rw [Nat.succ_mul]
    omega

def active (n k : ℕ) := ((range n).image gap).filter fun p => p ≤ k*budget n p
def spread (n k : ℕ) := ∑ p ∈ active n k, skips n p
def J (n : ℕ) := ∑ i ∈ range n, min (gap (i+1)) (gap (i+2))

lemma selected_cost (n S : ℕ) (hs : 0 < S) (hn : n+2 ≤ S^2)
    (F : Finset ℕ) (hF : F ⊆ (range n).image gap) :
    (∑ p ∈ F, ∑ i ∈ fiber n p, gap (i+2)) ≤
      F.card*(4*(n+2)+1) + 9*(n+∑ p ∈ F, skips n p)*S := by
  have hm : Set.MapsTo gap ↑(range n) ↑((range n).image gap) :=
    fun i hi => mem_image_of_mem gap hi
  have hf : ∑ p ∈ (range n).image gap, freq n p = n := by
    simpa [freq] using (card_eq_sum_card_fiberwise hm).symm
  have hu := (sum_le_sum_of_subset (f := freq n) hF).trans hf.le
  have hh := sum_le_sum (s := F) (fun p _ => skips_row n p S hs hn)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_mul,← mul_sum,sum_add_distrib] at hh
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hu _))) _)



lemma outside (n k : ℕ) :
    k * J n ≤ a n + k*(∑ p ∈ active n k, ∑ i ∈ fiber n p, gap (i+2)) := by
  have hm : ∀ i ∈ range n, gap i ∈ (range n).image gap :=
    fun i hi => mem_image_of_mem gap hi
  let u := fun i => if gap i ≤ k*budget n (gap i) then gap (i+2) else 0
  have he : (∑ i ∈ range n, u i) = ∑ p ∈ active n k, ∑ i ∈ fiber n p, gap (i+2) := by
    rw [← sum_fiberwise_of_maps_to hm u]
    unfold active
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : p ≤ k*budget n p
    · rw [if_pos h]
      apply sum_congr rfl
      intro i hi
      simp [u,(mem_filter.mp hi).2,h]
    · rw [if_neg h]
      apply sum_eq_zero
      intro i hi
      simp [u,(mem_filter.mp hi).2,h]
  have h : ∀ i ∈ range n, k*min (gap (i+1)) (gap (i+2)) ≤ gap i + k*u i := by
    intro i hi
    unfold u
    split
    · exact (Nat.mul_le_mul_left k (min_le_right _ _)).trans (Nat.le_add_left _ _)
    · rename_i hx
      have hh := Nat.mul_le_mul_left k ((min_le_left (gap (i+1)) (gap (i+2))).trans
        (output_bound i n (mem_range.mp hi)))
      omega
  have hu := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,total_gap,← mul_sum,he] at hu
  exact hu

theorem overlap_spread (n S k d : ℕ) (hs : 0 < S) (hn : n+2 ≤ S^2) (hd : n < S*2^d) :
    k * J n ≤ a n + k*((S+d*(14*k*S))*(4*(n+2)+1) + 9*(n+spread n k)*S) := by
  have hc : (active n k).card ≤ S + d*(14*k*S) := by
    apply active_card n S k d hs (by omega)
    intro p hp
    obtain ⟨hm,hb⟩ := mem_filter.mp hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact ⟨lt_of_le_of_lt ((gap_size i).trans (mem_range.mp hi)) hd,hb⟩
  refine (outside n k).trans (Nat.add_le_add_left (Nat.mul_le_mul_left k ?_) _)
  exact (selected_cost n S hs hn (active n k) (filter_subset _ _)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _)



def steep (n d : ℕ) := (range (n+1)).filter fun p => d ≤ budget n p
def high (l n d : ℕ) := (Ico l n).filter fun i => d ≤ gap (i+1) ∧ d ≤ gap (i+2)
def closeEnds (l n K : ℕ) := (Ioc l n).filter fun j => K ≤ j ∧ a j - a (j-K) ≤ n

lemma steep_size (n d S : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) :
    (steep n d).card*d ≤ 4*(n+1)+1+9*n*S := by
  have h : ∀ p ∈ steep n d, d ≤ budget n p := fun p hp => (mem_filter.mp hp).2
  have ht := sum_le_sum h
  rw [sum_const,smul_eq_mul] at ht
  have sub : steep n d ⊆ Icc 0 (0+n) := by
    intro p hp
    have := mem_range.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  exact ht.trans ((sum_le_sum_of_subset sub).trans (translated _ S _ _ hs hn))

lemma budget_mono (l n p : ℕ) (hl : l ≤ n) : budget l p ≤ budget n p := by
  unfold budget
  apply Nat.add_le_add_left
  apply card_le_card
  intro z hz
  simp only [hits,mem_filter,mem_product,mem_range] at *
  exact ⟨⟨by omega,by omega⟩,hz.2⟩

def freshPairs (l n : ℕ) (F : Finset ℕ) :=
  ((range (n+1)) ×ˢ (Ioc l n)).filter fun z : Edge =>
    z.1 < z.2 ∧ a z.2 - a z.1 ∈ F

lemma fresh_count (l n : ℕ) (F : Finset ℕ) (hl : l ≤ n) :
    (freshPairs l n F).card = ∑ p ∈ F, (budget n p - budget l p) := by
  let diff := fun z : Edge => a z.2 - a z.1
  have hm : Set.MapsTo diff ↑(freshPairs l n F) ↑F := fun z hz => (mem_filter.mp hz).2.2
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro p hp
  have sub : hits l p ⊆ hits n p := by
    intro z hz
    simp only [hits,mem_filter,mem_product,mem_range] at *
    exact ⟨⟨by omega,by omega⟩,hz.2⟩
  unfold budget
  rw [Nat.add_sub_add_left,← card_sdiff_of_subset sub]
  congr 1
  ext z
  simp only [freshPairs,mem_filter,mem_product,mem_range,mem_Ioc,diff,hits,mem_sdiff]
  grind

lemma fresh_cap (l n K : ℕ) (F : Finset ℕ) (hf : F ⊆ range (n+1)) :
    (freshPairs l n F).card ≤ (n-l)*K+(closeEnds l n K).card*F.card := by
  have hm : Set.MapsTo (fun z : Edge => z.2) ↑(freshPairs l n F) ↑(Ioc l n) := by
    intro z hz
    change z ∈ freshPairs l n F at hz
    simp only [freshPairs,mem_filter,mem_product] at hz
    exact hz.1.2
  rw [card_eq_sum_card_fiberwise hm]
  have h : ∀ j ∈ Ioc l n, ((freshPairs l n F).filter fun z => z.2 = j).card ≤
      K + if K ≤ j ∧ a j - a (j-K) ≤ n then F.card else 0 := by
    intro j _
    let T := (freshPairs l n F).filter fun z => z.2 = j
    have info : ∀ z ∈ T, z.1 < j ∧ z.2 = j ∧ a j - a z.1 ∈ F := by
      intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      obtain ⟨_,h3,h4⟩ := mem_filter.mp h1
      rw [h2] at h3 h4
      exact ⟨h3,h2,h4⟩
    split
    · apply le_trans _ (Nat.le_add_left _ _)
      apply card_le_card_of_injOn (fun z : Edge => a j - a z.1)
      · exact fun z hz => (info z hz).2.2
      · intro z hz w hw e
        obtain ⟨hz1,hz2,_⟩ := info z hz
        obtain ⟨hw1,hw2,_⟩ := info w hw
        change a j - a z.1 = a j - a w.1 at e
        have h1 := monoA hz1
        have h2 := monoA hw1
        exact Prod.ext (monoA.injective (by omega)) (hz2.trans hw2.symm)
    · rename_i hbad
      rw [add_zero,← card_range K]
      apply card_le_card_of_injOn (fun z : Edge => j-1-z.1)
      · intro z hz
        obtain ⟨hz1,_,hz2⟩ := info z hz
        have hu := mem_range.mp (hf hz2)
        apply mem_range.mpr
        change j-1-z.1 < K
        by_contra hh
        have he : z.1 ≤ j-K := by omega
        have := monoA.monotone he
        omega
      · intro z hz w hw he
        obtain ⟨hz1,hz2,_⟩ := info z hz
        obtain ⟨hw1,hw2,_⟩ := info w hw
        change j-1-z.1 = j-1-w.1 at he
        exact Prod.ext (by omega) (hz2.trans hw2.symm)
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_const,Nat.card_Ioc,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul] at hh
  exact hh



lemma local_row (l n d p S : ℕ) (hl : l ≤ n) (hs : 0 < S) (hn : n+2 ≤ S^2) :
    (∑ i ∈ (high l n d).filter (fun i => gap i = p), gap (i+2)) ≤
      4*(n+2)+1+9*(budget n p-budget l p)*S := by
  let T := (high l n d).filter (fun i => gap i = p)
  let u := fun i => gap (i+1)
  have inj : Set.InjOn u ↑T := by
    intro i hi j hj he
    exact adjacent_unique (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he)
  have hh : ∀ i ∈ T, l ≤ i ∧ i < n := by
    intro i hi
    exact mem_Ico.mp (mem_filter.mp (mem_filter.mp hi).1).1
  have sub : T.image u ⊆ Icc (budget l p) (budget l p+(budget n p-budget l p)) := by
    rw [Nat.add_sub_of_le (budget_mono l n p hl)]
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨h1,h2⟩ := hh i hi
    rw [← (mem_filter.mp hi).2]
    apply mem_Icc.mpr
    refine ⟨?_,output_bound i n h2⟩
    refine (budget_mono l (i+1) (gap i) (by omega)).trans ?_
    change 1+(hits (i+1) (gap i)).card ≤ a (i+2)-a (i+1)
    rw [step];omega
  have he : ∀ i ∈ T, gap (i+2) ≤ budget (n+1) (u i) :=
    fun i hi => output_bound (i+1) (n+1) (Nat.succ_lt_succ (hh i hi).2)
  have hu := sum_le_sum he
  rw [← sum_image inj] at hu
  exact hu.trans ((sum_le_sum_of_subset sub).trans (translated _ S _ _ hs hn))

theorem local_density (l n d S K : ℕ) (hl : l ≤ n) (hs : 0 < S) (hn : n+2 ≤ S^2) :
    (high l n d).card*d ≤ (steep n d).card*(4*(n+2)+1) +
      9*((n-l)*K+(closeEnds l n K).card*(steep n d).card)*S := by
  have hm : ∀ i ∈ high l n d, gap i ∈ steep n d := by
    intro i hi
    obtain ⟨hr,hq,_⟩ := mem_filter.mp hi
    have ht := (mem_Ico.mp hr).2
    exact mem_filter.mpr ⟨mem_range.mpr (by have := gap_size i; omega),
      hq.trans (output_bound i n ht)⟩
  have h : ∀ i ∈ high l n d, d ≤ gap (i+2) :=
    fun i hi => (mem_filter.mp hi).2.2
  have hu := sum_le_sum h
  rw [sum_const,smul_eq_mul,← sum_fiberwise_of_maps_to hm (fun i => gap (i+2))] at hu
  have hh := sum_le_sum (s := steep n d) (fun p _ => local_row l n d p S hl hs hn)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_mul,← mul_sum,← fresh_count l n _ hl] at hh
  exact hu.trans (hh.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (fresh_cap l n K (steep n d)
      (filter_subset _ _)))) _))



lemma long_span (l n d : ℕ) (h : ∀ i, l ≤ i → i < n → d ≤ gap i)
    (j K : ℕ) (hj : j ≤ n) (hk : l+K ≤ j) :
    K*d ≤ a j - a (j-K) := by
  induction K generalizing j with
  | zero => simp
  | succ K ih =>
    have he := ih (j-1) (by omega) (by omega)
    have ht := h (j-1) (by omega) (by omega)
    unfold gap at ht
    rw [show j-1+1=j by omega] at ht
    rw [Nat.succ_mul,show j-(K+1)=j-1-K by omega]
    have hv : a (j-1) ≤ a j := monoA.monotone (by omega)
    have hu := monoA.monotone (show j-1-K ≤ j-1 by omega)
    omega

lemma close_few (l n d K : ℕ) (h : ∀ i, l ≤ i → i < n → d ≤ gap i)
    (hk : n < K*d) : (closeEnds l n K).card ≤ K := by
  have sub : closeEnds l n K ⊆ Ico l (l+K) := by
    intro j hj
    obtain ⟨hl,_,ha⟩ := mem_filter.mp hj
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hl
    apply mem_Ico.mpr
    refine ⟨by omega,?_⟩
    by_contra! he
    have := long_span l n d h j K h2 he
    omega
  simpa using card_le_card sub

theorem high_run (l n d S K : ℕ) (hl : l ≤ n) (hs : 0 < S) (hn : n+2 ≤ S^2)
    (h : ∀ i, l ≤ i → i < n → d ≤ gap i)
    (hk : n < K*d) (hd : 18*K*S ≤ d) :
    (n-l)*d^2 ≤ 4*d^2 + (4*(n+1)+1+9*n*S)*(8*(n+2)+2+18*K*S) := by
  have hc : n-l ≤ (high l n d).card+2 := by
    have sub : Ico l (n-2) ⊆ high l n d := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_Ico.mp hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h1,by omega⟩,h _ (by omega) (by omega),
        h _ (by omega) (by omega)⟩
    have hh := card_le_card sub
    rw [Nat.card_Ico] at hh
    omega
  have ha := local_density l n d S K hl hs hn
  have hb := close_few l n d K h hk
  have he : (n-l)*d ≤ 4*d + (steep n d).card*(8*(n+2)+2+18*K*S) := by
    nlinarith only [Nat.mul_le_mul_right d hc,ha,Nat.mul_le_mul_left (n-l) hd,
      Nat.mul_le_mul_right ((steep n d).card*S) hb]
  have hu := steep_size n d S hs (by omega)
  nlinarith only [Nat.mul_le_mul_right d he,Nat.mul_le_mul_right (8*(n+2)+2+18*K*S) hu]

lemma gap_inside (T : Finset ℕ) (M k : ℕ) (hk : 0 < k)
    (len : ∀ i ∈ T, k ≤ gap i)
    (diam : ∀ i ∈ T, ∀ j ∈ T, a (j+1) ≤ a i + M) :
    T.card ≤ M/k := by
  apply (Nat.le_div_iff_mul_le hk).mpr
  by_cases ht : T.Nonempty
  · let l := T.min' ht
    let r := T.max' ht
    have hl : l ∈ T := min'_mem T ht
    have hr : r ∈ T := max'_mem T ht
    have hs : T ⊆ Ico l (r+1) := fun i hi =>
      mem_Ico.mpr ⟨min'_le T i hi, Nat.lt_succ_of_le (le_max' T i hi)⟩
    have h := sum_range_add_sum_Ico gap (mem_Ico.mp (hs hl)).2.le
    have hu := sum_le_sum_of_subset (f := gap) hs
    have hd := diam l hl r hr
    rw [total_gap,total_gap] at h
    have hv := sum_le_sum len
    rw [sum_const,smul_eq_mul] at hv
    omega
  · simp [not_nonempty_iff_eq_empty.mp ht]

lemma endpoint_charge (T : Finset Edge) (x y : Edge → ℕ) (l n M : ℕ)
    (small : ∀ z ∈ T, x z ∈ Ico l n ∧ gap (x z) ≤ gap (y z))
    (inj : ∀ z ∈ T, ∀ w ∈ T, x z = x w → y z = y w → z = w)
    (diam : ∀ z ∈ T, ∀ w ∈ T, x z = x w → a (y z+1) ≤ a (y w) + M) :
    T.card ≤ ∑ i ∈ Ico l n, M / gap i := by
  have hm : Set.MapsTo x ↑T ↑(Ico l n) := fun z hz => (small z hz).1
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_le_sum
  intro i _
  let Q := T.filter fun z => x z = i
  have hy : Set.InjOn y ↑Q := by
    intro z hz w hw eq
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    obtain ⟨h3,h4⟩ := mem_filter.mp hw
    exact inj _ h1 _ h3 (h2.trans h4.symm) eq
  change Q.card ≤ _
  rw [← card_image_of_injOn hy]
  apply gap_inside _ _ _ (Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self i)))
  · intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    rw [← h2]
    exact (small _ h1).2
  · intro j hj k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    obtain ⟨h3,h4⟩ := mem_filter.mp hw
    exact diam _ h3 _ h1 (h4.trans h2.symm)





lemma internal_cost (l n M : ℕ) (T : Finset Edge)
    (ht : ∀ z ∈ T, l ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ n ∧ a z.2 ≤ a z.1+M) :
    T.card ≤ 2 * ∑ i ∈ Ico l n, M/gap i := by
  let f := fun z : Edge => z.1
  let g := fun z : Edge => z.2-1
  let P := fun z => gap (f z) ≤ gap (g z)
  have inj : ∀ z ∈ T, ∀ w ∈ T, f z = f w → g z = g w → z = w := by
    intro z hz w hw e h
    have h1 := ht z hz
    have h2 := ht w hw
    unfold g at h
    exact Prod.ext e (by omega)
  have h1 : (T.filter P).card ≤ ∑ i ∈ Ico l n, M/gap i := by
    apply endpoint_charge _ f g
    · intro z hz
      have hh := ht z (mem_filter.mp hz).1
      exact ⟨mem_Ico.mpr ⟨hh.1,hh.2.1.trans_le hh.2.2.1⟩,(mem_filter.mp hz).2⟩
    · exact fun z hz w hw => inj z (mem_filter.mp hz).1 w (mem_filter.mp hw).1
    · intro z hz w hw e
      have hu := ht z (mem_filter.mp hz).1
      have hv := ht w (mem_filter.mp hw).1
      unfold f at e
      unfold g
      rw [show z.2-1+1=z.2 by omega]
      have ha := monoA.monotone (show z.1 ≤ w.2-1 by omega)
      omega
  have h2 : (T.filter fun z => ¬P z).card ≤ ∑ i ∈ Ico l n, M/gap i := by
    apply endpoint_charge _ g f
    · intro z hz
      have hh := ht z (mem_filter.mp hz).1
      refine ⟨?_,Nat.le_of_not_ge (mem_filter.mp hz).2⟩
      unfold g
      rw [mem_Ico]
      omega
    · exact fun z hz w hw e h => inj z (mem_filter.mp hz).1 w (mem_filter.mp hw).1 h e
    · intro z hz w hw e
      have hu := ht z (mem_filter.mp hz).1
      have hv := ht w (mem_filter.mp hw).1
      unfold g at e
      unfold f
      have ha := monoA.monotone (show z.1+1 ≤ w.2 by omega)
      omega
  have hc := card_filter_add_card_filter_not (s := T) P
  omega

lemma fresh_internal (l n M d : ℕ) (F : Finset ℕ)
    (hf : ∀ p ∈ F, p ≤ M ∧ p ≤ n)
    (h : ∀ i, l ≤ i → i < n → d ≤ gap i) (hd : 0 < d) :
    (freshPairs l n F).card ≤ 2*(∑ i ∈ Ico l n, M/gap i) + n/d*F.card := by
  let T := freshPairs l n F
  let P := fun z : Edge => l ≤ z.1
  have info : ∀ z ∈ T, l < z.2 ∧ z.2 ≤ n ∧ z.1 < z.2 ∧ a z.2-a z.1 ∈ F := by
    intro z hz
    obtain ⟨hr,hl,hu⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_product.mp hr).2
    exact ⟨h1,h2,hl,hu⟩
  have h1 : (T.filter P).card ≤ 2*(∑ i ∈ Ico l n, M/gap i) := by
    apply internal_cost
    intro z hz
    obtain ⟨ht,hp⟩ := mem_filter.mp hz
    obtain ⟨_,hj,hlt,ha⟩ := info z ht
    have := (hf _ ha).1
    exact ⟨hp,hlt,hj,by omega⟩
  have h2 : (T.filter fun z => ¬P z).card ≤ n/d*F.card := by
    rw [← card_range (n/d),← card_product]
    apply card_le_card_of_injOn (fun z : Edge => (z.2-l-1,a z.2-a z.1))
    · intro z hz
      obtain ⟨ht,hp⟩ := mem_filter.mp hz
      obtain ⟨hj,hj',hlt,ha⟩ := info z ht
      apply mem_product.mpr
      refine ⟨mem_range.mpr ?_,ha⟩
      unfold P at hp
      have hh := long_span l n d h z.2 (z.2-l) hj' (by omega)
      rw [show z.2-(z.2-l)=l by omega] at hh
      have hu := monoA.monotone (show z.1 ≤ l by omega)
      have hx := (hf _ ha).2
      have he : z.2-l ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
      change z.2-l-1 < n/d
      omega
    · intro z hz w hw e
      have h1 := info z (mem_filter.mp hz).1
      have h2 := info w (mem_filter.mp hw).1
      simp only [Prod.mk.injEq] at e
      have h3 : z.2 = w.2 := by omega
      have h4 := monoA h1.2.2.1
      have h5 := monoA h2.2.2.1
      have h6 := congrArg a h3
      exact Prod.ext (monoA.injective (by omega)) h3
  rw [← card_filter_add_card_filter_not (s := T) P]
  exact Nat.add_le_add h1 h2



def band (n X : ℕ) := (range (n+1)).filter fun p =>
  X ≤ p ∧ p < 2*X ∧ p ≤ 4*budget n p

def following (l n X : ℕ) := (Ico l n).filter fun i => gap i ∈ band n X

theorem scale_cost (l n S X : ℕ) (hl : l ≤ n) (hs : 0 < S)
    (hn : n+2 ≤ S^2) (hx : S ≤ X)
    (h : ∀ i, l ≤ i → i < n → S ≤ gap i) :
    (∑ i ∈ following l n X, gap (i+2)) ≤
      56*S*(13*n+9) + 18*S*(∑ i ∈ Ico l n, 2*X/gap i) := by
  let F := band n X
  have info : ∀ p ∈ F, p ≤ 2*X ∧ p ≤ n := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.2.1.le,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)⟩
  have hc : F.card ≤ 56*S := by
    apply shell n S 4 X hs (by omega) hx
    intro p hp
    obtain ⟨_,h1,h2,h3⟩ := mem_filter.mp hp
    exact ⟨h1,by omega,h3⟩
  have hm : ∀ i ∈ following l n X, gap i ∈ F :=
    fun _ hi => (mem_filter.mp hi).2
  have hr : ∀ p ∈ F, (∑ i ∈ (following l n X).filter (fun i => gap i = p), gap (i+2)) ≤
      4*(n+2)+1+9*(budget n p-budget l p)*S := by
    intro p _
    have he := local_row l n 0 p S hl hs hn
    simp only [high,Nat.zero_le,and_self,filter_true] at he
    refine le_trans (sum_le_sum_of_subset ?_) he
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have hu := sum_le_sum hr
  rw [sum_fiberwise_of_maps_to hm,sum_add_distrib,sum_const,smul_eq_mul,
    ← sum_mul,← mul_sum,← fresh_count l n _ hl] at hu
  have ha := fresh_internal l n (2*X) S F info h hs
  have hb := Nat.div_mul_le_self n S
  have hd : n/S*F.card*S ≤ n*F.card := by
    nlinarith only [Nat.mul_le_mul_right F.card hb]
  nlinarith only [hu,Nat.mul_le_mul_right S ha,hd,Nat.mul_le_mul_right (13*n+9) hc]

#print axioms translated
#print axioms selected_cost
#print axioms overlap_spread
#print axioms steep_size
#print axioms local_density
#print axioms high_run
#print axioms scale_cost

end OMA.S_oeis_a399492
