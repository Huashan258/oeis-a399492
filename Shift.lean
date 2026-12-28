import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-
Shift multiplicity and a quadratic bound for OEIS A399492. Partial results, not a proof of the conjecture.
The sequence definition below is from lefttosolve2/open-math-agents,
statements/oeis-a399492.lean (credit @gblacher2).
The adjacent sum counting argument is related to the work of @Mikurox,
Left to Solve notes #3237079 and #3240401.
The aligned-transition argument refines alchemist2014, number/A399492.md,
https://github.com/alchemist2014/left-to-solve-research .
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

lemma charge (T : Finset Edge) (x y : Edge → ℕ) (n M S : ℕ)
    (hs : 0 < S) (hn : n ≤ S^2)
    (small : ∀ z ∈ T, x z < n ∧ span2 (x z) ≤ span2 (y z))
    (inj : ∀ z ∈ T, ∀ w ∈ T, x z = x w → y z = y w → z = w)
    (diam : ∀ z ∈ T, ∀ w ∈ T, x z = x w → a (y z+2) ≤ a (y w) + M) :
    T.card ≤ 4*M*S := by
  have hm : Set.MapsTo x ↑T ↑(range n) := fun z hz => mem_range.mpr (small z hz).1
  rw [card_eq_sum_card_fiberwise hm]
  apply le_trans _ (costSum n M S hs hn)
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
  apply inside _ _ _ (span_pos i)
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

lemma longBound (T : Finset Edge) (n M S : ℕ)
    (hs : 0 < S) (hn : n ≤ S^2)
    (valid : ∀ z ∈ T, z.1+2 ≤ z.2 ∧ z.2 ≤ n ∧ a z.2 ≤ a z.1 + M) :
    T.card ≤ 8*M*S := by
  let x := fun z : Edge => z.1
  let y := fun z : Edge => z.2-2
  have eq : ∀ z ∈ T, y z + 2 = z.2 := by
    intro z hz
    have := valid z hz
    unfold y
    omega
  have le : ∀ z ∈ T, a (x z) ≤ a (y z) := by
    intro z hz
    apply monoA.monotone
    have := valid z hz
    unfold x y
    omega
  have inj : ∀ z ∈ T, ∀ w ∈ T, x z = x w → y z = y w → z = w := by
    intro z hz w hw h1 h2
    exact Prod.ext h1 (by rw [← eq z hz, ← eq w hw, h2])
  let L := fun z => span2 (x z) ≤ span2 (y z)
  have hl : (T.filter L).card ≤ 4*M*S := by
    apply charge _ x y n M S hs hn
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      have := valid z h1
      exact ⟨by unfold x; omega,h2⟩
    · exact fun z hz w hw => inj z (mem_filter.mp hz).1 w (mem_filter.mp hw).1
    · intro z hz w hw he
      have h := (mem_filter.mp hz).1
      rw [eq z h]
      have e := le w (mem_filter.mp hw).1
      rw [← he] at e
      exact (valid z h).2.2.trans (Nat.add_le_add_right e _)
  have hr : (T.filter (fun z => ¬ L z)).card ≤ 4*M*S := by
    apply charge _ y x n M S hs hn
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      have := valid z h1
      exact ⟨by unfold y; omega,(lt_of_not_ge h2).le⟩
    · exact fun z hz w hw e f => inj z (mem_filter.mp hz).1 w (mem_filter.mp hw).1 f e
    · intro z hz w hw he
      have h := (mem_filter.mp hw).1
      have h1 : x z + 2 ≤ w.2 := by
        rw [← eq w h, ← he, eq z (mem_filter.mp hz).1]
        exact (valid z (mem_filter.mp hz).1).1
      exact (monoA.monotone h1).trans (valid w h).2.2
  have ht := card_filter_add_card_filter_not (s := T) L
  nlinarith

lemma countBound (n M S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    (∑ d ∈ range (M+1), (1 + (hits n d).card)) ≤ M + 1 + n + 8*M*S := by
  let T := ((range (n+1)) ×ˢ (range (n+1))).filter fun z : Edge =>
    z.1 < z.2 ∧ a z.2 - a z.1 ≤ M
  let diff := fun z : Edge => a z.2 - a z.1
  have info : ∀ z ∈ T, z.1 < z.2 ∧ z.2 ≤ n ∧ diff z ≤ M := by
    intro z hz
    obtain ⟨h,h1,h2⟩ := mem_filter.mp hz
    exact ⟨h1,Nat.le_of_lt_succ (mem_range.mp (mem_product.mp h).2),h2⟩
  have hm : Set.MapsTo diff ↑T ↑(range (M+1)) := fun z hz =>
    mem_range.mpr (Nat.lt_succ_of_le (info z hz).2.2)
  have ct : (∑ d ∈ range (M+1), (hits n d).card) = T.card := by
    rw [card_eq_sum_card_fiberwise hm]
    apply sum_congr rfl
    intro d hd
    have h := Nat.le_of_lt_succ (mem_range.mp hd)
    congr 1
    ext z
    simp only [T, diff, hits, mem_filter]
    grind
  let L := fun z : Edge => z.1+2 ≤ z.2
  have hl : (T.filter L).card ≤ 8*M*S := by
    apply longBound _ n M S hs hn
    intro z hz
    obtain ⟨h,h1⟩ := mem_filter.mp hz
    obtain ⟨_,h2,h3⟩ := info z h
    unfold diff at h3
    exact ⟨h1,h2,by omega⟩
  have hr : (T.filter (fun z => ¬ L z)).card ≤ n := by
    rw [← card_range n]
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      obtain ⟨h1,h2,_⟩ := info z (mem_filter.mp hz).1
      exact mem_range.mpr (by omega)
    · intro z hz w hw he
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      obtain ⟨h3,h4⟩ := mem_filter.mp hw
      have a1 := info z h1
      have a2 := info w h3
      unfold L at h2 h4
      exact Prod.ext he (by omega)
  have ht := card_filter_add_card_filter_not (s := T) L
  rw [sum_add_distrib, sum_const, card_range, ct]
  change (M+1)*1 + T.card ≤ _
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



lemma prior_hit (n i : ℕ) (hi : i < n) : gap i ≤ 1 + (hits n (prior i)).card := by
  cases i with
  | zero => rw [show gap 0 = 1 from rfl]; omega
  | succ i =>
    have hsub : hits (i+1) (gap i) ⊆ hits n (gap i) := by
      intro z hz
      simp only [hits, mem_filter, mem_product, mem_range] at *
      exact ⟨⟨by omega, by omega⟩, hz.2⟩
    have hc := card_le_card hsub
    change a (i+2) - a (i+1) ≤ 1 + (hits n (gap i)).card
    rw [step i]
    omega

lemma total_gap (n : ℕ) : (∑ i ∈ range n, gap i) = a n := by
  have h : ∑ i ∈ range n, gap i = a n - a 0 := sum_range_tsub monoA.monotone _
  simpa only [show a 0 = 0 from rfl, Nat.sub_zero] using h


def src (n d : ℕ) := (hits n d).image Prod.fst
def dst (n d : ℕ) := (hits n d).image Prod.snd

lemma hinfo {n d : ℕ} {z : Edge} (h : z ∈ hits n d) :
    z.1 < z.2 ∧ z.2 ≤ n ∧ a z.2 = a z.1 + d := by
  obtain ⟨hm,hl,he⟩ := mem_filter.mp h
  have := mem_range.mp (mem_product.mp hm).2
  have := monoA hl
  omega

lemma source_inj (n d : ℕ) : Set.InjOn (Prod.fst : Edge → ℕ) ↑(hits n d) := by
  intro z hz w hw h
  have ht := (hinfo hz).2.2
  have hu := (hinfo hw).2.2
  exact Prod.ext h (monoA.injective (by rw [ht,hu,h]))

lemma target_inj (n d : ℕ) : Set.InjOn (Prod.snd : Edge → ℕ) ↑(hits n d) := by
  intro z hz w hw h
  have ht := (hinfo hz).2.2
  have hu := (hinfo hw).2.2
  rw [h] at ht
  exact Prod.ext (monoA.injective (by omega)) h

lemma after_source {n d : ℕ} {z : Edge} (hz : z ∈ hits n d)
    (hs : z.1+1 ∈ src n d) : z.2 < n := by
  obtain ⟨w,hw,he⟩ := mem_image.mp hs
  obtain ⟨_,hb,ha⟩ := hinfo hw
  rw [he] at ha
  have h := (hinfo hz).2.2
  have hh : a z.1 < a (z.1+1) := monoA (by omega)
  by_contra! h'
  have := monoA.monotone (hb.trans h')
  omega

lemma no_third {n d : ℕ} {z : Edge} (hz : z ∈ hits n d)
    (hs : z.1+1 ∈ src n d) (ht : z.2+1 ∈ dst n d) :
    z.1+2 ∉ src n d := by
  obtain ⟨u,hu,he⟩ := mem_image.mp hs
  obtain ⟨v,hv,hf⟩ := mem_image.mp ht
  obtain ⟨hl,_,ha⟩ := hinfo hz
  have hb := (hinfo hu).2.2
  have hc := (hinfo hv).2.2
  rw [he] at hb
  rw [hf] at hc
  have hj : z.2+1 ≤ u.2 := by
    by_contra! h
    have := monoA.monotone (show u.2 ≤ z.2 by omega)
    have : a z.1 < a (z.1+1) := monoA (by omega)
    omega
  have hi : z.1+1 ≤ v.1 := by
    by_contra! h
    have := monoA.monotone (show v.1 ≤ z.1 by omega)
    have : a z.2 < a (z.2+1) := monoA (by omega)
    omega
  have hj' := monoA.monotone hj
  have hi' := monoA.monotone hi
  have heq : gap z.1 = gap z.2 := by unfold gap; omega
  have hr := row z.1 z.2 hl heq
  intro h
  obtain ⟨w,hw,hg⟩ := mem_image.mp h
  have hd := (hinfo hw).2.2
  rw [hg] at hd
  have h1 : a (z.1+1) < a (z.1+2) := monoA (by omega)
  have h2 : z.2+2 ≤ w.2 := by
    by_contra! h'
    have := monoA.monotone (show w.2 ≤ z.2+1 by omega)
    omega
  have := monoA.monotone h2
  change a (z.1+2) - a (z.1+1) < a (z.2+2) - a (z.2+1) at hr
  omega

theorem shift_bound (n d : ℕ) : 4*(hits n d).card ≤ 3*(n+1) := by
  let A := (hits n d).filter fun z => z.1+1 ∈ src n d
  let B := A.filter fun z => z.2+1 ∈ dst n d
  let C := range (n+1) \ src n d
  let D := range (n+1) \ dst n d
  have hs : src n d ⊆ range (n+1) := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨hl,ht,_⟩ := hinfo hz
    exact mem_range.mpr (by omega)
  have ht : dst n d ⊆ range (n+1) := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (hinfo hz).2.1)
  have hC : C.card + (hits n d).card = n+1 := by
    have h := card_sdiff_add_card_eq_card hs
    rw [card_range,show (src n d).card = _ from card_image_of_injOn (source_inj n d)] at h
    exact h
  have hD : D.card + (hits n d).card = n+1 := by
    have h := card_sdiff_add_card_eq_card ht
    rw [card_range,show (dst n d).card = _ from card_image_of_injOn (target_inj n d)] at h
    exact h
  have h1 : ((hits n d) \ A).card ≤ C.card := by
    apply card_le_card_of_injOn (fun z => z.1+1)
    · intro z hz
      obtain ⟨hh,hx⟩ := mem_sdiff.mp hz
      obtain ⟨hl,hu,_⟩ := hinfo hh
      exact mem_sdiff.mpr ⟨mem_range.mpr (by dsimp; omega),fun he => hx (mem_filter.mpr ⟨hh,he⟩)⟩
    · intro z hz w hw h
      exact source_inj n d (mem_sdiff.mp hz).1 (mem_sdiff.mp hw).1 (Nat.add_right_cancel h)
  have h2 : (A \ B).card ≤ D.card := by
    apply card_le_card_of_injOn (fun z => z.2+1)
    · intro z hz
      obtain ⟨hh,hx⟩ := mem_sdiff.mp hz
      have := after_source (mem_filter.mp hh).1 (mem_filter.mp hh).2
      exact mem_sdiff.mpr ⟨mem_range.mpr (by dsimp; omega),fun he => hx (mem_filter.mpr ⟨hh,he⟩)⟩
    · intro z hz w hw h
      exact target_inj n d (mem_filter.mp (mem_sdiff.mp hz).1).1
        (mem_filter.mp (mem_sdiff.mp hw).1).1 (Nat.add_right_cancel h)
  have h3 : B.card ≤ C.card := by
    apply card_le_card_of_injOn (fun z => z.1+2)
    · intro z hz
      obtain ⟨hh,hx⟩ := mem_filter.mp hz
      obtain ⟨hu,hv⟩ := mem_filter.mp hh
      have := after_source hu hv
      have := (hinfo hu).1
      exact mem_sdiff.mpr ⟨mem_range.mpr (by dsimp; omega),no_third hu hv hx⟩
    · intro z hz w hw h
      exact source_inj n d (mem_filter.mp (mem_filter.mp hz).1).1
        (mem_filter.mp (mem_filter.mp hw).1).1 (Nat.add_right_cancel h)
  have h4 := card_sdiff_add_card_eq_card (show A ⊆ hits n d from filter_subset _ _)
  have h5 := card_sdiff_add_card_eq_card (show B ⊆ A from filter_subset _ _)
  omega


lemma gap_rec (n : ℕ) : gap n = 1 + (hits n (prior n)).card := by
  cases n with
  | zero => simp [hits,prior,show gap 0 = 1 from rfl]
  | succ i =>
    unfold gap
    rw [step,prior]
    unfold gap
    omega

lemma gap_cap (n : ℕ) : 4*gap n ≤ 3*n+7 := by
  rw [gap_rec]
  have := shift_bound n (prior n)
  omega

lemma prior_cap (j : ℕ) : 4*prior j ≤ 3*j+4 := by
  cases j with
  | zero => simp [prior]
  | succ i => rw [prior]; have := gap_cap i; omega

def slackAt (j : ℕ) := 3*j+8-4*prior j
lemma slackAt_eq (j : ℕ) : slackAt j + 4*prior j = 3*j+8 :=
  Nat.sub_add_cancel (by have := prior_cap j; omega)

lemma total_slack (n : ℕ) :
    2*(∑ j ∈ range (n+1), slackAt j) + 8*a n = (3*n+16)*(n+1) := by
  induction n with
  | zero => simp [slackAt,prior,show a 0 = 0 from rfl]
  | succ n ih =>
    rw [sum_range_succ]
    have he := slackAt_eq (n+1)
    rw [prior] at he
    have hu : a (n+1) = a n + gap n := by
      have hm : a n ≤ a (n+1) := monoA.monotone (by omega)
      unfold gap
      omega
    nlinarith only [he,hu,ih]

lemma single_budget (n d S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    d*freq n d ≤ n+1+n+8*n*S := by
  let T := (range n).filter fun i => gap i = d
  have hu : ∀ i ∈ T, d ≤ 1+(hits n (prior i)).card := by
    intro i hi
    obtain ⟨hh,he⟩ := mem_filter.mp hi
    rw [← he]
    exact prior_hit n i (mem_range.mp hh)
  have sub : T.image prior ⊆ range (n+1) := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    have := mem_range.mp (mem_filter.mp hi).1
    have := prior_cap i
    exact mem_range.mpr (by omega)
  have h := sum_le_sum hu
  rw [sum_const,smul_eq_mul,mul_comm,← sum_image (f := fun x => 1+(hits n x).card)
    (prior_inj n d)] at h
  exact h.trans ((sum_le_sum_of_subset sub).trans (countBound n n S hs hn))

def trail (c t j : ℕ) := ∑ l ∈ range t, if c+l < j then 1 else 0

lemma trail_le (c t j : ℕ) : trail c t j ≤ j-c := by
  unfold trail
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have sub : (range t).filter (fun l => c+l<j) ⊆ range (j-c) := by
    intro l hl
    have := (mem_filter.mp hl).2
    exact mem_range.mpr (by omega)
  simpa only [card_range] using card_le_card sub

lemma end_cost (n d c t : ℕ) (hc : n ≤ 2*c) (hd : 4*d ≤ 3*n+4)
    (z : Edge) (hz : z ∈ hits n d) :
    6*trail c t z.2 ≤ slackAt z.2 + slackAt (z.2-1) +
      (if prior z.2 = d then 4*d else 0) := by
  obtain ⟨hl,hj,he⟩ := hinfo hz
  have hu := trail_le c t z.2
  have hp := slackAt_eq z.2
  have hq := slackAt_eq (z.2-1)
  split
  · omega
  · rename_i hne
    have hr : prior z.2 + prior (z.2-1) ≤ d := by
      obtain ⟨i,j⟩ := z
      dsimp at *
      cases j with
      | zero => omega
      | succ j =>
        rw [prior,Nat.add_sub_cancel]
        rw [prior] at hne
        have h : i ≠ j := by
          intro h
          subst i
          unfold gap at hne
          omega
        cases j with
        | zero => omega
        | succ j =>
          have := monoA.monotone (show i ≤ j by omega)
          have ha : a j ≤ a (j+1) := monoA.monotone (by omega)
          have hb : a (j+1) ≤ a (j+1+1) := monoA.monotone (by omega)
          rw [prior]
          unfold gap
          omega
    omega

lemma cost_total (n d c t : ℕ) (hc : n ≤ 2*c) (hd : 4*d ≤ 3*n+4) :
    6*(∑ z ∈ hits n d, trail c t z.2) + 8*a n ≤ (3*n+16)*(n+1)+4*d*freq n d := by
  have ha : (∑ z ∈ hits n d, slackAt z.2) ≤ ∑ j ∈ range (n+1), slackAt j := by
    rw [← sum_image (target_inj n d)]
    apply sum_le_sum_of_subset
    intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (hinfo hz).2.1)
  have hi : Set.InjOn (fun z : Edge => z.2-1) ↑(hits n d) := by
    intro z hz w hw he
    have := (hinfo hz).1
    have := (hinfo hw).1
    apply target_inj n d hz hw
    dsimp at he
    omega
  have hb : (∑ z ∈ hits n d, slackAt (z.2-1)) ≤ ∑ j ∈ range (n+1), slackAt j := by
    rw [← sum_image (f := slackAt) hi]
    apply sum_le_sum_of_subset
    intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    have := (hinfo hz).2.1
    exact mem_range.mpr (by omega)
  have hf : ((hits n d).filter fun z => prior z.2=d).card ≤ freq n d := by
    apply card_le_card_of_injOn (fun z => z.2-1)
    · intro z hz
      obtain ⟨hh,he⟩ := mem_filter.mp hz
      obtain ⟨hl,hj,_⟩ := hinfo hh
      have h : prior z.2 = gap (z.2-1) := by
        cases ht : z.2 with
        | zero => omega
        | succ j => simp [prior]
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),h.symm.trans he⟩
    · exact hi.mono (filter_subset _ _)
  have hu := sum_le_sum (end_cost n d c t hc hd)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hu
  nlinarith only [ha,hb,hu,total_slack n,Nat.mul_le_mul_left (4*d) hf]

lemma cut (n d k : ℕ) :
    4*(hits n d).card ≤ 3*(k+1) +
      4*∑ z ∈ hits n d, (if k < z.2 then 1 else 0 : ℕ) := by
  have sub : (hits n d).filter (fun z => ¬ k < z.2) ⊆ hits k d := by
    intro z hz
    obtain ⟨hh,he⟩ := mem_filter.mp hz
    obtain ⟨hl,_,ha⟩ := hinfo hh
    simp only [hits,mem_filter,mem_product,mem_range]
    exact ⟨⟨by omega,by omega⟩,hl,by omega⟩
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have ht := card_filter_add_card_filter_not (s := hits n d) (fun z => k < z.2)
  have := card_le_card sub
  have := shift_bound k d
  omega

lemma triangle (t : ℕ) : 2*(∑ i ∈ range t, i)+t = t^2 := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ]; nlinarith

lemma combined (n d c t : ℕ) (hc : n ≤ 2*c) (hd : 4*d ≤ 3*n+4) :
    24*t*(hits n d).card + 32*a n ≤
      18*t*(c+1) + 9*t^2 + 4*(3*n+16)*(n+1)+16*d*freq n d := by
  have hh := sum_le_sum (s := range t) (fun l _ => cut n d (c+l))
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum,
    sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul,
    sum_comm (s := range t) (t := hits n d)] at hh
  have hu := cost_total n d c t hc hd
  unfold trail at hu
  nlinarith only [hh,hu,triangle t,Nat.zero_le t]


theorem area_step (n S : ℕ) (hp : 0 < n) (hs : 0 < S) (hn : n ≤ S^2) :
    2048*a n + 576*n*gap n ≤ 1065*n^2 + 25000*n*S := by
  let c := (n+1)/2
  let t := 3*n/8
  have hc : n ≤ 2*c := by unfold c; omega
  have hc' : 2*(c+1) ≤ n+3 := by unfold c; omega
  have ht : 8*t ≤ 3*n := by unfold t; omega
  have ht' : 3*n ≤ 8*t+7 := by unfold t; omega
  have hh := combined n (prior n) c t hc (prior_cap n)
  have hu := single_budget n (prior n) S hs hn
  have hv := shift_bound n (prior n)
  rw [gap_rec]
  nlinarith only [hh,hu,hv,Nat.mul_le_mul ht hc',Nat.mul_le_mul ht ht,
    Nat.mul_le_mul_right (hits n (prior n)).card ht',hp,
    Nat.mul_le_mul_left n (show 1 ≤ S from hs)]

theorem area (n S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    640*a n ≤ 213*n^2 + 6400*n*S := by
  induction n with
  | zero => simp [show a 0 = 0 from rfl]
  | succ n ih =>
    have hi := ih (by omega)
    have he : a (n+1) = a n + gap n := by
      have ht : a n ≤ a (n+1) := monoA.monotone (by omega)
      unfold gap
      omega
    by_cases hl : n < 4
    · have := gap_cap n
      nlinarith only [hi,he,hl,hs,this,Nat.zero_le n]
    have h := area_step n S (by omega) hs (by omega)
    have h1 := Nat.mul_le_mul_left (576*n-2048) hi
    have hu : 576*n-2048+2048 = 576*n := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 576*n by omega)
    nlinarith only [h1,h,Nat.mul_le_mul_left (576*n) he.le,
      congrArg (fun z : ℕ => z*(640*a n)) hu,
      congrArg (fun z : ℕ => z*(213*n^2+6400*n*S)) hu,Nat.zero_le (n*S),Nat.zero_le n]

theorem area_sqrt (n : ℕ) :
    640*a n ≤ 213*n^2 + 6400*n*(Nat.sqrt n+1) := by
  apply area n _ (by omega)
  have := Nat.lt_succ_sqrt n
  nlinarith

theorem local_shift (n d : ℕ) (T : Finset Edge) (U : Finset ℕ)
    (sub : T ⊆ hits n d) (hu : ∀ z ∈ T, z.1 ∈ U ∧ z.2 ∈ U ∧
      z.1+1 ∈ U ∧ z.1+2 ∈ U ∧ z.2+1 ∈ U) : 4*T.card ≤ 3*U.card := by
  let X := T.image Prod.fst
  let Y := T.image Prod.snd
  have si : Set.InjOn (Prod.fst : Edge → ℕ) ↑T := (source_inj n d).mono sub
  have ti : Set.InjOn (Prod.snd : Edge → ℕ) ↑T := (target_inj n d).mono sub
  let A := T.filter fun z => z.1+1 ∈ X
  let B := A.filter fun z => z.2+1 ∈ Y
  let C := U \ X
  let D := U \ Y
  have hs : X ⊆ U := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (hu z hz).1
  have ht : Y ⊆ U := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    exact (hu z hz).2.1
  have hC : C.card + T.card = U.card := by
    have h := card_sdiff_add_card_eq_card hs
    rw [show (X).card = _ from card_image_of_injOn si] at h
    exact h
  have hD : D.card + T.card = U.card := by
    have h := card_sdiff_add_card_eq_card ht
    rw [show (Y).card = _ from card_image_of_injOn ti] at h
    exact h
  have h1 : (T \ A).card ≤ C.card := by
    apply card_le_card_of_injOn (fun z => z.1+1)
    · intro z hz
      obtain ⟨hh,hx⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨(hu z hh).2.2.1,fun he => hx (mem_filter.mpr ⟨hh,he⟩)⟩
    · intro z hz w hw h
      exact si (mem_sdiff.mp hz).1 (mem_sdiff.mp hw).1 (Nat.add_right_cancel h)
  have h2 : (A \ B).card ≤ D.card := by
    apply card_le_card_of_injOn (fun z => z.2+1)
    · intro z hz
      obtain ⟨hh,hx⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨(hu z (mem_filter.mp hh).1).2.2.2.2,fun he => hx (mem_filter.mpr ⟨hh,he⟩)⟩
    · intro z hz w hw h
      exact ti (mem_filter.mp (mem_sdiff.mp hz).1).1
        (mem_filter.mp (mem_sdiff.mp hw).1).1 (Nat.add_right_cancel h)
  have h3 : B.card ≤ C.card := by
    apply card_le_card_of_injOn (fun z => z.1+2)
    · intro z hz
      obtain ⟨hh,hx⟩ := mem_filter.mp hz
      obtain ⟨hz',hv⟩ := mem_filter.mp hh
      have hu' := no_third (sub hz') (image_subset_image sub hv) (image_subset_image sub hx)
      exact mem_sdiff.mpr ⟨(hu z hz').2.2.2.1,fun h => hu' (image_subset_image sub h)⟩
    · intro z hz w hw h
      exact si (mem_filter.mp (mem_filter.mp hz).1).1
        (mem_filter.mp (mem_filter.mp hw).1).1 (Nat.add_right_cancel h)
  have h4 := card_sdiff_add_card_eq_card (show A ⊆ T from filter_subset _ _)
  have h5 := card_sdiff_add_card_eq_card (show B ⊆ A from filter_subset _ _)
  omega



lemma span_payment (T : Finset ℕ) (A B : ℕ)
    (hl : ∀ i ∈ T, A ≤ a i) (hu : ∀ i ∈ T, a (i+1) ≤ A+B) :
    ∑ i ∈ T, gap i ≤ B := by
  induction T using Finset.induction_on_max generalizing B with
  | empty => simp
  | insert b T h ih =>
    have hb : b ∉ T := fun ht => (lt_irrefl b) (h b ht)
    have hx := hl b (mem_insert_self _ _)
    have hy := hu b (mem_insert_self _ _)
    have hh := ih (a b-A) (fun i hi => hl i (mem_insert_of_mem hi))
      (fun i hi => (monoA.monotone (show i+1 ≤ b from h i hi)).trans (by omega))
    rw [sum_insert hb]
    have := monoA.monotone (show b ≤ b+1 by omega)
    unfold gap at *
    omega

lemma jump_three (n j : ℕ) (hj : j ≤ n) :
    a (j+3) ≤ a j + 3*(n+3) := by
  have h1 := gap_cap j
  have h2 := gap_cap (j+1)
  have h3 := gap_cap (j+2)
  change 4*(a (j+2)-a (j+1)) ≤ _ at h2
  change 4*(a (j+3)-a (j+2)) ≤ _ at h3
  unfold gap at h1
  omega

def fence (z : Edge) :=
  gap z.1 + gap (z.1+1) + gap (z.1+2) + gap z.2 + gap (z.2+1)

lemma fence_sum (T : Finset Edge) (n d y : ℕ) (hd : d ≤ n+3) (sub : T ⊆ hits n d)
    (cross : ∀ z ∈ T, z.1 ≤ y ∧ y ≤ z.2) :
    ∑ z ∈ T, fence z ≤ 25*(n+3) := by
  let A := a y - d
  have hh : ∀ (f : Edge → ℕ), Set.InjOn f ↑T →
      (∀ z ∈ T, z.1 ≤ f z ∧ f z ≤ z.2+2) →
      (∑ z ∈ T, gap (f z)) ≤ 5*(n+3) := by
    intro f hi hf
    rw [← sum_image hi]
    apply span_payment _ A _
    · intro i hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      have := monoA.monotone (hf z hz).1
      have := monoA.monotone (cross z hz).2
      have := (hinfo (sub hz)).2.2
      unfold A
      omega
    · intro i hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨_,hl,he⟩ := hinfo (sub hz)
      have hu := monoA.monotone (cross z hz).1
      have ht := (hf z hz).2
      have := monoA.monotone (show f z+1 ≤ z.2+3 by omega)
      have := jump_three n z.2 hl
      unfold A
      omega
  have si := (source_inj n d).mono (show (↑T : Set Edge) ⊆ ↑(hits n d) from sub)
  have ti := (target_inj n d).mono (show (↑T : Set Edge) ⊆ ↑(hits n d) from sub)
  have hs : ∀ b ≤ 2, (∑ z ∈ T, gap (z.1+b)) ≤ 5*(n+3) := by
    intro b hb
    exact hh (fun z => z.1+b) (fun _ hx _ hy he => si hx hy (Nat.add_right_cancel he))
      (fun z hz => by have := (hinfo (sub hz)).1; omega)
  have ht : ∀ b ≤ 2, (∑ z ∈ T, gap (z.2+b)) ≤ 5*(n+3) := by
    intro b hb
    exact hh (fun z => z.2+b) (fun _ hx _ hy he => ti hx hy (Nat.add_right_cancel he))
      (fun z hz => by have := (hinfo (sub hz)).1; omega)
  simp only [fence,sum_add_distrib]
  have h0 := hs 0 (by omega)
  have h1 := hs 1 (by omega)
  have h2 := hs 2 (by omega)
  have h3 := ht 0 (by omega)
  have h4 := ht 1 (by omega)
  simp only [add_zero] at h0 h3
  omega

lemma sparse_fence (T : Finset Edge) (n d k D : ℕ) (hd : d ≤ n+3) (sub : T ⊆ hits n d)
    (bad : ∀ z ∈ T, z.1+k ≤ z.2 ∧ D ≤ fence z) :
    k*D*T.card ≤ 25*(n+3)^2 := by
  let C := fun y (z : Edge) => z.1 ≤ y ∧ y < z.2
  have hh : ∀ y ∈ range n, (∑ z ∈ T, if C y z then fence z else 0) ≤ 25*(n+3) := by
    intro y _
    rw [← sum_filter]
    apply fence_sum _ n d y hd ((filter_subset _ _).trans sub)
    intro z hz
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hz
    exact ⟨h1,h2.le⟩
  have ht : ∀ z ∈ T, k*D ≤ ∑ y ∈ range n, if C y z then fence z else 0 := by
    intro z hz
    have he : (range n).filter (fun y => C y z) = Ico z.1 z.2 := by
      ext y
      have := (hinfo (sub hz)).2.1
      simp only [mem_filter,mem_range,mem_Ico,C]
      omega
    rw [← sum_filter,he,sum_const,Nat.card_Ico,smul_eq_mul]
    have hv := bad z hz
    exact Nat.mul_le_mul (by omega) hv.2
  have hu := sum_le_sum ht
  have hl := sum_le_sum hh
  rw [sum_const,smul_eq_mul,sum_comm] at hu
  rw [sum_const,card_range,smul_eq_mul] at hl
  nlinarith only [hu,hl,Nat.zero_le n]


def lows (i D : ℕ) := ((range i).filter fun j => gap j ≤ D).card
def short (i d k : ℕ) := ((hits i d).filter fun z => z.2 < z.1+k).card

lemma lows_step (i D : ℕ) : lows (i+1) D = lows i D + if gap i ≤ D then 1 else 0 := by
  unfold lows
  rw [range_add_one,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · simp

lemma lows_le (i D : ℕ) : lows i D ≤ i := (card_filter_le _ _).trans (card_range _).le

theorem long_payment (i d k D : ℕ) (hd : d ≤ i+3) :
    k*D*(4*(hits i d).card) ≤
      k*D*(3*lows i D+9+4*short i d k) + 100*(i+3)^2 := by
  let G := (hits i d).filter fun z => fence z < D
  let B := ((hits i d) \ G).filter fun z => z.1+k ≤ z.2
  let U := (range (i+3)).filter fun j => gap j ≤ D
  have he : U.card ≤ lows i D + 3 := by
    change lows (i+3) D ≤ _
    rw [lows_step,lows_step,lows_step]
    split_ifs <;> omega
  have hh := local_shift i d G U (filter_subset _ _) (by
    intro z hz
    obtain ⟨hm,hf⟩ := mem_filter.mp hz
    obtain ⟨hl,hj,_⟩ := hinfo hm
    unfold fence at hf
    simp only [U,mem_filter,mem_range]
    omega)
  have hb := sparse_fence B i d k D hd (by
    intro z hz
    exact (mem_sdiff.mp (mem_filter.mp hz).1).1) (by
    intro z hz
    obtain ⟨ht,hk⟩ := mem_filter.mp hz
    obtain ⟨hm,hg⟩ := mem_sdiff.mp ht
    exact ⟨hk,le_of_not_gt (fun hf => hg (mem_filter.mpr ⟨hm,hf⟩))⟩)
  have hsub : hits i d ⊆ G ∪ B ∪ ((hits i d).filter fun z => z.2 < z.1+k) := by
    intro z hz
    by_cases hg : z ∈ G
    · exact mem_union_left _ (mem_union_left _ hg)
    by_cases hl : z.1+k ≤ z.2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hz,hg⟩,hl⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hz,by omega⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hu := card_union_le G B
  have ht : 4*(hits i d).card ≤ 3*lows i D+9+4*short i d k+4*B.card := by
    unfold short
    omega
  nlinarith only [Nat.mul_le_mul_left (k*D) ht,hb]

lemma short_total (n k : ℕ) (T : Finset ℕ) : (∑ d ∈ T, short n d k) ≤ n*k := by
  let E := ((range (n+1)) ×ˢ (range (n+1))).filter fun z : Edge =>
    z.1 < z.2 ∧ z.2 < z.1+k
  let diff := fun z : Edge => a z.2 - a z.1
  have he : ∀ d ∈ T, short n d k = (E.filter fun z => diff z=d).card := by
    intro d _
    unfold short hits
    congr 1
    ext z
    simp only [E,diff,mem_filter]
    tauto
  rw [sum_congr rfl he,sum_card_fiberwise_eq_card_filter]
  have hc : E.card ≤ ((range n) ×ˢ (range k)).card := by
    apply card_le_card_of_injOn (fun z => (z.1,z.2-z.1))
    · intro z hz
      simp only [SetLike.mem_coe,E,mem_filter,mem_product,mem_range] at *
      omega
    · intro z hz w hw hh
      simp only [SetLike.mem_coe,E,mem_filter,mem_product,mem_range,Prod.mk.injEq] at *
      exact Prod.ext hh.1 (by omega)
  rw [card_product,card_range,card_range] at hc
  exact (card_filter_le _ _).trans hc


def penaltyShort (n k D i : ℕ) := if gap i ≤ D then 0 else short n (gap i) k

lemma total_short (n k D S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    D*∑ i ∈ range n, penaltyShort n k D i ≤ (n+1+n+8*n*S)*(n*k) := by
  let F := fun d => if d ≤ D then 0 else short n d k
  let T := (range n).image gap
  have hp : ∀ d ∈ T, D*(freq n d*F d) ≤ (n+1+n+8*n*S)*short n d k := by
    intro d _
    unfold F
    split
    · simp
    · rename_i h
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_right _ (le_of_not_ge h)).trans (single_budget n d S hs hn))
  have h := sum_le_sum hp
  rw [← mul_sum,← mul_sum] at h
  change D*(∑ i ∈ range n, F (gap i)) ≤ _
  rw [regroup]
  exact h.trans (Nat.mul_le_mul_left _ (short_total n k T))

def pot (i D : ℕ) := (i+1-lows (i+1) D)*lows i D

lemma grow_pot (i D : ℕ) :
    pot i D + (if gap (i+1) ≤ D then 0 else
      if gap i ≤ D then i+1 else lows i D) ≤ pot (i+1) D := by
  have hh := lows_le i D
  have hu : i-lows i D+lows i D = i := by omega
  unfold pot
  rw [lows_step (i+1),lows_step i]
  split_ifs <;> simp only [add_zero] <;>
    simp only [show i+1-(lows i D+1)=i-lows i D by omega,
      show i+1+1-(lows i D+1+1)=i-lows i D by omega,
      show i+1+1-(lows i D+1)=i-lows i D+1 by omega,
      show i+1-lows i D=i-lows i D+1 by omega,
      show i+1+1-lows i D=i-lows i D+2 by omega] <;> nlinarith

lemma transition (i n k D : ℕ) (hi : i < n) :
    k*D*(4*gap (i+1)+3*pot i D) ≤
      k*D*(3*pot (i+1) D+4*D+16+4*penaltyShort n k D i)+100*(n+3)^2 := by
  have hg := grow_pot i D
  have hx : 100*(i+1+3)^2 ≤ 100*(n+3)^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  by_cases hl : gap (i+1) ≤ D
  · rw [if_pos hl] at hg
    exact (Nat.mul_le_mul_left (k*D) (by omega : 4*gap (i+1)+3*pot i D ≤
      3*pot (i+1) D+4*D+16+4*penaltyShort n k D i)).trans (Nat.le_add_right _ _)
  rw [if_neg hl] at hg
  by_cases hp : gap i ≤ D
  · rw [if_pos hp] at hg
    have := gap_cap (i+1)
    exact (Nat.mul_le_mul_left (k*D) (by omega : 4*gap (i+1)+3*pot i D ≤
      3*pot (i+1) D+4*D+16+4*penaltyShort n k D i)).trans (Nat.le_add_right _ _)
  rw [if_neg hp] at hg
  have hs : short (i+1) (gap i) k ≤ penaltyShort n k D i := by
    unfold penaltyShort
    rw [if_neg hp]
    apply card_le_card
    apply filter_subset_filter
    intro z hz
    simp only [hits,mem_filter,mem_product,mem_range] at *
    exact ⟨⟨by omega,by omega⟩,hz.2⟩
  have hh := long_payment (i+1) (gap i) k D (by have := gap_cap i; omega)
  rw [lows_step,if_neg hp] at hh
  rw [gap_rec (i+1),prior]
  have he : 4 + 3*pot i D + (3*(lows i D+0)+9+4*short (i+1) (gap i) k) ≤
      3*pot (i+1) D+4*D+16+4*penaltyShort n k D i := by omega
  nlinarith only [hh,hx,Nat.mul_le_mul_left (k*D) he]

lemma running (m n k D : ℕ) (hm : m ≤ n) :
    k*D*(4*a (m+1)) ≤ k*D*(3*pot m D+4+m*(4*D+16)+
      4*∑ i ∈ range m, penaltyShort n k D i)+m*(100*(n+3)^2) := by
  induction m with
  | zero => simp [pot,lows,show a 1 = 1 from rfl]
  | succ m ih =>
    have ht := transition m n k D hm
    have hh := ih (by omega)
    have he : a (m+1+1) = a (m+1) + gap (m+1) := by
      have hu : a (m+1) ≤ a (m+1+1) := monoA.monotone (by omega)
      unfold gap
      omega
    rw [sum_range_succ,he]
    nlinarith only [hh,ht]

lemma pot_bound (n D : ℕ) : 4*pot n D ≤ (n+1)^2 := by
  have hl := lows_le n D
  have hu := lows_le (n+1) D
  have hs := lows_step n D
  have he : n+1-lows (n+1) D + lows n D ≤ n+1 := by split at hs <;> omega
  have hh := Nat.pow_le_pow_left he 2
  unfold pot
  rcases le_total (n+1-lows (n+1) D) (lows n D) with h|h <;>
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h <;>
    rw [hx] at hh ⊢ <;> nlinarith only [hh,Nat.zero_le (x^2)]

theorem product_bound (n k D S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    k*D*(16*a (n+1)) ≤
      k*D*(3*(n+1)^2+16+n*(16*D+64)) +
        16*k*(n+1+n+8*n*S)*(n*k) + 400*n*(n+3)^2 := by
  have hh := running n n k D le_rfl
  have hp := pot_bound n D
  have hu := total_short n k D S hs hn
  nlinarith only [hh,Nat.mul_le_mul_left (k*D) hp,Nat.mul_le_mul_left k hu]


theorem eighth_scale (n t : ℕ) (ht : 0 < t) (hn : n ≤ t^8) :
    16*a (n+1) ≤ 3*(n+1)^2 + 6672*t^15 := by
  have h := product_bound n (t^2) (t^7) (t^4) (by positivity) (by rw [← pow_mul]; exact hn)
  have hm : ∀ i : ℕ, i ≤ 24 → t^i ≤ t^24 := fun i hi => Nat.pow_le_pow_right ht hi
  have hx : n+1+n+8*n*t^4 ≤ 11*t^12 := by
    have he := Nat.pow_le_pow_right ht (show 8 ≤ 12 by omega)
    have hu := Nat.mul_le_mul_right (t^4) hn
    rw [← pow_add,show (8:ℕ)+4=12 by rfl] at hu
    have hp : 1 ≤ t^12 := by have : 0 < t^12 := by positivity
                             omega
    nlinarith only [he,hu,hn,hp]
  have h1 : 16*t^7+64 ≤ 80*t^7 := by
    have : 0 < t^7 := by positivity
    omega
  have h2 : n+3 ≤ 4*t^8 := by
    have : 0 < t^8 := by positivity
    omega
  have h3 := Nat.mul_le_mul_left (t^2*t^7) (Nat.mul_le_mul hn h1)
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul_left (16*t^2) hx) (Nat.mul_le_mul_right (t^2) hn)
  have h5 := Nat.mul_le_mul (Nat.mul_le_mul_left 400 hn) (Nat.pow_le_pow_left h2 2)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t^2*t^7 by positivity)
  nlinarith only [h,h3,h4,h5,hm 9 (by omega)]


theorem three_sixteenths (n : ℕ) :
    (a n : ℝ) ≤ (3/16:ℝ)*(n:ℝ)^2 + 13664256*(n:ℝ)^(15/8:ℝ) := by
  cases n with
  | zero => rw [show a 0 = 0 from rfl,Nat.cast_zero]; positivity
  | succ n =>
    let x : ℝ := (↑(n+1 : ℕ) : ℝ)
    let u := x^(1/8:ℝ)
    let t := ⌈u⌉₊
    have hx : 1 ≤ x := by unfold x; simp
    have hx0 : 0 ≤ x := by linarith
    have hu : 1 ≤ u := Real.one_le_rpow hx (by norm_num)
    have ht : u ≤ (t:ℝ) := Nat.le_ceil _
    have hp : 0 < t := by
      have : (0:ℝ) < t := by linarith
      exact_mod_cast this
    have he : u^8 = x := by
      unfold u
      rw [← Real.rpow_mul_natCast hx0]
      norm_num
    have hn : n ≤ t^8 := by
      have h : x ≤ (t:ℝ)^8 := he ▸ (pow_le_pow_left₀ (by linarith : 0 ≤ u) ht 8)
      have h' : n+1 ≤ t^8 := by unfold x at h; exact_mod_cast h
      omega
    have ha : (16:ℝ)*a (n+1) ≤ 3*x^2+6672*(t:ℝ)^15 := by
      unfold x
      exact_mod_cast eighth_scale n t hp hn
    have hb : (t:ℝ) ≤ 2*u := by
      have h : (t:ℝ) < u+1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hl := pow_le_pow_left₀ (Nat.cast_nonneg t : (0:ℝ) ≤ t) hb 15
    rw [mul_pow] at hl
    have hz : u^15 = x^(15/8:ℝ) := by
      unfold u
      rw [← Real.rpow_mul_natCast hx0]
      norm_num
    change (a (n+1) : ℝ) ≤ (3/16:ℝ)*x^2 + 13664256*x^(15/8:ℝ)
    rw [← hz]
    linarith

#print axioms no_third
#print axioms shift_bound
#print axioms area_sqrt
#print axioms local_shift
#print axioms sparse_fence
#print axioms long_payment
#print axioms total_short
#print axioms grow_pot
#print axioms product_bound
#print axioms eighth_scale
#print axioms three_sixteenths
end OMA.S_oeis_a399492
