import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-
Packing active differences for OEIS A399492. Partial results only.
The sequence definition below is from lefttosolve2/open-math-agents,
statements/oeis-a399492.lean (credit @gblacher2).
The adjacent sum counting argument is related to the work of @Mikurox,
Left to Solve notes #3237079 and #3240401.
The starting point in Shift.lean refines alchemist2014, number/A399492.md,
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

lemma gap_rec (n : ℕ) : gap n = 1 + (hits n (prior n)).card := by
  cases n with
  | zero => simp [hits,prior,show gap 0 = 1 from rfl]
  | succ i =>
    unfold gap
    rw [step,prior]
    unfold gap
    omega

lemma gap_size (n : ℕ) : gap n ≤ n+1 := by
  rw [gap_rec]
  have hh : (hits n (prior n)).card ≤ n := by
    conv_rhs => rw [← card_range n]
    apply card_le_card_of_injOn Prod.fst _ (source_inj n (prior n))
    intro z hz
    obtain ⟨hl,hu,_⟩ := hinfo hz
    exact mem_range.mpr (by omega)
  omega

def delta (z : Edge) := a z.2 - a z.1
def push (z : Edge) (h : ℕ) : Edge := (z.1,z.2+h)
def clash (T : Finset Edge) (B h : ℕ) :=
  T.filter fun z => span2 z.2 ≤ B ∧ push z h ∈ T

theorem collisions (T P : Finset Edge) (B h : ℕ) (hh : h = 1 ∨ h = 2)
    (ord : ∀ z ∈ T, z.1 < z.2)
    (labels : ∀ z ∈ clash T B h, (delta z,delta (push z h)) ∈ P) :
    (clash T B h).card ≤ P.card*(B+1) := by
  let enc := fun z : Edge => ((delta z,delta (push z h)),gap (z.2+1))
  rw [← card_range (B+1), ← card_product]
  apply card_le_card_of_injOn enc
  · intro z hz
    have hs := (mem_filter.mp hz).2.1
    unfold span2 at hs
    exact mem_product.mpr ⟨labels z hz,mem_range.mpr (show gap (z.2+1) < B+1 by omega)⟩
  · intro z hz w hw he
    have l := monoA (ord z (mem_filter.mp hz).1)
    have r := monoA (ord w (mem_filter.mp hw).1)
    have u := monoA (Nat.lt_succ_self z.2)
    have v := monoA (Nat.lt_succ_self w.2)
    have u' := monoA (Nat.lt_succ_self (z.2+1))
    have v' := monoA (Nat.lt_succ_self (w.2+1))
    have z1 : a z.2 < a (z.2+1) := u
    have w1 : a w.2 < a (w.2+1) := v
    have z2 : a (z.2+1) < a (z.2+1+1) := u'
    have w2 : a (w.2+1) < a (w.2+1+1) := v'
    simp only [enc, Prod.mk.injEq,delta,push,gap] at he
    have hj : z.2 = w.2 := by
      apply adjacent_unique
      simp only [Prod.mk.injEq,gap]
      rcases hh with rfl | rfl
      · omega
      · rw [show z.2+2 = z.2+1+1 by rfl, show w.2+2 = w.2+1+1 by rfl] at he
        omega
    have hi : z.1 = w.1 := monoA.injective (by rw [hj] at he l; omega)
    exact Prod.ext hi hj

def wide (T : Finset Edge) (B : ℕ) := T.filter fun z => B < span2 z.2

theorem wide_bound (T : Finset Edge) (n B : ℕ) (hb : 0 < B)
    (valid : ∀ z ∈ T, z.1 < z.2 ∧ z.2+2 ≤ n ∧ a z.2 ≤ a z.1+n) :
    (wide T B).card ≤ n*(6*n/B) := by
  have hm : Set.MapsTo (Prod.fst : Edge → ℕ) ↑(wide T B) ↑(range n) := by
    intro z hz
    have := valid z (mem_filter.mp hz).1
    exact mem_range.mpr (by omega)
  rw [card_eq_sum_card_fiberwise hm]
  have eq : n*(6*n/B) = ∑ _i ∈ range n, 6*n/B := by simp
  rw [eq]
  apply sum_le_sum
  intro i _
  let Q := (wide T B).filter fun z => z.1 = i
  have inj : Set.InjOn (Prod.snd : Edge → ℕ) ↑Q := by
    intro z hz w hw he
    exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he
  change Q.card ≤ _
  rw [← card_image_of_injOn inj, show 6*n = 2*(3*n) by omega]
  apply inside _ _ _ hb
  · intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp (mem_filter.mp hz).1).2.le
  · intro j hj k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
    obtain ⟨hz,ez⟩ := mem_filter.mp hz
    obtain ⟨hw,ew⟩ := mem_filter.mp hw
    have l := monoA (valid z (mem_filter.mp hz).1).1
    have r := valid w (mem_filter.mp hw).1
    have h := gap_size w.2
    have h' := gap_size (w.2+1)
    unfold gap at h h'
    rw [ez] at l
    rw [ew] at r
    change a (w.2+1+1) ≤ a z.2 + 3*n
    omega


theorem packing (T P F : Finset Edge) (n B : ℕ) (hb : 0 < B)
    (valid : ∀ z ∈ T, z.1 < z.2 ∧ z.2+2 ≤ n ∧ a z.2 ≤ a z.1+n)
    (labels : ∀ h, h = 1 ∨ h = 2 → ∀ z ∈ clash T B h, (delta z,delta (push z h)) ∈ P)
    (room : ∀ z ∈ T, span2 z.2 ≤ B → ∀ h < 3, push z h ∈ F) :
    3*T.card ≤ F.card + 3*(n*(6*n/B) + 2*P.card*(B+1)) := by
  let X := wide T B ∪ clash T B 1 ∪ clash T B 2
  let G := T \ X
  have good : ∀ z ∈ G, z ∈ T ∧ span2 z.2 ≤ B ∧ push z 1 ∉ T ∧ push z 2 ∉ T := by
    intro z hz
    obtain ⟨ht,hx⟩ := mem_sdiff.mp hz
    have hs : span2 z.2 ≤ B := by
      by_contra! h
      exact hx (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,h⟩)))
    exact ⟨ht,hs,fun h => hx (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht,hs,h⟩))),
      fun h => hx (mem_union_right _ (mem_filter.mpr ⟨ht,hs,h⟩))⟩
  have sep : ∀ z ∈ G, ∀ w ∈ G, z.1 = w.1 → z.2 < w.2 → z.2+2 < w.2 := by
    intro z hz w hw he hl
    have h := good z hz
    have h1 : z.2+1 ≠ w.2 := fun e => h.2.2.1
      ((show push z 1 = w from Prod.ext he e).symm ▸ (good w hw).1)
    have h2 : z.2+2 ≠ w.2 := fun e => h.2.2.2
      ((show push z 2 = w from Prod.ext he e).symm ▸ (good w hw).1)
    omega
  have hg : 3*G.card ≤ F.card := by
    rw [← card_range 3, ← card_product]
    apply card_le_card_of_injOn (fun x : ℕ × Edge => push x.2 x.1)
    · intro x hx
      obtain ⟨hi,hz⟩ := mem_product.mp hx
      exact room _ (good _ hz).1 (good _ hz).2.1 _ (mem_range.mp hi)
    · rintro ⟨i,z⟩ hx ⟨j,w⟩ hy he
      simp only [mem_coe,mem_product,mem_range] at hx hy
      simp only [push,Prod.mk.injEq] at he
      have h := sep z hx.2 w hy.2 he.1
      have h' := sep w hy.2 z hx.2 he.1.symm
      exact Prod.ext (show i=j by omega) (show z=w from Prod.ext he.1 (by omega))
  have ht : T.card ≤ G.card + X.card := by
    apply le_trans _ (card_union_le G X)
    apply card_le_card
    intro z hz
    by_cases h : z ∈ X
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
  have bound := collisions T P B
  have ord : ∀ z ∈ T, z.1 < z.2 := fun z hz => (valid z hz).1
  have h1 := bound 1 (.inl rfl) ord (labels 1 (.inl rfl))
  have h2 := bound 2 (.inr rfl) ord (labels 2 (.inr rfl))
  have h3 := wide_bound T n B hb valid
  have h4 := card_union_le (wide T B) (clash T B 1)
  have h5 : X.card ≤ _ := card_union_le (wide T B ∪ clash T B 1) (clash T B 2)
  rw [mul_assoc 2]
  omega

theorem rectangle (p r c : ℝ) (hp : p ≤ c) (hr : 0 ≤ r) (hu : r ≤ c) :
    c*p + (3/4)*c*r - c^2 ≤ max (p-c/4) 0 * r := by
  have h := mul_le_mul_of_nonneg_right (le_max_left (p-c/4) (0 : ℝ)) hr
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hu)]

theorem run_mass (w v y : ℝ) (hw : 0 < w)
    (h : let c := 2*w/3; (7/4)*c*y - c^2*v ≤ (8*w/9)*(3*c/4)^2/2) :
    y ≤ (8*w*v+2*w^2)/21 := by
  dsimp at h
  apply le_of_mul_le_mul_left _ hw
  linarith

theorem combined (w u v y : ℝ) (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : w+2*u+v=1) (triv : y ≤ 2*w*v/3) (flow : y ≤ (8*w*v+2*w^2)/21) :
    y + 3*w*u/4 + u^2/2 ≤ 9/64 := by
  have e : u = (1-w-v)/2 := by linarith
  rw [e]
  have corner : 0 ≤ w^2/18 - w/24 + 1/64 := by nlinarith [sq_nonneg (8*w-3)]
  by_cases hs : v ≤ w/3
  · apply le_trans (show y + 3*w*((1-w-v)/2)/4 + ((1-w-v)/2)^2/2 ≤ 2*w*v/3 + 3*w*((1-w-v)/2)/4 + ((1-w-v)/2)^2/2 by linarith)
    by_cases hz : w=0
    · have : v=0 := by linarith
      subst w v
      norm_num
    apply le_of_mul_le_mul_left _ (show 0 < w by exact lt_of_le_of_ne hw (Ne.symm hz))
    have a1 := mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (4*w-1))
    have a2 := mul_nonneg hv corner
    have a3 := mul_nonneg (mul_nonneg hw hv) (sub_nonneg.mpr hs)
    linarith only [a1,a2,a3]
  · apply le_trans (show y + 3*w*((1-w-v)/2)/4 + ((1-w-v)/2)^2/2 ≤
        (8*w*v+2*w^2)/21 + 3*w*((1-w-v)/2)/4 + ((1-w-v)/2)^2/2 by linarith)
    have h1 : 0 ≤ 1-w-v := by linarith
    have h2 : 0 ≤ v-w/3 := by linarith
    have h3 : 0 < 1-w-w/3 := by linarith
    apply le_of_mul_le_mul_left _ h3
    have a1 := mul_nonneg h1 corner
    have a2 := mul_nonneg h2 (sq_nonneg (3*w-2))
    have a3 := mul_nonneg (mul_nonneg h1 h2) h3.le
    linarith only [a1,a2,a3,h2]


def R (n d : ℕ) := 1 + (hits n d).card

lemma successor_R (n i : ℕ) (hi : i < n) : gap (i+1) ≤ R n (gap i) := by
  rw [gap_rec]
  have h : hits (i+1) (gap i) ⊆ hits n (gap i) := by
    intro z hz
    obtain ⟨hl,hu,_⟩ := hinfo hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (by omega)⟩,(mem_filter.mp hz).2⟩
  exact Nat.add_le_add_left (card_le_card h) 1

/-- The first two entries of a triple identify the step. Each second
label can be charged at most once in a given first-label row. -/
theorem flow (I A : Finset ℕ) (n t L E : ℕ)
    (valid : ∀ i ∈ I, i+1 < n ∧ gap i ∈ A ∧ gap (i+1) ∈ A)
    (preBound : ∀ m, (∑ q ∈ A.filter (fun q => q ≤ m), R n q) ≤ L*m+E) :
    (∑ i ∈ I, (gap i-t)*gap (i+2)) ≤
    L * (∑ p ∈ A, (p-t)*R n p) + E * (∑ p ∈ A, (p-t)) := by
  have hm : ∀ i ∈ I, gap i ∈ A := fun i hi => (valid i hi).2.1
  rw [← sum_fiberwise_of_maps_to hm (fun i => (gap i-t)*gap (i+2)), mul_sum, mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  let J := I.filter fun i => gap i = p
  let f := fun i => gap (i+1)
  have inj : Set.InjOn f ↑J := by
    intro i hi j hj he
    apply adjacent_unique
    exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he
  have sub : J.image f ⊆ A.filter (fun q => q ≤ R n p) := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨ha,hp⟩ := mem_filter.mp hi
    obtain ⟨hx,_,hy⟩ := valid i ha
    exact mem_filter.mpr ⟨hy,hp ▸ successor_R n i (by omega)⟩
  have h := (sum_le_sum_of_subset (f := R n) sub).trans (preBound _)
  rw [sum_image inj] at h
  calc
    _ ≤ ∑ i ∈ J, (p-t)*R n (f i) := by
      apply sum_le_sum
      intro i hi
      rw [(mem_filter.mp hi).2]
      exact Nat.mul_le_mul_left _ (successor_R n (i+1) (valid i (mem_filter.mp hi).1).1)
    _ ≤ (p-t)*(L*R n p+E) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem ramp (A : Finset ℕ) (n t m L E : ℕ)
    (top : ∀ p ∈ A, p ≤ t+m) (tail : ∀ j ≤ m, (∑ p ∈ A.filter (fun p => t+j < p), R n p) ≤ L*(m-j)+E) :
    2*(∑ p ∈ A, (p-t)*R n p) ≤ L*m*(m+1)+2*m*E := by
  have step : ∀ j ≤ m, 2*(∑ p ∈ A, (p-(t+j))*R n p) ≤
      L*(m-j)*(m-j+1)+2*(m-j)*E := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self =>
      have he : (∑ p ∈ A, (p-(t+m))*R n p) = 0 :=
        sum_eq_zero fun p hp => by rw [Nat.sub_eq_zero_of_le (top p hp), zero_mul]
      rw [he]; omega
    | of_succ j hj ih =>
      have he : (∑ p ∈ A, (p-(t+j))*R n p) =
          (∑ p ∈ A, (p-(t+(j+1)))*R n p) + ∑ p ∈ A.filter (fun p => t+j < p), R n p := by
        rw [sum_filter, ← sum_add_distrib]
        apply sum_congr rfl
        intro p _
        split
        · rw [show p-(t+j) = p-(t+(j+1))+1 by omega, add_mul, one_mul]
        · rw [Nat.sub_eq_zero_of_le (by omega : p ≤ t+j),
            Nat.sub_eq_zero_of_le (by omega : p ≤ t+(j+1)), zero_mul,add_zero]
      rw [he]
      have h := tail j (by omega)
      rw [show m-j = m-(j+1)+1 by omega] at h ⊢
      linarith
  simpa using step 0 (Nat.zero_le _)


def active (n M H : ℕ) := (range (M+1)).filter fun p => H ≤ R n p

lemma active_size (n M H S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    (active n M H).card * H ≤ M+1+n+8*M*S := by
  calc
    _ = ∑ _ ∈ active n M H, H := by simp
    _ ≤ ∑ d ∈ active n M H, R n d := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ ∑ d ∈ range (M+1), R n d := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := countBound n M S hs hn

/-- Entries from a small input to two very high successors. -/
theorem entries (I : Finset ℕ) (n D H S : ℕ) (hs : 0 < S) (hn : n ≤ S^2)
    (valid : ∀ i ∈ I, i+1 < n ∧ gap i ≤ D ∧ H ≤ gap (i+1) ∧ H ≤ gap (i+2)) :
    I.card * H^2 ≤ (D+1+n+8*D*S)*(n+1+n+8*n*S) := by
  have h : I.card ≤ (active n D H ×ˢ active n n H).card := by
    apply card_le_card_of_injOn (fun i => (gap i,gap (i+1))) _ adjacent_unique.injOn
    intro i hi
    obtain ⟨hx,hp,hq,hr⟩ := valid i hi
    have b := gap_size (i+1)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (show gap i < D+1 by omega),
      hq.trans (successor_R n i (by omega))⟩,
      mem_filter.mpr ⟨mem_range.mpr (show gap (i+1) < n+1 by omega),
      hr.trans (successor_R n (i+1) hx)⟩⟩
  rw [card_product] at h
  apply le_trans (Nat.mul_le_mul_right _ h)
  rw [sq, mul_mul_mul_comm]
  exact Nat.mul_le_mul (active_size n D H S hs hn) (active_size n n H S hs hn)

def nearby (A : Finset ℕ) (B : ℕ) :=
  (A ×ˢ A).filter fun z => z.1 ≤ z.2 ∧ z.2 ≤ z.1+B

theorem nearby_size (A : Finset ℕ) (n B H Z : ℕ)
    (hot : ∀ d ∈ A, H ≤ R n d)
    (strip : ∀ d ∈ A, (∑ q ∈ Icc d (d+B), R n q) ≤ Z) :
    (nearby A B).card * H ≤ A.card * Z := by
  have hm : Set.MapsTo (Prod.fst : Edge → ℕ) ↑(nearby A B) ↑A :=
    fun _ hz => (mem_product.mp (mem_filter.mp hz).1).1
  rw [card_eq_sum_card_fiberwise hm, sum_mul]
  conv_rhs => rw [show A.card*Z = ∑ _ ∈ A, Z by simp]
  apply sum_le_sum
  intro d hd
  let T := (nearby A B).filter fun z => z.1=d
  have inj : Set.InjOn (Prod.snd : Edge → ℕ) ↑T :=
    fun _ hz _ hw he => Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he
  have sub : T.image Prod.snd ⊆ Icc d (d+B) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,he⟩ := mem_filter.mp hz
    rw [← he]
    exact mem_Icc.mpr (mem_filter.mp ha).2
  change T.card*H ≤ Z
  rw [← card_image_of_injOn inj]
  calc
    _ = ∑ _ ∈ T.image Prod.snd, H := by simp
    _ ≤ ∑ q ∈ T.image Prod.snd, R n q := by
      apply sum_le_sum
      intro q hq
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
      exact hot _ (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
    _ ≤ _ := (sum_le_sum_of_subset sub).trans (strip d hd)


def tailLL (k m D : ℕ) := (Ico k m).filter fun j => gap j ≤ D ∧ gap (j+1) ≤ D
def tailRow (k m D d : ℕ) := (Ico k m).filter fun j => gap j = d ∧ D < gap (j+1)

/-- Only a launch in the same row can supply a singleton without
using a low-low transition. Longer hits pay at the penultimate gap. -/
theorem suffix_response (k m D d : ℕ) (hd : d ≤ D) :
    R m d ≤ R k d + 2*(tailLL k m D).card + (tailRow k m D d).card + 1 := by
  let X := tailLL k m D
  let Y := tailRow k m D d
  let Z := (X.image (fun j => j+1) ∪ X.image (fun j => j+2)) ∪
    Y.image (fun j => j+1) ∪ {k+1}
  have sub : (hits m d \ hits k d).card ≤ Z.card := by
    apply card_le_card_of_injOn Prod.snd _ ((target_inj m d).mono (by
      intro z hz; exact (mem_sdiff.mp hz).1))
    intro z hz
    obtain ⟨hm,hk⟩ := mem_sdiff.mp hz
    obtain ⟨hl,hu,he⟩ := hinfo hm
    have ht : k < z.2 := by
      by_contra! ht
      exact hk (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
        mem_range.mpr (by omega)⟩,(mem_filter.mp hm).2⟩)
    by_cases eq : z.2 = k+1
    · exact mem_union_right _ (mem_singleton.mpr eq)
    apply mem_union_left
    by_cases e : z.1+1 = z.2
    · have hg : gap z.1 = d := by unfold gap; rw [e,he]; omega
      have hi : z.1 ∈ Ico k m := mem_Ico.mpr ⟨by omega, by omega⟩
      by_cases h : gap (z.1+1) ≤ D
      · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
          ⟨z.1,mem_filter.mpr ⟨hi,hg.le.trans hd,h⟩,e⟩))
      · exact mem_union_right _ (mem_image.mpr
          ⟨z.1,mem_filter.mpr ⟨hi,hg,lt_of_not_ge h⟩,e⟩)
    have small : ∀ i, z.1 ≤ i → i < z.2 → gap i ≤ D := by
      intro i ha hb
      have h1 := monoA.monotone ha
      have h2 := monoA.monotone (show i+1 ≤ z.2 from hb)
      unfold gap
      omega
    have hj : z.2-2 ∈ X := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
      small _ (by omega) (by omega),small _ (by omega) (by omega)⟩
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨z.2-2,hj,by omega⟩))
  have bound : Z.card ≤ 2*X.card+Y.card+1 := by
    refine (card_union_le _ _).trans ?_
    rw [card_singleton]
    apply Nat.add_le_add_right
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hh : (hits m d).card ≤ (hits m d \ hits k d).card + (hits k d).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    by_cases h : z ∈ hits k d
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
  unfold R
  dsimp [X,Y] at bound
  omega

#print axioms suffix_response
#print axioms entries
#print axioms nearby_size
#print axioms flow
#print axioms ramp
#print axioms combined
#print axioms packing
#print axioms rectangle
#print axioms run_mass
end OMA.S_oeis_a399492
