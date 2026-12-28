import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-
Translated triples and a quadratic bound for OEIS A399492. Partial results, not a proof of the conjecture.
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
    have : prior i ≤ i := by
      cases i with
      | zero => simp [prior]
      | succ i => exact gap_size i
    exact mem_range.mpr (by omega)
  have h := sum_le_sum hu
  rw [sum_const,smul_eq_mul,mul_comm,← sum_image (f := fun x => 1+(hits n x).card)
    (prior_inj n d)] at h
  exact h.trans ((sum_le_sum_of_subset sub).trans (countBound n n S hs hn))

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
  have h1 := gap_size j
  have h2 := gap_size (j+1)
  have h3 := gap_size (j+2)
  change a (j+2)-a (j+1) ≤ _ at h2
  change a (j+3)-a (j+2) ≤ _ at h3
  unfold gap at h1
  omega

def fence (z : Edge) :=
  gap z.1 + gap (z.1+1) + gap (z.1+2) + gap (z.1+3)

lemma fence_sum (T : Finset Edge) (n d y : ℕ) (hd : d ≤ n+3) (sub : T ⊆ hits n d)
    (cross : ∀ z ∈ T, z.1 ≤ y ∧ y ≤ z.2) :
    ∑ z ∈ T, fence z ≤ 20*(n+3) := by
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

  have hs : ∀ b ≤ 3, (∑ z ∈ T, gap (z.1+b)) ≤ 5*(n+3) := by
    intro b hb
    exact hh (fun z => z.1+b) (fun _ hx _ hy he => si hx hy (Nat.add_right_cancel he))
      (fun z hz => by have := (hinfo (sub hz)).1; omega)
  simp only [fence,sum_add_distrib]
  have h0 := hs 0 (by omega)
  have h1 := hs 1 (by omega)
  have h2 := hs 2 (by omega)
  have h3 := hs 3 (by omega)
  simp only [add_zero] at h0
  omega

lemma sparse_fence (T : Finset Edge) (n d k D : ℕ) (hd : d ≤ n+3) (sub : T ⊆ hits n d)
    (bad : ∀ z ∈ T, z.1+k ≤ z.2 ∧ D ≤ fence z) :
    k*D*T.card ≤ 20*(n+3)^2 := by
  let C := fun y (z : Edge) => z.1 ≤ y ∧ y < z.2
  have hh : ∀ y ∈ range n, (∑ z ∈ T, if C y z then fence z else 0) ≤ 20*(n+3) := by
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


open Classical
noncomputable section

def pos (i d : ℕ) := if h : ∃ j, a j = a i+d then h.choose else 0

lemma pos_eq {i j d : ℕ} (h : a j = a i+d) : pos i d = j := by
  have he : ∃ j, a j = a i+d := ⟨j,h⟩
  unfold pos
  rw [dif_pos he]
  exact monoA.injective (he.choose_spec.trans h.symm)

def live (n i d : ℕ) := pos i d ≤ n ∧ a (pos i d) = a i + d
lemma pos_lt {n i j d : ℕ} (hi : live n i d) (hj : live n j d) (h : i < j) :
    pos i d < pos j d := by
  apply monoA.lt_iff_lt.mp
  rw [hi.2,hj.2]
  exact Nat.add_lt_add_right (monoA h) _

def triple (n k i d : ℕ) : Prop :=
  live n i d ∧ live n (i+1) d ∧ live n (i+2) d ∧
  pos (i+1) d - pos i d < k ∧ pos (i+2) d - pos (i+1) d < k

def shifts (n k i : ℕ) := (range (n+1)).filter fun d => triple n k i d
def copies (n k d : ℕ) := ((range n).filter fun i => triple n k i d).card
def near (n : ℕ) := ((range (n+1)) ×ˢ (range (n+1))).filter fun z : Edge =>
    a z.1 ≤ a z.2 + n ∧ a z.2 ≤ a z.1+n

lemma near_card (n S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    (near n).card ≤ 2*(n+1+n+8*n*S)+(n+1) := by
  let P := (near n).filter fun z => z.1 < z.2
  let R := (near n).filter fun z => ¬ z.1 < z.2
  let f := fun z : Edge => a z.2 - a z.1
  have hm : Set.MapsTo f ↑P ↑(range (n+1)) := by
    intro z hz
    have := (mem_filter.mp (mem_filter.mp hz).1).2.2
    exact mem_range.mpr (by unfold f; omega)
  have hp : P.card ≤ n+1+n+8*n*S := by
    rw [card_eq_sum_card_fiberwise hm]
    apply le_trans _ (countBound n n S hs hn)
    apply sum_le_sum
    intro d _
    have sub : P.filter (fun z => f z = d) ⊆ hits n d := by
      intro z hz
      obtain ⟨hz,hd⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2,hd⟩
    have := card_le_card sub
    omega
  have hr : (R.filter fun z => z.2 < z.1).card ≤ P.card := by
    apply card_le_card_of_injOn Prod.swap
    · intro z hz
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      obtain ⟨hu,hv⟩ := mem_filter.mp (mem_filter.mp hz).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨(mem_product.mp hu).2,(mem_product.mp hu).1⟩,hv.2,hv.1⟩,h⟩
    · exact Prod.swap_injective.injOn
  have hd : (R.filter fun z => ¬ z.2 < z.1).card ≤ (range (n+1)).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).1).1
    · intro z hz w hw he
      simp only [SetLike.mem_coe,R,mem_filter] at hz hw
      exact Prod.ext he (by omega)
  rw [card_range] at hd
  have ht : P.card+R.card = (near n).card := card_filter_add_card_filter_not _
  have := card_filter_add_card_filter_not (s := R) (fun z => z.2 < z.1)
  omega

def code (z : Σ _i : ℕ, Edge) :=
  let i := z.1
  let d := z.2.1
  let e := z.2.2
  ((pos (i+1) d, pos (i+1) e),
    (pos (i+1) d - pos i d, pos (i+2) e - pos (i+1) e))

-- The two shifts need only match their respective halves of the source triple.
def pairAt (n k i d : ℕ) : Prop :=
  live n i d ∧ live n (i+1) d ∧ pos (i+1) d - pos i d < k

def pairShifts (n k i : ℕ) := (range (n+1)).filter fun d => pairAt n k i d

lemma half_decode (n k i d e : ℕ) (hd : pairAt n k i d) (he : pairAt n k (i+1) e) :
    let z := code ⟨i,d,e⟩
    a z.1.1 - a (z.1.1-z.2.1) = gap i ∧
    a (z.1.2+z.2.2) - a z.1.2 = gap (i+1) := by
  have hl := pos_lt hd.1 hd.2.1 (by omega)
  have hr := pos_lt he.1 he.2.1 (by omega)
  rw [show i+1+1=i+2 by omega] at hr
  dsimp only [code]
  rw [show pos (i+1) d - (pos (i+1) d-pos i d) = pos i d by omega,
    show pos (i+1) e + (pos (i+2) e-pos (i+1) e) = pos (i+2) e by omega,
    hd.2.1.2,hd.1.2,he.2.1.2,he.1.2]
  unfold gap
  rw [show i+1+1=i+2 by omega]
  constructor <;> omega

theorem neighboring_pairs (n k S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    (∑ i ∈ range n, (pairShifts n k i).card * (pairShifts n k (i+1)).card) ≤
      (2*(n+1+n+8*n*S)+(n+1))*k^2 := by
  let T := (range n).sigma fun i => pairShifts n k i ×ˢ pairShifts n k (i+1)
  have data : ∀ z ∈ T, pairAt n k z.1 z.2.1 ∧ pairAt n k (z.1+1) z.2.2 ∧
      z.2.1 ≤ n ∧ z.2.2 ≤ n := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_sigma.mp hz).2
    exact ⟨(mem_filter.mp h1).2,(mem_filter.mp h2).2,
      Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h1).1),
      Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h2).1)⟩
  have hc : T.card ≤ (near n ×ˢ (range k ×ˢ range k)).card := by
    apply card_le_card_of_injOn code
    · intro z hz
      obtain ⟨hd,he,hu,hv⟩ := data z hz
      have hm := hd.2.1
      have ht := he.1
      unfold live at hm ht
      have := hd.2.2
      have last := he.2.2
      rw [show z.1+1+1=z.1+2 by omega] at last
      simp only [SetLike.mem_coe,code,mem_product,mem_range,near,mem_filter]
      omega
    · rintro ⟨i,d,e⟩ hz ⟨j,r,s⟩ hw eq
      obtain ⟨hd,he,_⟩ := data _ hz
      obtain ⟨hr,hs',_⟩ := data _ hw
      have ha := half_decode n k i d e hd he
      have hb := half_decode n k j r s hr hs'
      dsimp only at ha hb
      rw [eq] at ha
      have hij : i = j := adjacent_unique (Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2))
      subst j
      have h1 := hd.2.1.2
      have h2 := he.1.2
      have h3 := hr.2.1.2
      have h4 := hs'.1.2
      simp only [code,Prod.mk.injEq] at eq
      dsimp only at h1 h2 h3 h4
      rw [eq.1.1] at h1
      rw [eq.1.2] at h2
      rw [show d = r by omega,show e = s by omega]
  simp only [T,card_sigma,card_product,card_range,← sq] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (near_card n S hs hn))


theorem triple_energy (n k S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    (∑ d ∈ range (n+1), copies n k d)^2 ≤
      n*((2*(n+1+n+8*n*S)+(n+1))*k^2) := by
  have hc : (∑ i ∈ range n, (shifts n k i).card^2) ≤
      (2*(n+1+n+8*n*S)+(n+1))*k^2 := by
    apply le_trans _ (neighboring_pairs n k S hs hn)
    apply sum_le_sum
    intro i _
    rw [sq]
    apply Nat.mul_le_mul
    · apply card_le_card
      intro d hd
      obtain ⟨h,ha,hb,_,hx,_⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨h,ha,hb,hx⟩
    · apply card_le_card
      intro d hd
      obtain ⟨h,_,ha,hb,_,hx⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨h,ha,hb,hx⟩
  have ht : (∑ d ∈ range (n+1), copies n k d) = ∑ i ∈ range n, (shifts n k i).card := by
    simp only [copies,shifts,card_filter]
    rw [sum_comm]
  rw [ht]
  have hq := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℕ)) (fun i => (shifts n k i).card)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,card_range] at hq
  exact hq.trans (Nat.mul_le_mul_left n hc)


def leap (n k d : ℕ) := (range n).filter fun i =>
  live n i d ∧ live n (i+1) d ∧ k ≤ pos (i+1) d - pos i d

lemma leap_bound (n k d : ℕ) (hk : 0 < k) : (leap n k d).card*k ≤ n := by
  have ht : ∀ i ∈ leap n k d, pos i d+k ≤ pos (i+1) d ∧ pos (i+1) d ≤ n := by
    intro i hi
    obtain ⟨_,_,hu,hv⟩ := mem_filter.mp hi
    exact ⟨by omega,hu.1⟩
  have sep : ∀ i ∈ leap n k d, ∀ j ∈ leap n k d, i < j → pos i d+k ≤ pos j d := by
    intro i hi j hj hij
    apply (ht i hi).1.trans
    rcases eq_or_lt_of_le (show i+1 ≤ j by omega) with h|h
    · rw [h]
    exact (pos_lt (mem_filter.mp hi).2.2.1 (mem_filter.mp hj).2.1 h).le
  have hu : ((leap n k d) ×ˢ range k).card ≤ (range n).card := by
    apply card_le_card_of_injOn (fun z => pos z.1 d + z.2)
    · rintro ⟨i,t⟩ hz
      obtain ⟨hi,hl⟩ := mem_product.mp hz
      have := ht i hi
      have hv : t < k := mem_range.mp hl
      exact mem_range.mpr (by dsimp; omega)
    · rintro ⟨i,b⟩ hi ⟨j,c⟩ hj he
      simp only [SetLike.mem_coe,mem_product,mem_range] at hi hj
      change pos i d+b = pos j d+c at he
      rcases lt_trichotomy i j with h|h|h
      · have := sep i hi.1 j hj.1 h; omega
      · subst j; rw [show b=c by omega]
      · have := sep j hj.1 i hi.1 h; omega
  simpa only [card_product,card_range] using hu

lemma source_cover (n k d : ℕ) (X U : Finset ℕ)
    (ok : ∀ i ∈ X, i<n ∧ live n i d ∧ i∈U ∧ i+1∈U ∧ i+2∈U) :
    3*X.card ≤ 2*U.card + 2*(leap n k d).card + copies n k d := by
  let A := X.filter fun i => i+1 ∉ X
  let B := X.filter fun i => i+2 ∉ X
  let Z := (leap n k d).image fun j => j-1
  let V := (range n).filter fun i => triple n k i d
  have sub : X ⊆ U := fun i hi => (ok i hi).2.2.1
  have ha : A.card ≤ (U \ X).card := by
    apply card_le_card_of_injOn (fun i => i+1)
    · intro i hi
      obtain ⟨hx,he⟩ := mem_filter.mp hi
      exact mem_sdiff.mpr ⟨(ok i hx).2.2.2.1,he⟩
    · exact fun _ _ _ _ he => Nat.add_right_cancel he
  have hb : B.card ≤ (U \ X).card := by
    apply card_le_card_of_injOn (fun i => i+2)
    · intro i hi
      obtain ⟨hx,he⟩ := mem_filter.mp hi
      exact mem_sdiff.mpr ⟨(ok i hx).2.2.2.2,he⟩
    · exact fun _ _ _ _ he => Nat.add_right_cancel he
  have hs : X ⊆ A ∪ B ∪ leap n k d ∪ Z ∪ V := by
    intro i hi
    by_cases h1 : i+1 ∈ X
    · by_cases h2 : i+2 ∈ X
      · have hl := (ok i hi).2.1
        have hm := (ok (i+1) h1).2.1
        have hr := (ok (i+2) h2).2.1
        have hn := mem_range.mpr (ok i hi).1
        by_cases h3 : k ≤ pos (i+1) d - pos i d
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨hn,hl,hm,h3⟩)))
        by_cases h4 : k ≤ pos (i+2) d - pos (i+1) d
        · have hz : i+1 ∈ leap n k d :=
            mem_filter.mpr ⟨mem_range.mpr (ok _ h1).1,hm,hr,h4⟩
          exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i+1,hz,by simp⟩))
        exact mem_union_right _ (mem_filter.mpr ⟨hn,hl,hm,hr,by omega,by omega⟩)
      exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨hi,h2⟩))))
    exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨hi,h1⟩))))
  have h0 := card_sdiff_add_card_eq_card sub
  have h1 := card_union_le A B
  have h2 := card_union_le (A ∪ B) (leap n k d)
  have h3 := card_union_le (A ∪ B ∪ leap n k d) Z
  have h4 := (card_le_card hs).trans (card_union_le _ _)
  have hz : Z.card ≤ (leap n k d).card := card_image_le
  change 3*X.card ≤ 2*U.card + 2*(leap n k d).card + V.card
  omega


def W (n D : ℕ) := ((range n).filter fun i => gap i ≤ D ∧ gap (i+1) ≤ D).card
def U (n D : ℕ) := ((range n).filter fun i => gap i ≤ D ∧ D < gap (i+1)).card
def V (n D : ℕ) := ((range n).filter fun i => D < gap i ∧ D < gap (i+1)).card

lemma W_step (i D : ℕ) :
    W (i+1) D = W i D + if gap i ≤ D ∧ gap (i+1) ≤ D then 1 else 0 := by
  unfold W
  rw [range_add_one,filter_insert]
  split <;> simp_all

lemma U_step (i D : ℕ) :
    U (i+1) D = U i D + if gap i ≤ D ∧ D < gap (i+1) then 1 else 0 := by
  unfold U
  rw [range_add_one,filter_insert]
  split <;> simp_all

lemma V_step (i D : ℕ) :
    V (i+1) D = V i D + if D < gap i ∧ D < gap (i+1) then 1 else 0 := by
  unfold V
  rw [range_add_one,filter_insert]
  split <;> simp_all

lemma W_le (i n D : ℕ) (hi : i ≤ n) : W i D ≤ W n D :=
  card_le_card (filter_subset_filter _ (range_mono hi))

lemma balance (n D : ℕ) :
    W n D + U n D = lows n D ∧
    W n D + 2*U n D + V n D + (if gap n ≤ D then 1 else 0) =
      n + (if gap 0 ≤ D then 1 else 0) := by
  induction n with
  | zero => simp [W,U,V,lows]
  | succ n ih =>
    rw [W_step,U_step,V_step,lows_step]
    split_ifs at * <;> omega

lemma envelope (n D : ℕ) :
    4*W n D*V n D+6*W n D*U n D+3*(U n D)^2 ≤ (n+1)^2 := by
  have h : W n D + 2*U n D + V n D ≤ n+1 := by
    have := (balance n D).2
    split_ifs at this <;> omega
  have hh := Nat.pow_le_pow_left h 2
  rcases le_total (W n D) (V n D+U n D) with ht|ht
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le ht
    have hu := congrArg (fun x : ℕ => x^2) hz
    nlinarith only [hh,hu,congrArg (fun x : ℕ => W n D*x) hz,
      Nat.zero_le (U n D*V n D),Nat.zero_le (z^2)]
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le ht
    rw [hz] at hh ⊢
    nlinarith only [hh,Nat.zero_le (U n D*V n D),Nat.zero_le (z^2)]

def err (n b k d : ℕ) := copies n k d + 3*short n d b

theorem high_cost (n b k D d : ℕ) (hd : d ≤ n) (hk : 0 < k) :
    b*D*k*(3*(hits n d).card) ≤
      b*D*k*(2*W n D+6+err n b k d) + 2*n*b*D + 60*k*(n+3)^2 := by
  let G := (hits n d).filter fun z => fence z < D
  let B := ((hits n d) \ G).filter fun z => z.1+b ≤ z.2
  let X := G.image Prod.fst
  let F := (range (n+3)).filter fun i => gap i ≤ D ∧ gap (i+1) ≤ D
  have he : F.card ≤ W n D + 3 := by
    change W (n+3) D ≤ _
    rw [W_step,W_step,W_step]
    split_ifs <;> omega
  have hh := source_cover n k d X F (by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨hm,hf⟩ := mem_filter.mp hz
    obtain ⟨hl,hj,ha⟩ := hinfo hm
    have hp := pos_eq ha
    unfold fence at hf
    simp only [F,live,hp,mem_filter,mem_range, Nat.add_assoc]
    norm_num
    omega)
  have hx : X.card = G.card :=
    card_image_of_injOn ((source_inj n d).mono (show (↑G : Set Edge) ⊆ ↑(hits n d) from filter_subset _ _))
  have hb := sparse_fence B n d b D (by omega) (by
    intro z hz
    exact (mem_sdiff.mp (mem_filter.mp hz).1).1) (by
    intro z hz
    obtain ⟨ht,hk'⟩ := mem_filter.mp hz
    obtain ⟨hm,hg⟩ := mem_sdiff.mp ht
    exact ⟨hk',le_of_not_gt (fun hf => hg (mem_filter.mpr ⟨hm,hf⟩))⟩)
  have hsub : hits n d ⊆ G ∪ B ∪ ((hits n d).filter fun z => z.2 < z.1+b) := by
    intro z hz
    by_cases hg : z ∈ G
    · exact mem_union_left _ (mem_union_left _ hg)
    by_cases hl : z.1+b ≤ z.2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hz,hg⟩,hl⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hz,by omega⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hu := card_union_le G B
  have ht : 3*(hits n d).card ≤ 2*W n D+6+err n b k d+3*B.card+2*(leap n k d).card := by
    unfold err short
    omega
  nlinarith only [Nat.mul_le_mul_left (b*D*k) ht,Nat.mul_le_mul_left k hb,
    Nat.mul_le_mul_left (b*D) (leap_bound n k d hk)]

lemma low_response (i D : ℕ) (hi : gap i ≤ D) :
    gap (i+1) ≤ W i D + U i D + 2 := by
  rw [gap_rec,prior,(balance i D).1]
  have hc : (hits (i+1) (gap i)).card ≤ lows (i+1) D := by
    apply card_le_card_of_injOn (fun z => z.2-1)
    · intro z hz
      obtain ⟨hl,hj,he⟩ := hinfo hz
      have hm := monoA.monotone (show z.1 ≤ z.2-1 by omega)
      have hh : gap (z.2-1) ≤ D := by
        unfold gap
        rw [show z.2-1+1=z.2 by omega]
        omega
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),hh⟩
    · intro z hz w hw he
      have := (hinfo hz).1
      have := (hinfo hw).1
      apply target_inj _ _ hz hw
      dsimp at he
      omega
  rw [lows_step,if_pos hi] at hc
  omega


def bill (n b k D i : ℕ) := if gap i ≤ D then 0 else err n b k (gap i)

def stock (n D i : ℕ) := 4*W n D*V i D + 6*W n D*U i D + 3*(U i D)^2
def remainder (n b k D : ℕ) := 4*n*b*D + 120*k*(n+3)^2

lemma payment (n b k D i : ℕ) (hk : 0 < k) (hi : i < n) :
    b*D*k*(6*gap (i+1)+stock n D i) ≤
      b*D*k*(stock n D (i+1)+6*D+18+2*bill n b k D i) + remainder n b k D := by
  unfold stock
  rw [U_step,V_step]
  by_cases hq : gap (i+1) ≤ D
  · rw [if_neg (by omega),if_neg (by omega),add_zero,add_zero]
    exact (Nat.mul_le_mul_left _ (by omega : 6*gap (i+1) + stock n D i ≤
      stock n D i+6*D+18+2*bill n b k D i)).trans (Nat.le_add_right _ _)
  by_cases hp : gap i ≤ D
  · rw [if_neg (by omega),if_pos (by omega),add_zero]
    have hh := low_response i D hp
    have hu : 6*gap (i+1) + stock n D i ≤
        stock n D (i+1)+6*D+18+2*bill n b k D i := by
      unfold stock
      rw [U_step,V_step,if_neg (by omega),if_pos (by omega),add_zero]
      nlinarith only [hh,W_le i n D hi.le,Nat.zero_le D,Nat.zero_le (bill n b k D i)]
    unfold stock at hu
    rw [U_step,V_step,if_neg (by omega),if_pos (by omega),add_zero] at hu
    exact (Nat.mul_le_mul_left _ hu).trans (Nat.le_add_right _ _)
  rw [if_pos (by omega),if_neg (by omega),add_zero]
  unfold bill remainder
  rw [if_neg hp]
  have hc : gap (i+1) ≤ 1+(hits n (gap i)).card := by
    rw [gap_rec,prior]
    apply Nat.add_le_add_left
    apply card_le_card
    intro z hz
    simp only [hits,mem_filter,mem_product,mem_range] at *
    exact ⟨⟨by omega,by omega⟩,hz.2⟩
  have hh := high_cost n b k D (gap i) ((gap_size i).trans hi) hk
  nlinarith only [hh,Nat.mul_le_mul_left (b*D*k) hc,Nat.zero_le (b*D*k*D)]

lemma accumulate (n b k D m : ℕ) (hk : 0 < k) (hm : m ≤ n) :
    b*D*k*(6*a (m+1)) ≤ b*D*k*(stock n D m + 6 + m*(6*D+18) +
       2*∑ i ∈ range m, bill n b k D i) + m*remainder n b k D := by
  induction m with
  | zero => simp [stock,U,V,show a 1=1 from rfl]
  | succ m ih =>
    have ht := payment n b k D m hk hm
    have hh := ih (by omega)
    have he : a (m+1+1) = a (m+1)+gap (m+1) := by
      have hu : a (m+1) ≤ a (m+1+1) := monoA.monotone (by omega)
      unfold gap
      omega
    rw [he,sum_range_succ]
    nlinarith only [hh,ht]

lemma bill_total (n b k D S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    D*(∑ i ∈ range n, bill n b k D i) ≤
      (n+1+n+8*n*S)*((∑ d ∈ range (n+1), copies n k d)+3*(n*b)) := by
  let F := fun d => if d ≤ D then 0 else err n b k d
  let T := (range n).image gap
  have hp : ∀ d ∈ T, D*(freq n d*F d) ≤ (n+1+n+8*n*S)*err n b k d := by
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
  have sub : T ⊆ range (n+1) := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    have := gap_size i
    have := mem_range.mp hi
    exact mem_range.mpr (by omega)
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  unfold err
  rw [sum_add_distrib,← mul_sum]
  exact Nat.add_le_add (sum_le_sum_of_subset sub) (Nat.mul_le_mul_left _ (short_total n b T))

theorem main_bound (n b k D S : ℕ) (hk : 0 < k) (hs : 0 < S) (hn : n ≤ S^2) :
    b*D*k*(6*a (n+1)) ≤ b*D*k*((n+1)^2+6+n*(6*D+18)) +
      2*b*k*(n+1+n+8*n*S)*((∑ d ∈ range (n+1), copies n k d)+3*(n*b)) +
      n*(4*n*b*D+120*k*(n+3)^2) := by
  have hh := accumulate n b k D n hk le_rfl
  unfold stock remainder at hh
  nlinarith only [hh,Nat.mul_le_mul_left (b*D*k) (envelope n D),
    Nat.mul_le_mul_left (2*b*k) (bill_total n b k D S hs hn)]


theorem scale_bound (n t : ℕ) (ht : 0 < t) (hn : n ≤ t^12) :
    6*a (n+1) ≤ (n+1)^2 + 2130*t^23 := by
  have hs : n ≤ (t^6)^2 := by rw [← pow_mul]; exact hn
  have h := main_bound n (t^3) t (t^11) (t^6) ht (by positivity) hs
  have he := triple_energy n t (t^6) (by positivity) hs
  have ht' : ∀ i j : ℕ, i ≤ j → t^i ≤ t^j := fun _ _ hij => Nat.pow_le_pow_right ht hij
  have h1 : ∀ i : ℕ, 1 ≤ t^i := fun i => Nat.one_le_pow _ _ ht
  have ha : n+1+n+8*n*t^6 ≤ 11*t^18 := by
    have h2 := Nat.mul_le_mul_right (t^6) hn
    rw [← pow_add,show (12:ℕ)+6=18 by rfl] at h2
    nlinarith only [h2,hn,ht' 12 18 (by omega),h1 18]
  have hb : 2*(n+1+n+8*n*t^6)+(n+1) ≤ 24*t^18 := by
    nlinarith only [ha,hn,ht' 12 18 (by omega),h1 18]
  have hc : (∑ d ∈ range (n+1), copies n t d) ≤ 5*t^16 := by
    have h2 := Nat.mul_le_mul hn (Nat.mul_le_mul_right (t^2) hb)
    have h3 : (∑ d ∈ range (n+1), copies n t d)^2 ≤ (5*t^16)^2 := by
      nlinarith only [he,h2,Nat.zero_le (t^32)]
    by_contra! hu
    have := Nat.mul_self_lt_mul_self hu
    nlinarith only [h3,this]
  have hd : (∑ d ∈ range (n+1), copies n t d)+3*(n*t^3) ≤ 8*t^16 := by
    nlinarith only [hc,Nat.mul_le_mul_right (t^3) hn,ht' 15 16 (by omega)]
  have hu : 6+n*(6*t^11+18) ≤ 30*t^23 := by
    have hu1 : 6*t^11+18 ≤ 24*t^11 := by have := h1 11; omega
    nlinarith only [h1 23,Nat.mul_le_mul hn hu1]
  have hv : n+3 ≤ 4*t^12 := by have := h1 12; omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (2*t^3*t) ha) hd
  have hx := Nat.mul_le_mul hn (Nat.add_le_add
    (Nat.mul_le_mul_right (t^11) (Nat.mul_le_mul_right (t^3) (Nat.mul_le_mul_left 4 hn)))
    (Nat.mul_le_mul_left (120*t) (Nat.pow_le_pow_left hv 2)))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t^3*t^11*t by positivity)
  nlinarith only [h,hm,hx,Nat.mul_le_mul_left (t^3*t^11*t) hu,ht' 37 38 (by omega)]


theorem one_sixth (n : ℕ) :
    (a n : ℝ) ≤ (1/6:ℝ)*(n:ℝ)^2 + 2977955840*(n:ℝ)^(23/12:ℝ) := by
  cases n with
  | zero => rw [show a 0 = 0 from rfl,Nat.cast_zero]; positivity
  | succ n =>
    let x : ℝ := (↑(n+1 : ℕ) : ℝ)
    let u := x^(1/12:ℝ)
    let t := ⌈u⌉₊
    have hx : 1 ≤ x := by unfold x; simp
    have hx0 : 0 ≤ x := by linarith
    have hu : 1 ≤ u := Real.one_le_rpow hx (by norm_num)
    have ht : u ≤ (t:ℝ) := Nat.le_ceil _
    have hp : 0 < t := by
      have : (0:ℝ) < t := by linarith
      exact_mod_cast this
    have he : u^12 = x := by
      unfold u
      rw [← Real.rpow_mul_natCast hx0]
      norm_num
    have hn : n ≤ t^12 := by
      have h : x ≤ (t:ℝ)^12 := he ▸ (pow_le_pow_left₀ (by linarith : 0 ≤ u) ht 12)
      have h' : n+1 ≤ t^12 := by unfold x at h; exact_mod_cast h
      omega
    have ha : (6:ℝ)*a (n+1) ≤ x^2+2130*(t:ℝ)^23 := by
      unfold x
      exact_mod_cast scale_bound n t hp hn
    have hb : (t:ℝ) ≤ 2*u := by
      have h : (t:ℝ) < u+1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hl := pow_le_pow_left₀ (Nat.cast_nonneg t : (0:ℝ) ≤ t) hb 23
    rw [mul_pow] at hl
    have hz : u^23 = x^(23/12:ℝ) := by
      unfold u
      rw [← Real.rpow_mul_natCast hx0]
      norm_num
    change (a (n+1) : ℝ) ≤ (1/6:ℝ)*x^2 + 2977955840*x^(23/12:ℝ)
    rw [← hz]
    linarith


lemma aligned {n d : ℕ} {z : Edge} (hz : z ∈ hits n d)
    (hs : z.1+1 ∈ src n d) (ht : z.2+1 ∈ dst n d) :
    gap z.1 = gap z.2 ∧ z.1+2 ∉ src n d := by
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
  refine ⟨heq,?_⟩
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


lemma small_inside {n D d j : ℕ} {z : Edge} (hd : d ≤ D) (hz : z ∈ hits n d)
    (hl : z.1 ≤ j) (hr : j < z.2) : j ∈ (range n).filter fun i => gap i ≤ D := by
  obtain ⟨_,hu,he⟩ := hinfo hz
  have := monoA.monotone hl
  have := monoA.monotone (show j+1 ≤ z.2 from hr)
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),by unfold gap; omega⟩

lemma through_next {n D d : ℕ} {z : Edge} (hd : d ≤ D) (hz : z ∈ hits n d)
    (ha : z.1+1 ∈ src n d) :
    ∀ j, z.1+1 ≤ j → j ≤ z.2 → j ∈ (range n).filter fun i => gap i ≤ D := by
  obtain ⟨w,hw,hf⟩ := mem_image.mp ha
  have he := (hinfo hz).2.2
  have hu := (hinfo hw).2.2
  have ht : z.2 < w.2 := by
    apply monoA.lt_iff_lt.mp
    rw [he,hu,hf]
    exact Nat.add_lt_add_right (monoA (by omega)) _
  intro j hl hr
  exact small_inside hd hw (by omega) (by omega)

theorem low_shift (n D d : ℕ) (hd : d ≤ D) :
    4*(hits n d).card ≤ 3*lows n D + U n D + 2 := by
  let L := (range n).filter fun i => gap i ≤ D
  let R := L.image (fun j => j+1)
  let X := src n d
  let Y := dst n d
  let A := (hits n d).filter fun z => z.1+1 ∈ X
  let B := A.filter fun z => z.2+1 ∈ Y
  let Q := B.filter fun z => z.1+1 = z.2
  let P := (range n).filter fun i => gap i ≤ D ∧ D < gap (i+1)
  have hx : X ⊆ L := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact small_inside hd hz le_rfl (hinfo hz).1
  have hy : Y ⊆ R := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    have := (hinfo hz).1
    exact mem_image.mpr ⟨z.2-1,small_inside hd hz (by omega) (by omega),by omega⟩
  have hf : ((hits n d) \ A).card ≤ (L \ X).card + P.card + 1 := by
    have hh : ((hits n d) \ A).card ≤ ((L \ X) ∪ P.image (fun j => j+1) ∪ {n}).card := by
      apply card_le_card_of_injOn (fun z => z.1+1)
      · intro z hz
        obtain ⟨hm,he⟩ := mem_sdiff.mp hz
        obtain ⟨hl,hu,_⟩ := hinfo hm
        by_cases h : z.1+1 = n
        · exact mem_union_right _ (mem_singleton.mpr h)
        apply mem_union_left
        by_cases ht : gap (z.1+1) ≤ D
        · exact mem_union_left _ (mem_sdiff.mpr
            ⟨mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),ht⟩,fun e => he (mem_filter.mpr ⟨hm,e⟩)⟩)
        have hs := (mem_filter.mp (small_inside hd hm le_rfl hl)).2
        exact mem_union_right _ (mem_image.mpr ⟨z.1,mem_filter.mpr
          ⟨mem_range.mpr (by omega),hs,by omega⟩,rfl⟩)
      · intro z hz w hw e
        exact source_inj n d (mem_sdiff.mp hz).1 (mem_sdiff.mp hw).1 (Nat.add_right_cancel e)
    refine hh.trans ((card_union_le _ _).trans ?_)
    rw [card_singleton]
    exact Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _
  have hg : (A \ B).card ≤ (R \ Y).card := by
    apply card_le_card_of_injOn (fun z => z.2+1)
    · intro z hz
      obtain ⟨hh,he⟩ := mem_sdiff.mp hz
      obtain ⟨hm,hu⟩ := mem_filter.mp hh
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨z.2,through_next hd hm hu _ (hinfo hm).1 le_rfl,rfl⟩,
        fun h => he (mem_filter.mpr ⟨hh,h⟩)⟩
    · intro z hz w hw h
      exact target_inj n d (mem_filter.mp (mem_sdiff.mp hz).1).1
        (mem_filter.mp (mem_sdiff.mp hw).1).1 (Nat.add_right_cancel h)
  have hj : (B \ Q).card ≤ (L \ X).card := by
    apply card_le_card_of_injOn (fun z => z.1+2)
    · intro z hz
      obtain ⟨hh,he⟩ := mem_sdiff.mp hz
      obtain ⟨ha,ht⟩ := mem_filter.mp hh
      obtain ⟨hm,hu⟩ := mem_filter.mp ha
      have hv : z.1+1 ≠ z.2 := fun h => he (mem_filter.mpr ⟨hh,h⟩)
      have := (hinfo hm).1
      exact mem_sdiff.mpr ⟨through_next hd hm hu _ (by dsimp; omega) (by dsimp; omega),
        (aligned hm hu ht).2⟩
    · intro z hz w hw h
      exact source_inj n d (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hz).1).1).1
        (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hw).1).1).1 (Nat.add_right_cancel h)
  have hq : Q.card ≤ 1 := by
    have key : ∀ z ∈ Q, gap z.1 = d ∧ gap (z.1+1) = d := by
      intro z hz
      obtain ⟨hh,he⟩ := mem_filter.mp hz
      obtain ⟨ha,ht⟩ := mem_filter.mp hh
      obtain ⟨hm,hu⟩ := mem_filter.mp ha
      have hs := (aligned hm hu ht).1
      have hv := (hinfo hm).2.2
      rw [← he] at hv hs
      have hh' : gap z.1 = d := by unfold gap; omega
      exact ⟨hh',hs.symm.trans hh'⟩
    apply card_le_one.mpr
    intro z hz w hw
    have ez := key z hz
    have ew := key w hw
    have e : z.1 = w.1 := adjacent_unique (Prod.ext (ez.1.trans ew.1.symm) (ez.2.trans ew.2.symm))
    exact Prod.ext e (by rw [← (mem_filter.mp hz).2,← (mem_filter.mp hw).2,e])
  have h1 := card_sdiff_add_card_eq_card hx
  have h2 := card_sdiff_add_card_eq_card hy
  have h3 := card_sdiff_add_card_eq_card (show A ⊆ hits n d from filter_subset _ _)
  have h4 := card_sdiff_add_card_eq_card (show B ⊆ A from filter_subset _ _)
  have h5 := card_sdiff_add_card_eq_card (show Q ⊆ B from filter_subset _ _)
  have h6 : X.card = (hits n d).card := card_image_of_injOn (source_inj n d)
  have h7 : Y.card = (hits n d).card := card_image_of_injOn (target_inj n d)
  have h8 : R.card ≤ L.card := card_image_le
  change 4*(hits n d).card ≤ 3*L.card + P.card + 2
  omega


def launch (D i : ℕ) := if gap i ≤ D ∧ D < gap (i+1) then gap (i+1) else 0
def excess (n D i : ℕ) :=
  if D < gap i ∧ D < gap (i+1) then 3*gap (i+1) - 2*W n D else 0

lemma launch_step (i n D : ℕ) (hi : i < n) :
    4*launch D i + (3*W n D+10)*U i D + 2*(U i D)^2 ≤
      (3*W n D+10)*U (i+1) D + 2*(U (i+1) D)^2 := by
  unfold launch
  rw [U_step]
  split
  · rename_i h
    have hh := low_shift (i+1) D (gap i) h.1
    rw [lows_step,if_pos h.1,U_step,if_pos h,← (balance i D).1] at hh
    rw [gap_rec,prior]
    nlinarith only [hh,W_le i n D hi.le]
  · simp

theorem launch_total (n D : ℕ) :
    4*(∑ i ∈ range n, launch D i) ≤ (3*W n D+10)*U n D + 2*(U n D)^2 := by
  suffices h : ∀ m ≤ n, 4*(∑ i ∈ range m, launch D i) ≤
      (3*W n D+10)*U m D + 2*(U m D)^2 from h n le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have := ih (by omega)
    have := launch_step m n D hm
    omega

theorem excess_total (n b k D S : ℕ) (hk : 0 < k) (hs : 0 < S) (hn : n ≤ S^2) :
    b*D*k*(∑ i ∈ range n, excess n D i) ≤
      9*n*b*D*k + b*k*(n+1+n+8*n*S)*((∑ d ∈ range (n+1), copies n k d)+3*(n*b)) +
      n*(2*n*b*D+60*k*(n+3)^2) := by
  have hh : ∀ i ∈ range n, b*D*k*excess n D i ≤
      b*D*k*(9+bill n b k D i)+(2*n*b*D+60*k*(n+3)^2) := by
    intro i hi
    have ht := mem_range.mp hi
    unfold excess
    split
    · rename_i h
      have hc : gap (i+1) ≤ 1+(hits n (gap i)).card := by
        rw [gap_rec,prior]
        apply Nat.add_le_add_left
        apply card_le_card
        intro z hz
        simp only [hits,mem_filter,mem_product,mem_range] at *
        exact ⟨⟨by omega,by omega⟩,hz.2⟩
      have hu := high_cost n b k D (gap i) ((gap_size i).trans ht) hk
      unfold bill
      rw [if_neg (by omega)]
      by_cases hp : 2*W n D ≤ 3*gap (i+1)
      · have he := Nat.sub_add_cancel hp
        nlinarith only [hu,Nat.mul_le_mul_left (b*D*k) hc,
          congrArg (fun x : ℕ => b*D*k*x) he]
      rw [Nat.sub_eq_zero_of_le (by omega)]
      simp
    · simp
  have hu := sum_le_sum hh
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,sum_const,
    card_range,smul_eq_mul,smul_eq_mul] at hu
  nlinarith only [hu,Nat.mul_le_mul_left (b*k) (bill_total n b k D S hs hn)]


-- Scalar last step of the separate asymptotic argument in Triple.md.
theorem optimize (w u v : ℝ) (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : w+2*u+v=1) :
    11/18*w*v + 31/36*w*u + u^2/2 + 4/243*w^2 ≤ 363/2312 := by
  have h0 : 11/18*w*(1-w)+4/243*w^2 ≤ 363/2312 := by
    nlinarith only [sq_nonneg (289*w-297/2)]
  have h1 : 31/36*w*((1-w)/2)+((1-w)/2)^2/2+4/243*w^2 ≤ 2755/17984 := by
    nlinarith only [sq_nonneg (1124*w-351)]
  by_cases h : w=1
  · subst w
    have : u=0 := by linarith
    have : v=0 := by linarith
    subst u
    subst v
    norm_num
  have hp : 0 < 1-w := by by_contra! hh; apply h; linarith
  apply le_of_mul_le_mul_left _ hp
  have h2 : 31/36*w*((1-w)/2)+((1-w)/2)^2/2+4/243*w^2 ≤ 363/2312 := by linarith
  have heq : v=1-w-2*u := by linarith
  rw [heq] at hv ⊢
  nlinarith only [mul_le_mul_of_nonneg_left h0 hv,
    mul_le_mul_of_nonneg_left h2 hu,mul_nonneg (mul_nonneg hu hv) hp.le]


#print axioms neighboring_pairs
#print axioms triple_energy
#print axioms source_cover
#print axioms high_cost
#print axioms envelope
#print axioms main_bound
#print axioms scale_bound
#print axioms one_sixth
#print axioms low_shift
#print axioms launch_total
#print axioms excess_total
#print axioms optimize
end
end OMA.S_oeis_a399492
