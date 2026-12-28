import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-
Three-gap returns and the corners theorem for OEIS A399492. Partial results.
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

lemma row_order (i j : ℕ) (eq : gap i = gap j) :
    (i < j ↔ gap (i+1) < gap (j+1)) := by
  refine ⟨fun h => row i j h eq,fun h => ?_⟩
  rcases lt_trichotomy i j with h' | h' | h'
  · exact h'
  · subst j; omega
  · exact absurd (row j i h' eq.symm) (not_lt.mpr h.le)

def tripleSum (i : ℕ) := gap i + gap (i+1) + gap (i+2)
def xy (i : ℕ) := (gap i, gap (i+1))

/-- A common increasing return rule suffices, including the identity rule. -/
theorem no_corner (I : Finset ℕ) (p : ℕ)
    (sums : ∀ i ∈ I, tripleSum i = p)
    (ret : ∀ i ∈ I, ∀ j ∈ I, gap i < gap j → gap (i+3) < gap (j+3)) :
    IsCornerFree (I.image xy : Set (ℕ × ℕ)) := by
  intro x y u v h
  obtain ⟨ha,hb,hc,he⟩ := h
  obtain ⟨a,ha,ea⟩ := mem_image.mp ha
  obtain ⟨b,hb,eb⟩ := mem_image.mp hb
  obtain ⟨c,hc,ec⟩ := mem_image.mp hc
  simp only [xy,Prod.mk.injEq] at ea eb ec
  have sa := sums a ha
  have sb := sums b hb
  have sc := sums c hc
  unfold tripleSum at sa sb sc
  have hab := row_order a b (by omega)
  have hac := row_order (a+1) (c+1) (by omega)
  have hbc := row_order (b+2) (c+2) (by omega)
  have hba := row_order b a (by omega)
  have hca := row_order (c+1) (a+1) (by omega)
  have hcb := row_order (c+2) (b+2) (by omega)
  change a+1 < c+1 ↔ gap (a+2) < gap (c+2) at hac
  change c+1 < a+1 ↔ gap (c+2) < gap (a+2) at hca
  change b+2 < c+2 ↔ gap (b+3) < gap (c+3) at hbc
  change c+2 < b+2 ↔ gap (c+3) < gap (b+3) at hcb
  have := ret b hb c hc
  have h' := ret c hc b hb
  omega

theorem thin (I : Finset ℕ) (p : ℕ) (ε : ℝ) (he : 0 < ε)
    (hp : cornersTheoremBound (ε/9) ≤ p)
    (sums : ∀ i ∈ I, tripleSum i = p)
    (ret : ∀ i ∈ I, ∀ j ∈ I, gap i < gap j → gap (i+3) < gap (j+3)) :
    (I.card : ℝ) < ε * (p : ℝ)^2 := by
  have sub : I.image xy ⊆ range p ×ˢ range p := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hs := sums i hi
    have hg : 0 < gap (i+2) := Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self _))
    unfold tripleSum at hs
    simp only [xy,mem_product,mem_range]
    omega
  have hi : Set.InjOn xy ↑I := adjacent_unique.injOn
  rw [← card_image_of_injOn hi]
  exact lt_of_not_ge fun h => corners_theorem_nat he hp _ sub h (no_corner I p sums ret)


def blocks (n p : ℕ) := (range n).filter fun i => tripleSum i = p
def runs (n p : ℕ) := (blocks n p).filter fun i => tripleSum (i+1) = p

theorem thin_runs (n p : ℕ) (ε : ℝ) (he : 0 < ε)
    (hp : cornersTheoremBound (ε/9) ≤ p) :
    ((runs n p).card : ℝ) < ε * (p : ℝ)^2 := by
  have eq : ∀ i ∈ runs n p, gap (i+3) = gap i := by
    intro i hi
    obtain ⟨h,f⟩ := mem_filter.mp hi
    have g := (mem_filter.mp h).2
    change gap (i+1)+gap (i+2)+gap (i+3) = p at f
    unfold tripleSum at g
    omega
  apply thin _ p ε he hp
  · exact fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2
  · intro i hi j hj lt
    rwa [eq i hi,eq j hj]

theorem half_blocks (n p : ℕ) :
    2*(blocks n p).card ≤ n+1+(runs n p).card := by
  let X := blocks n p
  let Y := runs n p
  have hy : Y ⊆ X := filter_subset _ _
  have hx : X ⊆ range (n+1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (mem_filter.mp hi).1))
  have h : (X \ Y).card ≤ (range (n+1) \ X).card := by
    apply card_le_card_of_injOn (fun i => i+1)
    · intro i hi
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨mem_range.mpr (Nat.succ_lt_succ (mem_range.mp (mem_filter.mp ha).1)),
        fun hh => hb (mem_filter.mpr ⟨ha,(mem_filter.mp hh).2⟩)⟩
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  rw [card_sdiff_of_subset hy,card_sdiff_of_subset hx,card_range] at h
  have a := card_le_card hx
  rw [card_range] at a
  change 2*X.card ≤ n+1+Y.card
  omega

theorem short_return_bound (n p : ℕ) (ε : ℝ) (he : 0 < ε)
    (hp : cornersTheoremBound (ε/9) ≤ p) :
    2*((blocks n p).card : ℝ) < (n : ℝ)+1+ε * (p : ℝ)^2 := by
  have h : 2*((blocks n p).card : ℝ) ≤ (n : ℝ)+1+((runs n p).card : ℝ) := by
    exact_mod_cast half_blocks n p
  exact lt_of_le_of_lt h (by linarith [thin_runs n p ε he hp])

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


noncomputable def cutoff (m : ℕ) := cornersTheoremBound ((1 / (m : ℝ)^3) / 9)

lemma small_runs (n p m S : ℕ) (hm : 0 < m) (hp : p ≤ m*S) :
    m*(runs n p).card ≤ S^2 + m*(cutoff m)^2 := by
  by_cases hc : cutoff m ≤ p
  · have h := thin_runs n p (1/(m:ℝ)^3) (by positivity) hc
    rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity : 0 < (m:ℝ)^3)] at h
    have hh : (runs n p).card * m^3 < p^2 := by exact_mod_cast h
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_of_mul_le_mul_right _ (show 0 < m^2 by positivity)
    calc
      _ = (runs n p).card*m^3 := by ring
      _ ≤ (m*S)^2 := hh.le.trans (Nat.pow_le_pow_left hp _)
      _ = _ := by ring
  · have sub : (runs n p).image xy ⊆ range (cutoff m) ×ˢ range (cutoff m) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have hs := (mem_filter.mp (mem_filter.mp hi).1).2
      unfold tripleSum at hs
      simp only [xy,mem_product,mem_range]
      omega
    have hi : Set.InjOn xy ↑(runs n p) := adjacent_unique.injOn
    have h := card_le_card sub
    rw [card_image_of_injOn hi,card_product,card_range,← sq] at h
    exact (Nat.mul_le_mul_left m h).trans (Nat.le_add_left _ _)

lemma runs_total (n : ℕ) (A : Finset ℕ) :
    (∑ p ∈ A, (runs n p).card) ≤ n := by
  let T := (range n).filter fun i => tripleSum i ∈ A
  have hm : Set.MapsTo tripleSum ↑T ↑A := fun i hi => (mem_filter.mp hi).2
  have h : T.card ≤ n := (card_filter_le _ _).trans (card_range n).le
  rw [card_eq_sum_card_fiberwise hm] at h
  apply le_trans _ h
  apply sum_le_sum
  intro p hp
  apply card_le_card
  intro i hi
  obtain ⟨hi,_⟩ := mem_filter.mp hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,he.symm ▸ hp⟩,he⟩

def repeatLoad (n : ℕ) := ∑ i ∈ range n, (runs n (gap i)).card

theorem weighted (n m S : ℕ) (hm : 0 < m) (hs : 0 < S) (hn : n ≤ S^2) :
    m*repeatLoad n ≤ n*(S^2+m*(cutoff m)^2) + 11*(n+1)*n := by
  let A := (range n).image gap
  let K := S^2+m*(cutoff m)^2
  have point : ∀ p ∈ A, m*(freq n p*(runs n p).card) ≤
      freq n p*K + 11*(n+1)*(runs n p).card := by
    intro p _
    by_cases hp : p ≤ m*S
    · rw [← mul_assoc,mul_comm m, mul_assoc]
      exact (Nat.mul_le_mul_left _ (small_runs n p m S hm hp)).trans (Nat.le_add_right _ _)
    · have h : m*freq n p ≤ 11*(n+1) := by
        apply le_of_mul_le_mul_right _ hs
        calc
          _ = m*S*freq n p := by ring
          _ ≤ p*freq n p := Nat.mul_le_mul_right _ (by omega)
          _ ≤ _ := (single_budget n p S hs hn).trans (by nlinarith)
      rw [← mul_assoc]
      exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_left _ _)
  have hf : (∑ p ∈ A, freq n p) = n := by
    simpa [A] using (regroup n (fun _ => 1)).symm
  have h := sum_le_sum point
  rw [← mul_sum,sum_add_distrib,← sum_mul,← mul_sum,hf] at h
  unfold repeatLoad
  rw [regroup n (fun p => (runs n p).card)]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (runs_total n A)) _)

def lows (i D : ℕ) := ((range i).filter fun j => gap j ≤ D).card
def short (i d k : ℕ) := ((hits i d).filter fun z => z.2 < z.1+k).card

lemma lows_step (i D : ℕ) : lows (i+1) D = lows i D + if gap i ≤ D then 1 else 0 := by
  unfold lows
  rw [range_add_one,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · simp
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

theorem low_blocks (n p D : ℕ) (hp : p ≤ D) :
    2*(blocks n p).card ≤ W (n+1) D + (runs n p).card := by
  let X := blocks n p
  let Y := runs n p
  let Z := (range (n+1)).filter fun i => gap i ≤ D ∧ gap (i+1) ≤ D
  have hy : Y ⊆ X := filter_subset _ _
  have both : ∀ i ∈ X, i ∈ Z ∧ i+1 ∈ Z := by
    intro i hi
    obtain ⟨hf,hs⟩ := mem_filter.mp hi
    have := mem_range.mp hf
    unfold tripleSum at hs
    simp only [Z,mem_filter,mem_range]
    change (_ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ gap (i+2) ≤ D)
    omega
  have hx : X ⊆ Z := fun i hi => (both i hi).1
  have h : (X \ Y).card ≤ (Z \ X).card := by
    apply card_le_card_of_injOn (fun i => i+1)
    · intro i hi
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨(both i ha).2,fun hh => hb (mem_filter.mpr ⟨ha,(mem_filter.mp hh).2⟩)⟩
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  rw [card_sdiff_of_subset hy,card_sdiff_of_subset hx] at h
  have a := card_le_card hx
  change 2*X.card ≤ Z.card+Y.card
  omega

def actual (i : ℕ) := ((hits (i+1) (gap i)).filter fun z => z.2 = z.1+3).card
def load3 (n : ℕ) := ∑ i ∈ range n, actual i

lemma actual_le (n i : ℕ) (hi : i < n) :
    actual i ≤ gap (i+1) ∧ actual i ≤ (blocks n (gap i)).card := by
  constructor
  · rw [gap_rec,prior]
    exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
  unfold actual
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨hh,he⟩ := mem_filter.mp hz
    obtain ⟨hl,hu,ha⟩ := hinfo hh
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega),?_⟩
    rw [he] at ha
    have h1 : a z.1 < a (z.1+1) := monoA (by omega)
    have h2 : a (z.1+1) < a (z.1+2) := monoA (by omega)
    have h3 : a (z.1+2) < a (z.1+3) := monoA (by omega)
    change a (z.1+1) - a z.1 + (a (z.1+2) - a (z.1+1)) +
      (a (z.1+3) - a (z.1+2)) = gap i
    omega
  · intro z hz w hw e
    have ez := (mem_filter.mp hz).2
    have ew := (mem_filter.mp hw).2
    exact Prod.ext e (by omega)

lemma all_blocks (n : ℕ) (A : Finset ℕ) :
    (∑ p ∈ A, (blocks n p).card) ≤ n := by
  let T := (range n).filter fun i => tripleSum i ∈ A
  have hm : Set.MapsTo tripleSum ↑T ↑A := fun i hi => (mem_filter.mp hi).2
  have h : T.card ≤ n := (card_filter_le _ _).trans (card_range n).le
  rw [card_eq_sum_card_fiberwise hm] at h
  apply le_trans _ h
  apply sum_le_sum
  intro p hp
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,he.symm ▸ hp⟩,he⟩

def highTax (n D p : ℕ) := if D < p then (blocks n p).card else 0

lemma heavy_inputs (n m S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    m*(∑ i ∈ range n, highTax n (m*S) (gap i)) ≤ 11*(n+1)*n := by
  let A := (range n).image gap
  rw [regroup n (highTax n (m*S)),mul_sum]
  apply le_trans _ (Nat.mul_le_mul_left (11*(n+1)) (all_blocks n A))
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  unfold highTax
  split
  · rename_i hp
    have h : m*freq n p ≤ 11*(n+1) := by
      apply le_of_mul_le_mul_right _ hs
      calc
        _ = m*S*freq n p := by ring
        _ ≤ p*freq n p := Nat.mul_le_mul_right _ hp.le
        _ ≤ _ := (single_budget n p S hs hn).trans (by nlinarith)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ h
  · simp

theorem load_bound (n m S : ℕ) (hm : 0 < m) (hs : 0 < S) (hn : n ≤ S^2) :
    16*m*load3 n ≤ m*(n+2)^2 + 16*m*n*(m*S) +
      8*n*(S^2+m*(cutoff m)^2) + 176*(n+1)*n := by
  let D := m*S
  let F := fun i => if gap i ≤ D ∧ D < gap (i+1) then 1 else 0
  let L := W (n+1) D
  let K := S^2+m*(cutoff m)^2
  have point : ∀ i ∈ range n, 2*m*actual i ≤
      m*L*F i + 2*m*D + K + 2*m*highTax n D (gap i) := by
    intro i hi
    obtain ⟨a,b⟩ := actual_le n i (mem_range.mp hi)
    by_cases hp : gap i ≤ D
    · by_cases hq : D < gap (i+1)
      · have h : 2*actual i ≤ L + (runs n (gap i)).card :=
          (Nat.mul_le_mul_left _ b).trans (low_blocks n _ D hp)
        have hh : m*(runs n (gap i)).card ≤ K := small_runs n _ m S hm hp
        unfold F
        rw [if_pos ⟨hp,hq⟩,mul_one]
        nlinarith [Nat.mul_le_mul_left m h]
      · exact le_trans (Nat.mul_le_mul_left (2*m) (a.trans (le_of_not_gt hq))) (by omega)
    · unfold highTax
      rw [if_pos (by omega : D < gap i)]
      exact le_trans (Nat.mul_le_mul_left (2*m) b) (by omega)
  have h := sum_le_sum point
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul] at h
  have hf : (∑ i ∈ range n, F i) = U n D := by
    unfold F U
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [hf] at h
  have hx : L+2*U n D ≤ n+2 := by
    have := (balance (n+1) D).2
    rw [U_step] at this
    unfold L
    split_ifs at * <;> omega
  have he : 8*L*U n D ≤ (n+2)^2 := by
    nlinarith [Nat.pow_le_pow_left hx 2, sq_nonneg ((L:ℤ)-2*(U n D:ℤ))]
  have ht : m*(∑ i ∈ range n, highTax n D (gap i)) ≤ 11*(n+1)*n := heavy_inputs n m S hs hn
  change 16*m*(∑ i ∈ range n, actual i) ≤ m*(n+2)^2 + 16*m*n*D + 8*n*K + 176*(n+1)*n
  linarith only [h, Nat.mul_le_mul_left m he, ht]


def startBound (m K : ℕ) := (2*m^2+1)^2 + m*K^2

theorem eventual (n m : ℕ) (hm : 0 < m) (h : startBound m (cutoff m) ≤ n) :
    16*m*load3 n ≤ (m+416)*n^2 ∧ m*repeatLoad n ≤ 27*n^2 := by
  let S := Nat.sqrt n + 1
  have hs : 0 < S := by unfold S; omega
  have hn : n ≤ S^2 := by rw [sq]; exact (Nat.lt_succ_sqrt n).le
  have hr : Nat.sqrt n ^ 2 ≤ n := by rw [sq]; exact Nat.le_sqrt.mp le_rfl
  unfold startBound at h
  have hl : 2*m^2+1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rw [← sq]; omega)
  have hx : m^2*S ≤ n := by
    apply le_trans _ hr
    unfold S
    nlinarith [Nat.mul_le_mul_right (Nat.sqrt n) hl]
  have ha : 0 < n := by nlinarith
  have hb : S^2 ≤ 4*n := by
    unfold S
    nlinarith [Nat.mul_le_mul_left (Nat.sqrt n) (show 1 ≤ Nat.sqrt n by omega)]
  have hc : m ≤ n := by nlinarith
  have hd : S^2 + m*(cutoff m)^2 ≤ 5*n := by omega
  have he : m*(n+2)^2 ≤ m*n^2+8*n^2 := by
    nlinarith [Nat.mul_le_mul_right n hc]
  have hf := Nat.mul_le_mul_right (n^2) hx
  have hg := Nat.mul_le_mul_left n hd
  constructor
  · apply le_trans (load_bound n m S hm hs hn)
    nlinarith
  · apply le_trans (weighted n m S hm hs hn)
    nlinarith

theorem sixteenth (b : ℕ) (hb : 0 < b) :
    ∃ N, ∀ n ≥ N, 16*b*load3 n ≤ (b+1)*n^2 ∧ b*repeatLoad n ≤ n^2 := by
  refine ⟨startBound (416*b) (cutoff (416*b)), fun n hn => ?_⟩
  obtain ⟨h1,h2⟩ := eventual n (416*b) (by omega) hn
  constructor <;> nlinarith


def long3 (n p : ℕ) := (hits n p).filter fun z => z.1+3 ≤ z.2

lemma triple_eq (i : ℕ) : a (i+3) = a i + tripleSum i := by
  have h1 : a i < a (i+1) := monoA (by omega)
  have h2 : a (i+1) < a (i+2) := monoA (by omega)
  have h3 : a (i+2) < a (i+3) := monoA (by omega)
  change a (i+3) = a i + (a (i+1)-a i + (a (i+2)-a (i+1)) + (a (i+3)-a (i+2)))
  omega

/-- Shift the start of every long hit one place right. A collision with
a three-gap start forces both hits to have length exactly three. -/
theorem long_plus_three (n p D : ℕ) (hp : p ≤ D) :
    (long3 n p).card + (blocks n p).card ≤ W n D + (runs n p).card := by
  let Z := (range n).filter fun i => gap i ≤ D ∧ gap (i+1) ≤ D
  let T := long3 n p
  let A := T.filter fun z => z.1+1 ∈ blocks n p
  have sub : blocks n p ⊆ Z := by
    intro i hi
    obtain ⟨ht,hs⟩ := mem_filter.mp hi
    unfold tripleSum at hs
    exact mem_filter.mpr ⟨ht,by omega,by omega⟩
  have ca : A.card ≤ (runs n p).card := by
    apply card_le_card_of_injOn (Prod.fst : Edge → ℕ)
    · intro z hz
      obtain ⟨ht,hb⟩ := mem_filter.mp hz
      obtain ⟨hm,hl⟩ := mem_filter.mp ht
      obtain ⟨_,hu,he⟩ := hinfo hm
      have hx := (mem_filter.mp hb).2
      have hr := triple_eq (z.1+1)
      rw [hx] at hr
      have h1 : a z.1 < a (z.1+1) := monoA (by omega)
      have h2 : z.2 < z.1+1+3 := monoA.lt_iff_lt.mp (by omega)
      have h3 : z.2 = z.1+3 := by omega
      rw [h3,triple_eq] at he
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,hx⟩
    · intro z hz w hw e
      exact source_inj n p (mem_filter.mp (mem_filter.mp hz).1).1
        (mem_filter.mp (mem_filter.mp hw).1).1 e
  have cb : (T \ A).card ≤ (Z \ blocks n p).card := by
    apply card_le_card_of_injOn (fun z : Edge => z.1+1)
    · intro z hz
      obtain ⟨ht,ha⟩ := mem_sdiff.mp hz
      obtain ⟨hm,hl⟩ := mem_filter.mp ht
      obtain ⟨_,hu,he⟩ := hinfo hm
      have hx := monoA.monotone hl
      rw [triple_eq] at hx
      unfold tripleSum at hx
      change z.1+1 ∈ Z \ blocks n p
      apply mem_sdiff.mpr
      exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,
        show gap (z.1+2) ≤ D by omega⟩, fun h => ha (mem_filter.mpr ⟨ht,h⟩)⟩
    · intro z hz w hw e
      exact source_inj n p (mem_filter.mp (mem_sdiff.mp hz).1).1
        (mem_filter.mp (mem_sdiff.mp hw).1).1 (Nat.add_right_cancel e)
  rw [card_sdiff_of_subset (show A ⊆ T from filter_subset _ _), card_sdiff_of_subset sub] at cb
  have := card_le_card sub
  change T.card + (blocks n p).card ≤ Z.card + (runs n p).card
  omega


/-- Short matches of widths at most D cost a launch or one of two
sets of at most D+1 possible labels. -/
lemma pay_short (n p D : ℕ) (hp : p ≤ D) :
    (hits n p).card ≤ (long3 n p).card + U n D + 2*(D+1) := by
  let X := (range n).filter fun i => gap i ≤ D ∧ D < gap (i+1)
  let Y := (range n).filter fun i => gap i = p ∧ gap (i+1) ≤ D
  let Z := (range n).filter fun i => span2 i = p
  have hy : Y.card ≤ D+1 := by
    apply le_trans _ (card_range (D+1)).le
    apply card_le_card_of_injOn (fun i => gap (i+1))
    · exact fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2.2)
    · intro i hi j hj e
      exact adjacent_unique (Prod.ext ((mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm) e)
  have hz : Z.card ≤ D+1 := by
    apply le_trans _ (card_range (D+1)).le
    apply card_le_card_of_injOn gap
    · intro i hi
      have h := (mem_filter.mp hi).2
      unfold span2 at h
      exact mem_range.mpr (by omega)
    · intro i hi j hj e
      have h := (mem_filter.mp hi).2
      have h' := (mem_filter.mp hj).2
      unfold span2 at h h'
      exact adjacent_unique (Prod.ext e (show gap (i+1) = gap (j+1) by omega))
  have hh : (hits n p \ long3 n p).card ≤ (X ∪ Y ∪ Z).card := by
    apply card_le_card_of_injOn (Prod.fst : Edge → ℕ)
    · intro z hz'
      obtain ⟨hm,he⟩ := mem_sdiff.mp hz'
      obtain ⟨hl,hu,ha⟩ := hinfo hm
      have h : ¬ z.1+3 ≤ z.2 := fun e => he (mem_filter.mpr ⟨hm,e⟩)
      have hi : z.1 ∈ range n := mem_range.mpr (by omega)
      by_cases e : z.2 = z.1+2
      · rw [e] at ha
        exact mem_union_right _ (mem_filter.mpr ⟨hi,by rw [span_eq]; omega⟩)
      have hg : gap z.1 = p := by
        rw [show z.2 = z.1+1 by omega] at ha
        unfold gap
        omega
      apply mem_union_left
      by_cases ht : gap (z.1+1) ≤ D
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,hg,ht⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,hg.le.trans hp,lt_of_not_ge ht⟩)
    · intro z hz' w hw e
      exact source_inj n p (mem_sdiff.mp hz').1 (mem_sdiff.mp hw).1 e
  rw [card_sdiff_of_subset (show long3 n p ⊆ hits n p from filter_subset _ _)] at hh
  have h1 := card_union_le X Y
  have h2 := card_union_le (X ∪ Y) Z
  change (hits n p).card ≤ (long3 n p).card + X.card + 2*(D+1)
  omega

theorem launch_bonus (n D i : ℕ) (hi : i < n) (hp : gap i ≤ D) :
    gap (i+1) + actual i ≤ W n D + U i D + 2*D + 4 + (runs n (gap i)).card := by
  have h1 := pay_short (i+1) (gap i) D hp
  have h2 := long_plus_three (i+1) (gap i) D hp
  have h3 := (actual_le (i+1) i (by omega)).2
  have h4 := W_le (i+1) n D hi
  have h5 : (runs (i+1) (gap i)).card ≤ (runs n (gap i)).card :=
    card_le_card (filter_subset_filter _ (filter_subset_filter _ (range_mono hi)))
  rw [gap_rec,prior]
  rw [U_step] at h1
  split_ifs at h1 <;> omega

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

def excess (n D i : ℕ) :=
  if D < gap i ∧ D < gap (i+1) then 3*gap (i+1) - 2*W n D else 0
def stock (n D i : ℕ) := 4*W n D*V i D + 6*W n D*U i D + 3*(U i D)^2
def charge3 (n D i : ℕ) := 12*D+24+6*(runs n (gap i)).card +
  6*highTax n D (gap i)+2*excess n D i

lemma joint_step (n D i : ℕ) (hi : i < n) :
    6*(gap (i+1)+actual i) + stock n D i ≤ stock n D (i+1) + charge3 n D i := by
  obtain ⟨h1,h2⟩ := actual_le n i hi
  unfold stock charge3
  rw [U_step,V_step]
  by_cases hq : gap (i+1) ≤ D
  · rw [if_neg (by omega),if_neg (by omega),add_zero,add_zero]
    omega
  by_cases hp : gap i ≤ D
  · rw [if_neg (by omega),if_pos (by omega),add_zero]
    have h := launch_bonus n D i hi hp
    nlinarith
  · rw [if_pos (by omega),if_neg (by omega),add_zero]
    unfold excess highTax
    rw [if_pos (by omega),if_pos (by omega)]
    have h : 3*gap (i+1) ≤ 2*W n D+(3*gap (i+1)-2*W n D) := by omega
    nlinarith

theorem joint (n D : ℕ) :
    6*(a (n+1)+load3 n) ≤ (n+1)^2 + 6 + n*(12*D+24) + 6*repeatLoad n +
      6*(∑ i ∈ range n, highTax n D (gap i)) + 2*(∑ i ∈ range n, excess n D i) := by
  have acc : ∀ m ≤ n, 6*(a (m+1)+load3 m) ≤ stock n D m + 6 + ∑ i ∈ range m, charge3 n D i := by
    intro m hm
    induction m with
    | zero => simp [show a 1 = 1 from rfl,load3]
    | succ i ih =>
      have h := ih (by omega)
      have hh := joint_step n D i hm
      have e : a (i+2) = a (i+1)+gap (i+1) := by
        have hlt : a (i+1) < a (i+2) := monoA (by omega)
        change a (i+2) = a (i+1)+(a (i+2)-a (i+1))
        omega
      have hl : load3 (i+1) = load3 i + actual i := sum_range_succ actual i
      rw [hl,sum_range_succ,show i+1+1 = i+2 from rfl,e]
      omega
  have h := acc n le_rfl
  have he : stock n D n ≤ (n+1)^2 := envelope n D
  simp only [charge3,sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul] at h
  unfold repeatLoad
  linarith only [h, he]

#print axioms no_corner
#print axioms thin
#print axioms thin_runs
#print axioms short_return_bound
#print axioms weighted
#print axioms low_blocks
#print axioms actual_le
#print axioms load_bound
#print axioms eventual
#print axioms sixteenth
#print axioms long_plus_three
#print axioms launch_bonus
#print axioms joint
end OMA.S_oeis_a399492
