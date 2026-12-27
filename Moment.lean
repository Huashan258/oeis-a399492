import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-
A weighted frequency moment for OEIS A399492. Partial results, not a proof of the conjecture.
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

lemma row_moment (n p S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    p * (freq n p)^2 ≤ 2*(n+1)*freq n p +
      36*S*(∑ i ∈ (range n).filter (fun i => gap i = p), prior i) := by
  let T := (range n).filter fun i => gap i = p
  let m := T.card
  let M := m*p / (18*S)
  let R := T.filter fun i => prior i ≤ M
  let F := fun d => 1 + (hits n d).card
  have sub : R.image prior ⊆ range (M+1) := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  have inj : Set.InjOn prior ↑R := (prior_inj n p).mono (filter_subset _ _)
  have near : R.card * p ≤ M + 1 + n + 8*M*S := by
    have h : ∀ i ∈ R, p ≤ F (prior i) := by
      intro i hi
      obtain ⟨hr,he⟩ := mem_filter.mp (mem_filter.mp hi).1
      rw [← he]
      exact prior_hit n i (mem_range.mp hr)
    have hh := sum_le_sum h
    rw [sum_const, ← sum_image inj] at hh
    exact hh.trans ((sum_le_sum_of_subset sub).trans (countBound n M S hs hn))
  have far : (T.filter fun i => ¬prior i ≤ M).card * (m*p) ≤ 18*S*(∑ i ∈ T, prior i) := by
    have h : ∀ i ∈ T.filter (fun i => ¬prior i ≤ M), m*p ≤ 18*S*prior i := by
      intro i hi
      have hi' : M < prior i := Nat.lt_of_not_ge (mem_filter.mp hi).2
      rw [mul_comm (18*S)]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 18*S) |>.mp hi').le
    have hh := sum_le_sum h
    rw [sum_const, ← mul_sum] at hh
    exact hh.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _)))
  have split : R.card + (T.filter fun i => ¬prior i ≤ M).card = m :=
    card_filter_add_card_filter_not (s := T) (fun i => prior i ≤ M)
  have div : M*(18*S) ≤ m*p := Nat.div_mul_le_self _ _
  have cut : 2*(R.card*p) ≤ 2*(n+1)+m*p := by
    nlinarith only [near, div, Nat.mul_le_mul_left M hs]
  change p*m^2 ≤ 2*(n+1)*m + 36*S*(∑ i ∈ T, prior i)
  nlinarith only [Nat.mul_le_mul_left m cut, far, congrArg (fun z => z*(m*p)) split]



def H (n : ℕ) := ∑ i ∈ range n, gap i * freq n (gap i)

lemma H_eq (n : ℕ) : H n = ∑ p ∈ (range n).image gap, p * (freq n p)^2 := by
  unfold H
  rw [regroup n (fun p => p * freq n p)]
  exact sum_congr rfl (fun p _ => by ring)

lemma total_gap (n : ℕ) : (∑ i ∈ range n, gap i) = a n := by
  have h : ∑ i ∈ range n, gap i = a n - a 0 := sum_range_tsub monoA.monotone _
  simpa only [show a 0 = 0 from rfl, Nat.sub_zero] using h

theorem weighted_frequency (n S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    H n ≤ 2*(n+1)*n + 36*S*a n := by
  have hm : ∀ i ∈ range n, gap i ∈ (range n).image gap :=
    fun i hi => mem_image_of_mem gap hi
  have hh := sum_le_sum (s := (range n).image gap) (fun p _ => row_moment n p S hs hn)
  rw [← H_eq, sum_add_distrib, ← mul_sum, ← mul_sum, sum_fiberwise_of_maps_to hm] at hh
  have hf : ∑ p ∈ (range n).image gap, freq n p = n := by
    simpa [freq] using (card_eq_sum_card_fiberwise (f := gap) (s := range n)
      (t := (range n).image gap) hm).symm
  have hp : ∑ i ∈ range n, prior i ≤ a n := by
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ']
      simp only [prior,total_gap, add_zero]
      exact monoA.monotone (by omega)
  rw [hf] at hh
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hp) _)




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

lemma volume (n S M : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    ∑ d ∈ range (M+1), budget n d ≤ (n+1)+9*S*M := by
  refine (countBound n M S hs hn).trans ?_
  nlinarith [Nat.mul_le_mul_left M hs]

lemma two_row (n p S : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) :
    (∑ i ∈ (range n).filter (fun i => gap i = p), gap (i+2)) ≤
      n+2 + 9*S*budget (n+1) p := by
  let T := (range n).filter fun i => gap i = p
  let u := fun i => gap (i+1)
  have inj : Set.InjOn u ↑T := by
    intro i hi j hj he
    exact adjacent_unique (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he)
  have sub : T.image u ⊆ range (budget (n+1) p + 1) := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    rw [← h2]
    exact mem_range.mpr (Nat.lt_succ_of_le (output_bound i _ ((mem_range.mp h1).trans (by omega))))
  have he : ∀ i ∈ T, gap (i+2) ≤ budget (n+1) (u i) := by
    intro i hi
    exact output_bound (i+1) (n+1) (Nat.succ_lt_succ (mem_range.mp (mem_filter.mp hi).1))
  have hh := sum_le_sum he
  rw [← sum_image inj] at hh
  exact hh.trans ((sum_le_sum_of_subset sub).trans (volume _ S _ hs hn))

theorem two_step (n S M : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) :
    (∑ i ∈ (range n).filter (fun i => gap i ≤ M), gap (i+2)) ≤
      (M+1)*(n+2) + 9*S*((n+2)+9*S*M) := by
  let T := (range n).filter fun i => gap i ≤ M
  have hm : ∀ i ∈ T, gap i ∈ range (M+1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  rw [← sum_fiberwise_of_maps_to hm (fun i => gap (i+2))]
  have hh : ∀ p ∈ range (M+1), (∑ i ∈ T.filter (fun i => gap i = p), gap (i+2)) ≤
      n+2 + 9*S*budget (n+1) p := by
    intro p _
    refine le_trans (sum_le_sum_of_subset ?_) (two_row n p S hs hn)
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have h := sum_le_sum hh
  rw [sum_add_distrib, sum_const, card_range, ← mul_sum] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (volume _ S _ hs hn)) _)



def witness (n i : ℕ) := min (freq n (gap i)) (max (gap i) (gap (i+2)))
def U (n : ℕ) := ∑ i ∈ range n, witness n i
def peak (i : ℕ) := gap (i+1) - max (gap i) (gap (i+2))
def B (n : ℕ) := ∑ i ∈ range n, peak i

lemma cut_witness (n S M : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) :
    M * U n ≤ H n + M * (n*M + ((M+1)*(n+2) + 9*S*((n+2)+9*S*M))) := by
  let T := (range n).filter fun i => gap i ≤ M
  let R := (range n).filter fun i => ¬gap i ≤ M
  have hsmall : (∑ i ∈ T, witness n i) ≤ n*M + ((M+1)*(n+2) + 9*S*((n+2)+9*S*M)) := by
    have h : ∀ i ∈ T, witness n i ≤ M + gap (i+2) := by
      intro i hi
      have := (mem_filter.mp hi).2
      unfold witness
      omega
    have hh := sum_le_sum h
    rw [sum_add_distrib, sum_const] at hh
    have hc : T.card ≤ n := by simpa using (card_le_card (show T ⊆ range n from filter_subset _ _))
    exact hh.trans (Nat.add_le_add (Nat.mul_le_mul_right M hc) (two_step n S M hs hn))
  have hlarge : M * (∑ i ∈ R, witness n i) ≤ H n := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset (show R ⊆ range n from filter_subset _ _))
    apply sum_le_sum
    intro i hi
    exact Nat.mul_le_mul (Nat.le_of_not_ge (mem_filter.mp hi).2) (min_le_left _ _)
  have he : (∑ i ∈ T, witness n i) + (∑ i ∈ R, witness n i) = U n :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← he, mul_add, add_comm]
  exact Nat.add_le_add hlarge (Nat.mul_le_mul_left _ hsmall)

lemma peak_charge (i n : ℕ) (hi : i < n) :
    freq (i+1) (gap i) ≤ peak i + witness n i := by
  have hf : freq (i+1) (gap i) ≤ freq n (gap i) := by
    apply card_le_card
    intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp h1) hi),h2⟩
  have hg : freq (i+1) (gap i) ≤ gap (i+1) := by
    change _ ≤ a (i+2) - a (i+1)
    rw [step]
    have := singleHits (i+1) (gap i)
    omega
  unfold peak witness
  omega

lemma ranks (n : ℕ) : 2 * (∑ i ∈ range n, freq (i+1) (gap i)) = E n + n := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
    rw [sum_range_succ, E_succ, mul_add, ih, freqSucc]
    simp only [↓reduceIte]
    omega

theorem peak_energy (n : ℕ) : E n + n ≤ 2*(B n + U n) := by
  have h := sum_le_sum (s := range n) (fun i hi => peak_charge i n (mem_range.mp hi))
  rw [sum_add_distrib] at h
  rw [← ranks]
  exact Nat.mul_le_mul_left _ h



theorem witness_bound (n S k : ℕ) (hn : 1 ≤ n) (hs : 0 < S) (hk : 0 < k)
    (hl : n+1 ≤ S^2) (hu : S^2 ≤ 4*n) :
    k * U n ≤ 36*a n + (4+358*k^2)*n*S := by
  have h := cut_witness n S (k*S) hs hl
  have ha := weighted_frequency n S hs (by omega)
  have h0 : 2*(n+1)*n ≤ S*(4*n*S) := by
    nlinarith only [Nat.mul_le_mul_left n hl, Nat.zero_le (n*S^2)]
  have h1 : (k*S+1)*(n+2) ≤ 2*(k*S)*(3*n) :=
    Nat.mul_le_mul (by have : 0 < k*S := Nat.mul_pos hk hs; omega) (by omega)
  have h2 : 9*S*(n+2) ≤ 27*k*n*S := by
    nlinarith only [Nat.mul_le_mul_left S hn, Nat.mul_le_mul_left (n*S) hk]
  have h3 : 9*S*(9*S*(k*S)) ≤ 324*k*n*S := by
    nlinarith only [Nat.mul_le_mul_left (k*S) hu]
  have hh : n*(k*S)+((k*S+1)*(n+2)+9*S*((n+2)+9*S*(k*S))) ≤ 358*k*n*S := by
    nlinarith only [h1,h2,h3]
  apply Nat.le_of_mul_le_mul_left _ hs
  nlinarith only [h,ha,h0,Nat.mul_le_mul_left (k*S) hh]

def PeakTest : Prop := ∃ C K : ℕ, ∀ n : ℕ,
  a n + 2*C*B n ≤ C*E n + K*n*(n.sqrt+1)

def factor (C K : ℕ) := 2*C*(4+358*(72*C+1)^2)+(72*C+1)*K

lemma from_peak (C K n S : ℕ) (hn : 1 ≤ n) (hs : 0 < S)
    (hl : n+1 ≤ S^2) (hu : S^2 ≤ 4*n)
    (ht : a n + 2*C*B n ≤ C*E n + K*n*S) :
    a n ≤ factor C K*n*S := by
  have h : a n ≤ 2*C*U n + K*n*S := by
    nlinarith only [ht,Nat.mul_le_mul_left C (peak_energy n), Nat.zero_le (C*n)]
  have hw := witness_bound n S (72*C+1) hn hs (by omega) hl hu
  unfold factor
  nlinarith only [Nat.mul_le_mul_left (72*C+1) h,Nat.mul_le_mul_left (2*C) hw]

open Filter
open scoped Asymptotics



theorem peak_reduction (test : PeakTest) :
    (fun n : ℕ => (a n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  apply Asymptotics.isBigO_iff.mpr
  obtain ⟨C,K,hK⟩ := test
  refine ⟨2 * ((factor C K : ℝ)), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hs : n+1 ≤ (n.sqrt+1)^2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt n
  have hu : (n.sqrt+1)^2 ≤ 4*n := by
    have hq := Nat.sqrt_le n
    have ht : n.sqrt ≤ n := Nat.sqrt_le_self n
    nlinarith
  have hc := from_peak C K n (n.sqrt+1) hn (by omega) hs hu (hK n)
  have hc' : (a n : ℝ) ≤ ((factor C K : ℝ)) * (n : ℝ) * ((n.sqrt : ℝ) + 1) := by exact_mod_cast hc
  have hr : (n.sqrt : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have hq : (n.sqrt : ℝ) + 1 ≤ 2 * Real.sqrt n := by
    linarith [Real.one_le_sqrt.mpr h]
  have he : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp,
      Real.rpow_one, Real.sqrt_eq_rpow]
  change ‖(a n : ℝ)‖ ≤ 2 * ((factor C K : ℝ)) * ‖(n : ℝ) ^ (3 / 2 : ℝ)‖
  rw [he, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hm := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ ((factor C K : ℝ))*(n : ℝ))
  nlinarith only [hc', hm]







theorem witness_square (n S : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) :
    (U n - (20*S^3 + 168*S^2))^2 ≤ 336*S^2*H n := by
  by_cases h : U n ≤ 20*S^3 + 168*S^2
  · rw [Nat.sub_eq_zero_of_le h]; simp
  let V := U n - 20*S^3
  let M := V / (168*S^2)
  have h0 : V + 20*S^3 = U n := by unfold V; omega
  have hl : M*(168*S^2) ≤ V := Nat.div_mul_le_self _ _
  have hu : V < (M+1)*(168*S^2) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 168*S^2)).mp (Nat.lt_succ_self M)
  have a1 : n*M ≤ S^2*M := Nat.mul_le_mul_right _ (by omega)
  have a2 : (M+1)*(n+2) ≤ (M+1)*(2*S^2) := Nat.mul_le_mul_left _ (by omega)
  have a3 : 9*S*(n+2) ≤ 18*S^3 := by
    nlinarith only [Nat.mul_le_mul_left (9*S) (by omega : n+2 ≤ 2*S^2)]
  have a4 : S^2 ≤ S^3 := by nlinarith [Nat.mul_le_mul_left (S^2) hs]
  have sub : n*M+((M+1)*(n+2)+9*S*((n+2)+9*S*M)) ≤ 84*S^2*M+20*S^3 := by
    nlinarith only [a1,a2,a3,a4]
  have h1 : M*V ≤ 2*H n := by
    nlinarith only [cut_witness n S M hs hn, Nat.mul_le_mul_left M sub,
      Nat.mul_le_mul_left M hl, congrArg (fun x => M*x) h0]
  let W := U n - (20*S^3+168*S^2)
  have h2 : W ≤ 168*S^2*M := by
    unfold W
    rw [add_mul, one_mul] at hu
    rw [mul_comm M] at hu
    omega
  have h3 : W ≤ V := by unfold W; omega
  nlinarith only [Nat.mul_le_mul h2 h3,Nat.mul_le_mul_left (168*S^2) h1]



def excessPeak (i : ℕ) := extra i - max (gap i) (gap (i+2))
def Y (n : ℕ) := ∑ i ∈ range n, excessPeak i

theorem corrected_peak (n : ℕ) :
    2*B n ≤ E n + 3*n + 2*Y n ∧ E n + n + 2*Y n ≤ 2*(B n+U n) := by
  have he : ∀ i, gap (i+1) = 1 + freq (i+1) (gap i) + extra i := by
    intro i
    change a (i+2) - a (i+1) = _
    rw [step]
    unfold extra
    have := singleHits (i+1) (gap i)
    omega
  have h1 : ∀ i ∈ range n, peak i ≤ 1 + freq (i+1) (gap i) + excessPeak i := by
    intro i _
    unfold peak excessPeak
    have := he i
    omega
  have h2 : ∀ i ∈ range n, freq (i+1) (gap i) + excessPeak i ≤ peak i + witness n i := by
    intro i hi
    have hh := peak_charge i n (mem_range.mp hi)
    unfold peak excessPeak at *
    have := he i
    omega
  have ha := sum_le_sum h1
  have hb := sum_le_sum h2
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at ha
  rw [sum_add_distrib,sum_add_distrib] at hb
  unfold B Y U
  have := ranks n
  constructor <;> omega

#print axioms weighted_frequency
#print axioms two_step
#print axioms peak_energy
#print axioms witness_bound
#print axioms witness_square
#print axioms corrected_peak
#print axioms peak_reduction

end OMA.S_oeis_a399492
