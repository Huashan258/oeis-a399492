import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-
Small-gap density via an adaptive bound on two-gap sums for OEIS A399492. Partial results, not a proof of the conjecture.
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


def Fits (n S : ℕ) : Prop := ∀ M : ℕ,
  (∑ i ∈ range n, 2*M/span2 i) ≤ 4*M*S

lemma fits_mono {n S m : ℕ} (h : Fits n S) (hm : m ≤ n) : Fits m S :=
  fun M => (sum_le_sum_of_subset (range_mono hm)).trans (h M)

lemma charge (T : Finset Edge) (x y : Edge → ℕ) (n M S : ℕ)
    (_hs : 0 < S) (hn : Fits n S)
    (small : ∀ z ∈ T, x z < n ∧ span2 (x z) ≤ span2 (y z))
    (inj : ∀ z ∈ T, ∀ w ∈ T, x z = x w → y z = y w → z = w)
    (diam : ∀ z ∈ T, ∀ w ∈ T, x z = x w → a (y z+2) ≤ a (y w) + M) :
    T.card ≤ 4*M*S := by
  have hm : Set.MapsTo x ↑T ↑(range n) := fun z hz => mem_range.mpr (small z hz).1
  rw [card_eq_sum_card_fiberwise hm]
  apply le_trans _ (hn M)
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
    (hs : 0 < S) (hn : Fits n S)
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
    (_hs : 0 < S) (hn : Fits n S)
    (small : ∀ z ∈ T, x z < n ∧ span2 (x z) ≤ span2 (y z))
    (inj : ∀ z ∈ T, ∀ w ∈ T, x z = x w → y z = y w → z = w)
    (diam : ∀ z ∈ T, ∀ w ∈ T, x z = x w → a (y z) ≤ a (y w) + M) :
    T.card ≤ 4*M*S+2*n := by
  have hm : Set.MapsTo x ↑T ↑(range n) := fun z hz => mem_range.mpr (small z hz).1
  rw [card_eq_sum_card_fiberwise hm]
  have hc : (∑ i ∈ range n, (2*M / span2 i + 2)) ≤ 4*M*S+2*n := by
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_comm n 2]
    exact Nat.add_le_add_right (hn M) _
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



theorem translated (n S D M : ℕ) (hs : 0 < S) (hn : Fits (n+1) S) :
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





def high (l n d : ℕ) := (Ico l n).filter fun i => d ≤ gap (i+1) ∧ d ≤ gap (i+2)
lemma budget_mono (l n p : ℕ) (hl : l ≤ n) : budget l p ≤ budget n p := by
  unfold budget
  apply Nat.add_le_add_left
  apply card_le_card
  intro z hz
  simp only [hits,mem_filter,mem_product,mem_range] at *
  exact ⟨⟨by omega,by omega⟩,hz.2⟩

lemma local_row (l n d p S : ℕ) (hl : l ≤ n) (hs : 0 < S) (hn : Fits (n+2) S) :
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

def band (n X : ℕ) := (range (n+1)).filter fun p =>
  X ≤ p ∧ p < 2*X ∧ p ≤ 4*budget n p

def following (l n X : ℕ) := (Ico l n).filter fun i => gap i ∈ band n X


lemma budget_step (n p : ℕ) : budget (n+1) p ≤ budget n p + 1 := by
  let T := hits (n+1) p
  let P := fun z : Edge => z.2 ≤ n
  have ha : T.filter P ⊆ hits n p := by
    intro z hz
    simp only [T,hits,P,mem_filter,mem_product,mem_range] at *
    exact ⟨⟨by omega,by omega⟩,hz.1.2⟩
  have hb : (T.filter fun z => ¬ P z).card ≤ 1 := by
    apply card_le_one.mpr
    intro z hz w hw
    simp only [T,hits,P,mem_filter,mem_product,mem_range] at hz hw
    have hz' := monoA hz.1.2.1
    have hw' := monoA hw.1.2.1
    have he : z.2 = w.2 := by omega
    have := congrArg a he
    exact Prod.ext (monoA.injective (by omega)) he
  have hc := card_filter_add_card_filter_not (s := T) P
  have he := (Nat.add_le_add (card_le_card ha) hb)
  rw [hc] at he
  change 1+T.card ≤ 1+(hits n p).card+1
  omega

lemma stop_time (n p X : ℕ) (hx : 0 < X) :
    ∃ t ≤ n, budget t p = min X (budget n p) := by
  induction n with
  | zero =>
    have := hit_size 0 p
    exact ⟨0,le_rfl,by unfold budget;omega⟩
  | succ n ih =>
    by_cases h : budget (n+1) p ≤ X
    · exact ⟨_,le_rfl,(min_eq_right h).symm⟩
    obtain ⟨t,ht,he⟩ := ih
    have := budget_step n p
    exact ⟨t,by omega,by omega⟩

def blocks (n M : ℕ) := ((range (n+1)) ×ˢ (range (n+1))).filter fun z : Edge =>
  z.1+2 ≤ z.2 ∧ a z.2 ≤ a z.1+M

def fee (n M : ℕ) (f : Edge → ℕ) (p : ℕ) :=
  ((blocks n M).filter fun z => f z = p).card

def width (z : Edge) := a z.2 - a z.1
def startGap (z : Edge) := gap z.1

lemma charge_hit (n t p M : ℕ) (ht : t ≤ n) (hp : p ≤ M) :
    budget t p ≤ 1 + fee (n+1) M width p + (hits t p |>.filter fun z => ¬ z.1+2 ≤ z.2).card := by
  let P := fun z : Edge => z.1+2 ≤ z.2
  have h : ((hits t p).filter P).card ≤ fee (n+1) M width p := by
    apply card_le_card
    intro z hz
    apply mem_filter.mpr
    change z ∈ (hits t p).filter P at hz
    simp only [hits,blocks,P,width,mem_filter,mem_product,mem_range] at *
    exact ⟨⟨⟨by omega,by omega⟩,hz.2,by omega⟩,hz.1.2.2⟩
  have hc := card_filter_add_card_filter_not (s := hits t p) P
  unfold budget
  rw [← hc,← add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_left h _) _

lemma clipped (n p X : ℕ) (hx : 0 < X) (hp : p < 2*X) :
    min X (budget n p) ≤ 1 + fee (n+1) (3*X) width p + fee (n+1) (3*X) startGap p := by
  obtain ⟨t,ht,he⟩ := stop_time n p X hx
  rw [← he]
  refine (charge_hit n t p (3*X) ht (by omega)).trans (Nat.add_le_add_left ?_ _)
  unfold fee
  apply card_le_card_of_injOn (fun z : Edge => (z.1,z.2+1))
  · intro z hz
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    obtain ⟨h3,h4,h5⟩ := mem_filter.mp h1
    have hj := mem_range.mp (mem_product.mp h3).2
    have hz' : z.2 = z.1+1 := by omega
    rw [hz'] at h5
    have hg : gap z.1 = p := h5
    have hu := output_bound z.1 t (by omega)
    rw [hg] at hu
    unfold gap at hu
    have ha : a z.2 ≤ a z.1+p := by rw [hz'];omega
    rw [← hz'] at hu
    change (z.1,z.2+1) ∈ (blocks (n+1) (3*X)).filter _
    apply mem_filter.mpr
    simp only [blocks,mem_filter,mem_product,mem_range,startGap]
    exact ⟨⟨⟨by omega,by omega⟩,by omega,by omega⟩,hg⟩
  · intro z _ w _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Nat.add_right_cancel h.2)



lemma fee_sum (n M S : ℕ) (hs : 0 < S) (hf : Fits n S) (f : Edge → ℕ) (F : Finset ℕ) :
    ∑ p ∈ F, fee n M f p ≤ 8*M*S := by
  have hm : Set.MapsTo f ↑(blocks n M) ↑(F ∪ (blocks n M).image f) :=
    fun i hi => mem_union_right _ (mem_image_of_mem f hi)
  refine (sum_le_sum_of_subset (f := fee n M f) (subset_union_left (s₂ := (blocks n M).image f))).trans ?_
  unfold fee
  rw [← card_eq_sum_card_fiberwise hm]
  apply longBound _ _ _ _ hs hf
  intro z hz
  obtain ⟨hr,h1,h2⟩ := mem_filter.mp hz
  exact ⟨h1,Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hr).2),h2⟩

lemma few_core (n X S : ℕ) (hs : 0 < S) (hf : Fits (n+2) S) (hx : 8 ≤ X)
    (F : Finset ℕ) (hw : ∀ p ∈ F, p < 2*X ∧ X ≤ 4*budget n p) :
    F.card ≤ 384*S := by
  have hh : ∀ p ∈ F, X ≤ 4*(1+fee (n+1) (3*X) width p+fee (n+1) (3*X) startGap p) := by
    intro p hp
    obtain ⟨h2,h3⟩ := hw p hp
    have := clipped n p X (by omega) h2
    omega
  have hu := sum_le_sum hh
  rw [sum_const,smul_eq_mul,← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at hu
  have hv := fits_mono (m := n+1) hf (by omega)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < X)
  nlinarith only [hu,fee_sum (n+1) (3*X) S hs hv width F,
    fee_sum (n+1) (3*X) S hs hv startGap F,Nat.mul_le_mul_left F.card hx]

lemma few (n X S : ℕ) (hs : 0 < S) (hf : Fits (n+2) S) (hx : 8 ≤ X) :
    (band n X).card ≤ 384*S := by
  apply few_core n X S hs hf hx
  intro p hp
  obtain ⟨_,h1,h2,h3⟩ := mem_filter.mp hp
  exact ⟨h2,h1.trans h3⟩

lemma budget_prefix (n M S : ℕ) (hs : 0 < S) (hf : Fits (n+2) S) (F : Finset ℕ)
    (hp : ∀ p ∈ F, p ≤ M) : ∑ p ∈ F, budget n p ≤ 4*(n+1)+1+9*M*S := by
  have sub : F ⊆ Icc 0 (0+M) := by
    intro p h
    exact mem_Icc.mpr ⟨Nat.zero_le _,by simpa using hp p h⟩
  exact (sum_le_sum_of_subset sub).trans (translated n S 0 M hs (fits_mono hf (by omega)))

def shellSet (n X : ℕ) := (range n).filter fun i => X ≤ gap i ∧ gap i < 2*X ∧ gap i ≤ 4*gap (i+1)
def U (n X : ℕ) := ∑ i ∈ shellSet n X, gap (i+2)

lemma mass_core (n X S : ℕ) (hs : 0 < S) (hf : Fits (n+2) S)
    (F I : Finset ℕ) (hF : F.card ≤ 384*S) (hI : I ⊆ range n)
    (hm : ∀ i ∈ I, gap i ∈ F) (hp : ∀ p ∈ F, p ≤ 2*X) :
    (∑ i ∈ I, gap (i+2)) ≤ 4000*(n+2)*S+162*X*S^2 := by
  have he : ∀ p ∈ F, (∑ i ∈ I.filter (fun i => gap i = p), gap (i+2)) ≤
      4*(n+2)+1+9*budget n p*S := by
    intro p _
    have hu := local_row 0 n 0 p S (Nat.zero_le _) hs hf
    simp only [high,Nat.zero_le,and_self,filter_true] at hu
    refine le_trans (sum_le_sum_of_subset ?_) (hu.trans ?_)
    · intro i hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,mem_range.mp (hI (mem_filter.mp hi).1)⟩,
        (mem_filter.mp hi).2⟩
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) _
  have ha := sum_le_sum he
  rw [sum_fiberwise_of_maps_to hm,sum_add_distrib,sum_const,smul_eq_mul,← sum_mul,← mul_sum] at ha
  have hb := budget_prefix n (2*X) S hs hf F hp
  nlinarith only [ha, Nat.mul_le_mul_right (4*(n+2)+1) hF,
    Nat.mul_le_mul_right S hb,Nat.zero_le S,Nat.zero_le (n*S)]



theorem shell_bound (n X S : ℕ) (hs : 0 < S) (hf : Fits (n+2) S) (hx : 8 ≤ X) :
    U n X ≤ 4000*(n+2)*S + 162*X*S^2 := by
  let F := band n X
  have hm : ∀ i ∈ shellSet n X, gap i ∈ F := by
    intro i hi
    obtain ⟨hr,h1,h2,h3⟩ := mem_filter.mp hi
    have ht := mem_range.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr (by have := gap_size i;omega),h1,h2,
      h3.trans (Nat.mul_le_mul_left _ (output_bound i n ht))⟩
  exact mass_core n X S hs hf F _ (few n X S hs hf hx) (filter_subset _ _) hm
    (fun p hp => (mem_filter.mp hp).2.2.1.le)

def good (n X : ℕ) := (range n).filter fun i =>
  X ≤ gap i ∧ gap i ≤ 4*gap (i+1) ∧ gap i ≤ 4*gap (i+2)
def G (n X M : ℕ) := ∑ i ∈ good n X, M/gap i

lemma good_shell (n X M : ℕ) :
    X^2 * G n X M ≤ 4*M*U n X + X^2*G n (2*X) M := by
  let P := fun i => gap i < 2*X
  let T := (good n X).filter P
  have ht : T ⊆ shellSet n X := by
    intro i hi
    obtain ⟨hr,hp⟩ := mem_filter.mp hi
    obtain ⟨h1,h2,h3,_⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨h1,h2,hp,h3⟩
  have he : (good n X).filter (fun i => ¬P i) = good n (2*X) := by
    ext i
    simp only [good,mem_filter,P]
    grind
  have hu : ∀ i ∈ T, X^2*(M/gap i) ≤ 4*M*gap (i+2) := by
    intro i hi
    obtain ⟨_,h1,_,h2⟩ := mem_filter.mp (mem_filter.mp hi).1
    have hb : X*(M/gap i) ≤ M :=
      (Nat.mul_le_mul_right _ h1).trans (Nat.mul_div_le _ _)
    nlinarith only [Nat.mul_le_mul_left X hb,Nat.mul_le_mul_left M (h1.trans h2)]
  have h := sum_le_sum hu
  rw [← mul_sum,← mul_sum] at h
  unfold G U
  rw [← sum_filter_add_sum_filter_not (good n X) P,he,mul_add]
  exact Nat.add_le_add_right (h.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset ht))) _

lemma good_cost (n S B M k X : ℕ) (hs : 0 < S) (hf : Fits (n+2) S)
    (hb : n+2 ≤ B^2) (hu : S ≤ B) (hx : 65536*B ≤ X)
    (hk : n < X*2^k) :
    X * G n X M ≤ 2048*B*S*M := by
  have b : 1 ≤ B := hs.trans_le hu
  induction k generalizing X with
  | zero =>
    have he : good n X = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hr,h,_⟩ := mem_filter.mp hi
      have := mem_range.mp hr
      have := gap_size i
      simp at hk
      omega
    simp [G,he]
  | succ k ih =>
    have hk' : n < 2*X*2^k := by rwa [pow_succ',← mul_assoc,mul_comm X 2] at hk
    have hh := ih (2*X) (by omega) hk'
    have ha : U n X ≤ 256*X*B*S := by
      have h1 : 65536*(n+2) ≤ X*B := by
        nlinarith only [Nat.mul_le_mul_right B hx,Nat.mul_le_mul_left 65536 hb]
      nlinarith only [shell_bound n X S hs hf (by omega), Nat.mul_le_mul_right S h1,
        Nat.mul_le_mul_left (X*S) hu, Nat.zero_le (X*B*S)]
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*X)
    nlinarith only [Nat.mul_le_mul_left 2 (good_shell n X M),
      Nat.mul_le_mul_left M ha,Nat.mul_le_mul_left X hh]



def low (n D : ℕ) := ((range n).filter fun i => gap i < D).card
def big (D M i : ℕ) := if D ≤ gap i then M / gap i else 0
def C (n D M : ℕ) := ∑ i ∈ range n, big D M i
def neighbor (D M i : ℕ) := big D M i + if gap i < D then 4*(M/D) else 0

lemma neighbor_sum (n D M : ℕ) (hd : 0 < D) :
    (∑ i ∈ range (n+2), neighbor D M i) ≤ C n D M + (low n D+2)*(4*(M/D)) := by
  have h : ∀ i, neighbor D M i ≤ 4*(M/D) := by
    intro i
    unfold neighbor big
    by_cases ht : D ≤ gap i
    · rw [if_pos ht,if_neg (not_lt.mpr ht)]
      have : M/gap i ≤ M/D := Nat.div_le_div_left ht hd
      omega
    · rw [if_neg ht,if_pos (not_le.mp ht)]
      omega
  have he : (∑ i ∈ range n, neighbor D M i) = C n D M + low n D*(4*(M/D)) := by
    unfold neighbor
    rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
    rfl
  rw [sum_range_succ,sum_range_succ,he,add_mul]
  have := h n
  have := h (n+1)
  omega

lemma pay_small (D M p q : ℕ) (hd : 0 < D) (hp : D ≤ gap p) (hq : 4*gap q ≤ gap p) :
    4*(M/gap p) ≤ neighbor D M q := by
  unfold neighbor big
  by_cases ht : D ≤ gap q
  · rw [if_pos ht,if_neg (not_lt.mpr ht),add_zero]
    apply (Nat.le_div_iff_mul_le (hd.trans_le ht)).mpr
    nlinarith only [Nat.mul_le_mul_left (M/gap p) hq,Nat.div_mul_le_self M (gap p)]
  · rw [if_neg ht,if_pos (not_le.mp ht),zero_add]
    exact Nat.mul_le_mul_left _ (Nat.div_le_div_left hp hd)

lemma reciprocal (n D M : ℕ) (hd : 0 < D) :
    C n D M ≤ 2*G n D M + (low n D+2)*(4*(M/D)) := by
  have ht : ∀ i ∈ range n, 4*big D M i ≤
      4*(if i ∈ good n D then M/gap i else 0)+neighbor D M (i+1)+neighbor D M (i+2) := by
    intro i hi
    unfold big
    by_cases h : D ≤ gap i
    · rw [if_pos h]
      by_cases h1 : gap i ≤ 4*gap (i+1)
      · by_cases h2 : gap i ≤ 4*gap (i+2)
        · rw [if_pos (show i ∈ good n D from mem_filter.mpr ⟨hi,h,h1,h2⟩)]
          omega
        · have := pay_small D M i (i+2) hd h (by omega)
          omega
      · have := pay_small D M i (i+1) hd h (by omega)
        omega
    · rw [if_neg h]
      omega
  have hh := sum_le_sum ht
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter] at hh
  have he : (range n).filter (fun i => i ∈ good n D) = good n D := by
    ext i
    simp only [good,mem_filter]
    tauto
  rw [he] at hh
  have ha := neighbor_sum n D M hd
  have hb := ha
  rw [sum_range_succ,sum_range_succ'] at ha
  rw [sum_range_succ',sum_range_succ'] at hb
  have hb' : (∑ i ∈ range n, neighbor D M (i+2)) + neighbor D M 1 + neighbor D M 0 ≤ C n D M + (low n D+2)*(4*(M/D)) := hb
  unfold C G at *
  omega


lemma span_refine (n D M T : ℕ) (ht : 0 < T) (hb : low n D ≤ T^2) :
    (∑ i ∈ range (n+2), 2*M/span2 i) ≤ 4*M*T+C n D (2*M)+4*M := by
  let F := fun i => 2*M / span2 i
  let U := (range n).filter fun i => span2 i < T
  have hsmall : (∑ i ∈ U, F i) ≤ T * (2*M) := by
    have hm : ∀ i ∈ U, span2 i ∈ range T :=
      fun i hi => mem_range.mpr (mem_filter.mp hi).2
    rw [← sum_fiberwise_of_maps_to hm F]
    apply le_trans (b := ∑ _i ∈ range T, 2*M) _ (by simp)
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


  have hx : ∀ i ∈ range n, F i ≤ (if span2 i < T then F i else 0) +
      (if gap i < D then 2*M/T else 0) + big D (2*M) i := by
    intro i _
    by_cases h : span2 i < T
    · rw [if_pos h];omega
    rw [if_neg h,zero_add]
    by_cases hl : gap i < D
    · rw [if_pos hl]
      exact (Nat.div_le_div_left (not_lt.mp h) ht).trans (Nat.le_add_right _ _)
    · unfold big
      rw [if_neg hl,zero_add,if_pos (not_lt.mp hl)]
      exact Nat.div_le_div_left (Nat.le_add_right _ _) (Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self _)))
  have hu := sum_le_sum hx
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,smul_eq_mul] at hu
  have hcost : low n D*(2*M/T) ≤ T*(2*M) := by
    rw [sq] at hb
    exact (Nat.mul_le_mul_right _ hb).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left T (Nat.mul_div_le _ _))
  have he : (∑ i ∈ range n, F i) ≤ 4*M*T+C n D (2*M) := by
    change (∑ i ∈ range n, F i) ≤ (∑ i ∈ U, F i) + low n D*(2*M/T) + C n D (2*M) at hu
    nlinarith only [hu,hcost,hsmall]
  change (∑ i ∈ range (n+2), F i) ≤ _
  rw [sum_range_succ,sum_range_succ]
  have h1 : F n ≤ 2*M := Nat.div_le_self _ _
  have h2 : F (n+1) ≤ 2*M := Nat.div_le_self _ _
  omega



lemma improve (n D B T S : ℕ) (hb : n+2 ≤ B^2) (hd : 65536*B ≤ D)
    (ht : 0 < T) (hl : low n D ≤ T^2) (hs : 0 < S) (hu : S ≤ B) (hf : Fits (n+2) S) :
    ∃ R, 0 < R ∧ R ≤ 4*T ∧ Fits (n+2) R := by
  induction S using Nat.strong_induction_on with
  | h S ih =>
    by_cases h : S ≤ 4*T
    · exact ⟨S,hs,h,hf⟩
    refine ih (S-1) (by omega) (by omega) (by omega) ?_
    intro M
    have hk : n < D*2^n := by
      have h1 := Nat.lt_two_pow_self (n := n)
      exact h1.trans_le (Nat.le_mul_of_pos_left _ (by omega))
    have hg : 16*G n D (2*M) ≤ S*M := by
      have h0 := good_cost n S B (2*M) n D hs hf hb hu hd hk
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4096*B)
      nlinarith only [h0,Nat.mul_le_mul_right (G n D (2*M)) hd]
    have he : (low n D+2)*(4*(2*M/D)) ≤ T*M := by
      have h1 : (low n D+2)*8 ≤ T*D := by
        nlinarith only [hl,Nat.mul_le_mul_left T (show 24*T ≤ D by omega),
          Nat.mul_self_le_mul_self ht]
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < D)
      nlinarith only [Nat.mul_le_mul_right M h1,
        Nat.mul_le_mul_left (4*(low n D+2)) (Nat.div_mul_le_self (2*M) D)]
    have ha : 9*T+S ≤ 4*(S-1) := by omega
    nlinarith only [span_refine n D M T ht hl,hg,he,reciprocal n D (2*M) (by omega),
      Nat.mul_le_mul_left M ha,Nat.mul_le_mul_left M ht,Nat.zero_le (S*M)]

noncomputable def toll (i : ℕ) : ℝ :=
  if gap i ≤ 4*gap (i+1) then (gap (i+2) : ℝ) / gap i else 0

lemma gpos (i : ℕ) : (1 : ℝ) ≤ gap i := by
  have h : 1 ≤ gap i := Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self _))
  exact_mod_cast h

lemma toll_pos (i : ℕ) : 0 ≤ toll i := by
  unfold toll
  split <;> positivity

lemma advance (i : ℕ) : ∃ j, i < j ∧ j ≤ i+2 ∧
    1 + Real.log (gap j) ≤ Real.log (gap i) + toll i := by
  have h : (0 : ℝ) < gap i := lt_of_lt_of_le zero_lt_one (gpos i)
  unfold toll
  split
  · refine ⟨i+2,by omega,le_rfl,?_⟩
    have hp : (0 : ℝ) < gap (i+2) := lt_of_lt_of_le zero_lt_one (gpos _)
    have ht := Real.log_le_sub_one_of_pos (div_pos hp h)
    rw [Real.log_div hp.ne' h.ne'] at ht
    linarith
  · rename_i hh
    refine ⟨i+1,by omega,by omega,?_⟩
    have hf : (4 : ℝ)*gap (i+1) ≤ gap i := by exact_mod_cast (le_of_not_ge hh)
    have hp : (0 : ℝ) < gap (i+1) := lt_of_lt_of_le zero_lt_one (gpos _)
    have ht := Real.log_le_log (by positivity) hf
    rw [Real.log_mul (by norm_num) hp.ne'] at ht
    have hu := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at hu
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at ht
    linarith

noncomputable def cap (n D i : ℕ) : ℝ :=
  if gap i < D then 1+Real.log ((n : ℝ)+1) else toll i

lemma cap_pos (n D i : ℕ) : 0 ≤ cap n D i := by
  unfold cap
  split
  · have := Real.log_nonneg (show (1:ℝ) ≤ (n:ℝ)+1 by simp)
    linarith
  · exact toll_pos i

theorem capped_walk (n D i : ℕ) : (n : ℝ) ≤ i + 2 + 2*(Real.log (gap i) +
    ∑ j ∈ Ico i n, cap n D j) := by
  by_cases h : i+2 ≤ n
  · obtain ⟨j,h1,h2,h3⟩ := advance i
    have hc : 1 + Real.log (gap j) ≤ Real.log (gap i) + cap n D i := by
      unfold cap
      split
      · have hh := Real.log_nonneg (gpos i)
        have hg : gap j ≤ j+1 := by
          cases j with
          | zero => exact le_rfl
          | succ u =>
            have ht : (hits (u+1) (gap u)).card ≤ u+1 := hit_size _ _
            change a (u+2)-a (u+1) ≤ u+1+1
            rw [step];omega
        have hf : (gap j : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast (show gap j ≤ n+1 by omega)
        have hr := Real.log_le_log (lt_of_lt_of_le zero_lt_one (gpos j)) hf
        linarith
      · exact h3
    have hi := capped_walk n D j
    have hu : cap n D i + (∑ k ∈ Ico j n, cap n D k) ≤ ∑ k ∈ Ico i n, cap n D k := by
      have he : i ∉ Ico j n := by simp [not_le.mpr h1]
      rw [← sum_insert he]
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [mem_insert,mem_Ico] at *
        omega
      · exact fun k _ _ => cap_pos n D k
    have hj : (j : ℝ) ≤ (i : ℝ)+2 := by exact_mod_cast h2
    linarith
  · have ht : (n : ℝ) ≤ (i : ℝ)+2 := by exact_mod_cast (le_of_not_ge h)
    have := Real.log_nonneg (gpos i)
    have hh := sum_nonneg (s := Ico i n) (fun k _ => cap_pos n D k)
    linarith
termination_by n-i
decreasing_by omega




noncomputable def upper (n X : ℕ) : ℝ :=
  ∑ i ∈ (range n).filter (fun i => X ≤ gap i), toll i

lemma upper_step (n X : ℕ) :
    X * upper n X ≤ (U n X : ℝ) + X * upper n (2*X) := by
  let T := (range n).filter fun i => X ≤ gap i
  let P := fun i => gap i < 2*X
  have ht : T.filter (fun i => ¬P i) = (range n).filter (fun i => 2*X ≤ gap i) := by
    ext i
    simp only [T,P,mem_filter]
    grind
  have he : (∑ i ∈ T.filter P, toll i) = ∑ i ∈ shellSet n X, toll i := by
    symm
    apply sum_subset
    · intro i hi
      obtain ⟨h1,h2,h3,_⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1,h2⟩,h3⟩
    · intro i hi hn
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      have h3 : ¬gap i ≤ 4*gap (i+1) := fun h =>
        hn (mem_filter.mpr ⟨(mem_filter.mp h1).1,(mem_filter.mp h1).2,h2,h⟩)
      exact if_neg h3
  have ha : ∀ i ∈ shellSet n X, (X:ℝ)*toll i ≤ (gap (i+2):ℝ) := by
    intro i hi
    obtain ⟨_,h1,_,h2⟩ := mem_filter.mp hi
    rw [toll,if_pos h2,← mul_div_assoc]
    have hp : (0:ℝ) < gap i := lt_of_lt_of_le zero_lt_one (gpos i)
    rw [div_le_iff₀ hp,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (by positivity)
  have hu := sum_le_sum ha
  rw [← mul_sum] at hu
  unfold upper U
  rw [← sum_filter_add_sum_filter_not T P,he,ht,mul_add,Nat.cast_sum]
  exact add_le_add hu le_rfl

lemma upper_bound (n X S k : ℕ) (hs : 0 < S) (hf : Fits (n+2) S) (hx : 8 ≤ X)
    (hk : n < X*2^k) :
    (X:ℝ)*upper n X ≤ 8000*((n:ℝ)+2)*S+162*k*X*(S:ℝ)^2 := by
  induction k generalizing X with
  | zero =>
    have he : (range n).filter (fun i => X ≤ gap i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hr,h1⟩ := mem_filter.mp hi
      have := mem_range.mp hr
      have := gap_size i
      simp at hk
      omega
    unfold upper
    rw [he,sum_empty,mul_zero]
    positivity
  | succ k ih =>
    have hk' : n < 2*X*2^k := by rwa [pow_succ',← mul_assoc,mul_comm X 2] at hk
    have hh := ih (2*X) (by omega) hk'
    have hu : (U n X : ℝ) ≤ 4000*((n:ℝ)+2)*S + 162*X*(S:ℝ)^2 := by
      exact_mod_cast shell_bound n X S hs hf hx
    push_cast at hh ⊢
    linarith only [hh,hu,upper_step n X]



lemma walk_upper (n D k : ℕ) (hk : n < 2^k) :
    (n:ℝ) ≤ 2+2*((low n D:ℝ)*(1+k)+upper n D) := by
  have hw := capped_walk n D 0
  rw [show gap 0 = 1 from rfl,Nat.cast_one,Real.log_one,Nat.cast_zero,zero_add,zero_add,
    Nat.Ico_zero_eq_range] at hw
  have hlog : Real.log ((n:ℝ)+1) ≤ k := by
    have he : (n:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast (show n+1 ≤ 2^k from hk)
    have ha := Real.log_le_log (by positivity) he
    rw [Real.log_pow] at ha
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    nlinarith only [ha,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) k)]
  have hz : ∀ i ∈ range n, cap n D i ≤
      (if gap i < D then (1:ℝ)+k else 0) + (if D ≤ gap i then toll i else 0) := by
    intro i _
    unfold cap
    by_cases h : gap i < D
    · rw [if_pos h,if_pos h,if_neg (not_le.mpr h)]
      linarith
    · simp [h,not_lt.mp h]
  have hu := sum_le_sum hz
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,nsmul_eq_mul] at hu
  unfold low upper
  linarith only [hu,hw]

lemma density_aux (n D B T k : ℕ) (hb : n+2 ≤ B^2)
    (hd : 262144*B ≤ D) (ht : 0 < T) (hu : T ≤ B)
    (hl : low n D ≤ T^2) (hk : n < 2^k) :
    n ≤ 11000*(k+1)*T^2 := by
  have hp : 0 < B := ht.trans_le hu
  have hi : Fits (n+2) B := fun M => costSum _ M _ hp hb
  obtain ⟨S,hs,hS,hf⟩ := improve n D B T B hb (by omega) ht hl hp le_rfl hi
  have hx := upper_bound n D S k hs hf (by omega) (hk.trans_le (Nat.le_mul_of_pos_left _ (by omega)))
  have h1 : 32000*(S:ℝ) ≤ D := by exact_mod_cast (show 32000*S ≤ D by omega)
  have h2 : (S:ℝ)^2 ≤ 16*(T:ℝ)^2 := by
    have : (S:ℝ) ≤ 4*T := by exact_mod_cast hS
    nlinarith
  have hd' : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have h3 : 4*upper n D ≤ (n:ℝ)+2+10368*k*(T:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ hd'
    linarith only [hx,mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n:ℝ)+2 by positivity),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ (k:ℝ)*D by positivity)]
  have h4 : (low n D:ℝ) ≤ (T:ℝ)^2 := by exact_mod_cast hl
  have h5 : (1:ℝ) ≤ (T:ℝ)^2 := by exact_mod_cast (show 1 ≤ T^2 by nlinarith)
  have h6 : (n:ℝ) ≤ 11000*((k:ℝ)+1)*(T:ℝ)^2 := by
    nlinarith only [walk_upper n D k hk,h3,h5,
      mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ 1+k by positivity),
      show (0:ℝ) ≤ (k:ℝ)*(T:ℝ)^2 by positivity]
  exact_mod_cast h6



def threshold (n : ℕ) := 262144*((n+2).sqrt+1)

theorem density (n k : ℕ) (hk : n < 2^k) :
    n ≤ 33000*(k+1)*(low n (threshold n)+1) := by
  let b := low n (threshold n)
  have h1 : n+2 ≤ ((n+2).sqrt+1)^2 := by rw [sq];exact (Nat.lt_succ_sqrt (n+2)).le
  have h2 : b ≤ (b.sqrt+1)^2 := by rw [sq];exact (Nat.lt_succ_sqrt _).le
  have h3 : b ≤ n := by
    unfold b low
    exact (card_le_card (filter_subset _ _)).trans (card_range _).le
  have ht : b.sqrt+1 ≤ (n+2).sqrt+1 := Nat.succ_le_succ (Nat.sqrt_le_sqrt (by omega))
  have he := density_aux n (threshold n) _ _ k h1 le_rfl (Nat.succ_pos _) ht h2 hk
  have h4 : (b.sqrt+1)^2 ≤ 3*(b+1) := by
    nlinarith [Nat.sqrt_le b,Nat.sqrt_le_self b]
  change n ≤ 33000*(k+1)*(b+1)
  nlinarith only [he,Nat.mul_le_mul_left (11000*(k+1)) h4]

theorem density_log (n : ℕ) :
    n ≤ 33000*(Nat.log 2 n+2)*(low n (threshold n)+1) :=
  density n (Nat.log 2 n+1) (Nat.lt_pow_succ_log_self (by decide) n)



noncomputable def level (D i : ℕ) := Real.log (max (D:ℝ) (gap i : ℝ))
noncomputable def mark (D i : ℕ) : ℝ :=
  if 4*D ≤ gap i ∧ 4*D ≤ gap (i+1) then 1 else 0
noncomputable def price (D i : ℕ) : ℝ :=
  if gap i < D then (if D ≤ gap (i+1) then (gap (i+2):ℝ)/D else 0) else toll i

lemma price_pos (D i : ℕ) : 0 ≤ price D i := by
  unfold price
  split
  · split <;> positivity
  · exact toll_pos i

lemma mark_bound (D i : ℕ) : mark D i ≤ 1 := by unfold mark; split <;> norm_num

lemma jump_log (a b : ℝ) (hb : 0 < b) (ha : 4*b ≤ a) :
    1+Real.log b ≤ Real.log a := by
  have ht := Real.log_le_log (by positivity) ha
  rw [Real.log_mul (by norm_num) hb.ne'] at ht
  have hu := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at hu
  rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at ht
  linarith

lemma pair_step (D i : ℕ) (hd : 0 < D) :
    mark D i + 2*level D (i+1) ≤ 2*level D i + 2*price D i ∨
    mark D i + mark D (i+1) + 2*level D (i+2) ≤ 2*level D i + 2*price D i := by
  have hpos : (0:ℝ) < D := by exact_mod_cast hd
  have h0 := price_pos D i
  have h1 := mark_bound D i
  have h2 := mark_bound D (i+1)
  have hbase : Real.log D ≤ level D i := Real.log_le_log hpos (le_max_left _ _)
  by_cases hq : gap (i+1) < D
  · left
    have hz : mark D i = 0 := by rw [mark,if_neg (by omega)]
    have he : level D (i+1) = Real.log D := by
      rw [level,max_eq_left (by exact_mod_cast hq.le)]
    linarith
  have hq' : D ≤ gap (i+1) := by omega
  by_cases hp : 4*gap (i+1) < gap i
  · left
    have hj := jump_log (gap i) (gap (i+1)) (by linarith [gpos (i+1)]) (by exact_mod_cast hp.le)
    rw [level,level,max_eq_right (by exact_mod_cast hq'),
      max_eq_right (by exact_mod_cast (show D ≤ gap i by omega))]
    linarith
  right
  by_cases hr : gap (i+2) < D
  · have he : level D (i+2) = Real.log D := by
      rw [level,max_eq_left (by exact_mod_cast hr.le)]
    have hz : mark D (i+1) = 0 := by
      rw [mark,if_neg (by change ¬(4*D ≤ gap (i+1) ∧ 4*D ≤ gap (i+2)); omega)]
    by_cases hm : 4*D ≤ gap i
    · have hj := jump_log (gap i) D hpos (by exact_mod_cast hm)
      have hh : level D i = Real.log (gap i) := by
        rw [level,max_eq_right (by exact_mod_cast (show D ≤ gap i by omega))]
      linarith
    · rw [show mark D i = 0 by simp [mark,hm]]
      linarith
  have ha : price D i = (gap (i+2):ℝ) / max (D:ℝ) (gap i : ℝ) := by
    unfold price
    split
    · rename_i h
      rw [max_eq_left (by exact_mod_cast h.le)]
    · rename_i h
      rw [toll,if_pos (not_lt.mp hp),max_eq_right (by exact_mod_cast (not_lt.mp h))]
  have hb : (0:ℝ) < gap (i+2) := by linarith [gpos (i+2)]
  have hc : 0 < max (D:ℝ) (gap i:ℝ) := hpos.trans_le (le_max_left _ _)
  have hu := Real.log_le_sub_one_of_pos (div_pos hb hc)
  rw [Real.log_div hb.ne' hc.ne',← ha] at hu
  rw [level,max_eq_right (by exact_mod_cast (not_lt.mp hr)),level]
  linarith only [h1,h2,hu]



lemma pair_walk (n D i : ℕ) (hd : 0 < D) :
    (∑ j ∈ Ico i n, mark D j) + 2*Real.log D ≤
      1 + 2*level D i + 2*(∑ j ∈ Ico i n, price D j) := by
  by_cases h : i+2 ≤ n
  · have h1 : i < n := by omega
    rw [sum_eq_sum_Ico_succ_bot h1,sum_eq_sum_Ico_succ_bot h1]
    rcases pair_step D i hd with hstep|hstep
    · linarith only [pair_walk n D (i+1) hd,hstep]
    · have h2 : i+1 < n := by omega
      rw [sum_eq_sum_Ico_succ_bot h2,sum_eq_sum_Ico_succ_bot h2]
      have ih := pair_walk n D (i+2) hd
      change (∑ j ∈ Ico (i+1+1) n, mark D j) + 2*Real.log D ≤
        1 + 2*level D (i+1+1) + 2*(∑ j ∈ Ico (i+1+1) n, price D j) at ih
      change _ + 2*level D (i+1+1) ≤ _ at hstep
      linarith only [ih,hstep,price_pos D (i+1)]
  · have he : (∑ j ∈ Ico i n, mark D j) ≤ 1 := by
      have hu := sum_le_sum (s := Ico i n) (fun j _ => mark_bound D j)
      rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one] at hu
      exact hu.trans (by exact_mod_cast (show n-i ≤ 1 by omega))
    have hh : Real.log D ≤ level D i :=
      Real.log_le_log (by exact_mod_cast hd) (le_max_left _ _)
    linarith only [he,hh,sum_nonneg (s := Ico i n) (fun j _ => price_pos D j)]
termination_by n-i
decreasing_by all_goals omega

def launch (n D : ℕ) := (range n).filter fun i => gap i < D ∧ D ≤ gap (i+1)

lemma launch_cost (n D S : ℕ) (hs : 0 < S) (hf : Fits (n+2) S) (hd : 8 ≤ D) :
    (∑ i ∈ launch n D, gap (i+2)) ≤ 4000*(n+2)*S+162*D*S^2 := by
  let F := (range D).filter fun p => D ≤ budget n p
  have hF : F.card ≤ 384*S := by
    apply few_core n D S hs hf hd
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    have := mem_range.mp h1
    omega
  apply mass_core n D S hs hf F _ hF (filter_subset _ _)
  · intro i hi
    obtain ⟨hr,h1,h2⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr h1,h2.trans (output_bound i n (mem_range.mp hr))⟩
  · intro p hp
    have := mem_range.mp (mem_filter.mp hp).1
    omega

def pairs (n D : ℕ) := ((range n).filter fun i => 4*D ≤ gap i ∧ 4*D ≤ gap (i+1)).card

lemma price_identity (n D : ℕ) (hd : 0 < D) :
    (D:ℝ) * (∑ i ∈ range n, price D i) =
      (∑ i ∈ launch n D, (gap (i+2):ℝ)) + (D:ℝ)*upper n D := by
  unfold launch upper
  rw [sum_filter,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h : (D:ℝ) ≠ 0 := by positivity
  by_cases hl : gap i < D
  · by_cases hr : D ≤ gap (i+1)
    · simp [price,hl,hr,not_le.mpr hl]
      rw [mul_comm,div_mul_cancel₀ _ h]
    · simp [price,hl,hr,not_le.mpr hl]
  · simp [price,hl,not_lt.mp hl]



theorem pair_tail (n D S k : ℕ) (hs : 0 < S) (hf : Fits (n+2) S) (hd : 8 ≤ D)
    (hk : n < D*2^k) :
    D * pairs n D ≤ D + 24000*(n+2)*S + 324*(k+1)*D*S^2 := by
  have hd' : 0 < D := by omega
  have hw := pair_walk n D 0 hd'
  have hz : level D 0 = Real.log D := by
    rw [level,show gap 0 = 1 from rfl,Nat.cast_one,max_eq_left (by exact_mod_cast hd')]
  rw [hz,Nat.Ico_zero_eq_range] at hw
  have hp : (∑ j ∈ range n, mark D j) = (pairs n D : ℝ) := by
    unfold mark pairs
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [hp] at hw
  have hu : (∑ i ∈ launch n D, (gap (i+2):ℝ)) ≤
      4000*((n:ℝ)+2)*S+162*D*(S:ℝ)^2 := by
    rw [← Nat.cast_sum]
    exact_mod_cast launch_cost n D S hs hf hd
  have he : (D:ℝ)*pairs n D ≤ D + 24000*((n:ℝ)+2)*S + 324*((k:ℝ)+1)*D*(S:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) D),
      price_identity n D hd',upper_bound n D S k hs hf hd hk,hu]
  exact_mod_cast he

noncomputable def harmonic (n : ℕ) := ∑ i ∈ range (n+2), (1:ℝ) / span2 i

lemma fits_harmonic (n S : ℕ) (hh : harmonic n ≤ 2*(S:ℝ)) : Fits (n+2) S := by
  intro M
  have hx : ∀ i ∈ range (n+2), ((2*M/span2 i : ℕ):ℝ) ≤
      2*(M:ℝ)*(1/(span2 i:ℝ)) := by
    intro i _
    rw [← mul_div_assoc,mul_one]
    have hp : (0:ℝ) < span2 i := by exact_mod_cast span_pos i
    rw [le_div_iff₀ hp]
    exact_mod_cast Nat.div_mul_le_self (2*M) (span2 i)
  have hu := sum_le_sum hx
  rw [← Nat.cast_sum,← mul_sum] at hu
  unfold harmonic at hh
  have he : ((∑ i ∈ range (n+2), 2*M/span2 i : ℕ):ℝ) ≤ 4*(M:ℝ)*S := by
    linarith only [hu,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) M)]
  exact_mod_cast he



theorem density_scaled (n m : ℕ) (hm : 0 < m) :
    n ≤ (1048576*m)^2 * (33001*(Nat.log 2 n+2)*(low n (n.sqrt/m)+1)) := by
  let W := (1048576*m)^2
  let t := n/W
  let K := Nat.log 2 n + 2
  have hw : 0 < W := by unfold W;positivity
  have ht : t*W ≤ n := Nat.div_mul_le_self _ _
  have hu : n < (t+1)*W :=
    (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self t)
  have hk : 1 ≤ K := by unfold K;omega
  have hlo : 1 ≤ K*(low n (n.sqrt/m)+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hv : t ≤ 33000*K*(low n (n.sqrt/m)+1) := by
    by_cases hz : t = 0
    · omega
    have ha : (t+2).sqrt ≤ t+2 := Nat.sqrt_le_self _
    have hb : ((t+2).sqrt+1)^2 ≤ 16*t := by nlinarith [Nat.sqrt_le (t+2),show 1 ≤ t from Nat.one_le_iff_ne_zero.mpr hz]
    have hc : (threshold t * m)^2 ≤ n := by
      refine le_trans ?_ ht
      unfold threshold W
      nlinarith only [Nat.mul_le_mul_right (m^2) hb]
    have hd : threshold t ≤ n.sqrt/m := (Nat.le_div_iff_mul_le hm).mpr (Nat.le_sqrt.mpr (by
      rw [← sq];exact hc))
    have he : t ≤ n := Nat.div_le_self _ _
    have hf : low t (threshold t) ≤ low n (n.sqrt/m) := by
      apply card_le_card
      intro i hi
      obtain ⟨hr,hg⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨range_mono he hr,hg.trans_le hd⟩
    exact (density t (Nat.log 2 n+1) (he.trans_lt (Nat.lt_pow_succ_log_self (by decide) n))).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hf 1))
  have hh : t+1 ≤ 33001*K*(low n (n.sqrt/m)+1) := by nlinarith only [hv,hlo]
  exact hu.le.trans (by rw [mul_comm];exact Nat.mul_le_mul_left W hh)

#print axioms few
#print axioms shell_bound
#print axioms reciprocal
#print axioms improve
#print axioms density_log
#print axioms density_scaled
#print axioms pair_tail
#print axioms fits_harmonic

end OMA.S_oeis_a399492
