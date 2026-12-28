import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-
Logarithmic walk estimate for OEIS A399492. Partial results, not a proof of the conjecture.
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

theorem walk (n i : ℕ) : (n : ℝ) ≤ i + 2 + 2*(Real.log (gap i) +
    ∑ j ∈ Ico i n, toll j) := by
  by_cases h : i+2 ≤ n
  · obtain ⟨j,h1,h2,h3⟩ := advance i
    have hi := walk n j
    have hu : toll i + (∑ k ∈ Ico j n, toll k) ≤ ∑ k ∈ Ico i n, toll k := by
      have he : i ∉ Ico j n := by simp [not_le.mpr h1]
      rw [← sum_insert he]
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [mem_insert,mem_Ico] at *
        omega
      · exact fun k _ _ => toll_pos k
    have hj : (j : ℝ) ≤ (i : ℝ)+2 := by exact_mod_cast h2
    linarith
  · have ht : (n : ℝ) ≤ (i : ℝ)+2 := by exact_mod_cast (le_of_not_ge h)
    have := Real.log_nonneg (gpos i)
    have hh := sum_nonneg (s := Ico i n) (fun k _ => toll_pos k)
    linarith
termination_by n-i
decreasing_by omega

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


#print axioms walk
#print axioms capped_walk
end OMA.S_oeis_a399492
