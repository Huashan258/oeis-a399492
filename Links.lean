import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-
Aligned returns and interval counts in OEIS A399492. Partial results.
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

structure Frame where
  i : ℕ
  l : ℕ

def matchAt (p i j : ℕ) := a j = a i + p

def aligned (p : ℕ) (f : Frame) :=
  matchAt p f.i (f.i+f.l) ∧ matchAt p (f.i+1) (f.i+f.l+1)

def shortFrame (p : ℕ) (f : Frame) := aligned p f ∧ (f.l = 4 ∨ f.l = 5)

def link (p : ℕ) (f g : Frame) :=
  g.i + f.l = f.i + 4 + g.l ∧
  (4 ≤ g.i-f.i → matchAt p (g.i-1) (g.i+g.l-2))

def level (f : Frame) := gap (f.i+8-f.l)
def tailGap (f : Frame) := gap (f.i+3)

lemma within (p : ℕ) (f : Frame) (hf : aligned p f) (j : ℕ)
    (hj : f.i ≤ j) (hu : j < f.i+f.l) : gap j ≤ p := by
  have h := hf.1
  unfold matchAt at h
  have h1 := monoA.monotone hj
  have h2 := monoA.monotone (show j+1 ≤ f.i+f.l from hu)
  unfold gap
  omega

lemma copied (p : ℕ) (f : Frame) (hf : aligned p f) :
    gap (f.i+f.l) = gap f.i := by
  unfold aligned matchAt at hf
  unfold gap
  omega

lemma level_le (p : ℕ) (f : Frame) (hf : shortFrame p f) :
    level f ≤ p ∧ tailGap f ≤ p := by
  obtain ⟨h,e⟩ := hf
  refine ⟨?_,within p f h _ (by omega) (by omega)⟩
  unfold level
  rcases e with e | e
  · rw [show f.i+8-f.l = f.i+f.l by omega,copied p f h]
    exact within p f h _ le_rfl (by omega)
  · exact within p f h _ (by omega) (by omega)

lemma split_before (p : ℕ) (f g : Frame) (hg : aligned p g) (h : link p f g)
    (hb : 4 ≤ g.i-f.i) (hl : 4 ≤ g.l) :
    gap (g.i-1) = gap (g.i+g.l-2) + gap (g.i+g.l-1) := by
  let j := g.i+g.l
  have he : a j = a g.i + p := hg.1
  have hb' : a (j-2) = a (g.i-1) + p := h.2 hb
  have hj : 2 ≤ j := by unfold j; omega
  have h1 := monoA.monotone (show j-2 ≤ j-1 by omega)
  have h2 := monoA.monotone (show j-1 ≤ j by omega)
  change gap (g.i-1) = gap (j-2)+gap (j-1)
  unfold gap
  rw [show g.i-1+1=g.i by omega,show j-2+1=j-1 by omega,show j-1+1=j by omega]
  omega

theorem drop (p : ℕ) (f g : Frame) (hf : shortFrame p f)
    (hg : shortFrame p g) (h : link p f g) :
    level f = level g + if g.l = 5 then gap (g.i+4) else 0 := by
  have a1 := h.1
  have a2 := hf.2
  rcases hg.2 with e | e
  · have he := copied p g hg.1
    unfold level
    rw [if_neg (by omega), add_zero,show f.i+8-f.l=g.i by omega,
      show g.i+8-g.l=g.i+g.l by omega,he]
  · have ht := split_before p f g hg.1 h (by omega) (by omega)
    unfold level
    rw [if_pos e,show f.i+8-f.l=g.i-1 by omega,
      show g.i+8-g.l=g.i+g.l-2 by omega,show g.i+4=g.i+g.l-1 by omega]
    exact ht

theorem drop_four (p : ℕ) (f g : Frame) (hg : aligned p g)
    (h : link p f g) (ef : f.l=4) (eg : g.l=4) :
    tailGap f = gap (g.i+2) + tailGap g := by
  have a1 := h.1
  have ht := split_before p f g hg h (by omega) (by omega)
  unfold tailGap
  rw [show f.i+3=g.i-1 by omega, show g.i+2=g.i+g.l-2 by omega,
    show g.i+3=g.i+g.l-1 by omega]
  exact ht


/-- A succession of bounded potential drops may have missing links.
The number of small positive charges is bounded by adjacent uniqueness. -/
theorem drift (p n t : ℕ) (V J : ℕ → ℕ) (A B : Finset ℕ)
    (vle : ∀ i ≤ n, V i ≤ p)
    (sub : A ⊆ range n) (bad : B ⊆ range n)
    (one : Set.InjOn J ↑A)
    (small : ∀ i ∈ A, gap (J i) ≤ p)
    (stepV : ∀ i < n, V (i+1) + (if i ∈ A then gap (J i+1) else 0)
        ≤ V i + (if i ∈ B then p else 0)) :
    t*A.card ≤ p*(B.card+1)+(p+1)*t^2 := by
  have acc : ∀ m ≤ n, V m + (∑ i ∈ range m, if i ∈ A then gap (J i+1) else 0)
      ≤ V 0 + ∑ i ∈ range m, if i ∈ B then p else 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,sum_range_succ]
      have := ih (by omega)
      have := stepV m hm
      omega
  have h := acc n le_rfl
  have sa : ((range n).filter fun i => i ∈ A) = A := by
    ext i
    exact mem_filter.trans ⟨fun e => e.2,fun e => ⟨sub e,e⟩⟩
  have sb : ((range n).filter fun i => i ∈ B) = B := by
    ext i
    exact mem_filter.trans ⟨fun e => e.2,fun e => ⟨bad e,e⟩⟩
  rw [← sum_filter,← sum_filter,sa,sb,sum_const,smul_eq_mul] at h
  let X := A.filter fun i => gap (J i+1) < t
  have hx : X.card ≤ (p+1)*t := by
    rw [← card_range (p+1),← card_range t,← card_product]
    apply card_le_card_of_injOn (fun i => (gap (J i),gap (J i+1)))
    · intro i hi
      obtain ⟨ha,hb⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (small i ha)),mem_range.mpr hb⟩
    · intro i hi j hj he
      exact one (mem_filter.mp hi).1 (mem_filter.mp hj).1 (adjacent_unique he)
  have hz : (∑ _i ∈ A, t) ≤ ∑ i ∈ A, (gap (J i+1) + if gap (J i+1) < t then t else 0) := by
    apply sum_le_sum
    intro i _
    split <;> omega
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hz
  change A.card*t ≤ _ + X.card*t at hz
  nlinarith only [hz,h,Nat.zero_le (V n),vle 0 (Nat.zero_le _),Nat.mul_le_mul_right t hx]

open Classical
noncomputable section
def broken (p n : ℕ) (F : ℕ → Frame) :=
  (range n).filter fun i => ¬ link p (F i) (F (i+1))
def enters5 (n : ℕ) (F : ℕ → Frame) :=
  (range n).filter fun i => (F (i+1)).l = 5

theorem fives (p n t : ℕ) (F : ℕ → Frame) (inc : StrictMono fun i => (F i).i)
    (ok : ∀ i ≤ n, shortFrame p (F i)) :
    t*(enters5 n F).card ≤
      p*((broken p n F).card+1)+(p+1)*t^2+t*(broken p n F).card := by
  classical
  let B := broken p n F
  let A := enters5 n F \ B
  have h : t*A.card ≤ p*(B.card+1)+(p+1)*t^2 := by
    apply drift p n t (fun i => level (F i)) (fun i => (F (i+1)).i+3) A B
    · exact fun i hi => (level_le p _ (ok i hi)).1
    · exact fun i hi => (mem_filter.mp (mem_sdiff.mp hi).1).1
    · exact filter_subset _ _
    · intro i _ j _ he
      exact Nat.add_right_cancel (inc.injective (Nat.add_right_cancel he))
    · intro i hi
      have hm := mem_range.mp (mem_filter.mp (mem_sdiff.mp hi).1).1
      exact (level_le p _ (ok (i+1) hm)).2
    · intro i hi
      have hv := (level_le p _ (ok (i+1) hi)).1
      by_cases hb : i ∈ B
      · rw [if_pos hb, if_neg (show i ∉ A from fun h => (mem_sdiff.mp h).2 hb)]
        omega
      have hh : link p (F i) (F (i+1)) := by
        by_contra hn
        exact hb (mem_filter.mpr ⟨mem_range.mpr hi,hn⟩)
      have hd := drop p _ _ (ok i hi.le) (ok (i+1) hi) hh
      have ha : i ∈ A ↔ (F (i+1)).l=5 := by simp [A,enters5,hb,hi]
      rw [if_neg hb, if_congr ha rfl rfl, add_zero]
      exact hd.ge
  have hs : (enters5 n F).card ≤ A.card + B.card := by
    apply le_trans _ (card_union_le A B)
    apply card_le_card
    intro i hi
    by_cases hb : i ∈ B
    · exact mem_union_right _ hb
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hb⟩)
  change _ ≤ p*(B.card+1)+(p+1)*t^2+t*B.card
  nlinarith only [h,Nat.mul_le_mul_left t hs]


def spoiled (p n : ℕ) (F : ℕ → Frame) :=
  (range n).filter fun i => i ∈ broken p n F ∨ (F i).l=5 ∨ (F (i+1)).l=5

lemma spoil_bound (p n : ℕ) (F : ℕ → Frame) :
    (spoiled p n F).card ≤ (broken p n F).card + 2*(enters5 n F).card + 1 := by
  let X := (range n).filter fun i => (F i).l=5
  let Y := enters5 n F
  let B := broken p n F
  have sub : spoiled p n F ⊆ B ∪ X ∪ Y := by
    intro i hi
    obtain ⟨hm,h|h|h⟩ := mem_filter.mp hi
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,h⟩)
  have hx : X ⊆ insert 0 (Y.image (fun i => i+1)) := by
    intro i hi
    cases i with
    | zero => exact mem_insert_self _ _
    | succ i =>
      obtain ⟨hm,he⟩ := mem_filter.mp hi
      have ht := mem_range.mp hm
      exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩,rfl⟩)
  have h1 := (card_le_card hx).trans (card_insert_le _ _)
  have h2 : (Y.image (fun i => i+1)).card ≤ Y.card := card_image_le
  have h3 := (card_le_card sub).trans (card_union_le _ _)
  have h4 := card_union_le B X
  change _ ≤ B.card+2*Y.card+1
  omega

theorem short_chain (p n t : ℕ) (F : ℕ → Frame) (inc : StrictMono fun i => (F i).i)
    (ok : ∀ i ≤ n, shortFrame p (F i)) :
    t*n ≤ (p+t)*((broken p n F).card + 2*(enters5 n F).card + 2) + (p+1)*t^2 := by
  let B := spoiled p n F
  let A := range n \ B
  have hb : B ⊆ range n := filter_subset _ _
  have h : t*A.card ≤ p*(B.card+1)+(p+1)*t^2 := by
    apply drift p n t (fun i => tailGap (F i)) (fun i => (F (i+1)).i+1) A B
    · exact fun i hi => (level_le p _ (ok i hi)).2
    · exact fun i hi => (mem_sdiff.mp hi).1
    · exact hb
    · intro i _ j _ he
      exact Nat.add_right_cancel (inc.injective (Nat.add_right_cancel he))
    · intro i hi
      have hm := mem_range.mp (mem_sdiff.mp hi).1
      have hh := ok (i+1) hm
      have := hh.2
      exact within p _ hh.1 _ (by omega) (by omega)
    · intro i hi
      have hv := (level_le p _ (ok (i+1) hi)).2
      by_cases he : i ∈ B
      · rw [if_pos he, if_neg (show i ∉ A from fun h => (mem_sdiff.mp h).2 he)]
        omega
      have hh : link p (F i) (F (i+1)) ∧ (F i).l=4 ∧ (F (i+1)).l=4 := by
        have h1 := (ok i hi.le).2
        have h2 := (ok (i+1) hi).2
        simp [B,spoiled,broken,hi] at he
        exact ⟨he.1,by omega,by omega⟩
      have hd := drop_four p _ _ (ok (i+1) hi).1 hh.1 hh.2.1 hh.2.2
      rw [if_neg he, if_pos (show i ∈ A from mem_sdiff.mpr ⟨mem_range.mpr hi,he⟩),add_zero]
      rw [add_comm]
      exact hd.ge
  have ht : A.card+B.card=n := by
    rw [show A = range n \ B from rfl,card_sdiff_of_subset hb,card_range]
    have := card_le_card hb
    rw [card_range] at this
    omega
  have hx : B.card ≤ _ := spoil_bound p n F
  nlinarith only [h,congrArg (fun v => t*v) ht, Nat.mul_le_mul_left (p+t) hx, Nat.zero_le t]

/-- An alignment, followed by a (2,1) jump and q jumps of type (1,2). -/
def regular (p : ℕ) (f g : Frame) (q : ℕ) :=
  g.i = f.i+3+q ∧ g.i+g.l = f.i+f.l+2+2*q ∧
  ∀ j ≤ q, matchAt p (f.i+3+j) (f.i+f.l+2+2*j)

theorem regular_link (p : ℕ) (f g : Frame) (q : ℕ) (h : regular p f g q) :
    link p f g ∧ f.l ≤ g.l+1 := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨⟨by omega,fun hh => ?_⟩,by omega⟩
  have hx := h3 (q-1) (by omega)
  rwa [show f.i+3+(q-1) = g.i-1 by omega,
    show f.i+f.l+2+2*(q-1) = g.i+g.l-2 by omega] at hx


def span (i : ℕ) := gap i + gap (i+1)
def Z (n h : ℕ) := ∑ i ∈ range n, (h - span i)

lemma level_count (n h : ℕ) :
    ((range n).filter fun i => span i = h).card + 1 ≤ h+1 ∧
    ((range n).filter fun i => span i = h).card ≤ h-1 := by
  have h0 : ((range n).filter fun i => span i = h).card ≤ h-1 := by
    apply le_trans _ (card_range (h-1)).le
    apply card_le_card_of_injOn (fun i => gap i - 1)
    · intro i hi
      have e := (mem_filter.mp hi).2
      have h1 : 0 < gap i := Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self _))
      have h2 : 0 < gap (i+1) := Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self _))
      unfold span at e
      exact mem_range.mpr (show gap i - 1 < h-1 by omega)
    · intro i hi j hj e
      have h1 : 0 < gap i := Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self _))
      have h2 : 0 < gap j := Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self _))
      have e1 := (mem_filter.mp hi).2
      have e2 := (mem_filter.mp hj).2
      unfold span at e1 e2
      change gap i-1 = gap j-1 at e
      exact adjacent_unique (Prod.ext (show gap i = gap j by omega)
        (show gap (i+1) = gap (j+1) by omega))
  omega

lemma cumulative (n h : ℕ) :
    2*((range n).filter fun i => span i ≤ h).card + h ≤ h^2 := by
  induction h with
  | zero =>
    have he : ((range n).filter fun i => span i ≤ 0) =
        ((range n).filter fun i => span i = 0) := by simp
    rw [he]
    have := (level_count n 0).2
    omega
  | succ h ih =>
    have sub : ((range n).filter fun i => span i ≤ h+1) ⊆
        ((range n).filter fun i => span i ≤ h) ∪ ((range n).filter fun i => span i = h+1) := by
      intro i hi
      simp only [mem_filter,mem_union] at *
      grind
    have hh := (card_le_card sub).trans (card_union_le _ _)
    have he := (level_count n (h+1)).2
    rw [Nat.add_sub_cancel] at he
    nlinarith

theorem deficit (n h : ℕ) : 6*Z n h+h ≤ h^3 := by
  induction h with
  | zero => simp [Z]
  | succ h ih =>
    have e : Z n (h+1) = Z n h + ((range n).filter fun i => span i ≤ h).card := by
      unfold Z
      have he : ((range n).filter fun i => span i ≤ h).card =
          ∑ i ∈ range n, if span i ≤ h then 1 else 0 := by
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      rw [he,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split <;> omega
    rw [e]
    nlinarith [cumulative n h]

def sep (I : Finset ℕ) := ∀ i ∈ I, ∀ j ∈ I, i < j → i+3 ≤ j

def cover (I : Finset ℕ) (L : ℕ → ℕ) (j : ℕ) :=
  I.filter fun i => i ≤ j ∧ j < i+L i

lemma nine (I : Finset ℕ) (L : ℕ → ℕ) (j : ℕ) (hs : sep I)
    (hl : ∀ i ∈ I, L i ≤ 9) : (cover I L j).card ≤ 3 := by
  apply le_trans _ (card_range 3).le
  apply card_le_card_of_injOn (fun i => (j-i)/3)
  · intro i hi
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hi
    have := hl i ha
    exact mem_range.mpr (show (j-i)/3 < 3 by omega)
  · intro i hi k hk e
    obtain ⟨ha,hb,_⟩ := mem_filter.mp hi
    obtain ⟨hc,hd,_⟩ := mem_filter.mp hk
    change (j-i)/3 = (j-k)/3 at e
    have h1 := hs i ha k hc
    have h2 := hs k hc i ha
    omega

lemma seven (I Y : Finset ℕ) (j : ℕ) (hs : sep I)
    (ht : ∀ i ∈ I, i+3 ∈ I → i+6 ∈ I → i ∈ Y)
    (hne : j ∉ Y.image (fun i => i+6)) :
    (cover I (fun _ => 7) j).card ≤ 2 := by
  let T := cover I (fun _ => 7) j
  by_contra! h
  change 2 < T.card at h
  have hn : T.Nonempty := card_pos.mp (by omega)
  let i := T.min' hn
  have hi : i ∈ T := min'_mem _ _
  have hc := card_erase_add_one hi
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (T.erase i).card by omega)
  have lower : ∀ x ∈ T.erase i, i+3 ≤ x ∧ x ≤ j ∧ x ∈ I := by
    intro x hx
    obtain ⟨he,hm⟩ := mem_erase.mp hx
    have hle : i ≤ x := min'_le _ _ hm
    exact ⟨hs i (mem_filter.mp hi).1 x (mem_filter.mp hm).1 (by omega),
      (mem_filter.mp hm).2.1,(mem_filter.mp hm).1⟩
  obtain ⟨ha1,ha2,ha3⟩ := lower a ha
  obtain ⟨hb1,hb2,hb3⟩ := lower b hb
  have h1 := hs a ha3 b hb3
  have h2 := hs b hb3 a ha3
  have h3 : j < i+7 := (mem_filter.mp hi).2.2
  have h4 : i+3 ∈ I := by
    rcases show i+3=a ∨ i+3=b by omega with e|e
    · rwa [e]
    · rwa [e]
  have h5 : i+6 ∈ I := by
    rcases show i+6=a ∨ i+6=b by omega with e|e
    · rwa [e]
    · rwa [e]
  exact hne (mem_image.mpr ⟨i,ht i (mem_filter.mp hi).1 h4 h5,by omega⟩)


lemma local_cost (p h i l r : ℕ) (ha : aligned p ⟨i,r⟩) (hle : l ≤ r) :
    l*h ≤ 2*p + ∑ j ∈ Ico i (i+l), (h-span j) := by
  have aux : ∀ m : ℕ, m*h+a i+a (i+1) ≤
      a (i+m)+a (i+m+1)+(∑ j ∈ Ico i (i+m), (h-span j)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc i m 1,sum_Ico_succ_top (by omega),Nat.succ_mul]
      have h1 : a (i+m) < a (i+m+1) := monoA (by omega)
      have h2 : a (i+m+1) < a (i+m+1+1) := monoA (by omega)
      unfold span gap at *
      omega
  have hh := aux l
  have h1 := monoA.monotone (show i+l ≤ i+r by omega)
  have h2 := monoA.monotone (show i+l+1 ≤ i+r+1 by omega)
  simp only [aligned,matchAt] at ha
  omega

lemma aggregate (p h n : ℕ) (I : Finset ℕ) (L : ℕ → ℕ)
    (ok : ∀ i ∈ I, i+L i ≤ n ∧ L i*h ≤ 2*p + ∑ j ∈ Ico i (i+L i), (h-span j)) :
    (∑ i ∈ I, L i)*h ≤ I.card*(2*p) + ∑ j ∈ range n, (cover I L j).card*(h-span j) := by
  have hx : ∀ i ∈ I, L i*h ≤ 2*p +
      ∑ j ∈ range n, if i ≤ j ∧ j < i+L i then h-span j else 0 := by
    intro i hi
    have e : ((range n).filter fun j => i ≤ j ∧ j < i+L i) = Ico i (i+L i) := by
      ext j
      have := (ok i hi).1
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    rw [← sum_filter,e]
    exact (ok i hi).2
  have hh := sum_le_sum hx
  rw [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,sum_comm] at hh
  apply le_trans hh
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro j _
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact le_rfl

theorem extended (p h n : ℕ) (I Y : Finset ℕ)
    (hs : sep I) (sub : Y ⊆ I)
    (ht : ∀ i ∈ I, i+3 ∈ I → i+6 ∈ I → i ∈ Y)
    (ok : ∀ i ∈ I, i+7 ≤ n ∧ 7*h ≤ 2*p + ∑ j ∈ Ico i (i+7), (h-span j))
    (more : ∀ i ∈ Y, i+9 ≤ n ∧ 9*h ≤ 2*p + ∑ j ∈ Ico i (i+9), (h-span j)) :
    126*h*I.card ≤ 36*p*I.card + 7*h^3 := by
  let T := Y.image fun i => i+6
  have h1 := aggregate p h n I (fun _ => 7) ok
  rw [sum_const,smul_eq_mul] at h1
  have u : ∀ j ∈ range n, (cover I (fun _ => 7) j).card*(h-span j) ≤
      2*(h-span j) + if j ∈ T then h else 0 := by
    intro j _
    split
    · have hc := nine I (fun _ => 7) j hs (by intros; omega)
      nlinarith [Nat.sub_le h (span j)]
    · rename_i he
      exact (Nat.mul_le_mul_right _ (seven I Y j hs ht he)).trans (Nat.le_add_right _ _)
  have hu := sum_le_sum u
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at hu
  have ct : ((range n).filter fun j => j ∈ T).card ≤ Y.card :=
    (card_le_card (show ((range n).filter fun j => j ∈ T) ⊆ T from
      fun _ hj => (mem_filter.mp hj).2)).trans card_image_le
  let L := fun i => 7 + if i ∈ Y then 2 else 0
  have hy : ∀ i ∈ I, i+L i ≤ n ∧ L i*h ≤ 2*p + ∑ j ∈ Ico i (i+L i), (h-span j) := by
    intro i hi
    unfold L
    by_cases e : i ∈ Y
    · rw [if_pos e]; exact more i e
    · rw [if_neg e]; exact ok i hi
  have h2 := aggregate p h n I L hy
  have es : (∑ i ∈ I, L i) = I.card*7+Y.card*2 := by
    have he : (I.filter fun i => i ∈ Y) = Y := by
      ext i
      exact mem_filter.trans ⟨fun e => e.2,fun e => ⟨sub e,e⟩⟩
    unfold L
    rw [sum_add_distrib,← sum_filter,he,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  rw [es] at h2
  have h3 : (∑ j ∈ range n, (cover I L j).card*(h-span j)) ≤ 3*Z n h := by
    unfold Z
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    exact Nat.mul_le_mul_right _ (nine I L j hs (by intro i _; unfold L; split <;> omega))
  have hd := deficit n h
  unfold Z at h3 hd
  linarith only [h1,hu,Nat.mul_le_mul_right h ct,h2,h3,hd,Nat.zero_le h]


theorem hole (p i l : ℕ) (hl : 0 < l) (ha : aligned p ⟨i,l⟩) (j : ℕ) :
    ¬ matchAt p (i+2) j := by
  intro he
  have hr : gap (i+1) < gap (i+l+1) :=
    row i (i+l) (by omega) (copied p _ ha).symm
  have h1 : a (i+1) < a (i+2) := monoA (by omega)
  have h2 : a (i+l+1) < a (i+l+2) := monoA (by omega)
  have h3 : a (i+l+1) = a (i+1)+p := ha.2
  unfold matchAt at he
  change a (i+2)-a (i+1) < a (i+l+2)-a (i+l+1) at hr
  have h4 := monoA.lt_iff_lt.mp (show a (i+l+1) < a j by omega)
  have h5 := monoA.lt_iff_lt.mp (show a j < a (i+l+2) by omega)
  omega

theorem seven_bound (p h n : ℕ) (I : Finset ℕ) (L : ℕ → ℕ)
    (ok : ∀ i ∈ I, aligned p ⟨i,L i⟩ ∧ 7 ≤ L i ∧ i+L i ≤ n)
    (next : ∀ i ∈ I, i+3 ∈ I → L (i+3)+1 = L i) :
    126*h*I.card ≤ 36*p*I.card + 7*h^3 := by
  let Y := I.filter fun i => 9 ≤ L i
  have hs : sep I := by
    intro i hi j hj h
    obtain ⟨ha,hb,_⟩ := ok i hi
    obtain ⟨hc,_,_⟩ := ok j hj
    have hx := hole p i (L i) (by omega) ha
    by_contra! ht
    rcases show j=i+1 ∨ j=i+2 by omega with e|e
    · have he : matchAt p (j+1) (j+L j+1) := hc.2
      rw [show j+1=i+2 by omega] at he
      exact hx _ he
    · have he : matchAt p j (j+L j) := hc.1
      rw [e] at he
      exact hx _ he
  apply extended p h n I Y hs (filter_subset _ _)
  · intro i hi h3 h6
    have a1 := next i hi h3
    have a2 := next (i+3) h3 h6
    change L (i+6)+1=L (i+3) at a2
    have a3 := (ok _ h6).2.1
    exact mem_filter.mpr ⟨hi,by omega⟩
  · intro i hi
    obtain ⟨ha,hb,hc⟩ := ok i hi
    exact ⟨by omega,local_cost p h i 7 (L i) ha hb⟩
  · intro i hi
    obtain ⟨hm,hl⟩ := mem_filter.mp hi
    obtain ⟨ha,_,hc⟩ := ok i hm
    exact ⟨by omega,local_cost p h i 9 (L i) ha hl⟩

#print axioms drop
#print axioms drop_four
#print axioms drift
#print axioms fives
#print axioms short_chain
#print axioms regular_link
#print axioms deficit
#print axioms extended
#print axioms hole
#print axioms seven_bound
end
end OMA.S_oeis_a399492
