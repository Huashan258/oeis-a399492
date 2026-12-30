import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sigma

/-
Repeated queries in a high band for OEIS A399492. Finite estimates, not a proof of the conjecture.
The sequence definition below is from lefttosolve2/open-math-agents,
statements/oeis-a399492.lean (credit @gblacher2).
The adjacent sum counting argument is related to the work of @Mikurox,
Left to Solve notes #3237079 and #3240401.
Extends the sequence setup of Overlap.lean (9d92cfb). Author account: Huashan258. Developed with Codex.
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


abbrev Block := ℕ × ℕ

def wide (x : ℕ) (z : Block) : Prop :=
  z.1+1 < z.2 ∧ a z.2 = a z.1 + x

def marked (D : ℕ) (S : Finset ℕ) (i : ℕ) : Prop :=
  gap i ≤ D → gap i ∈ S ∧ D < gap (i+1) ∧ D < gap (i-1)

def cleanEnds (D : ℕ) (S : Finset ℕ) (z : Block) :=
  marked D S z.1 ∧ marked D S (z.2-1)

def tag (D i : ℕ) := if gap i ≤ D then gap i else 0
def key (D : ℕ) (z : Block) := (tag D z.1, tag D (z.2-1))
def readKey (x : ℕ) (c : Block) : Block :=
  if c.1 = 0 then (x-c.2,c.2) else (c.1,x-c.1-c.2)

lemma nextA (i : ℕ) : a (i+1) = a i + gap i := by
  have : a i < a (i+1) := monoA (Nat.lt_succ_self i)
  unfold gap
  omega

lemma label_pos (i : ℕ) : 0 < gap i := Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self i))

lemma shape {D x : ℕ} {S : Finset ℕ} {z : Block} (hx : x ≤ 2*D)
    (hz : wide x z) (hc : cleanEnds D S z) :
    key D z ≠ (0,0) ∧ readKey x (key D z) = (gap z.1,gap (z.1+1)) := by
  obtain ⟨l,r⟩ := z
  obtain ⟨a1,a2⟩ := hz
  obtain ⟨b1,b2⟩ := hc
  simp only [marked] at b1 b2
  change l+1 < r at a1
  change a r = a l+x at a2
  have c := nextA l
  have e : a r = a (r-1) + gap (r-1) := by
    have t := nextA (r-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)] at t
  have h := monoA.monotone (show l+1 ≤ r-1 by omega)
  have f := nextA (l+1)
  have u := label_pos l
  have v := label_pos (r-1)
  simp only [key,tag,readKey]
  by_cases i : gap l ≤ D
  · have y := (b1 i).2.1
    by_cases j : gap (r-1) ≤ D
    case neg =>
      have k : r-1 = l+1 := by
        by_contra bad
        have := monoA.monotone (show l+1+1 ≤ r-1 by omega)
        omega
      simp only [if_pos i,if_neg j,if_neg u.ne',Prod.mk.injEq,ne_eq]
      rw [k] at e
      constructor <;> simp_all only [true_and,and_true] <;> omega
    simp only [if_pos i,if_pos j,if_neg u.ne',Prod.mk.injEq,ne_eq]
    constructor
    · omega
    refine ⟨trivial,?_⟩
    have t := (b2 j).2.2
    have k : r = l+3 := by
      by_cases eq : r = l+1+1
      · rw [show r-1=l+1 by omega] at j
        omega
      by_contra bad
      have g := nextA (r-1-1)
      rw [show r-1-1+1=r-1 by omega] at g
      have := monoA.monotone (show l+1+1 ≤ r-1-1 by omega)
      omega
    rw [show r-1=l+1+1 by omega] at e ⊢
    omega
  · have j : gap (r-1) ≤ D := by omega
    have t := (b2 j).2.2
    have k : r-1 = l+1 := by
      by_contra bad
      have g := nextA (r-1-1)
      rw [show r-1-1+1=r-1 by omega] at g
      have := monoA.monotone (show l+1 ≤ r-1-1 by omega)
      omega
    simp only [if_neg i,if_pos j,if_true,Prod.mk.injEq,ne_eq]
    rw [k] at e v ⊢
    constructor <;> simp_all only [true_and,and_true] <;> omega


open Classical

lemma key_bound {D x : ℕ} {S : Finset ℕ} (A : Finset Block)
    (hx : x ≤ 2*D) (ha : ∀ z ∈ A, wide x z ∧ cleanEnds D S z) :
    A.card ≤ S.card^2 + 2*S.card := by
  let T := insert 0 S
  have f : ∀ i, marked D S i → tag D i ∈ T := by
    intro i hi
    unfold tag
    split
    · exact mem_insert_of_mem (hi (by assumption)).1
    · exact mem_insert_self _ _
  have h : A.card ≤ ((T ×ˢ T).erase (0,0)).card := by
    apply card_le_card_of_injOn (key D)
    · intro z hz
      obtain ⟨b,c⟩ := ha z hz
      exact mem_erase.mpr ⟨(shape hx b c).1,mem_product.mpr ⟨f _ c.1,f _ c.2⟩⟩
    · intro u hu v hv eq
      obtain ⟨b,c⟩ := ha u hu
      obtain ⟨d,e⟩ := ha v hv
      have ht := congrArg (readKey x) eq
      rw [(shape hx b c).2,(shape hx d e).2] at ht
      have he : u.1 = v.1 := adjacent_unique ht
      exact Prod.ext he (monoA.injective (by rw [b.2,d.2,he]))
  have hm : (0,0) ∈ T ×ˢ T := mem_product.mpr ⟨mem_insert_self _ _,mem_insert_self _ _⟩
  have t : T.card ≤ S.card+1 := card_insert_le _ _
  have e := card_erase_add_one hm
  rw [card_product] at e
  nlinarith [Nat.mul_le_mul t t]

noncomputable def region (l r D : ℕ) (S : Finset ℕ) :=
  (Icc l r).filter fun i => ¬ marked D S i

def inside (l r x : ℕ) :=
  (hits (r+1) x).filter fun z => l ≤ z.1 ∧ z.1+1 < z.2

lemma hit_eq {r x : ℕ} {z : Block} (hz : z ∈ hits r x) :
    z.1 < z.2 ∧ z.2 ≤ r ∧ a z.2 = a z.1 + x := by
  obtain ⟨g,u,v⟩ := mem_filter.mp hz
  have := mem_range.mp (mem_product.mp g).2
  have := monoA u
  omega

lemma inside_bound (l r x D : ℕ) (S : Finset ℕ) (hx : x ≤ 2*D) :
    (inside l r x).card ≤ S.card^2 + 2*S.card + 2*(region l r D S).card := by
  let A := inside l r x
  let B := region l r D S
  let C := A.filter (cleanEnds D S)
  let U := A.filter fun z => z.1 ∈ B
  let V := A.filter fun z => z.2-1 ∈ B
  have h : ∀ z ∈ A, l ≤ z.1 ∧ z.2 ≤ r+1 ∧ wide x z := by
    intro z hz
    obtain ⟨a0,b,c⟩ := mem_filter.mp hz
    obtain ⟨_,u,v⟩ := hit_eq a0
    exact ⟨b,u,c,v⟩
  have sub : A ⊆ C ∪ U ∪ V := by
    intro z hz
    obtain ⟨p,q,t,e⟩ := h z hz
    by_cases m : marked D S z.1
    · by_cases n : marked D S (z.2-1)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz,m,n⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hz,mem_filter.mpr ⟨mem_Icc.mpr (by omega),n⟩⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
      ⟨hz,mem_filter.mpr ⟨mem_Icc.mpr (by omega),m⟩⟩))
  have hc : C.card ≤ S.card^2+2*S.card :=
    key_bound C hx fun z hz => ⟨(h z (mem_filter.mp hz).1).2.2,(mem_filter.mp hz).2⟩
  have hu : U.card ≤ B.card := by
    apply card_le_card_of_injOn Prod.fst (fun _ hz => (mem_filter.mp hz).2)
    intro u au v av e
    have t := (h u (mem_filter.mp au).1).2.2.2
    have s := (h v (mem_filter.mp av).1).2.2.2
    exact Prod.ext e (monoA.injective (by rw [t,s,e]))
  have hv : V.card ≤ B.card := by
    apply card_le_card_of_injOn (fun z : Block => z.2-1) (fun _ hz => (mem_filter.mp hz).2)
    intro u au v av e
    obtain ⟨t,s⟩ := (h u (mem_filter.mp au).1).2.2
    obtain ⟨y,z⟩ := (h v (mem_filter.mp av).1).2.2
    change u.2-1 = v.2-1 at e
    have k : u.2 = v.2 := by omega
    rw [k,z] at s
    exact Prod.ext (monoA.injective (by omega)) k
  change A.card ≤ _ + 2*B.card
  have := card_le_card sub
  have := card_union_le C U
  have := card_union_le (C ∪ U) V
  omega

#print axioms inside_bound

def copies (l r x : ℕ) := (Icc l r).filter fun i => gap i = x

lemma response_count (i j x : ℕ) (hi : gap i = x) (hj : gap j = x) :
    gap (j+1) ≤ gap (i+1) + (copies (i+1) j x).card + (inside (i+1) j x).card := by
  have sub : hits (j+1) x ⊆ hits (i+1) x ∪
      (copies (i+1) j x).image (fun k => (k,k+1)) ∪ inside (i+1) j x := by
    intro z hz
    obtain ⟨p,q,e⟩ := hit_eq hz
    by_cases h : z.2 ≤ i+1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,(mem_filter.mp hz).2⟩))
    have u : i+1 ≤ z.1 := by
      by_contra bad
      have := monoA.monotone (show z.1 ≤ i by omega)
      have := monoA (show i+1 < z.2 by omega)
      have := nextA i
      omega
    by_cases t : z.1+1 < z.2
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,u,t⟩)
    have w : z.2 = z.1+1 := by omega
    have a0 := nextA z.1
    rw [w] at e
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨z.1,mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega⟩,Prod.ext rfl w.symm⟩))
  have h := (card_le_card sub).trans (card_union_le _ _)
  have g := card_union_le (hits (i+1) x) ((copies (i+1) j x).image (fun k => (k,k+1)))
  have f : ((copies (i+1) j x).image (fun k => (k,k+1))).card ≤ (copies (i+1) j x).card :=
    card_image_le
  have a1 := step i
  have a2 := step j
  rw [hi] at a1
  rw [hj] at a2
  change a (j+2) - a (j+1) ≤ a (i+2) - a (i+1) + _ + _
  omega

theorem return_band (i j x D : ℕ) (S : Finset ℕ)
    (hi : gap i = x) (hj : gap j = x) (hx : x ≤ 2*D) :
    gap (j+1) ≤ gap (i+1) + (copies (i+1) j x).card +
      (S.card^2 + 2*S.card + 2*(region (i+1) j D S).card) :=
  (response_count i j x hi hj).trans (Nat.add_le_add_left (inside_bound _ _ _ _ _ hx) _)

#print axioms return_band
/- Adapted from Density.lean. -/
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

lemma packSpans (T : Finset ℕ) (M k : ℕ) (hk : 0 < k)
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

lemma subsetCost (J : Finset ℕ) (M S : ℕ) (hs : 0 < S) (hn : J.card ≤ S^2) :
    (∑ i ∈ J, 2*M / span2 i) ≤ 4*M*S := by
  let F := fun i => 2*M / span2 i
  let U := (J).filter fun i => span2 i < S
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
  have hbig : (∑ i ∈ J, F i) ≤ (∑ i ∈ U, F i) + J.card * (2*M/S) := by
    have hx : ∀ i ∈ J, F i ≤ (if span2 i < S then F i else 0) + 2*M/S := by
      intro i _
      split
      · exact Nat.le_add_right _ _
      · rw [zero_add]; exact Nat.div_le_div_left (by omega) hs
    have hu := sum_le_sum hx
    rw [sum_add_distrib, ← sum_filter, sum_const] at hu
    exact hu
  have bound : J.card * (2*M/S) ≤ S * (2*M) := by
    rw [sq] at hn
    apply (Nat.mul_le_mul_right _ hn).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  change (∑ i ∈ J, F i) ≤ _
  nlinarith


lemma clipped (T : Finset ℕ) (M k : ℕ) (hk : 0 < k)
    (len : ∀ i ∈ T, k ≤ span2 i)
    (diam : (∀ i ∈ T, ∀ j ∈ T, a j ≤ a i + M) ∨
      (∀ i ∈ T, ∀ j ∈ T, a (j+2) ≤ a (i+2) + M)) :
    T.card ≤ 2*M/k + 2 := by
  by_cases ht : T.Nonempty
  · rcases diam with d|d
    · let r := T.max' ht
      let U := T.filter fun i => i+2 ≤ r
      have b : U.card ≤ 2*M/k := by
        apply packSpans _ _ _ hk (fun i hi => len i (mem_filter.mp hi).1)
        intro i hi j hj
        exact (monoA.monotone (mem_filter.mp hj).2).trans
          (d i (mem_filter.mp hi).1 r (max'_mem T ht))
      have sub : T ⊆ U ∪ {r-1,r} := by
        intro i hi
        have e : i ≤ r := le_max' T i hi
        simp only [U,mem_union,mem_filter,hi,mem_insert,mem_singleton,true_and]
        omega
      have f := (card_le_card sub).trans (card_union_le _ _)
      have := card_insert_le (r-1) ({r} : Finset ℕ)
      rw [card_singleton] at this
      omega
    · let l := T.min' ht
      let U := T.filter fun i => l+2 ≤ i
      have b : U.card ≤ 2*M/k := by
        apply packSpans _ _ _ hk (fun i hi => len i (mem_filter.mp hi).1)
        intro i hi j hj
        exact (d l (min'_mem T ht) j (mem_filter.mp hj).1).trans
          (Nat.add_le_add_right (monoA.monotone (mem_filter.mp hi).2) _)
      have sub : T ⊆ U ∪ {l,l+1} := by
        intro i hi
        have e : l ≤ i := min'_le T i hi
        simp only [U,mem_union,mem_filter,hi,mem_insert,mem_singleton,true_and]
        omega
      have f := (card_le_card sub).trans (card_union_le _ _)
      have := card_insert_le l ({l+1} : Finset ℕ)
      rw [card_singleton] at this
      omega
  · simp [not_nonempty_iff_eq_empty.mp ht]

def smallSpans (J : Finset ℕ) (D : ℕ) := J.filter fun i => span2 i ≤ D

lemma sliceCost (J : Finset ℕ) (M D S : ℕ) (hs : 0 < S) (hd : M ≤ D)
    (hn : (smallSpans J D).card ≤ S^2) :
    (∑ i ∈ J, (2*M/span2 i+2)) ≤ 4*M*S + 3*J.card := by
  have h : ∀ i ∈ J, 2*M/span2 i+2 ≤ (if span2 i ≤ D then 2*M/span2 i else 0)+3 := by
    intro i _
    split
    · omega
    · have : 2*M/span2 i < 2 := (Nat.div_lt_iff_lt_mul (span_pos i)).mpr (by omega)
      omega
  have t := sum_le_sum h
  conv_rhs at t => rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm J.card]
  exact t.trans (Nat.add_le_add_right (subsetCost _ _ _ hs hn) _)

lemma orientedSlice (T : Finset Block) (x y : Block → ℕ) (J : Finset ℕ)
    (M D S : ℕ) (hs : 0 < S) (hd : M ≤ D) (hn : (smallSpans J D).card ≤ S^2)
    (small : ∀ z ∈ T, x z ∈ J ∧ span2 (x z) ≤ span2 (y z))
    (inj : ∀ z ∈ T, ∀ w ∈ T, x z = x w → y z = y w → z = w)
    (diam : (∀ z ∈ T, ∀ w ∈ T, x z = x w → a (y z) ≤ a (y w)+M) ∨
      (∀ z ∈ T, ∀ w ∈ T, x z = x w → a (y z+2) ≤ a (y w+2)+M)) :
    T.card ≤ 4*M*S+3*J.card := by
  have hm : Set.MapsTo x ↑T ↑J := fun z hz => (small z hz).1
  rw [card_eq_sum_card_fiberwise hm]
  apply le_trans _ (sliceCost J M D S hs hd hn)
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
  apply clipped _ _ _ (span_pos i)
  · intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    rw [← h2]
    exact (small _ h1).2
  rcases diam with d|d
  · left
    intro j hj k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    obtain ⟨h3,h4⟩ := mem_filter.mp hw
    exact d _ h3 _ h1 (h4.trans h2.symm)
  · right
    intro j hj k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    obtain ⟨h3,h4⟩ := mem_filter.mp hw
    exact d _ h3 _ h1 (h4.trans h2.symm)

#print axioms orientedSlice

theorem band_pack (T : Finset Block) (J : Finset ℕ) (b M D S : ℕ)
    (hs : 0 < S) (hd : M ≤ D) (hn : (smallSpans J D).card ≤ S^2)
    (valid : ∀ z ∈ T, z.1+2 ≤ z.2 ∧ z.1 ∈ J ∧ z.2-2 ∈ J ∧
      a z.1+b ≤ a z.2 ∧ a z.2 ≤ a z.1+b+M) :
    T.card ≤ 8*M*S + 6*J.card := by
  let x := fun z : Block => z.1
  let y := fun z : Block => z.2-2
  have eq : ∀ z ∈ T, y z + 2 = z.2 := by
    intro z hz
    have := (valid z hz).1
    unfold y
    omega
  have inj : ∀ z ∈ T, ∀ w ∈ T, x z = x w → y z = y w → z = w := by
    intro z hz w hw h1 h2
    exact Prod.ext h1 (by rw [← eq z hz, ← eq w hw, h2])
  let L := fun z => span2 (x z) ≤ span2 (y z)
  have hl : (T.filter L).card ≤ 4*M*S+3*J.card := by
    apply orientedSlice _ x y J M D S hs hd hn
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact ⟨(valid z h1).2.1,h2⟩
    · exact fun z hz w hw => inj z (mem_filter.mp hz).1 w (mem_filter.mp hw).1
    · right
      intro z hz w hw he
      have h := (mem_filter.mp hz).1
      have k := (mem_filter.mp hw).1
      rw [eq z h,eq w k]
      change z.1 = w.1 at he
      have := congrArg a he
      have := (valid z h).2.2.2
      have := (valid w k).2.2.2
      omega
  have hr : (T.filter (fun z => ¬ L z)).card ≤ 4*M*S+3*J.card := by
    apply orientedSlice _ y x J M D S hs hd hn
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact ⟨(valid z h1).2.2.1,(lt_of_not_ge h2).le⟩
    · exact fun z hz w hw e f => inj z (mem_filter.mp hz).1 w (mem_filter.mp hw).1 f e
    · left
      intro z hz w hw he
      have h := (mem_filter.mp hz).1
      have k := (mem_filter.mp hw).1
      have e : z.2 = w.2 := by rw [← eq z h,← eq w k,he]
      have := congrArg a e
      have := (valid z h).2.2.2
      have := (valid w k).2.2.2
      unfold x
      omega
  have ht := card_filter_add_card_filter_not (s := T) L
  nlinarith

#print axioms band_pack

lemma band_all (X : Finset ℕ) (l r b M D S : ℕ) (hs : 0 < S) (hd : M ≤ D)
    (hn : (smallSpans (Icc l r) D).card ≤ S^2)
    (hx : ∀ x ∈ X, b ≤ x ∧ x ≤ b+M) :
    (∑ x ∈ X, ((copies l r x).card + (inside l r x).card)) ≤
      8*M*S + 7*(Icc l r).card := by
  have e : (∑ x ∈ X, (copies l r x).card) ≤ (Icc l r).card := by
    rw [← card_biUnion]
    · apply card_le_card
      intro i hi
      obtain ⟨x,_,h⟩ := mem_biUnion.mp hi
      exact (mem_filter.mp h).1
    · intro x _ y _ h
      exact disjoint_left.mpr fun _ hi hj => h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have f : (∑ x ∈ X, (inside l r x).card) ≤ 8*M*S + 6*(Icc l r).card := by
    rw [← card_biUnion]
    · apply band_pack _ _ b _ D _ hs hd hn
      intro z hz
      obtain ⟨x,g,h⟩ := mem_biUnion.mp hz
      obtain ⟨t,v,u⟩ := mem_filter.mp h
      obtain ⟨_,w,c⟩ := hit_eq t
      have := hx x g
      exact ⟨by omega,mem_Icc.mpr (by omega),mem_Icc.mpr (by omega),by omega,by omega⟩
    · intro x _ y _ h
      apply disjoint_left.mpr
      intro z hi hj
      have := (hit_eq (mem_filter.mp hi).1).2.2
      have := (hit_eq (mem_filter.mp hj).1).2.2
      omega
  rw [sum_add_distrib]
  omega

theorem delay (X : Finset ℕ) (l r b M D S : ℕ) (hs : 0 < S) (hd : M ≤ D)
    (hn : (smallSpans (Icc l r) D).card ≤ S^2)
    (hx : ∀ x ∈ X, b ≤ x ∧ x ≤ b+M)
    (i j : ℕ → ℕ) (hw : ∀ x ∈ X, l ≤ i x + 1 ∧ j x ≤ r ∧
      gap (i x) = x ∧ gap (j x) = x) :
    (∑ x ∈ X, (gap (j x+1) - gap (i x+1))) ≤ 8*M*S + 7*(Icc l r).card := by
  apply le_trans _ (band_all X l r b M D S hs hd hn hx)
  apply sum_le_sum
  intro x h
  obtain ⟨a1,a2,a3,a4⟩ := hw x h
  have e : copies (i x+1) (j x) x ⊆ copies l r x := by
    intro k hk
    obtain ⟨w,u⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨Icc_subset_Icc a1 a2 w,u⟩
  have f : inside (i x+1) (j x) x ⊆ inside l r x := by
    intro z hz
    obtain ⟨w,u,v⟩ := mem_filter.mp hz
    obtain ⟨g,h1,h2⟩ := mem_filter.mp w
    have := mem_range.mp (mem_product.mp g).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,h1,h2⟩,by omega,v⟩
  have := card_le_card e
  have := card_le_card f
  have := response_count (i x) (j x) x a3 a4
  omega

#print axioms delay
/- Frequency accounting from Overlap.lean, retaining the square term. -/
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


def L (n : ℕ) := ∑ i ∈ range n, extra i

lemma total_gap (n : ℕ) : (∑ i ∈ range n, gap i) = a n := by
  have h : ∑ i ∈ range n, gap i = a n - a 0 := sum_range_tsub monoA.monotone _
  simpa only [show a 0 = 0 from rfl, Nat.sub_zero] using h





def income (i p : ℕ) := ∑ j ∈ (range i).filter (fun j => gap j = p), (prior j + 1)
def slack (i p : ℕ) := 2*income i p - (freq i p)^2

lemma slack_eq (i p : ℕ) : slack i p + (freq i p)^2 = 2*income i p := by
  let T := (range i).filter fun j => gap j = p
  let r := fun j => prior j + 1
  have hinj : Set.InjOn r ↑T := by
    intro a ha b hb h
    exact prior_inj i p ha hb (Nat.add_right_cancel h)
  have h := square_card (T.image r) (by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact Nat.succ_pos _)
  rw [card_image_of_injOn hinj,sum_image hinj] at h
  exact Nat.sub_add_cancel h


lemma slack_bound (i p : ℕ) : slack i p ≤ 2*L i+5*i+2 := by
  let T := insert p ((range i).image gap)
  have hm : ∀ j ∈ range i, gap j ∈ T :=
    fun j hj => mem_insert_of_mem (mem_image_of_mem gap hj)
  have hs := sum_congr (s₁ := T) (s₂ := T) rfl (fun d _ => slack_eq i d)
  rw [sum_add_distrib, ← mul_sum] at hs
  have h1 : slack i p ≤ ∑ d ∈ T, slack i d :=
    single_le_sum (f := slack i) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)
  have h2 : E i ≤ ∑ d ∈ T, (freq i d)^2 := by
    rw [E_sq]
    exact sum_le_sum_of_subset (subset_insert _ _)
  have h3 : (∑ d ∈ T, income i d) ≤ a (i+1)+i := by
    unfold income
    rw [sum_fiberwise_of_maps_to hm,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
    have ht : (∑ j ∈ range (i+1), prior j) = a i := by
      rw [sum_range_succ'];simp [prior,total_gap]
    rw [sum_range_succ] at ht
    have hlt : a i < a (i+1) := monoA (Nat.lt_succ_self i)
    omega
  have h4 : 2*a (i+1) = 2 + 3*i + E i + 2*L i := identity i
  omega


def incomingSet (n p : ℕ) :=
  ((range n).filter fun j => gap j = p).image prior


theorem holes_square (n p U : ℕ) (B : Finset ℕ)
    (hm : ∀ x ∈ B, x ≤ U ∧ x ∉ incomingSet n p) :
    B.card^2 + 2*B.card*freq n p ≤ 2*B.card*(U+1) + slack n p := by
  let T := (range n).filter fun j => gap j = p
  let R := incomingSet n p
  have hd : Disjoint R B := disjoint_left.mpr (fun {_} hr hb => (hm _ hb).2 hr)
  have hi : Function.Injective (fun x : ℕ => x+1) := fun _ _ he => Nat.add_right_cancel he
  have h := square_card ((R ∪ B).image (fun x : ℕ => x+1)) (by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact Nat.succ_pos _)
  rw [card_image_of_injective _ hi,sum_image hi.injOn,card_union_of_disjoint hd,
    sum_union hd] at h
  have hr : R.card = freq n p := card_image_of_injOn (prior_inj n p)
  have he : ∑ x ∈ R, (x+1) = income n p := by
    unfold R incomingSet
    rw [sum_image (prior_inj n p)]
    rfl
  rw [hr,he] at h
  have hb : ∑ x ∈ B, (x+1) ≤ B.card*(U+1) := by
    have hh := sum_le_sum (s := B) (fun x hx => Nat.add_le_add_right (hm x hx).1 1)
    simpa only [sum_const,smul_eq_mul] using hh
  nlinarith only [h,hb,slack_eq n p]



lemma deficit (n p H : ℕ) (hh : slack n p ≤ H^2) :
    ((range (freq n p)) \ incomingSet n p).card ≤ H ∧
    (incomingSet n p \ range (freq n p)).card ≤ H := by
  have eq : (incomingSet n p).card = (range (freq n p)).card := by
    rw [card_range]
    exact card_image_of_injOn (prior_inj n p)
  have a : ((range (freq n p)) \ incomingSet n p).card ≤ H := by
    by_cases hp : freq n p = 0
    · simp [hp]
    have t := holes_square n p (freq n p-1) (range (freq n p) \ incomingSet n p) (by
      intro x hx
      obtain ⟨u,v⟩ := mem_sdiff.mp hx
      exact ⟨Nat.le_sub_one_of_lt (mem_range.mp u),v⟩)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ freq n p)] at t
    nlinarith
  refine ⟨a,?_⟩
  rw [card_sdiff_comm eq]
  exact a

lemma arrived {n p x : ℕ} (h : x ∈ incomingSet n p) (hx : 0 < x) :
    ∃ i, i+1 < n ∧ gap i = x ∧ gap (i+1) = p := by
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  obtain ⟨g,t⟩ := mem_filter.mp hi
  cases i with
  | zero => simp [prior] at e; omega
  | succ k => exact ⟨k,mem_range.mp g,e,t⟩

theorem window_delay (l r n p q b M D S H : ℕ)
    (_hp : p < q) (hb : 0 < b) (hl : freq l p ≤ b)
    (hn : b+M ≤ freq n p) (hr : b+M ≤ freq r q)
    (hs : 0 < S) (hd : M ≤ D) (hw : (smallSpans (Icc l r) D).card ≤ S^2)
    (he : slack l p ≤ H^2) (hf : slack n p ≤ H^2) (hg : slack r q ≤ H^2) :
    (M-3*H)*(q-p) ≤ 8*M*S + 7*(Icc l r).card := by
  let R := range
  let B := Ico b (b+M)
  let F := (R (freq n p) \ incomingSet n p) ∪ (R (freq r q) \ incomingSet r q) ∪
    (incomingSet l p \ R (freq l p))
  let X := B \ F
  have bound : F.card ≤ 3*H := by
    have a := (deficit n p H hf).1
    have c := (deficit r q H hg).1
    have d := (deficit l p H he).2
    unfold F R
    apply le_trans (card_union_le _ _)
    apply le_trans (Nat.add_le_add (card_union_le _ _) d)
    omega
  have mass : M-3*H ≤ X.card := by
    have c : B.card = M := by simp [B]
    have t : B ⊆ X ∪ F := by
      intro x hx
      by_cases h : x ∈ F
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    have := (card_le_card t).trans (card_union_le _ _)
    omega
  have mem : ∀ x ∈ X, b ≤ x ∧ x ≤ b+M := fun x hx =>
    ⟨(mem_Ico.mp (mem_sdiff.mp hx).1).1,(mem_Ico.mp (mem_sdiff.mp hx).1).2.le⟩
  have pairs : ∀ x ∈ X, ∃ i j, l ≤ i+1 ∧ j ≤ r ∧ gap i = x ∧ gap j = x ∧
      gap (i+1) = p ∧ gap (j+1) = q := by
    intro x hx
    obtain ⟨h,t⟩ := mem_sdiff.mp hx
    obtain ⟨u,v⟩ := mem_Ico.mp h
    simp only [F,R,mem_union,mem_sdiff,mem_range] at t
    have a : x ∈ incomingSet n p := by by_contra bad; exact t (Or.inl (Or.inl ⟨by omega,bad⟩))
    have c : x ∈ incomingSet r q := by by_contra bad; exact t (Or.inl (Or.inr ⟨by omega,bad⟩))
    obtain ⟨i,_,hi,ei⟩ := arrived a (by omega)
    obtain ⟨j,hj,xj,ej⟩ := arrived c (by omega)
    have k : l ≤ i+1 := by
      by_contra bad
      exact t (Or.inr ⟨mem_image.mpr ⟨i+1,mem_filter.mpr
        ⟨mem_range.mpr (by omega),ei⟩,hi⟩,by omega⟩)
    exact ⟨i,j,k,by omega,hi,xj,ei,ej⟩
  choose! i j hij using pairs
  have a := delay X l r b M D S hs hd hw mem i j fun x hx => by
    obtain ⟨u,v,w,z,_⟩ := hij x hx
    exact ⟨u,v,w,z⟩
  have e : (∑ x ∈ X, (gap (j x+1)-gap (i x+1))) = ∑ _ ∈ X, (q-p) := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨_,_,_,_,c,d⟩ := hij x hx
    rw [c,d]
  rw [e,sum_const,smul_eq_mul] at a
  exact (Nat.mul_le_mul_right _ mass).trans a

#print axioms window_delay
lemma freq_mono (m n p : ℕ) (hm : m ≤ n) : freq m p ≤ freq n p :=
  card_le_card (filter_subset_filter _ (range_mono hm))


lemma response_eq (i : ℕ) : gap (i+1) = freq i (gap i)+2+extra i := by
  change a (i+2) - a (i+1) = _
  rw [step]
  have h := singleHits (i+1) (gap i)
  unfold extra
  rw [freqSucc,if_pos rfl] at h ⊢
  omega


lemma slack_pool (i : ℕ) (P : Finset ℕ) : (∑ p ∈ P, slack i p) ≤ 2*L i+5*i+2 := by
  let T := P ∪ (range i).image gap
  have hm : ∀ j ∈ range i, gap j ∈ T :=
    fun j hj => mem_union_right _ (mem_image_of_mem gap hj)
  have hs := sum_congr (s₁ := T) (s₂ := T) rfl (fun d _ => slack_eq i d)
  rw [sum_add_distrib, ← mul_sum] at hs
  have h1 : (∑ p ∈ P, slack i p) ≤ ∑ d ∈ T, slack i d :=
    sum_le_sum_of_subset subset_union_left
  have h2 : E i ≤ ∑ d ∈ T, (freq i d)^2 := by
    rw [E_sq]
    exact sum_le_sum_of_subset subset_union_right
  have h3 : (∑ d ∈ T, income i d) ≤ a (i+1)+i := by
    unfold income
    rw [sum_fiberwise_of_maps_to hm,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
    have ht : (∑ j ∈ range (i+1), prior j) = a i := by
      rw [sum_range_succ'];simp [prior,total_gap]
    rw [sum_range_succ] at ht
    have hlt : a i < a (i+1) := monoA (Nat.lt_succ_self i)
    omega
  have h4 : 2*a (i+1) = 2 + 3*i + E i + 2*L i := identity i
  omega


def bigJump (d i : ℕ) : Prop :=
  gap i + d ≤ gap (i+2) ∨ gap (i+2) + d ≤ gap i
instance (d i : ℕ) : Decidable (bigJump d i) := by unfold bigJump; infer_instance

def visits (l r p : ℕ) := (Ico l r).filter fun i => gap i = p
def jumps (l r p d : ℕ) := (visits l r p).filter (bigJump d)
def jumpWidth (i : ℕ) := gap (i+1)
def late (l r p : ℕ) := (visits l r p).filter fun i => freq r p ≤ jumpWidth i
def miss (t p : ℕ) := range (freq t p) \ incomingSet t p
def early (t p : ℕ) := incomingSet t p \ range (freq t p)
def waste (l r p : ℕ) := (late l r p).card + (miss r p).card + (early l p).card

lemma window_size (l r p : ℕ) (hl : l ≤ r) :
    (visits l r p).card + freq l p = freq r p := by
  have e : Ico l r ∪ range l = range r := by ext; simp; omega
  have h : Disjoint (Ico l r) (range l) := by
    apply disjoint_left.mpr
    intro i hi hj
    have := mem_Ico.mp hi
    have := mem_range.mp hj
    omega
  unfold visits freq
  conv_rhs => rw [← e,filter_union,card_union_of_disjoint
    (h.mono (filter_subset _ _) (filter_subset _ _))]

lemma late_sq (l r p : ℕ) :
    (late l r p).card^2 ≤ 4*(visits l r p).card + 2*∑ i ∈ visits l r p, extra i := by
  let A := late l r p
  let g := fun i => freq r p - freq i p
  have fact : ∀ i ∈ A, i < r ∧ gap i = p ∧ freq r p ≤ jumpWidth i := by
    intro i hi
    obtain ⟨t,c⟩ := mem_filter.mp hi
    exact ⟨(mem_Ico.mp (mem_filter.mp t).1).2,(mem_filter.mp t).2,c⟩
  have inc : ∀ i ∈ A, ∀ j, i < j → freq i p < freq j p := by
    intro i hi j h
    have := freq_mono (i+1) j p h
    rw [freqSucc,if_pos (fact i hi).2.1] at this
    omega
  have inj : Set.InjOn g ↑A := by
    intro i hi j hj e
    have := inc i hi r (fact i hi).1
    have := inc j hj r (fact j hj).1
    unfold g at e
    rcases lt_trichotomy i j with h|h|h
    · have := inc i hi j h; omega
    · exact h
    · have := inc j hj i h; omega
  have t := square_card (A.image g) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact Nat.sub_pos_of_lt (inc i hi r (fact i hi).1))
  rw [card_image_of_injOn inj,sum_image inj] at t
  have b : (∑ i ∈ A, g i) ≤ ∑ i ∈ A, (2 + extra i) := by
    apply sum_le_sum
    intro i hi
    have c : freq r p ≤ gap (i+1) := (fact i hi).2.2
    rw [response_eq,(fact i hi).2.1] at c
    unfold g
    omega
  have sub : A ⊆ visits l r p := filter_subset _ _
  rw [sum_add_distrib,sum_const,smul_eq_mul] at b
  change A.card^2 ≤ _
  linarith only [t,b,card_le_card sub,sum_le_sum_of_subset (f := extra) sub]

lemma waste_sq (l r p : ℕ) :
    (waste l r p)^2 ≤ 3*(4*(visits l r p).card + 2*(∑ i ∈ visits l r p, extra i) +
      slack r p + slack l p) := by
  have ds : ∀ t, (miss t p).card^2 ≤ slack t p ∧ (early t p).card^2 ≤ slack t p := by
    intro t
    have eq : (early t p).card = (miss t p).card := by
      unfold early miss
      apply card_sdiff_comm
      rw [card_range]
      exact card_image_of_injOn (prior_inj t p)
    rw [eq]
    by_cases hp : freq t p = 0
    · simp [miss,hp]
    have g := holes_square t p (freq t p-1) (miss t p) (by
      intro x hx
      obtain ⟨u,v⟩ := mem_sdiff.mp hx
      exact ⟨Nat.le_sub_one_of_lt (mem_range.mp u),v⟩)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ freq t p)] at g
    constructor <;> omega
  have cs := sum_mul_sq_le_sq_mul_sq (range 3) (fun _ => (1:ℕ))
    (fun i => if i=0 then (late l r p).card else if i=1 then (miss r p).card else (early l p).card)
  simp [sum_range_succ] at cs
  unfold waste
  nlinarith only [cs,late_sq l r p,(ds l).2,(ds r).1]

#print axioms waste_sq

lemma paid (l r p i : ℕ) (hv : i ∈ visits l r p)
    (h : ∃ k, l ≤ k+1 ∧ k+1 < r ∧ gap k = jumpWidth i ∧ gap (k+1) = p)
    (d : ℕ) (hd : bigJump d i) :
    d ≤ (copies l r (jumpWidth i)).card + (inside l r (jumpWidth i)).card := by
  obtain ⟨k,hk,kr,ke,kp⟩ := h
  obtain ⟨t,g⟩ := mem_filter.mp hv
  obtain ⟨u,v⟩ := mem_Ico.mp t
  let x := jumpWidth i
  have bound : ∀ y z, l ≤ y+1 → z ≤ r → gap y = x → gap z = x →
      gap (z+1) ≤ gap (y+1) + (copies l r x).card + (inside l r x).card := by
    intro y z b c e f
    have s : copies (y+1) z x ⊆ copies l r x :=
      fun j hj => mem_filter.mpr ⟨Icc_subset_Icc b c (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
    have t0 : inside (y+1) z x ⊆ inside l r x := by
      intro j hj
      obtain ⟨w,h1,h2⟩ := mem_filter.mp hj
      obtain ⟨q,h3,h4⟩ := mem_filter.mp w
      have := mem_range.mp (mem_product.mp q).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,h3,h4⟩,by omega,h2⟩
    have := response_count y z x e f
    have := card_le_card s
    have := card_le_card t0
    omega
  have a := bound k (i+1) hk (by omega) ke rfl
  have b := bound (i+1) k (by omega) (by omega) rfl ke
  change gap (i+1+1) ≤ _ at a
  change gap i + d ≤ gap (i+1+1) ∨ gap (i+1+1)+d ≤ gap i at hd
  change d ≤ (copies l r x).card + (inside l r x).card
  omega

theorem jump_local (l r p d D S : ℕ) (hl : l ≤ r)
    (hs : 0 < S) (hd : (visits l r p).card ≤ D) (hn : (smallSpans (Icc l r) D).card ≤ S^2) :
    d*(jumps l r p d).card ≤ d*waste l r p + 8*(visits l r p).card*S + 7*(Icc l r).card := by
  let T := jumps l r p d
  let A := T.image jumpWidth
  let F := (late l r p).image jumpWidth ∪ miss r p ∪ early l p
  let X := A \ F
  have inj : Set.InjOn jumpWidth ↑T := by
    intro i hi j hj e
    have vi := (mem_filter.mp (mem_filter.mp hi).1).2
    have vj := (mem_filter.mp (mem_filter.mp hj).1).2
    exact adjacent_unique (Prod.ext (vi.trans vj.symm) e)
  have size : T.card ≤ X.card + waste l r p := by
    have a : A.card = T.card := card_image_of_injOn inj
    have b : A ⊆ X ∪ F := by
      intro x hx
      by_cases h : x ∈ F
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    have c : F.card ≤ waste l r p :=
      (card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) _)
    have := (card_le_card b).trans (card_union_le _ _)
    omega
  have valid : ∀ x ∈ X, freq l p ≤ x ∧ x < freq r p ∧
      d ≤ (copies l r x).card + (inside l r x).card := by
    intro x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi,e⟩ := mem_image.mp u
    obtain ⟨vi,bi⟩ := mem_filter.mp hi
    obtain ⟨t,g⟩ := mem_filter.mp vi
    have a := freq_mono l i p (mem_Ico.mp t).1
    have z : x = freq i p+2+extra i := by rw [← e,jumpWidth,response_eq,g]
    have h : x < freq r p := by
      by_contra bad
      exact v (mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨vi,by omega⟩,e⟩)))
    have m : x ∈ incomingSet r p := by
      by_contra bad
      exact v (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_range.mpr h,bad⟩)))
    obtain ⟨k,kr,ke,kp⟩ := arrived m (by omega)
    have kl : l ≤ k+1 := by
      by_contra bad
      exact v (mem_union_right _ (mem_sdiff.mpr ⟨mem_image.mpr
        ⟨k+1,mem_filter.mpr ⟨mem_range.mpr (by omega),kp⟩,ke⟩,
        fun h0 => by have := mem_range.mp h0; omega⟩))
    refine ⟨by omega,h,?_⟩
    rw [← e]
    exact paid l r p i vi ⟨k,kl,kr,ke.trans e.symm,kp⟩ d bi
  have ws := window_size l r p hl
  have h := band_all X l r (freq l p) (visits l r p).card D S hs hd hn
    (fun x hx => by obtain ⟨a,b,_⟩ := valid x hx; omega)
  have t := (sum_le_sum (s := X) fun x hx => (valid x hx).2.2).trans h
  rw [sum_const,smul_eq_mul] at t
  change d*T.card ≤ _
  nlinarith only [t,Nat.mul_le_mul_left d size]

#print axioms jump_local

def rows (n : ℕ) := (range n).image gap
def visitsSum (l r : ℕ) (g : ℕ → ℕ) := ∑ i ∈ Ico l r, g i
def weight (d i : ℕ) := if bigJump d i then gap (i+1) else 0

lemma slice_pool (l r n : ℕ) (g : ℕ → ℕ) (hr : r ≤ n) :
    (∑ p ∈ rows n, ∑ i ∈ visits l r p, g i) = visitsSum l r g := by
  have hm : ∀ i ∈ Ico l r, gap i ∈ rows n := fun i hi => mem_image_of_mem _
    (mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 hr))
  exact sum_fiberwise_of_maps_to hm g

lemma cost_pool (l r n : ℕ) (hl : l ≤ r) (hr : r ≤ n) :
    ∑ p ∈ rows n, (waste l r p)^2 ≤ 18*L n + 42*n + 12 := by
  have b := sum_le_sum (s := rows n) fun p _ => waste_sq l r p
  have a : (∑ p ∈ rows n, (visits l r p).card) = r-l := by
    simpa [visitsSum] using slice_pool l r n (fun _ => 1) hr
  have c : visitsSum l r extra ≤ L n := sum_le_sum_of_subset fun i hi =>
    mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 hr)
  have e : L l ≤ L n := sum_le_sum_of_subset (range_mono (hl.trans hr))
  have f : L r ≤ L n := sum_le_sum_of_subset (range_mono hr)
  simp only [← mul_sum,sum_add_distrib,a,slice_pool l r n extra hr] at b
  have := slack_pool l (rows n)
  have := slack_pool r (rows n)
  omega

lemma global_waste (l r n C : ℕ) (hl : l ≤ r) (hr : r ≤ n)
    (hc : E n*(18*L n+42*n+12) ≤ C^2) :
    (∑ p ∈ rows n, freq n p * waste l r p) ≤ C := by
  have t := sum_mul_sq_le_sq_mul_sq (rows n) (freq n) (waste l r)
  have e : (∑ p ∈ rows n, (freq n p)^2) = E n := (E_sq n).symm
  rw [e] at t
  have b := t.trans ((Nat.mul_le_mul_left _ (cost_pool l r n hl hr)).trans hc)
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by omega) b

lemma freq_pool (l r n : ℕ) (hr : r ≤ n) :
    (∑ p ∈ rows n, freq n p * (visits l r p).card) =
    visitsSum l r (fun i => freq n (gap i)) := by
  rw [← slice_pool l r n _ hr]
  apply sum_congr rfl
  intro p _
  rw [show (∑ i ∈ visits l r p, freq n (gap i)) = ∑ _ ∈ visits l r p, freq n p from
    sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2],sum_const,smul_eq_mul,mul_comm]

lemma estimate_row (l r n p d : ℕ) (hr : r ≤ n) :
    (∑ i ∈ visits l r p, weight d i) ≤
      freq n p * (jumps l r p d).card + ∑ i ∈ visits l r p, (2+extra i) := by
  have t : ∀ i ∈ visits l r p, weight d i ≤ (if bigJump d i then freq n p else 0) +
      (2+extra i) := by
    intro i hi
    obtain ⟨v,e⟩ := mem_filter.mp hi
    have h := freq_mono i n p ((mem_Ico.mp v).2.le.trans hr)
    unfold weight
    split
    · rw [response_eq,e]; omega
    · omega
  have e := sum_le_sum t
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm] at e
  exact e

theorem weighted_window (l r n d S C : ℕ) (hl : l ≤ r) (hr : r ≤ n)
    (hs : 0 < S) (hw : (smallSpans (Icc l r) (r-l)).card ≤ S^2)
    (hc : E n*(18*L n+42*n+12) ≤ C^2) :
    d*visitsSum l r (weight d) ≤
      d*(C + visitsSum l r (fun i => 2+extra i)) +
      8*S*visitsSum l r (fun i => freq n (gap i)) + 7*(r-l+1)*n := by
  have a := sum_le_sum (s := rows n) fun p _ => estimate_row l r n p d hr
  rw [sum_add_distrib,slice_pool l r n _ hr,slice_pool l r n _ hr] at a
  have t : ∀ p ∈ rows n, d*(freq n p*(jumps l r p d).card) ≤
      d*(freq n p*waste l r p) + 8*S*(freq n p*(visits l r p).card) +
        7*(r-l+1)*freq n p := by
    intro p _
    have e : (visits l r p).card ≤ r-l := (card_filter_le _ _).trans (Nat.card_Ico _ _).le
    have g := Nat.mul_le_mul_left (freq n p) (jump_local l r p d _ S hl hs e hw)
    rw [Nat.card_Icc,show r+1-l=r-l+1 by omega] at g
    linarith only [g]
  have b := sum_le_sum t
  have f : (∑ p ∈ rows n, freq n p) = n := by
    simpa [rows] using (regroup n (fun _ => 1)).symm
  simp only [sum_add_distrib,← mul_sum,freq_pool l r n hr,f] at b
  linarith only [Nat.mul_le_mul_left d a,b,Nat.mul_le_mul_left d (global_waste l r n C hl hr hc)]

#print axioms weighted_window

def displaced (n d : ℕ) := ∑ i ∈ range n, weight d i

lemma paste (l r : ℕ) (hl : l ≤ r) (g : ℕ → ℕ) :
    (∑ i ∈ range l, g i) + visitsSum l r g = ∑ i ∈ range r, g i :=
  sum_range_add_sum_Ico g hl

theorem weighted_jumps (n d k t S C : ℕ)
    (ht : n ≤ k*t) (hs : t+1 ≤ S^2)
    (hc : E n*(18*L n+42*n+12) ≤ C^2) :
    d*displaced n d ≤ d*(k*C + 2*n + L n) + 8*S*E n + 7*(n+k)*n := by
  have pos : 0 < S := by by_contra h; rw [show S=0 by omega] at hs; simp at hs
  have aux : ∀ j m, m ≤ n → m ≤ j*t →
      d*(∑ i ∈ range m, weight d i) ≤
      d*(j*C+(∑ i ∈ range m, (2+extra i))) +
      8*S*(∑ i ∈ range m, freq n (gap i)) + 7*(m+j)*n := by
    intro j
    induction j with
    | zero =>
      intro m _ h
      simp at h
      subst m
      simp
    | succ j ih =>
      intro m hm e
      let l := m-t
      have hl : l ≤ m := Nat.sub_le _ _
      have h : m-l ≤ t := by unfold l; omega
      have u : l ≤ j*t := by rw [Nat.succ_mul] at e; unfold l; omega
      have f : (smallSpans (Icc l m) (m-l)).card ≤ S^2 := by
        apply le_trans (card_filter_le _ _)
        rw [Nat.card_Icc]
        omega
      have v := weighted_window l m n d S C hl hm pos f hc
      have b := ih l (hl.trans hm) u
      rw [← paste l m hl (weight d),← paste l m hl (fun i => 2+extra i),
        ← paste l m hl (fun i => freq n (gap i))]
      have z : 7*(m-l+1)*n + 7*(l+j)*n = 7*(m+j.succ)*n := by
        rw [← add_mul,← mul_add,show (m-l+1)+(l+j) = m+j.succ by omega]
      linarith only [b,v,z]
  have b := aux k n le_rfl ht
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_range,mul_comm n 2,← add_assoc] at b
  exact b

#print axioms weighted_jumps
/- Chain transport and the parametric reduction from Chains.lean. -/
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



lemma counted (n : ℕ) : a (n+1) ≤ n+1 +
    ∑ d ∈ (range n).image gap, freq n d * (hits (n+1) d).card := by
  simpa only [regroup n (fun d => (hits (n+1) d).card)] using boundByHits n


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



def dev (i : ℕ) :=
  10 * extra i - 9 * gap i

def D (n : ℕ) := ∑ i ∈ range n, dev i

def loss : ℕ → ℕ
  | 0 => 0
  | i+1 => dev i


def toll (n i : ℕ) := loss i + 10 * freq n (prior i) + 10

lemma band_cost (i n : ℕ) (hi : i < n) :
    10 * gap i ≤ 9 * prior i + toll n i := by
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
    omega

lemma freqBudget (n p : ℕ) :
    ∑ i ∈ (range n).filter (fun i => gap i = p), freq n (prior i) ≤ n := by
  let T := ((range n).filter fun i => gap i = p).image prior
  rw [← sum_image (prior_inj n p)]
  have h : ∑ d ∈ ((range n).image gap ∪ T), freq n d = n := by
    have hm : Set.MapsTo gap ↑(range n) ↑((range n).image gap ∪ T) :=
      fun i hi => mem_union_left _ (mem_image_of_mem gap hi)
    simpa [freq] using (card_eq_sum_card_fiberwise hm).symm
  exact le_trans (sum_le_sum_of_subset (subset_union_right (s₁ := (range n).image gap) (s₂ := T))) h.le




def earned : ℕ → ℕ
  | 0 => 0
  | i+1 => extra i



def encode (k p r : ℕ) :=
  let b := 10*p/9
  if b ≤ r then (r-b) + (r-b)/k + 1 else (k+1)*(b-r)

lemma omitted (k x y : ℕ) (hk : 0 < k) :
    x + x/k + 1 ≠ (k+1)*y := by
  have hl := Nat.div_mul_le_self x k
  have hu : x < (x/k+1)*k := by
    by_contra h
    have := (Nat.le_div_iff_mul_le hk).mpr (le_of_not_gt h)
    omega
  intro h
  by_cases he : y ≤ x/k
  · nlinarith only [hl,h,Nat.mul_le_mul_left (k+1) he]
  · nlinarith only [hu,h,Nat.mul_le_mul_left (k+1) (show x/k+1 ≤ y by omega)]

lemma encode_inj (k p : ℕ) (hk : 0 < k) : Function.Injective (encode k p) := by
  intro r s h
  simp only [encode] at h
  split at h <;> split at h
  · by_cases he : r ≤ s
    · have : (r-10*p/9)/k ≤ (s-10*p/9)/k := Nat.div_le_div_right (Nat.sub_le_sub_right he _)
      omega
    · have : (s-10*p/9)/k ≤ (r-10*p/9)/k := Nat.div_le_div_right (Nat.sub_le_sub_right (le_of_not_ge he) _)
      omega
  · exact absurd h (omitted _ _ _ hk)
  · exact absurd h.symm (omitted _ _ _ hk)
  · have := Nat.eq_of_mul_eq_mul_left (show 0 < k+1 by omega) h
    omega

lemma price (k p r w t : ℕ) (hw : w ≤ p) (hp : 10*p ≤ 9*r+t) (ht : 10 ≤ t) :
    9*k*encode k p r + 10*(k+1)*w ≤ 9*(k+1)*r + 2*(k+1)^2*t := by
  let b := 10*p/9
  change 9*k*(if b ≤ r then (r-b)+(r-b)/k+1 else (k+1)*(b-r)) + _ ≤ _
  have h1 : 9*b ≤ 10*p := by unfold b; omega
  have h2 : 10*w ≤ 9*b+8 := by unfold b; omega
  have h3 : (k+1)*t ≤ (k+1)^2*t := Nat.mul_le_mul_right _ (by nlinarith)
  split
  · rename_i h
    have ha : r-b+b = r := by omega
    nlinarith only [Nat.div_mul_le_self (r-b) k, h3, Nat.mul_le_mul_left (k+1) ht,
      congrArg (fun x => (k+1)*x) ha, Nat.mul_le_mul_left (k+1) h2, Nat.zero_le k]
  · rename_i h
    have h4 : 9*(b-r) ≤ t := by omega
    have h5 : 10*w ≤ 9*r+t := by omega
    have a1 := Nat.mul_le_mul_left (k*(k+1)) h4
    have a2 := Nat.mul_le_mul_left (k+1) h5
    nlinarith only [a1,a2,Nat.zero_le ((k+1)^2*t)]

lemma credit_cost (k n i : ℕ) (hi : i < n) :
    (9*k) * encode k (gap i) (prior i) + (10*(k+1)) * earned i ≤
      (9*(k+1)) * prior i + (2*(k+1)^2) * toll n i := by
  have he : earned i ≤ gap i := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      change extra i ≤ a (i+2) - a (i+1)
      rw [step]
      unfold extra
      omega
  have hh := band_cost i n hi
  have ht : 10 ≤ toll n i := by unfold toll; omega
  exact price k _ _ _ _ he hh ht

lemma group_flow (k : ℕ) (hk : 0 < k) (n p S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    (9*k) * (freq n p)^2 +
      (∑ i ∈ (range n).filter (fun i => gap i = p), (20*(k+1)) * earned i) ≤
      ∑ i ∈ (range n).filter (fun i => gap i = p),
        ((18*(k+1)) * prior i + (4*(k+1)^2) * loss i + (80*(k+1)^2)*S) := by
  let T := (range n).filter fun i => gap i = p
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_const]
  change (9*k) * T.card^2 + (20*(k+1)) * (∑ i ∈ T, earned i) ≤
      (18*(k+1)) * (∑ i ∈ T, prior i) + (4*(k+1)^2) * (∑ i ∈ T, loss i) + T.card*((80*(k+1)^2)*S)
  by_cases h : T.card ≤ S
  · have he : ∀ i ∈ T, 10 * earned i ≤ 9 * prior i + loss i := by
      intro i _
      cases i <;> simp only [earned, prior, loss, dev] <;> omega
    have hh := sum_le_sum he
    rw [← mul_sum, sum_add_distrib, ← mul_sum] at hh
    have hi : 9*k ≤ 80*(k+1)^2 := by nlinarith
    have hj : 2*(k+1) ≤ 4*(k+1)^2 := by nlinarith
    have hu := Nat.mul_le_mul (show 9*k ≤ 80*(k+1)^2 from hi) (Nat.mul_le_mul_left T.card h)
    nlinarith only [hu, Nat.mul_le_mul_left (2*(k+1)) hh, Nat.mul_le_mul_right (∑ i ∈ T, loss i) hj]
  let F := fun i => encode k p (prior i)
  have hinj : Set.InjOn F ↑T :=
    fun i hi j hj he => prior_inj n p hi hj (encode_inj k p hk he)
  have hpos : ∀ z ∈ T.image F, 0 < z := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    simp only [F, encode]
    split
    · exact Nat.zero_lt_succ _
    · exact Nat.mul_pos (by omega) (by omega)
  have hsq := square_card _ hpos
  rw [card_image_of_injOn hinj, sum_image hinj] at hsq
  have hc : ∀ i ∈ T, (9*k) * F i + (10*(k+1)) * earned i ≤ (9*(k+1)) * prior i + (2*(k+1)^2) * toll n i := by
    intro i hi
    obtain ⟨hl,he⟩ := mem_filter.mp hi
    unfold F
    rw [← he]
    exact credit_cost k n i (mem_range.mp hl)
  have hu := sum_le_sum hc
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at hu
  have htoll : (∑ i ∈ T, toll n i) = ∑ i ∈ T, (loss i + 10 * freq n (prior i) + 10) := rfl
  rw [htoll, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const] at hu
  have hb : ∑ i ∈ T, freq n (prior i) ≤ n := freqBudget n p
  have hx : n ≤ T.card*S := hn.trans (by nlinarith)
  have hm : T.card • (10 : ℕ) = T.card * 10 := rfl
  rw [hm] at hu
  have ha := Nat.mul_le_mul_left ((k+1)^2) (hb.trans hx)
  have hc2 := Nat.mul_le_mul_left ((k+1)^2) (Nat.mul_le_mul_left T.card (show 1 ≤ S from hs))
  nlinarith only [ha, hc2, Nat.mul_le_mul_left (9*k) hsq, hu]



def charge (k i : ℕ) := min (gap (i+1)) (k * prior i) + k

lemma split_price (k x y : ℕ) : k * (x+y)^2 ≤ (k+1)*(x^2+k*y^2) := by
  rcases le_total x (k*y) with h | h
  all_goals nlinarith [congrArg (fun z : ℕ => z^2) (Nat.sub_add_cancel h)]

lemma row_transport (n p k : ℕ) :
    k*(freq n p)^2 ≤ 2*(k+1) * ∑ i ∈ (range n).filter (fun i => gap i = p), charge k i := by
  let T := (range n).filter fun i => gap i = p
  let P := fun i => gap (i+1) ≤ k * prior i
  let X := T.filter P
  let Y := T.filter fun i => ¬P i
  let q := fun i => gap (i+1)
  let r := fun i => prior i + 1
  have hq : Set.InjOn q ↑X := by
    intro i hi j hj h
    exact adjacent_unique (Prod.ext ((mem_filter.mp (mem_filter.mp hi).1).2.trans
      (mem_filter.mp (mem_filter.mp hj).1).2.symm) h)
  have hr : Set.InjOn r ↑Y := by
    intro i hi j hj h
    exact prior_inj n p (mem_filter.mp hi).1 (mem_filter.mp hj).1 (Nat.add_right_cancel h)
  have hx := square_card (X.image q) (by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self _)))
  have hy := square_card (Y.image r) (by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact Nat.succ_pos _)
  rw [card_image_of_injOn hq,sum_image hq] at hx
  rw [card_image_of_injOn hr,sum_image hr] at hy
  have ax : ∑ i ∈ X, q i ≤ ∑ i ∈ X, charge k i := by
    apply sum_le_sum
    intro i hi
    have h : gap (i+1) ≤ k*prior i := (mem_filter.mp hi).2
    simp [q,charge,min_eq_left h]
  have ay : k*(∑ i ∈ Y, r i) ≤ ∑ i ∈ Y, charge k i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h : ¬gap (i+1) ≤ k*prior i := (mem_filter.mp hi).2
    simp [r,charge,min_eq_right (Nat.le_of_not_ge h),mul_add]
  have hc : X.card+Y.card = freq n p := card_filter_add_card_filter_not (s := T) P
  have he : (∑ i ∈ X, charge k i)+(∑ i ∈ Y, charge k i) = ∑ i ∈ T, charge k i :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← hc,← he]
  refine (split_price k X.card Y.card).trans ?_
  rw [show 2*(k+1)=(k+1)*2 by ring,mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith only [hx,ax,ay,Nat.mul_le_mul_left k hy]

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



def jump (k i : ℕ) := gap (i+1) - k * prior i
def Z (n k : ℕ) := ∑ i ∈ range n, jump k i

theorem transport (n k : ℕ) :
    (k+1)*Z n k ≤ a n + (k+1)*(L n + (k+4)*(n+1)) := by
  have hm : ∀ i ∈ range n, gap i ∈ (range n).image gap :=
    fun i hi => mem_image_of_mem gap hi
  have h := sum_le_sum (s := (range n).image gap) (fun p _ => row_transport n p k)
  rw [← mul_sum,← E_sq,← mul_sum,sum_fiberwise_of_maps_to hm] at h
  have he : (∑ i ∈ range n, charge k i) + Z n k =
      (∑ i ∈ range n, gap (i+1)) + n*k := by
    unfold Z
    rw [← sum_add_distrib]
    have hu : n*k = ∑ _i ∈ range n, k := by simp
    rw [hu,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold charge jump
    omega
  have ha := total_gap (n+1)
  rw [sum_range_succ',show gap 0 = 1 from rfl] at ha
  have hb := total_gap (n+1)
  rw [sum_range_succ,total_gap] at hb
  have hi : 2*a (n+1) = 2+3*n+E n + 2*L n := identity n
  nlinarith only [h,congrArg (fun z : ℕ => 2*(k+1)*z) he,
    congrArg (fun z : ℕ => 2*(k+1)*z) ha,hb, gap_size n,
    congrArg (fun z : ℕ => k*z) hi, Nat.zero_le (L n),Nat.zero_le n,Nat.zero_le k]

def chain : ℕ → ℕ → ℕ
  | 0, i => gap i
  | h+1, i => min (gap i) (chain h (i+2))

def mass (h n : ℕ) := ∑ i ∈ range n, chain h i

lemma first_bound (h i : ℕ) : chain h i ≤ gap i := by
  cases h with
  | zero => exact le_rfl
  | succ h => exact min_le_left _ _

def previousChain (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => chain (h+1) i

lemma shift_chain (h n k : ℕ) : mass h n ≤ k*mass (h+1) n + Z n k + 1 := by
  have point : ∀ i ∈ range n, chain h (i+1) ≤ k*previousChain h i + jump k i := by
    intro i _
    have ht := first_bound h (i+1)
    cases i with
    | zero => simp [previousChain,jump,prior]; exact ht
    | succ j =>
      simp only [previousChain,chain,jump,prior]
      rcases le_total (gap j) (chain h (j+2)) with hl|hl
      · rw [min_eq_left hl]
        omega
      · rw [min_eq_right hl]
        by_cases hk : k = 0
        · simp [hk]; exact ht
        have := Nat.mul_le_mul_right (chain h (j+2)) (show 1 ≤ k by omega)
        simp only [one_mul] at this
        exact this.trans (Nat.le_add_right _ _)
  have hh := sum_le_sum point
  rw [sum_add_distrib,← mul_sum] at hh
  have hp : ∑ i ∈ range n, previousChain h i ≤ mass (h+1) n := by
    have he : ∑ i ∈ range (n+1), previousChain h i = mass (h+1) n := by
      rw [sum_range_succ']; simp [previousChain,mass]
    rw [sum_range_succ] at he
    omega
  have hb : mass h n + chain h n = (∑ i ∈ range n, chain h (i+1)) + chain h 0 := by
    unfold mass
    rw [← sum_range_succ,sum_range_succ']
  have hz := first_bound h 0
  rw [show gap 0 = 1 from rfl] at hz
  unfold Z
  have := Nat.mul_le_mul_left k hp
  omega



def factor : ℕ → ℕ
  | 0 => 1
  | h+1 => 4*(factor h)^2

lemma factor_pos (h : ℕ) : 1 ≤ factor h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => rw [factor]; nlinarith

theorem chain_bound (h n : ℕ) :
    a n ≤ factor h * (mass h n + 10*(L n + n+1)) := by
  induction h with
  | zero =>
    simp only [factor,one_mul,mass,chain,total_gap]
    omega
  | succ h ih =>
    let c := factor h
    have hc : 1 ≤ c := factor_pos h
    change a n ≤ c * (mass h n + 10*(L n + n+1)) at ih
    have hz : 2*c*Z n (2*c) ≤ a n + (2*c+1)*(L n + (2*c+4)*(n+1)) :=
      le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (transport n (2*c))
    have hh := Nat.mul_le_mul_left (2*c) (shift_chain h n (2*c))
    have ha : a n ≤ 4*c^2*mass (h+1) n + 20*c*(L n+n+1) + 2*c +
        (2*c+1)*(L n+(2*c+4)*(n+1)) := by
      nlinarith only [ih,hz,hh]
    change a n ≤ 4*c^2*(mass (h+1) n + 10*(L n+n+1))
    have hb : c ≤ c^2 := by nlinarith
    have hd : 1 ≤ c^2 := hc.trans hb
    nlinarith only [ha,hb,hd,Nat.mul_le_mul_right n hb,Nat.mul_le_mul_right n hd,
      Nat.mul_le_mul_right (L n) hb,Nat.mul_le_mul_right (L n) hd,Nat.zero_le n,
      Nat.zero_le (L n), Nat.zero_le c, Nat.zero_le (c^2*L n),Nat.zero_le (c^2*n)]

theorem flow_bound (k : ℕ) (hk : 0 < k) (n S : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) :
    (9*k) * E n + (20*(k+1)) * L n ≤
      (18*(k+1)) * a n + (4*(k+1)^2) * D n + (n+1)*((80*(k+1)^2)*S) := by
  have hm : ∀ i ∈ range (n+1), gap i ∈ (range (n+1)).image gap :=
    fun i hi => mem_image_of_mem gap hi
  have hh := sum_le_sum (s := (range (n+1)).image gap)
    (fun p _ => group_flow k hk (n+1) p S hs hn)
  rw [sum_add_distrib, ← mul_sum, ← E_sq, sum_fiberwise_of_maps_to hm,
    sum_fiberwise_of_maps_to hm, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, sum_const, card_range] at hh
  have he : (∑ i ∈ range (n+1), earned i) = L n := by
    rw [sum_range_succ']; simp [L,earned]
  have hp : (∑ i ∈ range (n+1), prior i) = a n := by
    rw [sum_range_succ']
    have h : ∑ i ∈ range n, gap i = a n - a 0 := sum_range_tsub monoA.monotone _
    simp only [prior,h,show a 0 = 0 from rfl,Nat.sub_zero,add_zero]
  have hl : (∑ i ∈ range (n+1), loss i) = D n := by
    rw [sum_range_succ']; simp [D,loss]
  rw [he,hp,hl] at hh
  have hc : E n ≤ E (n+1) := by rw [E_succ]; omega
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (9*k) hc) _) hh



lemma one_sided (k : ℕ) (hk : 0 < k) (n S : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) :
    (2*k+20)*L n ≤ 18*a n + (4*(k+1)^2)*D n + (n+1)*(80*(k+1)^2*S)
      + 27*k*n + 18*k := by
  have h := flow_bound k hk n S hs hn
  unfold L at *
  have ha : a n ≤ a (n+1) := monoA.monotone (by omega)
  nlinarith only [Nat.mul_le_mul_left k ha, congrArg (fun z : ℕ => k*z) (identity n), h]

def cost (n S : ℕ) := 4*D n + 125*(n+1)*S

lemma basic (k : ℕ) (hk : 0 < k) (n S : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) :
    2*k*L n ≤ 18*a n + (k+1)^2*cost n S := by
  have h := one_sided k hk n S hs hn
  have hx : k ≤ (k+1)^2*S := by
    nlinarith [Nat.mul_le_mul_left ((k+1)^2) (show 1 ≤ S from hs)]
  unfold cost
  nlinarith only [h, hx, Nat.mul_le_mul_right n hx, Nat.zero_le (L n), Nat.zero_le k]

theorem quadratic (n S : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) :
    (L n)^2 ≤ (36*a n + 4*L n) * cost n S := by
  by_cases hz : L n = 0
  · simp [hz]
  let k := 18*a n / L n + 1
  have hk : 0 < k := Nat.zero_lt_succ _
  have lo : 18*a n < k*L n := by
    by_contra h
    have := (Nat.le_div_iff_mul_le (show 0 < L n by omega)).mpr (le_of_not_gt h)
    unfold k at this
    omega
  have hi : (k+1)*L n ≤ 18*a n + 2*L n := by
    unfold k
    nlinarith only [Nat.div_mul_le_self (18*a n) (L n)]
  have h := basic k hk n S hs hn
  have h1 : (k+1)^2 ≤ k*(2*(k+1)) := by nlinarith
  have h2 : k*L n ≤ k*(2*(k+1)*cost n S) := by
    nlinarith only [h,lo,Nat.mul_le_mul_right (cost n S) h1]
  have h3 := Nat.le_of_mul_le_mul_left h2 hk
  nlinarith only [Nat.mul_le_mul_right (L n) h3, Nat.mul_le_mul_right (cost n S) hi]


def Sufficient : Prop := ∃ C K : ℕ, ∀ n : ℕ,
  D n ≤ K*n*(n.sqrt+1) ∧ a n ≤ C*L n + K*n*(n.sqrt+1)

def scale (C K : ℕ) := 20*K + (10*C+2)^2*(4*K+250)

lemma mass_bound (C K n S : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) (h : 1 ≤ n)
    (ht : D n ≤ K*n*S ∧ a n ≤ C*L n + K*n*S) :
    a n ≤ scale C K * n * S := by
  have he := basic (10*C+1) (by omega) n S hs hn
  have hc : cost n S ≤ (4*K+250)*n*S := by
    unfold cost
    nlinarith only [ht.1, Nat.mul_le_mul_right S h]
  have hx := Nat.mul_le_mul_left ((10*C+2)^2) hc
  unfold scale
  nlinarith only [he, hx, ht.2, Nat.zero_le (L n), Nat.zero_le (a n)]

open Filter
open scoped Asymptotics



theorem parametric_reduction (test : Sufficient) :
    (fun n : ℕ => (a n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  apply Asymptotics.isBigO_iff.mpr
  obtain ⟨C,K,hK⟩ := test
  refine ⟨2 * ((scale C K : ℝ)), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hs : n+1 ≤ (n.sqrt+1)^2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt n
  have hc := mass_bound C K n (n.sqrt+1) (by omega) hs hn (hK n)
  have hc' : (a n : ℝ) ≤ ((scale C K : ℝ)) * (n : ℝ) * ((n.sqrt : ℝ) + 1) := by exact_mod_cast hc
  have hr : (n.sqrt : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have hq : (n.sqrt : ℝ) + 1 ≤ 2 * Real.sqrt n := by
    linarith [Real.one_le_sqrt.mpr h]
  have he : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp,
      Real.rpow_one, Real.sqrt_eq_rpow]
  change ‖(a n : ℝ)‖ ≤ 2 * ((scale C K : ℝ)) * ‖(n : ℝ) ^ (3 / 2 : ℝ)‖
  rw [he, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hm := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ ((scale C K : ℝ))*(n : ℝ))
  nlinarith only [hc', hm]






lemma answer_bound (n i : ℕ) (hi : i < n) :
    gap (i+1) ≤ 1 + freq n (gap i) + extra i := by
  have hf : freq (i+1) (gap i) ≤ freq n (gap i) := by
    apply card_le_card
    intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp h1) hi),h2⟩
  change a (i+2) - a (i+1) ≤ _
  rw [step]
  unfold extra
  have := singleHits (i+1) (gap i)
  omega

def overlap (i : ℕ) := min (gap i) (gap (i+1))

lemma overlap_row (n p S : ℕ) (hn : n ≤ S^2) :
    (∑ i ∈ (range n).filter (fun i => gap i = p), overlap i) ≤
      ∑ i ∈ (range n).filter (fun i => gap i = p), (1+S+extra i+earned i) := by
  let T := (range n).filter fun i => gap i = p
  by_cases h : freq n p ≤ S
  · apply sum_le_sum
    intro i hi
    obtain ⟨hr,hp⟩ := mem_filter.mp hi
    have hh := answer_bound n i (mem_range.mp hr)
    rw [hp] at hh
    unfold overlap
    omega
  have he : ∀ i ∈ T, overlap i ≤ 1 + freq n (prior i) + extra i + earned i := by
    intro i hi
    have ht := mem_range.mp (mem_filter.mp hi).1
    unfold overlap
    cases i with
    | zero => rw [show gap 0 = 1 from rfl]; omega
    | succ j =>
      have hh := answer_bound n j (by omega)
      rw [prior,earned]
      omega
  refine le_trans (sum_le_sum he) ?_
  simp only [sum_add_distrib,sum_const,smul_eq_mul]
  have hm : S ≤ T.card := Nat.le_of_not_ge h
  have hf : (∑ i ∈ T, freq n (prior i)) ≤ T.card*S :=
    (freqBudget n p).trans (hn.trans (by rw [sq];exact Nat.mul_le_mul_right _ hm))
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hf _) _) _

theorem overlap_bound (n S : ℕ) (hn : n ≤ S^2) :
    (∑ i ∈ range n, overlap i) ≤ n*(1+S) + 2*L n := by
  have hm : ∀ i ∈ range n, gap i ∈ (range n).image gap :=
    fun i hi => mem_image_of_mem gap hi
  have hh := sum_le_sum (s := (range n).image gap) (fun p _ => overlap_row n p S hn)
  rw [sum_fiberwise_of_maps_to hm,sum_fiberwise_of_maps_to hm,
      sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul] at hh
  have he : (∑ i ∈ range (n+1), earned i) = L n := by
    rw [sum_range_succ'];simp [earned,L]
  rw [sum_range_succ] at he
  unfold L at *
  omega



def tax (d i : ℕ) := ∑ j ∈ range d, overlap (i+j)
def clean (h b i : ℕ) := chain h i - b * tax (2*h) i
def cleanMass (h b n : ℕ) := ∑ i ∈ range n, clean h b i

lemma tax_bound (d n S : ℕ) (hn : n ≤ S^2) :
    (∑ i ∈ range n, tax d i) ≤ d * (n*(1+S)+2*L n+d*(n+d)) := by
  have hh : ∀ j ∈ range d, (∑ i ∈ range n, overlap (i+j)) ≤ n*(1+S)+2*L n+d*(n+d) := by
    intro j hj
    have he : (∑ i ∈ range n, overlap (i+j)) ≤ ∑ i ∈ range (n+d), overlap i := by
      let f := fun i => i+j
      have hi : Set.InjOn f ↑(range n) := by
        intro i _ k _ e
        exact Nat.add_right_cancel e
      have sub : (range n).image f ⊆ range (n+d) := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact mem_range.mpr (Nat.add_lt_add (mem_range.mp hi) (mem_range.mp hj))
      have h := sum_le_sum_of_subset (f := overlap) sub
      rw [sum_image hi] at h
      exact h
    refine he.trans ?_
    rw [sum_range_add]
    apply Nat.add_le_add (overlap_bound n S hn)
    have h : ∀ i ∈ range d, overlap (n+i) ≤ n+d := by
      intro i hi
      have := mem_range.mp hi
      exact (min_le_left _ _).trans ((gap_size _).trans (by omega))
    simpa using sum_le_sum h
  unfold tax
  rw [sum_comm]
  simpa using sum_le_sum hh

theorem alternating_bound (h b n S : ℕ) (hn : n ≤ S^2) :
    a n ≤ factor h * (cleanMass h b n +
      b*(2*h * (n*(1+S)+2*L n+2*h*(n+2*h))) + 10*(L n+n+1)) := by
  have ht : ∀ i ∈ range n, chain h i ≤ clean h b i + b*tax (2*h) i := by
    intro i _
    unfold clean
    omega
  have hh := sum_le_sum ht
  rw [sum_add_distrib,← mul_sum] at hh
  refine (chain_bound h n).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left b (tax_bound (2*h) n S hn)) _)



def AlternatingTest : Prop := ∃ h b K : ℕ, 0 < h ∧ 0 < b ∧ ∀ n : ℕ,
  D n ≤ K*n*(n.sqrt+1) ∧ cleanMass h b n ≤ K*n*(n.sqrt+1)

def multiplier (h b K : ℕ) := factor h*(K+b*(2*h)*(4+2*h*(1+2*h))+30)

lemma clean_to_mass (h b K n S : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ S) (hu : n ≤ S^2)
    (ht : cleanMass h b n ≤ K*n*S) :
    a n ≤ multiplier h b K * (L n + n*S) := by
  let R := L n + n*S
  have h1 : n ≤ R := by unfold R; nlinarith
  have h2 : 1 ≤ R := hn.trans h1
  have h3 : n*S ≤ R := Nat.le_add_left _ _
  have h4 : L n ≤ R := Nat.le_add_right _ _
  have h5 : n+2*h ≤ (1+2*h)*R := by
    nlinarith only [h1,Nat.mul_le_mul_left (2*h) h2]
  have h6 : n*(1+S)+2*L n+2*h*(n+2*h) ≤ (4+2*h*(1+2*h))*R := by
    nlinarith only [h1,h3,h4,Nat.mul_le_mul_left (2*h) h5]
  refine (alternating_bound h b n S hu).trans ?_
  unfold multiplier
  rw [mul_assoc (factor h)]
  apply Nat.mul_le_mul_left
  change _ ≤ _ * R
  nlinarith only [h1,h2,h4,ht,Nat.mul_le_mul_left K h3,Nat.mul_le_mul_left (b*(2*h)) h6]


def baseBudget (n : ℕ) := L n + n*(n.sqrt+1)
def blocks (u v : ℕ) := (128*u*v)^2
def unitLen (n u v : ℕ) := n.sqrt/(128*u*v)+1
def radius (n u v : ℕ) := 128*u*unitLen n u v

lemma scales (n u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    n ≤ blocks u v * (unitLen n u v)^2 ∧
    64*u*(unitLen n u v+1) ≤ radius n u v ∧ 0 < radius n u v ∧
    n ≤ radius n u v*v*(n.sqrt+1) := by
  let m := 128*u*v
  have pos : 0 < m := by unfold m; positivity
  have h : n.sqrt < m*unitLen n u v := by
    change n.sqrt < m*(n.sqrt/m+1)
    rw [mul_add,mul_one]
    have := Nat.mod_add_div n.sqrt m
    have := Nat.mod_lt n.sqrt pos
    omega
  have t : n ≤ (n.sqrt+1)*(n.sqrt+1) := (Nat.lt_succ_sqrt n).le
  have a : 1 ≤ unitLen n u v := Nat.succ_pos _
  refine ⟨?_,?_,?_,?_⟩
  · change n ≤ m^2*_
    rw [← mul_pow,sq]
    exact t.trans (Nat.mul_le_mul h h)
  · unfold radius
    linarith only [Nat.mul_le_mul_left u a]
  · unfold radius; positivity
  · have e : radius n u v*v = m*unitLen n u v := by unfold radius m; ring
    rw [e]
    exact t.trans (Nat.mul_le_mul_right _ h)

lemma choose_cost (A B w : ℕ) (hw : 0 < w) :
    ∃ C, A*B ≤ C^2 ∧ w*C ≤ A + w + w^2*B := by
  let m := A/w+1
  have a : A ≤ w*m := by
    unfold m
    rw [mul_add,mul_one]
    have := Nat.mod_add_div A w
    have := Nat.mod_lt A hw
    omega
  refine ⟨m+w*B,?_,?_⟩
  · have e : w*m*B = m*(w*B) := by ring
    have f := Nat.mul_le_mul_right B a
    rw [e] at f
    rw [sq]; exact f.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  · unfold m
    linarith only [Nat.div_mul_le_self A w]

def penalty (u v k : ℕ) := 10 + 16*u*k + (16*u*k)^2*72 + 3*u + 7*u*v*(k+1)

theorem absorb (n u v : ℕ) (hn : 1 ≤ n) (hu : 0 < u) (hv : 0 < v) :
    u*displaced n (radius n u v) ≤ a n + penalty u v (blocks u v)*baseBudget n := by
  let R := baseBudget n
  let k := blocks u v
  let s := unitLen n u v
  let d := radius n u v
  have kp : 0 < k := by unfold k blocks; positivity
  have an : n ≤ R := by unfold R baseBudget; nlinarith
  have b : L n ≤ R := Nat.le_add_right _ _
  have c : n*(n.sqrt+1) ≤ R := Nat.le_add_left _ _
  have r1 : 1 ≤ R := hn.trans an
  obtain ⟨ht,hs,hp,hv'⟩ := scales n u v hu hv
  change 64*u*(s+1) ≤ d at hs
  change n ≤ d*v*(n.sqrt+1) at hv'
  obtain ⟨C,hc,hC⟩ := choose_cost (E n) (18*L n+42*n+12) (16*u*k) (by positivity)
  have z := weighted_jumps n d k (s^2) (s+1) C ht (by nlinarith) hc
  have e : E n ≤ 2*a n+4*R := by
    have g := gap_size n
    have y := nextA n
    have h := identity n
    change 2*a (n+1) = 2+3*n+E n+2*L n at h
    omega
  have f : 16*u*k*C ≤ E n + (16*u*k + (16*u*k)^2*72)*R := by
    have f0 : 18*L n+42*n+12 ≤ 72*R := by omega
    linarith only [hC,Nat.mul_le_mul_left ((16*u*k)^2) f0,Nat.mul_le_mul_left (16*u*k) r1]
  have g : u*(k*C+2*n+L n) ≤ u*k*C+3*u*R := by
    linarith only [Nat.mul_le_mul_left u an,Nat.mul_le_mul_left u b]
  have y : 7*u*(n+k)*n ≤ 7*u*v*(k+1)*d*R := by
    have j : n+k ≤ (k+1)*n := by nlinarith
    have q : n*n ≤ d*v*R := by
      linarith only [Nat.mul_le_mul_left n hv',Nat.mul_le_mul_left (d*v) c]
    linarith only [Nat.mul_le_mul_left (7*u*n) j,Nat.mul_le_mul_left (7*u*(k+1)) q]
  change u*displaced n d ≤ a n + penalty u v k*R
  unfold penalty
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*d by omega)
  linarith only [Nat.mul_le_mul_left (16*u) z,Nat.mul_le_mul_left d e,
    Nat.mul_le_mul_left d f,Nat.mul_le_mul_left d g,y,Nat.mul_le_mul_right (E n) hs,
    Nat.zero_le (d*a n),Nat.zero_le (d*R),Nat.zero_le (d*u*k*R),
    Nat.zero_le (d*(16*u*k)^2*R),Nat.zero_le (d*(16*u*k)*R)]

#print axioms absorb

def debit (n d i : ℕ) := if i < n then weight d i else 0
def changes (h n d i : ℕ) := ∑ j ∈ range h, debit n d (i+2*j+1)
def retained (h b n d : ℕ) := ∑ i ∈ range n, (clean h b i - changes h n d i)

lemma debit_bound (n d t : ℕ) :
    (∑ i ∈ range n, debit n d (i+t)) ≤ displaced n d := by
  unfold debit displaced
  rw [← sum_filter]
  let A := (range n).filter fun i => i+t < n
  have sub : A.image (fun i => i+t) ⊆ range n := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (mem_filter.mp hi).2
  have q := sum_le_sum_of_subset (f := weight d) sub
  rw [sum_image (by intro i _ j _ e; exact Nat.add_right_cancel e)] at q
  exact q

lemma restore (h b n d : ℕ) :
    cleanMass h b n ≤ retained h b n d + h*displaced n d := by
  have a : cleanMass h b n ≤ retained h b n d + ∑ i ∈ range n, changes h n d i := by
    unfold cleanMass retained
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by omega
  have c : (∑ i ∈ range n, changes h n d i) ≤ ∑ _ ∈ range h, displaced n d := by
    unfold changes
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    simpa only [Nat.add_assoc] using debit_bound n d (2*j+1)
  rw [sum_const,card_range,smul_eq_mul] at c
  exact a.trans (Nat.add_le_add_left c _)

def strength (h : ℕ) := 2*factor h*h
def refinedConstant (h b K v : ℕ) :=
  2*multiplier h b K + penalty (strength h) v (blocks (strength h) v)

theorem retained_general (h b n v : ℕ) (hn : 1 ≤ n) (hh : 0 < h) (hv : 0 < v) :
    a n ≤ 2*factor h*retained h b n (radius n (strength h) v) +
      refinedConstant h b 0 v * baseBudget n := by
  let S := n.sqrt+1
  let R := baseBudget n
  let u := strength h
  let d := radius n u v
  have hs : 1 ≤ S := Nat.succ_pos _
  have hu : n ≤ S^2 := by rw [sq]; exact (Nat.lt_succ_sqrt n).le
  have h1 : n ≤ R := by unfold R baseBudget; nlinarith
  have h2 : 1 ≤ R := hn.trans h1
  have h3 : n*S ≤ R := Nat.le_add_left _ _
  have h4 : L n ≤ R := Nat.le_add_right _ _
  have h5 : n+2*h ≤ (1+2*h)*R := by
    nlinarith only [h1,Nat.mul_le_mul_left (2*h) h2]
  have h6 : n*(1+S)+2*L n+2*h*(n+2*h) ≤ (4+2*h*(1+2*h))*R := by
    nlinarith only [h1,h3,h4,Nat.mul_le_mul_left (2*h) h5]
  have g : a n ≤ multiplier h b 0*R + factor h*(retained h b n d + h*displaced n d) := by
    apply (alternating_bound h b n S hu).trans
    unfold multiplier
    rw [mul_assoc (factor h),← mul_add]
    apply Nat.mul_le_mul_left

    nlinarith only [h1,h2,h4,restore h b n d,
      Nat.mul_le_mul_left (b*(2*h)) h6]
  have up : 0 < u := by
    have := factor_pos h
    unfold u strength
    positivity
  have t : 2*factor h*h*displaced n d ≤ a n + penalty u v (blocks u v)*R :=
    absorb n u v hn up hv
  change a n ≤ 2*factor h*retained h b n d + (2*multiplier h b 0 + penalty u v (blocks u v))*R
  linarith only [g,t]

theorem retained_bound (h b n v K : ℕ) (hn : 1 ≤ n) (hh : 0 < h) (hv : 0 < v)
    (ht : retained h b n (radius n (strength h) v) ≤ K*n*(n.sqrt+1)) :
    a n ≤ refinedConstant h b K v * baseBudget n := by
  have e := retained_general h b n v hn hh hv
  unfold refinedConstant multiplier at e ⊢
  have t : K*n*(n.sqrt+1) ≤ K*baseBudget n := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  linarith only [e,Nat.mul_le_mul_left (2*factor h) (ht.trans t)]

theorem unconditional_reduction (h b n v : ℕ) (hn : 1 ≤ n) (hh : 0 < h) (hv : 0 < v) :
    a n ≤ 4*factor h*retained h b n (radius n (strength h) v) +
      2*refinedConstant h b 0 v*n*(n.sqrt+1) +
      (18*refinedConstant h b 0 v+2)^2*cost n (n.sqrt+1) := by
  let z := refinedConstant h b 0 v
  have hs : n+1 ≤ (n.sqrt+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt n
  have a1 := retained_general h b n v hn hh hv
  unfold baseBudget at a1
  have a2 := basic (18*z+1) (Nat.succ_pos _) n (n.sqrt+1) (Nat.succ_pos _) hs
  have a3 := Nat.zero_le ((18*z+2)^2*cost n (n.sqrt+1))
  unfold z at a2 a3
  linarith only [a1,a2,a3,Nat.zero_le (L n)]

#print axioms unconditional_reduction

def RetainedTest : Prop := ∃ h b v K : ℕ, 0 < h ∧ 0 < b ∧ 0 < v ∧ ∀ n : ℕ,
  D n ≤ K*n*(n.sqrt+1) ∧ retained h b n (radius n (strength h) v) ≤ K*n*(n.sqrt+1)

theorem retained_reduction (test : RetainedTest) :
    (fun n : ℕ => (a n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  apply parametric_reduction
  obtain ⟨h,b,v,K,hh,_,hv,ht⟩ := test
  let C := refinedConstant h b K v
  refine ⟨C,K+C,fun n => ⟨?_,?_⟩⟩
  · exact (ht n).1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  · by_cases hz : n = 0
    · rw [hz,show a 0 = 0 from rfl]; omega
    have g : a n ≤ C*(L n+n*(n.sqrt+1)) :=
      retained_bound h b n v K (by omega) hh hv (ht n).2
    nlinarith only [g,Nat.zero_le (K*n*(n.sqrt+1))]

#print axioms retained_bound
#print axioms retained_reduction

lemma chain_entry (i h j : ℕ) (hj : j ≤ h) : chain h i ≤ gap (i+2*j) := by
  induction h generalizing i j with
  | zero =>
    rw [show j=0 by omega]
    simp [chain]
  | succ h ih =>
    cases j with
    | zero => simpa only [mul_zero,add_zero] using first_bound (h+1) i
    | succ j =>
      rw [chain,show i+2*(j+1)=i+2+2*j by omega]
      exact (min_le_right _ _).trans (ih (i+2) j (by omega))

theorem retained_near (h b n d i j : ℕ) (hj : j < h) (ht : i+2*j+1 < n)
    (hw : 0 < clean h b i - changes h n d i) :
    gap (i+2*j+1) < gap (i+2*j+3)+d ∧ gap (i+2*j+3) < gap (i+2*j+1)+d := by
  have t : debit n d (i+2*j+1) ≤ changes h n d i :=
    single_le_sum (f := fun k => debit n d (i+2*k+1)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hj)
  have a := chain_entry i h (j+1) hj
  rw [show i+2*(j+1)=i+2*j+1+1 by omega] at a
  unfold clean at hw
  rw [debit,if_pos ht,weight] at t
  split at t
  · omega
  · rename_i e
    unfold bigJump at e
    change gap (i+2*j+1) < gap (i+2*j+1+2)+d ∧ gap (i+2*j+1+2) < gap (i+2*j+1)+d
    omega

#print axioms retained_near

/-- If two rows both cross the same band of visit counts, their labels
    cannot be far apart on the square-root scale of the time window. -/
theorem active_diameter (l r p q b M S H : ℕ) (hl : l ≤ r) (hb : 0 < b)
    (hm : 0 < M) (hs : r-l+1 ≤ S^2) (hsize : r-l+1 ≤ S*M)
    (hH : 6*H ≤ M) (he : 2*L r+5*r+2 ≤ H^2)
    (hp : freq l p ≤ b ∧ b+M ≤ freq r p)
    (hq : freq l q ≤ b ∧ b+M ≤ freq r q) :
    p ≤ q+30*S ∧ q ≤ p+30*S := by
  have e : (Icc l r).card = r-l+1 := by rw [Nat.card_Icc]; omega
  have w : (smallSpans (Icc l r) M).card ≤ S^2 :=
    (card_filter_le _ _).trans (e.le.trans hs)
  have pos : 0 < S := by
    by_contra bad
    rw [show S=0 by omega] at hs
    simp at hs
  have a : L l ≤ L r := sum_le_sum_of_subset (range_mono hl)
  have aux : ∀ x y, x < y → freq l x ≤ b → b+M ≤ freq r x → b+M ≤ freq r y →
      y ≤ x+30*S := by
    intro x y xy xl xr yr
    have z := window_delay l r r x y b M M S H xy hb xl xr yr pos le_rfl w
      ((slack_bound l x).trans (by omega)) ((slack_bound r x).trans he)
      ((slack_bound r y).trans he)
    rw [e] at z
    have t := Nat.mul_le_mul_right (y-x) (show M ≤ 2*(M-3*H) by omega)
    have g : M*(y-x) ≤ M*(30*S) := by linarith only [z,t,hsize]
    have := Nat.le_of_mul_le_mul_left g hm
    omega
  rcases lt_trichotomy p q with h|h|h
  · exact ⟨by omega,aux p q h hp.1 hp.2 hq.2⟩
  · omega
  · exact ⟨aux q p h hq.1 hq.2 hp.2,by omega⟩

#print axioms active_diameter
end OMA.S_oeis_a399492
