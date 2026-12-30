import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-
Divisor constraints and backward reciprocal transitions for OEIS A399492. Partial results.
The sequence definition below is from lefttosolve2/open-math-agents,
statements/oeis-a399492.lean (credit @gblacher2).
Builds on @Mikurox, Left to Solve #3332451 and #3333100, and prior adjacent counting.
Left to Solve notes #3237079 and #3240401.
The starting point in Shift.lean refines alchemist2014, number/A399492.md,
https://github.com/alchemist2014/left-to-solve-research .
Extends Sparse.lean and Immediate.lean (#3372812). Author account: Huashan258. Developed with Codex.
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



lemma total_gap (n : ℕ) : (∑ i ∈ range n, gap i) = a n := by
  have h : ∑ i ∈ range n, gap i = a n - a 0 := sum_range_tsub monoA.monotone _
  simpa only [show a 0 = 0 from rfl, Nat.sub_zero] using h

def mass (S : Finset ℕ) := ∑ x ∈ S, x
def mismatch (S T : Finset ℕ) := mass (S \ T) + mass (T \ S)

lemma triangular (S : Finset ℕ) : S.card^2 ≤ 2*mass S + S.card := by
  unfold mass
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert b S h ih =>
    have hn : b ∉ S := fun hh => (lt_irrefl b) (h b hh)
    have he : S ⊆ range b := fun i hi => mem_range.mpr (h i hi)
    have hc := (card_le_card he).trans (card_range b).le
    rw [card_insert_of_notMem hn,sum_insert hn]
    nlinarith

lemma row_cut (S T : Finset ℕ) (f u : ℕ) (hs : S.card=f) (ht : T.card=f) :
    u*mismatch S T + (u^2+u)*f^2 ≤ f^2 + (u^2+u)*(mass S + mass T + f) := by
  let r := (S \ T).card
  have h1 : (S ∩ T).card + r = f := by
    unfold r
    rw [card_sdiff,inter_comm T S]
    have := card_le_card (inter_subset_left (s₁:=S) (s₂:=T))
    omega
  have h2 : (S ∪ T).card = f+r := by
    have := card_union_add_card_inter S T
    omega
  have h3 : mass (S ∪ T) + mass (S ∩ T) = mass S + mass T :=
    by unfold mass; exact sum_union_inter
  have h4 : mismatch S T + 2*mass (S ∩ T) = mass S + mass T := by
    have a := sum_sdiff (f := fun i : ℕ => i) (show S ∩ T ⊆ S from inter_subset_left)
    have b := sum_sdiff (f := fun i : ℕ => i) (show T ∩ S ⊆ T from inter_subset_left)
    have sa : S \ (S ∩ T) = S \ T := by ext; simp
    have sb : T \ (T ∩ S) = T \ S := by ext; simp
    rw [sa] at a
    rw [sb,inter_comm T S] at b
    unfold mismatch mass
    omega
  have hu := triangular (S ∪ T)
  have hi := triangular (S ∩ T)
  rw [h2] at hu
  have h5 : f^2+r^2 ≤ mass S + mass T + f := by
    rw [← h1] at hu ⊢
    nlinarith
  have h6 : mismatch S T + f^2 ≤ mass S + mass T + f + 2*f*r := by
    rw [← h1]
    nlinarith
  have h7 : 2*f*(u*r) ≤ f^2+(u*r)^2 := by
    rcases le_total f (u*r) with h|h <;> nlinarith
  nlinarith only [Nat.mul_le_mul_left (u^2) h5, Nat.mul_le_mul_left u h6,h7]

def outLabel (i : ℕ) := gap (i+1)
def visits (n p : ℕ) := (range n).filter fun i => gap i = p
def cut (n : ℕ) := ∑ p ∈ (range n).image gap,
  mismatch ((visits n p).image prior) ((visits n p).image outLabel)

lemma out_inj (n p : ℕ) : Set.InjOn outLabel ↑(visits n p) := by
  intro i hi j hj e
  exact adjacent_unique (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e)

lemma side_mass (n : ℕ) (g : ℕ → ℕ) (hg : ∀ p, Set.InjOn g ↑(visits n p)) :
    (∑ p ∈ (range n).image gap, mass ((visits n p).image g)) = ∑ i ∈ range n, g i := by
  have hm : ∀ i ∈ range n, gap i ∈ (range n).image gap :=
    fun i hi => mem_image_of_mem gap hi
  rw [← sum_fiberwise_of_maps_to hm g]
  apply sum_congr rfl
  intro p _
  exact sum_image (hg p)

theorem prefix_cut (n u : ℕ) :
    u*cut n ≤ 2*a (n+1) + (u^2+u)*(2+4*n+2*(∑ i ∈ range n, extra i)) := by
  let A := (range n).image gap
  have hf : (∑ p ∈ A, freq n p) = n := by simpa [A] using (regroup n (fun _ => 1)).symm
  have hl : (∑ i ∈ range n, prior i) ≤ a (n+1) := by
    rw [← total_gap, sum_range_succ]
    have he : (∑ i ∈ range (n+1), prior i) = ∑ i ∈ range n, gap i := by
      rw [sum_range_succ']
      simp [prior]
    rw [sum_range_succ] at he
    omega
  have hr : (∑ i ∈ range n, outLabel i) ≤ a (n+1) := by
    rw [← total_gap, sum_range_succ']
    unfold outLabel
    omega
  have h := sum_le_sum (s:=A) (fun p _ => row_cut _ _ (freq n p) u
    (card_image_of_injOn (prior_inj n p)) (card_image_of_injOn (out_inj n p)))
  simp only [sum_add_distrib,← mul_sum] at h
  unfold cut visits at *
  unfold A at *
  have ep := side_mass n prior (prior_inj n)
  have eo := side_mass n outLabel (out_inj n)
  unfold visits at ep eo
  rw [ep,eo,hf,← E_sq] at h
  have hi := identity n
  have he : E n ≤ 2*a (n+1) := by omega
  have hx : (∑ i ∈ range n, prior i)+(∑ i ∈ range n, outLabel i)+n ≤
      E n+(2+4*n+2*(∑ i ∈ range n, extra i)) := by omega
  nlinarith only [h,he,Nat.mul_le_mul_left (u^2+u) hx]


lemma erase_bound (S T X Y : Finset ℕ) :
    mass ((S \ X) \ (T \ Y)) ≤ mass (S \ T) + mass (Y \ X) := by
  have h : ((S \ X) \ (T \ Y)) ⊆ (S \ T) ∪ (Y \ X) := by
    intro i hi
    simp only [mem_sdiff,mem_union] at *
    tauto
  unfold mass
  apply le_trans (sum_le_sum_of_subset (f := fun x => x) h)
  have hh : mass ((S \ T) ∪ (Y \ X)) + mass ((S \ T) ∩ (Y \ X)) =
      mass (S \ T) + mass (Y \ X) := by unfold mass; exact sum_union_inter
  unfold mass at hh
  omega

lemma image_diff (S T : Finset ℕ) (g : ℕ → ℕ) (ht : T ⊆ S)
    (hi : Set.InjOn g ↑S) : (S \ T).image g = S.image g \ T.image g := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi'
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ ha,?_⟩
    intro he
    obtain ⟨j,hj,e⟩ := mem_image.mp he
    exact hb ((hi (ht hj) ha e) ▸ hj)
  · intro hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi',fun h => hb (mem_image_of_mem _ h)⟩,rfl⟩

def loss (J : Finset ℕ) := mismatch (J.image prior) (J.image outLabel)
def windowLoss (t n : ℕ) := ∑ p ∈ (range n).image gap, loss (visits n p \ visits t p)

theorem window_cut (t n : ℕ) (ht : t ≤ n) : windowLoss t n ≤ cut n + cut t := by
  have he : cut t = ∑ p ∈ (range n).image gap, loss (visits t p) := by
    apply sum_subset (image_subset_image (range_mono ht))
    intro p _ hp
    have hz : visits t p = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨ha,hb⟩ := mem_filter.mp hi
      exact hp (mem_image.mpr ⟨i,ha,hb⟩)
    simp [hz,mismatch,mass]
  rw [he]
  unfold windowLoss cut loss
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have h : visits t p ⊆ visits n p := filter_subset_filter _ (range_mono ht)
  rw [image_diff _ _ prior h (prior_inj n p),image_diff _ _ outLabel h (out_inj n p)]
  unfold mismatch
  have h1 := erase_bound ((visits n p).image prior) ((visits n p).image outLabel)
    ((visits t p).image prior) ((visits t p).image outLabel)
  have h2 := erase_bound ((visits n p).image outLabel) ((visits n p).image prior)
    ((visits t p).image outLabel) ((visits t p).image prior)
  omega

theorem localize (t n u : ℕ) (ht : t ≤ n) :
    u*windowLoss t n ≤ 4*a (n+1)+(u^2+u)*(4+8*n+4*(∑ i ∈ range n, extra i)) := by
  have h := Nat.mul_le_mul_left u (window_cut t n ht)
  have h1 := prefix_cut t u
  have h2 := prefix_cut n u
  have hm := monoA.monotone (Nat.succ_le_succ ht)
  have he := sum_le_sum_of_subset (f := extra) (range_mono ht)
  have hi := Nat.mul_le_mul_left (u^2+u) (show 2+4*t+2*(∑ i ∈ range t, extra i) ≤
      2+4*n+2*(∑ i ∈ range n, extra i) by omega)
  change a (t+1) ≤ a (n+1) at hm
  linarith only [h,h1,h2,hm,hi]


def shared (J : Finset ℕ) := mass ((J.image prior) ∩ (J.image outLabel))
def localMass (t n : ℕ) := ∑ p ∈ (range n).image gap, shared (visits n p \ visits t p)
def incoming (n : ℕ) := ∑ i ∈ range n, prior i

lemma local_account (t n : ℕ) (ht : t ≤ n) :
    incoming n ≤ incoming t + localMass t n + windowLoss t n := by
  have h1 : incoming n = incoming t + ∑ i ∈ range n \ range t, prior i := by
    unfold incoming
    rw [add_comm,sum_sdiff (range_mono ht)]
  have hm : ∀ i ∈ range n \ range t, gap i ∈ (range n).image gap :=
    fun i hi => mem_image_of_mem _ (mem_sdiff.mp hi).1
  rw [h1,← sum_fiberwise_of_maps_to hm prior,add_assoc]
  apply Nat.add_le_add_left
  unfold localMass windowLoss
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  let J := visits n p \ visits t p
  have eq : ((range n \ range t).filter fun i => gap i=p) = J := by
    ext
    simp only [J,visits,mem_filter,mem_sdiff]
    tauto
  have hi : Set.InjOn prior ↑J :=
    fun _ ha _ hb e => prior_inj n p (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 e
  rw [eq,← sum_image (f := fun x : ℕ => x) hi]
  let S := J.image prior
  let T := J.image outLabel
  change mass S ≤ mass (S ∩ T) + (mass (S \ T)+mass (T \ S))
  have a := sum_sdiff (f := fun i : ℕ => i) (show S ∩ T ⊆ S from inter_subset_left)
  rw [show S \ (S ∩ T) = S \ T by ext; simp] at a
  unfold mass
  omega

def cost (n u : ℕ) := 4*a (n+1)+(u^2+u)*(4+8*n+4*(∑ i ∈ range n, extra i))

lemma cost_mono (m n u : ℕ) (h : m ≤ n) : cost m u ≤ cost n u := by
  unfold cost
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (monoA.monotone (by omega)))
  apply Nat.mul_le_mul_left
  have := sum_le_sum_of_subset (f := extra) (range_mono h)
  omega

theorem partition_bound (n u k : ℕ) (b : ℕ → ℕ) (hb : Monotone b)
    (hz : b 0 = 0) (hend : b k = n) :
    u*incoming n ≤ u*(∑ i ∈ range k, localMass (b i) (b (i+1))) + k*cost n u := by
  have acc : ∀ j ≤ k, u*incoming (b j) ≤
      u*(∑ i ∈ range j, localMass (b i) (b (i+1))) + j*cost n u := by
    intro j hj
    induction j with
    | zero => simp [hz,incoming]
    | succ j ih =>
      have h := ih (by omega)
      have ha := hb (Nat.le_succ j)
      have he : b (j+1) ≤ n := hend ▸ hb hj
      have hh := Nat.mul_le_mul_left u (local_account _ _ ha)
      have hl := (localize _ _ u ha).trans (cost_mono _ _ _ he)
      rw [sum_range_succ,Nat.succ_mul]
      linarith only [h,hh,hl]
  simpa only [hend] using acc k le_rfl

def src (n d : ℕ) := (hits n d).image Prod.fst
def dst (n d : ℕ) := (hits n d).image Prod.snd

abbrev Edge := ℕ × ℕ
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

lemma end_cost (n : ℕ) : a (n+1) ≤ incoming n + 2*n+1 := by
  have he : (∑ i ∈ range (n+1), prior i) = a n := by
    rw [← total_gap, sum_range_succ']
    simp [prior]
  rw [sum_range_succ] at he
  have h : prior n ≤ n := by
    cases n with
    | zero => simp [prior]
    | succ i => exact gap_size i
  have e := gap_size n
  unfold incoming
  unfold gap at e
  omega

/-- Any partition may be selected after seeing the gaps. The cost of
using k intervals is quadratic in k in this margin formulation. -/
theorem margin (n k d V : ℕ) (hk : 0 < k)
    (b : ℕ → ℕ) (hb : Monotone b) (hz : b 0 = 0) (hend : b k = n)
    (test : d*(∑ i ∈ range k, localMass (b i) (b (i+1))) + a (n+1) ≤
      d*a (n+1) + V) :
    4*a (n+1) ≤ 8*V+8*d*(2*n+1)+
      ((8*d*k)^2+8*d*k)*(4+8*n+4*(∑ i ∈ range n, extra i)) := by
  have hp := partition_bound n (8*d*k) k b hb hz hend
  unfold cost at hp
  apply le_of_mul_le_mul_left _ hk
  linarith only [hp,Nat.mul_le_mul_left (8*k) test,Nat.mul_le_mul_left (8*d*k) (end_cost n)]

lemma skip_hits (i : ℕ) (he : gap i = gap (i+2)) :
    hits (i+3) (gap i) = insert (i+2,i+3) (hits (i+1) (gap i)) := by
  have ne : gap i ≠ gap (i+1) := by
    intro h
    have : gap (i+1) < gap (i+2) := row i (i+1) (by omega) h
    omega
  have h1 := monoA (Nat.lt_succ_self i)
  have h2 := monoA (Nat.lt_succ_self (i+1))
  have h3 := monoA (Nat.lt_succ_self (i+2))
  unfold gap at he ne
  simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at he ne h1 h2 h3
  apply Finset.ext
  rintro ⟨s,t⟩
  simp only [hits, mem_filter, mem_product, mem_range, mem_insert, Prod.mk.injEq, gap, Nat.add_assoc, Nat.reduceAdd]
  constructor
  · rintro ⟨⟨hs,ht⟩,hlt,hd⟩
    by_cases h : t = i+3
    · subst t
      have := monoA.injective (show a s = a (i+2) by omega)
      omega
    by_cases g : t = i+2
    · subst t
      by_cases e : s = i+1
      · subst s; omega
      have := monoA.monotone (show s ≤ i by omega)
      omega
    omega
  · rintro (⟨rfl,rfl⟩ | h) <;> omega

theorem skip_step (i : ℕ) (he : gap i = gap (i+2)) :
    gap (i+3) = gap (i+1) + 1 := by
  have hn : (i+2,i+3) ∉ hits (i+1) (gap i) := by
    intro h
    have hh := (hinfo h).2.1
    simp at hh
  rw [gap_rec (i+3), gap_rec (i+1), prior, prior, ← he, skip_hits i he,
    card_insert_of_notMem hn]
  omega

lemma transport (i : ℕ) (h : prior i = outLabel i) :
    gap (i+2) = gap i + 1 ∧ prior (i+2) = prior i := by
  unfold outLabel at h
  constructor
  · cases i with
    | zero => exact False.elim ((Nat.ne_of_lt (Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self (0+1))))) h)
    | succ j => exact skip_step j h
  · exact h.symm

def fast (n i : ℕ) : Prop := i+2 < n ∧ prior i = outLabel i
instance (n i : ℕ) : Decidable (fast n i) := by unfold fast; infer_instance

def instant (n : ℕ) := ∑ i ∈ (range n).filter (fast n), prior i
def rest (n : ℕ) := ∑ i ∈ (range n).filter (fun i => ¬fast n i), prior i

lemma split_input (n : ℕ) : instant n + rest n = incoming n := by
  exact sum_filter_add_sum_filter_not _ _ _

def weight (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :=
  ∑ i ∈ (range n).filter (fun i => P (gap i)), prior i

theorem shift_weight (n : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ p, P p → Q (p+1)) : weight n P ≤ weight n Q + rest n := by
  let J := (range n).filter fun i => P (gap i) ∧ fast n i
  have sub : J.image (fun i => i+2) ⊆ (range n).filter (fun i => Q (gap i)) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hp,hl,he⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_range.mpr hl, (transport i he).1.symm ▸ h _ hp⟩
  have le : (∑ i ∈ J, prior i) ≤ weight n Q := by
    apply le_trans _ (sum_le_sum_of_subset sub (f := prior))
    rw [sum_image (by intro i _ j _ e; exact Nat.add_right_cancel e)]
    exact le_of_eq (sum_congr rfl fun i hi => (transport i (mem_filter.mp hi).2.2.2).2.symm)
  apply le_trans _ (Nat.add_le_add_right le (rest n))
  unfold weight J rest
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hp : P (gap i) <;> by_cases hf : fast n i <;> simp [hp,hf]

theorem row_weight (n p : ℕ) : (∑ i ∈ visits n p, prior i) ≤ rest n := by
  have h := shift_weight n (fun q => p ≤ q) (fun q => p < q) (by intros; omega)
  have eq : weight n (fun q => p ≤ q) =
      (∑ i ∈ visits n p, prior i) + weight n (fun q => p < q) := by
    unfold weight visits
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split_ifs <;> omega
  omega

theorem peak_rest (n p : ℕ) : freq n p ^ 2 ≤ 2*rest n + n := by
  have h := triangular ((visits n p).image prior)
  unfold mass at h
  have inj : Set.InjOn prior ↑(visits n p) := prior_inj n p
  rw [card_image_of_injOn inj, sum_image inj] at h
  have hc : (visits n p).card ≤ n := (card_filter_le _ _).trans (card_range n).le
  change (visits n p).card ^ 2 ≤ _
  have := row_weight n p
  omega

def displaced (n k : ℕ) (b : ℕ → ℕ) :=
  (∑ i ∈ range k, localMass (b i) (b (i+1))) - instant n

theorem peak_displaced (n p u k : ℕ) (b : ℕ → ℕ) (hb : Monotone b)
    (hz : b 0 = 0) (hend : b k = n) :
    u * freq n p ^ 2 ≤ 2*u*displaced n k b + 2*k*cost n u + u*n := by
  have h := partition_bound n u k b hb hz hend
  rw [← split_input, Nat.mul_add] at h
  have le : (∑ i ∈ range k, localMass (b i) (b (i+1))) ≤ displaced n k b + instant n := by
    unfold displaced
    omega
  linarith [Nat.mul_le_mul_left u le, Nat.mul_le_mul_left u (peak_rest n p)]

lemma union_mass (S T : Finset ℕ) : mass (S ∪ T) ≤ mass S + mass T := by
  unfold mass
  have : mass (S ∪ T) + mass (S ∩ T) = mass S + mass T := sum_union_inter
  unfold mass at this
  omega

lemma cover_mass (S : Finset ℕ) (F : ℕ → Finset ℕ) :
    mass (S.biUnion F) ≤ ∑ p ∈ S, mass (F p) := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert p S hp ih =>
    rw [biUnion_insert, sum_insert hp]
    exact (union_mass _ _).trans (Nat.add_le_add_left ih _)

def earlier (J : Finset ℕ) :=
  (J.filter fun i => ∃ j ∈ J, j < i ∧ outLabel j = prior i).image prior

def back (t n : ℕ) := ∑ p ∈ (range n).image gap, mass (earlier (visits n p \ visits t p))
def stock (t n : ℕ) := mass ((range n \ range t).image prior)

theorem last_back (t n : ℕ) :
    stock t n ≤ back t n + windowLoss t n + 2*(n+2) := by
  let W := range n \ range t
  let J := fun p => visits n p \ visits t p
  let F := fun p => earlier (J p) ∪ ((J p).image prior \ (J p).image outLabel)
  let S := (range n).image gap
  have sub : W.image prior ⊆ (S.biUnion F) ∪ {outLabel (n-2),outLabel (n-1)} := by
    intro x hx
    obtain ⟨r,hr,he⟩ := mem_image.mp hx
    have ne : (W.filter fun i => prior i = x).Nonempty := ⟨r,mem_filter.mpr ⟨hr,he⟩⟩
    obtain ⟨i,hi,hm⟩ := exists_max_image _ (fun i => i) ne
    obtain ⟨hw,hi⟩ := mem_filter.mp hi
    have hw' := hw
    simp only [W,mem_sdiff,mem_range] at hw'
    by_cases h : x ∉ ({outLabel (n-2),outLabel (n-1)} : Finset ℕ)
    · apply mem_union.mpr
      left
      apply mem_biUnion.mpr
      have hj : i ∈ J (gap i) := by simp [J,visits]; omega
      refine ⟨gap i,mem_image_of_mem _ (mem_range.mpr hw'.1),?_⟩
      apply mem_union.mpr
      by_cases g : x ∈ (J (gap i)).image outLabel
      · obtain ⟨j,hj',ej⟩ := mem_image.mp g
        have lt : j < i := by
          by_contra! hg
          simp only [J,visits,mem_sdiff,mem_filter,mem_range] at hj'
          by_cases l : j+2 < n
          · have hh := hm (j+2) (mem_filter.mpr ⟨by simp [W]; omega,ej⟩)
            omega
          · apply False.elim; apply h
            rcases (show j = n-2 ∨ j = n-1 by omega) with e|e <;> rw [← ej,e] <;> simp
        exact Or.inl (mem_image.mpr ⟨i,mem_filter.mpr ⟨hj, j,hj',lt,ej.trans hi.symm⟩,hi⟩)
      · exact Or.inr (mem_sdiff.mpr ⟨mem_image.mpr ⟨i,hj,hi⟩,g⟩)
    · exact mem_union.mpr (Or.inr (not_not.mp h))
  have hu : mass (S.biUnion F) ≤ back t n + windowLoss t n := by
    apply (cover_mass _ _).trans
    unfold back windowLoss
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    exact (union_mass _ _).trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  have hd : mass {outLabel (n-2),outLabel (n-1)} ≤ 2*(n+2) := by
    have h := union_mass {outLabel (n-2)} {outLabel (n-1)}
    simp only [singleton_union] at h
    apply h.trans
    simp only [mass, sum_singleton, outLabel]
    have := gap_size (n-2+1)
    have := gap_size (n-1+1)
    omega
  exact (sum_le_sum_of_subset (f := fun x => x) sub).trans
    ((union_mass _ _).trans (Nat.add_le_add hu hd))

lemma peak_stock (t n p : ℕ) :
    (visits n p \ visits t p).card^2 ≤ 2*stock t n + (n-t) := by
  let J := visits n p \ visits t p
  have sub : J ⊆ range n \ range t := by
    intro i hi
    simp only [J,visits,mem_sdiff,mem_filter] at hi
    simp only [mem_sdiff]
    tauto
  have inj : Set.InjOn prior ↑J :=
    fun _ ha _ hb e => prior_inj n p (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 e
  have h := triangular (J.image prior)
  rw [card_image_of_injOn inj] at h
  have le : mass (J.image prior) ≤ stock t n :=
    by
      unfold mass stock
      apply sum_le_sum_of_subset
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem _ (sub hi)
  have hc : J.card ≤ n-t := by
    by_cases ht : t ≤ n
    · simpa [card_sdiff_of_subset (range_mono ht)] using card_le_card sub
    · have he : range n \ range t = ∅ := sdiff_eq_empty_iff_subset.mpr (range_mono (by omega))
      simpa [he] using (card_le_card sub).trans (show (range n \ range t).card ≤ n-t by simp [he])
  change J.card^2 ≤ _
  omega

theorem oriented (n u k : ℕ) (b : ℕ → ℕ) (hb : Monotone b)
    (hend : b k = n) :
    u*(∑ i ∈ range k, stock (b i) (b (i+1))) ≤
    u*(∑ i ∈ range k, back (b i) (b (i+1))) + k*(cost n u + u*(2*(n+2))) := by
  have h : ∀ i ∈ range k, u*stock (b i) (b (i+1)) ≤
      u*back (b i) (b (i+1)) + (cost n u + u*(2*(n+2))) := by
    intro i hi
    have he : b (i+1) ≤ n := hend ▸ hb (mem_range.mp hi)
    have hl := (localize _ _ u (hb (Nat.le_succ i))).trans (cost_mono _ _ _ he)
    have hu := Nat.mul_le_mul_left u (last_back (b i) (b (i+1)))
    have hn := Nat.mul_le_mul_left u (show 2*(b (i+1)+2) ≤ 2*(n+2) by omega)
    linarith only [hl,hu,hn]
  have hh := sum_le_sum h
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul] at hh
  linarith only [hh]

theorem order_test (i j : ℕ) (hi : 0 < i) (hx : prior i = outLabel j)
    (hp : gap i = gap j) : gap (j+2) < gap j ↔ j+2 < i := by
  cases i with
  | zero => omega
  | succ r =>
    change gap r = gap (j+1) at hx
    rcases lt_trichotomy r (j+1) with h|h|h
    · have he : gap (r+1) < gap (j+2) := row r (j+1) h hx
      omega
    · subst r; change gap (j+2) = gap j at hp; omega
    · have he : gap (j+2) < gap (r+1) := row (j+1) r h hx.symm
      omega

def outWeight (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :=
  ∑ i ∈ (range n).filter (fun i => P (gap i)), outLabel i

lemma filtered_mass (n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (g : ℕ → ℕ) (hg : ∀ p, Set.InjOn g ↑(visits n p)) :
    (∑ i ∈ (range n).filter (fun i => P (gap i)), g i) =
    ∑ p ∈ (range n).image gap, if P p then mass ((visits n p).image g) else 0 := by
  have hm : ∀ i ∈ range n, gap i ∈ (range n).image gap :=
    fun i hi => mem_image_of_mem gap hi
  rw [sum_filter, ← sum_fiberwise_of_maps_to hm (fun i => if P (gap i) then g i else 0)]
  apply sum_congr rfl
  intro p _
  change (∑ i ∈ visits n p, if P (gap i) then g i else 0) = _
  unfold mass
  rw [sum_image (hg p)]
  trans ∑ i ∈ visits n p, if P p then g i else 0
  swap
  · simp [sum_ite_irrel]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

lemma label_cut (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    weight n P ≤ outWeight n P + cut n := by
  unfold weight outWeight cut
  rw [filtered_mass n P prior (prior_inj n), filtered_mass n P outLabel (out_inj n),
    ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  split
  · let S := (visits n p).image prior
    let T := (visits n p).image outLabel
    have sub : S ⊆ T ∪ (S \ T) := by intro x hx; simp [hx]
    have le : mass S ≤ mass (T ∪ (S \ T)) := sum_le_sum_of_subset (f := fun x => x) sub
    exact le.trans ((union_mass _ _).trans (Nat.add_le_add_left (Nat.le_add_right _ _) _))
  · omega

def down (n : ℕ) :=
  ∑ i ∈ (range n).filter (fun i => i+2 ≥ n ∨ gap (i+2) < gap i), outLabel i

def rise (n p : ℕ) :=
  ∑ i ∈ (range n).filter (fun i => gap i = p ∧ gap i < gap (i+2)), outLabel i

theorem rise_bound (n p : ℕ) : rise n p ≤ down n + cut n := by
  let J := (range n).filter fun i => p < gap (i+2) ∧ i+2 < n
  have sub : J.image (fun i => i+2) ⊆ (range n).filter (fun i => p < gap i) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hi).2.2,(mem_filter.mp hi).2.1⟩
  have le : (∑ i ∈ J, outLabel i) ≤ weight n (fun q => p < q) := by
    apply le_trans _ (sum_le_sum_of_subset sub (f := prior))
    rw [sum_image (by intro i _ j _ e; exact Nat.add_right_cancel e)]
    exact le_rfl
  have hh : rise n p + outWeight n (fun q => p < q) ≤ (∑ i ∈ J, outLabel i) + down n := by
    unfold rise outWeight J down
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split_ifs <;> omega
  have := label_cut n (fun q => p < q)
  omega

theorem nonloop (n p : ℕ) :
    (∑ i ∈ (range n).filter (fun i => gap i = p ∧ gap (i+2) ≠ gap i), outLabel i)
      ≤ 2*down n + cut n := by
  have h := rise_bound n p
  apply le_trans _ (show rise n p + down n ≤ 2*down n + cut n by omega)
  unfold rise down
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs <;> omega

def sandwich (p x : ℕ) : Prop :=
  ∃ i, gap i = p ∧ gap (i+1) = x ∧ gap (i+2) = p

lemma before_peak (i j x y : ℕ) (he : gap i = gap j)
    (hx : gap (i+1) = x) (hy : gap (j+1) = y) (hlt : x < y) : i < j := by
  by_contra h
  rcases eq_or_lt_of_le (le_of_not_gt h) with h'|h'
  · subst j; omega
  · have := row j i h' he.symm
    omega

lemma next_peak (p x i : ℕ) (hp : gap i = p) (hx : gap (i+1) = x)
    (hr : gap (i+2) = p) (hs : sandwich p (x+1)) :
    gap (i+3) = x+1 ∧ gap (i+4) = p := by
  obtain ⟨j,hj,hu,hv⟩ := hs
  have lt := before_peak i j x (x+1) (hp.trans hj.symm) hx hu (by omega)
  by_cases he : j = i+1
  · subst j
    have h1 : gap (i+3) = p := hv
    have h2 := row i (i+2) (by omega) (hp.trans hr.symm)
    change gap (i+2) = x+1 at hu
    omega
  have ht : i+2 ≤ j := by omega
  rcases eq_or_lt_of_le ht with h|h
  · subst j
    exact ⟨hu,hv⟩
  · have hl := row i (i+2) (by omega) (hp.trans hr.symm)
    have hh := row (i+2) j h (hr.trans hj.symm)
    omega

lemma peak_run (p t i k : ℕ) (hp : gap i = p) (ht : gap (i+1) = t)
    (hr : gap (i+2) = p) (hs : ∀ j ≤ k, sandwich p (t+j)) :
    gap (i+2*k) = p ∧ gap (i+2*k+1) = t+k ∧ gap (i+2*k+2) = p ∧
    2*a (i+2*k) + k = 2*a i + 2*k*(p+t) + k^2 := by
  induction k with
  | zero => simp [hp,ht,hr]
  | succ k ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih (fun j hj => hs j (by omega))
    obtain ⟨h5,h6⟩ := next_peak p (t+k) (i+2*k) h1 h2 h3 (hs (k+1) le_rfl)
    rw [show i+2*(k+1)=i+2*k+2 by omega]
    refine ⟨h3,h5,h6,?_⟩
    have hm := monoA (Nat.lt_succ_self (i+2*k))
    have hm' := monoA (Nat.lt_succ_self (i+2*k+1))
    change a (i+2*k+1) - a (i+2*k) = p at h1
    change a (i+2*k+2) - a (i+2*k+1) = t+k at h2
    change a (i+2*k) < a (i+2*k+1) at hm
    change a (i+2*k+1) < a (i+2*k+2) at hm'
    have hz : a (i+2*k+2) = a (i+2*k) + p + (t+k) := by omega
    nlinarith only [hz,h4]

lemma block_hit (p t q k r : ℕ) (hk : 0 < k) (hsmall : t+k < q)
    (hq : 2*q+k = 2*k*(p+t)+k^2) (hs : ∀ j ≤ k, sandwich p (t+j))
    (hr : gap r = p) (hu : gap (r+1) = q) :
    ∃ z ∈ hits (r+2) q, z.2 = z.1 + 2*k := by
  obtain ⟨i,h1,h2,h3⟩ := hs 0 (Nat.zero_le k)
  rw [add_zero] at h2
  obtain ⟨ha,hb,_,hc⟩ := peak_run p t i k h1 h2 h3 hs
  have lt := before_peak (i+2*k) r (t+k) q (ha.trans hr.symm) hb hu hsmall
  refine ⟨(i,i+2*k),?_,rfl⟩
  simp only [hits,mem_filter,mem_product,mem_range]
  omega

theorem forced_lengths (p q : ℕ) (T : Finset ℕ) (hs : sandwich p q)
    (hb : ∀ k ∈ T, 0 < k ∧ ∃ t, t+k < q ∧ 2*q+k = 2*k*(p+t)+k^2 ∧
      ∀ j ≤ k, sandwich p (t+j)) :
    T.card + 1 ≤ p := by
  obtain ⟨r,hr,hu,hv⟩ := hs
  let length := fun z : ℕ × ℕ => (z.2-z.1)/2
  have sub : T ⊆ (hits (r+2) q).image length := by
    intro k hk
    obtain ⟨hk',t,ht,he,hts⟩ := hb k hk
    obtain ⟨z,hz,hl⟩ := block_hit p t q k r hk' ht he hts hr hu
    exact mem_image.mpr ⟨z,hz,by unfold length; omega⟩
  have hh := (card_le_card sub).trans card_image_le
  change a (r+3) - a (r+2) = p at hv
  rw [step (r+1),hu] at hv
  change a (r+2) + 1 + (hits (r+2) q).card - a (r+2) = p at hv
  omega


def multi (n : ℕ) := ∑ i ∈ range n, extra i

lemma output_cost (n p : ℕ) :
    2 * mass ((visits n p).image outLabel) ≤ (freq n p)^2 + 3*freq n p + 2*multi n := by
  unfold mass
  rw [sum_image (out_inj n p)]
  unfold visits multi
  induction n with
  | zero => simp [freq]
  | succ n ih =>
    rw [sum_range_succ, freqSucc, range_add_one, filter_insert]
    by_cases he : gap n = p
    · simp only [if_pos he]
      rw [sum_insert (by simp)]
      have h : outLabel n = 2 + freq n p + extra n := by
        have le := singleHits (n+1) (gap n)
        unfold extra
        rw [freqSucc, if_pos rfl, he] at le ⊢
        unfold outLabel
        rw [gap_rec, prior, he]
        omega
      nlinarith only [ih,h]
    · simp only [if_neg he, add_zero]
      omega

def budget (n : ℕ) := 2 * down n + cut n + 4*n + 2*multi n

lemma missing_cost (n p d U : ℕ) (B : Finset ℕ) (hu : 2*U ≤ freq n p)
    (hb : ∀ x ∈ B, d ≤ x ∧ x ≤ U ∧ ¬ sandwich p x) :
    d*B.card ≤ budget n := by
  let S := (visits n p).image outLabel
  have hcard : S.card = freq n p := card_image_of_injOn (out_inj n p)
  have hsize : freq n p ≤ n := (card_filter_le _ _).trans (card_range n).le
  have hB : mass (B \ S) ≤ (B \ S).card * U := by
    have h := sum_le_sum (s := B \ S) (fun x hx => (hb x (mem_sdiff.mp hx).1).2.1)
    simpa [mass] using h
  have miss : d*(B \ S).card ≤ 4*n + 2*multi n := by
    by_cases h : (B \ S).Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨hl,hr,_⟩ := hb x (mem_sdiff.mp hx).1
      have dis : Disjoint S (B \ S) := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a)
      have ht := triangular (S ∪ (B \ S))
      rw [card_union_of_disjoint dis, hcard] at ht
      have hm : mass (S ∪ (B \ S)) = mass S + mass (B \ S) := sum_union dis
      rw [hm] at ht
      have hc : 2*mass S ≤ (freq n p)^2 + 3*freq n p + 2*multi n := output_cost n p
      have hs : (B \ S).card ≤ (B \ S).card^2 := Nat.le_self_pow (by decide) _
      nlinarith only [ht,hc,hsize,hB,hs,
        Nat.mul_le_mul_right (B \ S).card (show d + 2*U ≤ 2*freq n p by omega)]
    · simp [not_nonempty_iff_eq_empty.mp h]
  have paid : d*(B ∩ S).card ≤ 2*down n + cut n := by
    let J := (range n).filter fun i => gap i = p ∧ gap (i+2) ≠ gap i
    have sub : B ∩ S ⊆ J.image outLabel := by
      intro x hx
      obtain ⟨hxb,hxs⟩ := mem_inter.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hxs
      obtain ⟨hr,he⟩ := mem_filter.mp hi
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hr,he,fun e =>
        (hb _ hxb).2.2 ⟨i,he,rfl,e.trans he⟩⟩,rfl⟩
    have inj : Set.InjOn outLabel ↑J := by
      intro i hi j hj h
      exact out_inj n p (mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩)
        (mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩) h
    have h := sum_le_sum (s := B ∩ S) (fun x hx => (hb x (mem_inter.mp hx).1).1)
    rw [sum_const,smul_eq_mul,mul_comm] at h
    apply h.trans
    apply (sum_le_sum_of_subset (f := fun x => x) sub).trans
    rw [sum_image inj]
    exact nonloop n p
  unfold budget
  rw [← card_sdiff_add_card_inter B S, Nat.mul_add]
  omega

lemma twin_hits (p t q k r : ℕ) (hk : 0 < k) (hsmall : t+k < q)
    (hq : 2*q+k = 2*k*(p+t)+k^2) (hs : ∀ j ≤ k, sandwich p (t+j))
    (hr : gap r = p) (hu : gap (r+1) = q) (b : ℕ) (hb : b < 2) :
    ∃ z ∈ hits (r+2) q, (z.2-z.1)/2 = k ∧ z.1%2 = b := by
  obtain ⟨i,h1,h2,h3⟩ := hs 0 (Nat.zero_le k)
  rw [add_zero] at h2
  obtain ⟨ha,hc,_,hd⟩ := peak_run p t i k h1 h2 h3 hs
  have lt := before_peak (i+2*k) r (t+k) q (ha.trans hr.symm) hc hu hsmall
  by_cases he : i%2 = b
  · refine ⟨(i,i+2*k),?_,by simp,he⟩
    simp only [hits,mem_filter,mem_product,mem_range]
    omega
  · have hmi : a i < a (i+1) := monoA (by omega)
    have hmj : a (i+2*k) < a (i+2*k+1) := monoA (by omega)
    unfold gap at h1 ha
    refine ⟨(i+1,i+2*k+1),?_,?_,?_⟩ <;>
      simp only [hits,mem_filter,mem_product,mem_range] <;> omega

def ready (p q k : ℕ) : Prop :=
  0 < k ∧ ∃ t, t+k < q ∧ 2*q+k = 2*k*(p+t)+k^2 ∧ ∀ j ≤ k, sandwich p (t+j)

theorem double_force (p q : ℕ) (T : Finset ℕ) (hs : sandwich p q)
    (hb : ∀ k ∈ T, ready p q k) : 2*T.card + 2 ≤ p := by
  obtain ⟨r,hr,hu,hv⟩ := hs
  let code := fun z : ℕ × ℕ => ((z.2-z.1)/2,z.1%2)
  have sub : insert (0,(r+1)%2) (T ×ˢ range 2) ⊆ (hits (r+2) q).image code := by
    rintro ⟨k,b⟩ hx
    rcases mem_insert.mp hx with e|h
    · rw [e]
      exact mem_image.mpr ⟨(r+1,r+2),mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (by simp),mem_range.mpr (by simp)⟩,by simp,hu⟩,
        Prod.ext (by simp [code]) rfl⟩
    · obtain ⟨hk,ht⟩ := mem_product.mp h
      obtain ⟨hp,t,hl,he,hs⟩ := hb k hk
      obtain ⟨z,hz,ha,hc⟩ := twin_hits p t q k r hp hl he hs hr hu b (mem_range.mp ht)
      exact mem_image.mpr ⟨z,hz,Prod.ext ha hc⟩
  have hh := (card_le_card sub).trans card_image_le
  have hn : (0,(r+1)%2) ∉ T ×ˢ range 2 := fun h => (Nat.lt_irrefl 0)
    (hb 0 (mem_product.mp h).1).1
  rw [card_insert_of_notMem hn,card_product,card_range] at hh
  change a (r+3) - a (r+2) = p at hv
  rw [step (r+1),hu] at hv
  change a (r+2) + 1 + (hits (r+2) q).card - a (r+2) = p at hv
  omega

lemma avoid_cost (p M k b d : ℕ) (B : Finset ℕ) (hk : 3 ≤ k)
    (hs : k*k ≤ M) (hd : k ∣ M) (ho : Odd k)
    (hl : k*(d+p+k) ≤ 2*M*b)
    (hb : ∀ x, d ≤ x → x ≤ 4*M*b → ¬ sandwich p x → x ∈ B) :
    ∀ J : Finset ℕ, J ⊆ Ico b (2*b) →
      (∀ s ∈ J, ¬ ready p (2*M*s) k) → J.card ≤ B.card := by
  let t := fun s => (2*M*s)/k - (p+k/2)
  have hp : 0 < k := by omega
  have div : ∀ s, k*((2*M*s)/k) = 2*M*s :=
    fun s => Nat.mul_div_cancel' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
  have ht : ∀ s ∈ Ico b (2*b), d ≤ t s ∧ t s+k < 2*M*s ∧
      2*(2*M*s)+k = 2*k*(p+t s)+k^2 := by
    intro s h
    obtain ⟨le,_⟩ := mem_Ico.mp h
    have hq : d+p+k ≤ 2*M*s/k := Nat.le_of_mul_le_mul_left
      ((hl.trans (Nat.mul_le_mul_left _ le)).trans_eq (div s).symm) hp
    have e : t s + (p+k/2) = 2*M*s/k := by unfold t; omega
    have hmul := congrArg (fun z => k*z) e
    change k*(t s+(p+k/2)) = k*(2*M*s/k) at hmul
    rw [div] at hmul
    have odd : 2*(k/2)+1 = k := by obtain ⟨a,ha⟩ := ho; omega
    refine ⟨by omega,?_,?_⟩
    · have hh := Nat.mul_le_mul_right (2*M*s/k) hk
      rw [div] at hh
      omega
    · have eq : k*(2*(k/2)+1) = k*k := congrArg (fun z => k*z) odd
      nlinarith only [hmul,eq]
  intro J hJ bad
  have h : ∀ s ∈ J, ∃ x, x ∈ B ∧ t s ≤ x ∧ x ≤ t s+k := by
    intro s h
    obtain ⟨lo,hi,eq⟩ := ht s (hJ h)
    by_contra! hn
    apply bad s h
    refine ⟨hp,t s,hi,eq,?_⟩
    intro j hj
    by_contra he
    have hle := Nat.mul_le_mul_left (2*M) (mem_Ico.mp (hJ h)).2.le
    have le : 2*M*s ≤ 4*M*b := by linarith only [hle]
    exact (not_lt_of_ge (Nat.add_le_add_left hj _))
      (hn (t s+j) (hb _ (by omega) (by omega) he) (by omega))
  choose! f hf using h
  have inc : ∀ s ∈ J, ∀ r ∈ J, s < r → f s < f r := by
    intro s h r g lt
    have hmul := Nat.mul_le_mul_left (2*M) (show s+1 ≤ r by omega)
    have le : 2*M*s/k + 2*k ≤ 2*M*r/k := by
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [Nat.mul_add,div,div]
      nlinarith only [hs,hmul]
    have := (hf s h).2.2
    have := (hf r g).2.1
    have := (ht s (hJ h)).1
    have he : d+p+k ≤ 2*M*s/k := Nat.le_of_mul_le_mul_left
      ((hl.trans (Nat.mul_le_mul_left _ (mem_Ico.mp (hJ h)).1)).trans_eq (div s).symm) hp
    unfold t at *
    omega
  apply card_le_card_of_injOn f (fun s h => (hf s h).1)
  intro s h r g he
  rcases lt_trichotomy s r with l|l|l
  · exact False.elim ((inc s h r g l).ne he)
  · exact l
  · exact False.elim ((inc r g s h l).ne he.symm)


theorem divisor_mask (p M b d : ℕ) (T B : Finset ℕ)
    (hp : 0 < p) (hc : p ≤ T.card) (hm : 0 < M) (hd : d ≤ 2*M*b)
    (hT : ∀ k ∈ T, 3 ≤ k ∧ k*k ≤ M ∧ k ∣ M ∧ Odd k ∧ k*(d+p+k) ≤ 2*M*b)
    (hb : ∀ x, d ≤ x → x ≤ 4*M*b → ¬ sandwich p x → x ∈ B) :
    b ≤ 3*B.card := by
  classical
  let S := Ico b (2*b)
  let G := S.filter fun s => sandwich p (2*M*s)
  have misses : (S \ G).card ≤ B.card := by
    apply card_le_card_of_injOn (fun s => 2*M*s)
    · intro s h
      obtain ⟨hs,hn⟩ := mem_sdiff.mp h
      obtain ⟨lo,hi⟩ := mem_Ico.mp hs
      apply hb
      · exact hd.trans (Nat.mul_le_mul_left _ lo)
      · have := Nat.mul_le_mul_left (2*M) hi.le
        linarith only [this]
      · exact fun h => hn (mem_filter.mpr ⟨hs,h⟩)
    · intro s _ t _ he
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2*M) he
  let fail := fun s k => if ¬ ready p (2*M*s) k then 1 else 0
  have rows : ∀ s ∈ G, T.card ≤ 2 * ∑ k ∈ T, fail s k := by
    intro s hs
    let P := fun k => ready p (2*M*s) k
    have f := double_force p (2*M*s) (T.filter P) (mem_filter.mp hs).2
      (fun k hk => (mem_filter.mp hk).2)
    have eq : (∑ k ∈ T, fail s k) = (T.filter fun k => ¬ P k).card := by
      simp only [fail,P,sum_boole,Nat.cast_id]
    rw [eq]
    have := card_filter_add_card_filter_not (s := T) P
    omega
  have cols : ∀ k ∈ T, (∑ s ∈ G, fail s k) ≤ B.card := by
    intro k hk
    obtain ⟨h1,h2,h3,h4,h5⟩ := hT k hk
    have eq : (∑ s ∈ G, fail s k) = (G.filter fun s => ¬ ready p (2*M*s) k).card := by
      simp only [fail,sum_boole,Nat.cast_id]
    rw [eq]
    exact avoid_cost p M k b d B h1 h2 h3 h4 h5 hb _
      (fun _ hs => (mem_filter.mp (mem_filter.mp hs).1).1) (fun _ hs => (mem_filter.mp hs).2)
  have hr := sum_le_sum rows
  rw [sum_const,smul_eq_mul,← mul_sum,sum_comm] at hr
  have hl := sum_le_sum cols
  rw [sum_const,smul_eq_mul] at hl
  have c : G.card ≤ 2*B.card := by
    apply Nat.le_of_mul_le_mul_left _ (hp.trans_le hc)
    nlinarith only [hr,hl]
  have hsub : G ⊆ S := filter_subset _ _
  rw [card_sdiff_of_subset hsub] at misses
  have ss : S.card = b := by simp [S]; omega
  omega

theorem divisor_obstruction (n p M b d : ℕ) (T : Finset ℕ)
    (hp : 0 < p) (hc : p ≤ T.card) (hm : 0 < M) (hd : d ≤ 2*M*b)
    (hT : ∀ k ∈ T, 3 ≤ k ∧ k*k ≤ M ∧ k ∣ M ∧ Odd k ∧ k*(d+p+k) ≤ 2*M*b)
    (hf : 8*M*b ≤ freq n p) : d*b ≤ 3*budget n := by
  classical
  let B := (Icc d (4*M*b)).filter fun x => ¬ sandwich p x
  have hb := divisor_mask p M b d T B hp hc hm hd hT (fun x lo hi h =>
    mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,h⟩)
  have le := missing_cost n p d (4*M*b) B (by linarith only [hf]) (by
    intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,e⟩)
  nlinarith only [le,Nat.mul_le_mul_left d hb]

theorem divisor_frequency (n p M R : ℕ) (T : Finset ℕ)
    (hp : 0 < p) (hc : p ≤ T.card) (hpr : p ≤ R) (hr : R*R ≤ M)
    (hT : ∀ k ∈ T, 3 ≤ k ∧ k ≤ R ∧ k ∣ M ∧ Odd k) :
    R * freq n p ^ 2 ≤ 768*M^2*budget n + 256*M^2*R := by
  have hR := hp.trans_le hpr
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hr
  let b := freq n p / (8*M)
  have lo : 8*M*b ≤ freq n p := Nat.mul_div_le _ _
  have hi : freq n p < 8*M*(b+1) :=
    by rw [Nat.mul_comm (8*M)]; exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 8*M)).mp (Nat.lt_succ_self b)
  by_cases hb : 2 ≤ b
  · have hd : R*b ≤ 2*M*b :=
      Nat.mul_le_mul_right _ (by nlinarith only [hr,hR])
    have h := divisor_obstruction n p M b (R*b) T hp hc hm hd (by
      intro k hk
      obtain ⟨h1,h2,h3,h4⟩ := hT k hk
      refine ⟨h1,(Nat.mul_le_mul h2 h2).trans hr,h3,h4,?_⟩
      have he := Nat.mul_le_mul h2 (show R*b+p+k ≤ R*(b+2) by nlinarith)
      nlinarith only [he,Nat.mul_le_mul_right (b+2) hr,Nat.mul_le_mul_left M hb]) lo
    have hs : freq n p ^ 2 ≤ (16*M*b)^2 :=
      Nat.pow_le_pow_left (by nlinarith only [hi,Nat.mul_le_mul_left M hb]) _
    nlinarith only [Nat.mul_le_mul_left R hs, Nat.mul_le_mul_left (256*M^2) h,
      Nat.zero_le (256*M^2*R)]
  · have hs : freq n p ^ 2 ≤ (16*M)^2 :=
      Nat.pow_le_pow_left (by nlinarith only [hi,Nat.mul_le_mul_left (8*M) (show b+1 ≤ 2 by omega)]) _
    nlinarith only [Nat.mul_le_mul_left R hs, Nat.zero_le (768*M^2*budget n)]

#print axioms missing_cost
#print axioms double_force
#print axioms avoid_cost
#print axioms divisor_mask
#print axioms divisor_obstruction
#print axioms divisor_frequency
end OMA.S_oeis_a399492
