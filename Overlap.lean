import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sigma

/-
Weighted costs of adjacent minima for OEIS A399492. Finite estimates, not a proof of the conjecture.
The sequence definition below is from lefttosolve2/open-math-agents,
statements/oeis-a399492.lean (credit @gblacher2).
The adjacent sum counting argument is related to the work of @Mikurox,
Left to Solve notes #3237079 and #3240401.
Extends Ascent.lean (134ed4a), Paired.lean (1d2798e) and Cut.lean (#3369887). Author account: Huashan258. Developed with Codex.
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




def dev (i : ℕ) :=
  10 * extra i - 9 * gap i

def D (n : ℕ) := ∑ i ∈ range n, dev i
def prior : ℕ → ℕ
  | 0 => 0
  | i+1 => gap i
def loss : ℕ → ℕ
  | 0 => 0
  | i+1 => dev i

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




def L (n : ℕ) := ∑ i ∈ range n, extra i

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





def income (i p : ℕ) := ∑ j ∈ (range i).filter (fun j => gap j = p), (prior j + 1)
def slack (i p : ℕ) := 2*income i p - (freq i p)^2
def bank (N i : ℕ) := ∑ p ∈ range (N+2), freq i p * slack i p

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

lemma income_step (i p : ℕ) : income (i+1) p =
    income i p + if gap i = p then prior i + 1 else 0 := by
  unfold income
  rw [sum_filter,sum_filter]
  rw [sum_range_succ]

lemma slack_step (i : ℕ) :
    slack (i+1) (gap i) + 2*freq i (gap i) =
    slack i (gap i) + 2*prior i + 1 := by
  have h := slack_eq (i+1) (gap i)
  rw [freqSucc, income_step,if_pos rfl,if_pos rfl] at h
  nlinarith only [h,slack_eq i (gap i)]

lemma bank_step (N i : ℕ) (hi : i ≤ N) :
    bank N (i+1) + 2*(freq i (gap i)+1)*freq i (gap i) =
    bank N i + slack i (gap i) + (freq i (gap i)+1)*(2*prior i+1) := by
  have hm : gap i ∈ range (N+2) := mem_range.mpr (by have := gap_size i; omega)
  unfold bank
  rw [← add_sum_erase _ _ hm,← add_sum_erase (range (N+2)) (fun p => freq i p * slack i p) hm]
  have he : (∑ p ∈ (range (N+2)).erase (gap i), freq (i+1) p * slack (i+1) p) =
      ∑ p ∈ (range (N+2)).erase (gap i), freq i p * slack i p := by
    apply sum_congr rfl
    intro p hp
    have h := (mem_erase.mp hp).1.symm
    simp [slack,freqSucc,income_step,h]
  rw [he,freqSucc,if_pos rfl]
  nlinarith only [congrArg (fun z : ℕ => (freq i (gap i)+1)*z) (slack_step i)]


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

def potential (N i : ℕ) := bank N i + (prior i)^2 + (gap i)^2
def delta (x y : ℕ) := (x-y)+(y-x)
def change2 (i : ℕ) := (delta (prior i) (gap (i+1)))^2

lemma response_eq (i : ℕ) : gap (i+1) = freq i (gap i)+2+extra i := by
  change a (i+2) - a (i+1) = _
  rw [step]
  have h := singleHits (i+1) (gap i)
  unfold extra
  rw [freqSucc,if_pos rfl] at h ⊢
  omega

lemma scalar (q r t w : ℕ) (h : q = t+2+w) :
    (delta r q)^2 + q^2 + 2*(t+1)*r ≤
    r^2 + 2*(t+1)^2 + 4*q*(w+1) := by
  have he : (delta r q)^2+2*r*q = r^2+q^2 := by
    rcases le_total r q with hl | hl
    · rw [delta,Nat.sub_eq_zero_of_le hl,zero_add]
      nlinarith only [congrArg (fun z : ℕ => z^2) (Nat.sub_add_cancel hl),congrArg (fun z : ℕ => r*z) (Nat.sub_add_cancel hl)]
    · rw [delta,Nat.sub_eq_zero_of_le hl,add_zero]
      nlinarith only [congrArg (fun z : ℕ => z^2) (Nat.sub_add_cancel hl),congrArg (fun z : ℕ => q*z) (Nat.sub_add_cancel hl)]
  subst q
  nlinarith only [he,Nat.zero_le (r*w),Nat.zero_le r,Nat.zero_le w,Nat.zero_le (w^2)]

lemma variation_step (N i : ℕ) (hi : i ≤ N) :
    change2 i + potential N (i+1) ≤ potential N i + slack i (gap i) +
      3*(freq i (gap i)+1)+4*gap (i+1)*(extra i+1) := by
  unfold change2 potential
  rw [show prior (i+1)=gap i from rfl]
  nlinarith only [bank_step N i hi,scalar _ (prior i) _ _ (response_eq i)]



lemma accumulation (N m : ℕ) (hm : m ≤ N) :
    (∑ i ∈ range m, change2 i) + potential N m ≤
    1+m*(2*L N+8*(N+1))+4*(N+1)*(L m + m) := by
  induction m with
  | zero =>
    simp [potential,bank,freq,prior,L,show gap 0 = 1 from rfl]
  | succ m ih =>
    have ht := ih (by omega)
    have hf : freq m (gap m) ≤ m := by
      unfold freq
      exact (card_le_card (filter_subset _ _)).trans (card_range _).le
    have hl : L m ≤ L N := sum_le_sum_of_subset (range_mono (by omega))
    have hh : slack m (gap m)+3*(freq m (gap m)+1) ≤ 2*L N+8*(N+1) := by
      have := slack_bound m (gap m)
      omega
    have hg : gap (m+1) ≤ N+1 := (gap_size _).trans (by omega)
    have hw := Nat.mul_le_mul_right (extra m+1) hg
    have he : L (m+1) = L m + extra m := sum_range_succ _ _
    rw [sum_range_succ,he]
    nlinarith only [ht,hh,hw,variation_step N m (by omega)]

theorem variation (n : ℕ) :
    (∑ i ∈ range n, change2 i) ≤ 6*(n+1)*L n + 12*n*(n+1)+1 := by
  nlinarith only [accumulation n n le_rfl,Nat.zero_le (potential n n),Nat.zero_le (L n)]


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



def incomingSet (n p : ℕ) :=
  ((range n).filter fun j => gap j = p).image prior

theorem holes (n p U : ℕ) (B : Finset ℕ)
    (hm : ∀ x ∈ B, x ≤ U ∧ x ∉ incomingSet n p) :
    2*B.card*freq n p ≤ 2*B.card*(U+1) + 2*L n + 5*n + 2 := by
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
  nlinarith only [h,hb,slack_eq n p,slack_bound n p,Nat.zero_le (B.card^2)]


lemma freq_mono (m n p : ℕ) (hm : m ≤ n) : freq m p ≤ freq n p :=
  card_le_card (filter_subset_filter _ (range_mono hm))

lemma hits_mono (m n p : ℕ) (hm : m ≤ n) : (hits m p).card ≤ (hits n p).card := by
  apply card_le_card
  intro z hz
  simp only [hits,mem_filter,mem_product,mem_range] at *
  exact ⟨⟨by omega,by omega⟩,hz.2⟩

def crowded (N M p : ℕ) := (range (3*M)).filter fun q =>
  2*M+2 ≤ q ∧ p ≤ (hits N q).card

lemma early (n N M p q : ℕ) (hc : q ∈ crowded N M p)
    (hr : q ∈ incomingSet n p) (hf : ∀ d, freq N d ≤ M) :
    ∃ i ∈ range n, M ≤ extra i ∧ gap (i+1) = q := by
  obtain ⟨_,hlo,hh⟩ := mem_filter.mp hc
  obtain ⟨j,hj,he⟩ := mem_image.mp hr
  obtain ⟨hi,hp⟩ := mem_filter.mp hj
  have lt := mem_range.mp hi
  cases j with
  | zero => change 0 = q at he; omega
  | succ j =>
    change gap j = q at he
    have ht : j+1 < N := by
      by_contra h
      have hu := hh.trans (hits_mono N (j+1) q (by omega))
      change a (j+2) - a (j+1) = p at hp
      rw [step,he] at hp
      omega
    cases j with
    | zero => rw [show gap 0 = 1 from rfl] at he; omega
    | succ i =>
      have hm := (freq_mono i N (gap i) (by omega)).trans (hf _)
      have hr := response_eq i
      exact ⟨i,mem_range.mpr (by omega),by omega,he⟩

theorem crowded_bound (n N M p : ℕ) (hm : 4*M ≤ freq n p)
    (hf : ∀ d, freq N d ≤ M) :
    M*(crowded N M p).card ≤ 2*L n + 3*n + 1 := by
  let C := crowded N M p
  let R := incomingSet n p
  let A := (range n).filter fun i => M ≤ extra i
  have sub : C ∩ R ⊆ A.image (fun i => gap (i+1)) := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_inter.mp hq
    obtain ⟨i,hi,he,hg⟩ := early n N M p q h1 h2 hf
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,hg⟩
  have hu : ∑ _i ∈ A, M ≤ ∑ i ∈ A, extra i :=
    sum_le_sum (fun _ hi => (mem_filter.mp hi).2)
  rw [sum_const,smul_eq_mul] at hu
  have hw : (C ∩ R).card * M ≤ L n :=
    (Nat.mul_le_mul_right M ((card_le_card sub).trans card_image_le)).trans
      (hu.trans (sum_le_sum_of_subset (filter_subset _ _)))
  have hb := holes n p (3*M-1) (C \ R) (by
    intro q hq
    obtain ⟨hc,hr⟩ := mem_sdiff.mp hq
    have ht := mem_range.mp (mem_filter.mp hc).1
    exact ⟨by omega,hr⟩)
  by_cases hz : M = 0
  · simp [hz]
  rw [show 3*M-1+1=3*M by omega] at hb
  change M*C.card ≤ _
  nlinarith only [hw,hb,Nat.mul_le_mul_left (C \ R).card hm,
    congrArg (fun z : ℕ => M*z) (card_sdiff_add_card_inter C R),Nat.zero_le n]

def width (k i : ℕ) := a (i+2*k) - a i

lemma width_next (k i : ℕ) :
    width (k+1) i = width k i + gap (i+2*k) + gap (i+2*k+1) := by
  have h := monoA.monotone (show i ≤ i+2*k by omega)
  have h1 : a (i+2*k) < a (i+2*k+1) := monoA (by omega)
  have h2 : a (i+2*k+1) < a (i+2*k+2) := monoA (by omega)
  unfold width gap
  rw [show i+2*(k+1)=i+2*k+2 by omega,show i+2*k+1+1=i+2*k+2 by omega]
  omega

lemma word_mono (k i j : ℕ) (hlt : i < j) (hk : 0 < k)
    (he : ∀ l < k, gap (i+2*l) = gap (j+2*l)) :
    width k i < width k j := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hp := he k (by omega)
    have hq := row (i+2*k) (j+2*k) (by omega) hp
    rw [width_next,width_next,hp]
    by_cases hz : k = 0
    · subst k
      simp only [mul_zero,add_zero] at hq
      simp only [width,mul_zero,add_zero,Nat.sub_self]
      omega
    have := ih (by omega) (fun l hl => he l (by omega))
    omega


lemma word_count (k q : ℕ) (R F : Finset ℕ) (hk : 0 < k)
    (hr : ∀ i ∈ F, ∀ l < k, gap (i+2*l) ∈ R) :
    (F.filter fun i => width k i = q).card ≤ R.card^k := by
  let A := F.filter fun i => width k i = q
  let w : ↥A → Fin k → ↥R := fun i j =>
    ⟨gap (i.val+2*j.val), hr i.val (mem_filter.mp i.property).1 j.val j.isLt⟩
  have hi : Function.Injective w := by
    intro i j he
    have hw : ∀ l < k, gap (i.val+2*l) = gap (j.val+2*l) := by
      intro l hl
      exact congrArg Subtype.val (congrFun he ⟨l,hl⟩)
    have h1 := (mem_filter.mp i.property).2
    have h2 := (mem_filter.mp j.property).2
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · have := word_mono k i.val j.val h hk hw
      omega
    · exact h
    · have := word_mono k j.val i.val h hk (fun l hl => (hw l hl).symm)
      omega
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective w hi

def col (F : ℕ → Finset ℕ) (k q : ℕ) :=
  ((F k).filter fun i => width k i = q).card

lemma col_hits (N q : ℕ) (T : Finset ℕ) (F : ℕ → Finset ℕ)
    (hk : ∀ k ∈ T, 0 < k) (hn : ∀ k ∈ T, ∀ i ∈ F k, i+2*k ≤ N) :
    (∑ k ∈ T, col F k q) ≤ (hits N q).card := by
  let half := fun z : ℕ × ℕ => (z.2-z.1)/2
  have hu : ∀ k ∈ T, col F k q ≤ ((hits N q).filter fun z => half z = k).card := by
    intro k hkt
    have hpos := hk k hkt
    apply card_le_card_of_injOn (fun i => (i,i+2*k))
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      have := hn k hkt i h1
      simp only [SetLike.mem_coe,mem_filter,hits,mem_product,mem_range,half]
      exact ⟨⟨⟨by omega,by omega⟩,by omega,h2⟩,by omega⟩
    · intro i _ j _ he
      exact congrArg Prod.fst he
  have h := sum_le_sum hu
  rw [sum_card_fiberwise_eq_card_filter] at h
  exact h.trans (card_filter_le _ _)

theorem packing (n N M p : ℕ) (T R : Finset ℕ) (F : ℕ → Finset ℕ)
    (hm : 4*M ≤ freq n p) (hf : ∀ d, freq N d ≤ M)
    (hk : ∀ k ∈ T, 0 < k)
    (hn : ∀ k ∈ T, ∀ i ∈ F k, i+2*k ≤ N)
    (hr : ∀ k ∈ T, ∀ i ∈ F k, ∀ l < k, gap (i+2*l) ∈ R)
    (hw : ∀ k ∈ T, ∀ i ∈ F k, 2*M+2 ≤ width k i ∧ width k i < 3*M) :
    M * (∑ k ∈ T, (F k).card) ≤
      M*(3*M*p) + (2*L n+3*n+1)*(∑ k ∈ T, R.card^k) := by
  let C := crowded N M p
  let B := ∑ k ∈ T, R.card^k
  have hu : ∀ q ∈ range (3*M), (∑ k ∈ T, col F k q) ≤ p + if q ∈ C then B else 0 := by
    intro q hq
    split
    · have hc := sum_le_sum (s := T)
        (fun k ht => word_count k q R (F k) (hk k ht) (hr k ht))
      exact hc.trans (Nat.le_add_left _ _)
    · rename_i h
      by_cases hl : 2*M+2 ≤ q
      · have ht : (hits N q).card < p := by
          by_contra! h'
          exact h (mem_filter.mpr ⟨hq,hl,h'⟩)
        exact (col_hits N q T F hk hn).trans (by omega)
      · have he : ∀ k ∈ T, col F k q = 0 := by
          intro k hkt
          unfold col
          apply card_eq_zero.mpr
          apply eq_empty_of_forall_notMem
          intro i hi
          obtain ⟨hi',he⟩ := mem_filter.mp hi
          have := (hw k hkt i hi').1
          omega
        rw [sum_eq_zero he]
        omega
  have hh := sum_le_sum hu
  have he : ∀ k ∈ T, (∑ q ∈ range (3*M), col F k q) = (F k).card := by
    intro k ht
    unfold col
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
    exact fun i hi => mem_range.mpr (hw k ht i hi).2
  rw [sum_comm,sum_congr rfl he,sum_add_distrib,← sum_filter,sum_const,sum_const,
    card_range,smul_eq_mul,smul_eq_mul] at hh
  have hc : (range (3*M)).filter (fun q => q ∈ C) = C := by
    ext q
    exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp h).1)
  rw [hc] at hh
  have hb : M*C.card ≤ 2*L n+3*n+1 := crowded_bound n N M p hm hf
  exact (Nat.mul_le_mul_left M hh).trans (by
    rw [Nat.mul_add,← Nat.mul_assoc M C.card B]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right B hb) _)


-- A common set of reliable starts for every window length up to K.
def tollAt (d i : ℕ) := d*(extra i + overlap i) + change2 i
def noise (K d i : ℕ) := ∑ j ∈ range (2*K), tollAt d (i+j)
def reliable (N K d i : ℕ) : Prop := i+2*K ≤ N ∧ noise K d i < d^2

instance (N K d i : ℕ) : Decidable (reliable N K d i) := by
  unfold reliable
  infer_instance

def heavy (n d : ℕ) := ((range n).image gap).filter fun x => d ≤ freq n x

lemma heavy_card (n d : ℕ) : (heavy n d).card*d ≤ n := by
  have hm : Set.MapsTo gap ↑(range n) ↑((range n).image gap) :=
    fun i hi => mem_image_of_mem gap hi
  have he : ∑ x ∈ (range n).image gap, freq n x = n := by
    simpa [freq] using (card_eq_sum_card_fiberwise hm).symm
  have ht : ∑ _x ∈ heavy n d, d ≤ ∑ x ∈ heavy n d, freq n x :=
    sum_le_sum (fun _ hx => (mem_filter.mp hx).2)
  rw [sum_const,smul_eq_mul] at ht
  exact ht.trans ((sum_le_sum_of_subset (filter_subset _ _)).trans he.le)

lemma quiet (N K d i l : ℕ) (hg : reliable N K d i) (hl : l < K) :
    extra (i+2*l) ≤ d ∧ overlap (i+2*l) ≤ d ∧
    delta (prior (i+2*l)) (gap (i+2*l+1)) ≤ d := by
  have h : tollAt d (i+2*l) < d^2 := by
    have hu : tollAt d (i+2*l) ≤ noise K d i :=
      single_le_sum (f := fun j => tollAt d (i+j)) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (show 2*l < 2*K by omega))
    exact hu.trans_lt hg.2
  unfold tollAt change2 at h
  have ht : extra (i+2*l) + overlap (i+2*l) ≤ d := by
    by_contra! h'
    nlinarith only [h,Nat.mul_le_mul_left d h'.le,
      Nat.zero_le ((delta (prior (i+2*l)) (gap (i+2*l+1)))^2)]
  refine ⟨by omega,by omega,?_⟩
  by_contra! h'
  have := Nat.mul_le_mul h'.le h'.le
  nlinarith only [h,this,Nat.zero_le (d*(extra (i+2*l) + overlap (i+2*l)))]

lemma stable (N K d i l : ℕ) (hg : reliable N K d i) (hl : l < K) :
    gap (i+1) ≤ gap (i+2*l+1) + l*d ∧
    gap (i+2*l+1) ≤ gap (i+1) + l*d := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hh := (quiet N K d i (l+1) hg hl).2.2
    rw [show i+2*(l+1)=i+2*l+1+1 by omega,prior] at hh
    unfold delta at hh
    have := ih (by omega)
    rw [Nat.succ_mul l d,show i+2*(l+1)=i+2*l+1+1 by omega]
    omega

def starts (N K d U x k : ℕ) := (range N).filter fun i =>
  gap i = x ∧ 22*U ≤ k*freq i x ∧ k*freq i x ≤ 24*U ∧ reliable N K d i

lemma peak_band (N K d U x k i l : ℕ) (hd : 0 < d) (hK : 10*K^2*d ≤ U)
    (hk : 0 < k) (hkl : k ≤ K) (hi : i ∈ starts N K d U x k) (hl : l < k) :
    21*U ≤ k*gap (i+2*l+1) ∧ k*gap (i+2*l+1) ≤ 25*U := by
  obtain ⟨_,he,hlo,hhi,hg⟩ := mem_filter.mp hi
  have hq := response_eq i
  rw [he] at hq
  have ht := (quiet N K d i 0 hg (by omega)).1
  simp only [mul_zero,add_zero] at ht
  have hh := stable N K d i l hg (by omega)
  have ha : k*d ≤ K^2*d := Nat.mul_le_mul_right d (by nlinarith)
  have hb : k*l*d ≤ K^2*d := Nat.mul_le_mul_right d (by
    rw [sq]
    exact Nat.mul_le_mul hkl (by omega))
  have hc := Nat.mul_le_mul_left k (show 1 ≤ d from hd)
  constructor <;> nlinarith only [hlo,hhi,hK,ha,hb,hc,Nat.mul_le_mul_left k ht,
    Nat.mul_le_mul_left k hh.1,Nat.mul_le_mul_left k hh.2,
    congrArg (fun z : ℕ => k*z) hq,Nat.zero_le (k*extra i),Nat.zero_le k]

lemma peak_letter (n N K d U x k i l : ℕ) (hn : N ≤ n)
    (hd : 0 < d) (hK : 10*K^2*d ≤ U) (hk : 0 < k) (hkl : k ≤ K)
    (hi : i ∈ starts N K d U x k) (hl : l < k) :
    gap (i+2*l) ∈ heavy n d ∧ gap (i+2*l) ≤ d := by
  have hh := (peak_band N K d U x k i l hd hK hk hkl hi hl).1
  have ha : k*d ≤ K^2*d := Nat.mul_le_mul_right d (by nlinarith)
  have hs : 3*d < gap (i+2*l+1) := by
    by_contra! h
    nlinarith only [hh,ha,hK,Nat.mul_le_mul_left k h,Nat.mul_pos hk hd]
  have hg := (mem_filter.mp hi).2.2.2.2
  have ht := quiet N K d i l hg (by omega)
  have hu := hg.1
  have hj : i+2*l < n := by omega
  have he := answer_bound n (i+2*l) hj
  unfold overlap at ht
  exact ⟨mem_filter.mpr ⟨mem_image_of_mem gap (mem_range.mpr hj),by omega⟩,by omega⟩


lemma width_band (N K d U x k i : ℕ) (hd : 0 < d) (hK : 10*K^2*d ≤ U)
    (hk : 0 < k) (hkl : k ≤ K) (hi : i ∈ starts N K d U x k) :
    2*(10*U)+2 ≤ width k i ∧ width k i < 3*(10*U) := by
  have hu : 2 ≤ U := by
    have h : 1 ≤ K^2*d := Nat.mul_pos (by nlinarith) hd
    nlinarith only [h,hK]
  have aux : ∀ j ≤ k, j*(21*U) ≤ k*width j i ∧ k*width j i ≤ j*(26*U) := by
    intro j hj
    induction j with
    | zero => simp [width]
    | succ j ih =>
      have hv := peak_band N K d U x k i j hd hK hk hkl hi (by omega)
      have hl := (peak_letter N N K d U x k i j le_rfl hd hK hk hkl hi (by omega)).2
      have ha : k*d ≤ K^2*d := Nat.mul_le_mul_right d (by nlinarith)
      have hh := ih (by omega)
      rw [width_next]
      constructor <;> nlinarith only [hh.1,hh.2,hv.1,hv.2,ha,hK,
        Nat.mul_le_mul_left k hl,Nat.zero_le (k*gap (i+2*j)),Nat.zero_le U]
  have ht := aux k le_rfl
  have hh := Nat.le_of_mul_le_mul_left ht.1 hk
  have hl := Nat.le_of_mul_le_mul_left ht.2 hk
  omega

def faults (N K d : ℕ) := (range N).filter fun i => ¬ reliable N K d i

lemma rank_hit (N x r : ℕ) (h : r < freq N x) :
    ∃ i ∈ range N, gap i = x ∧ freq i x = r := by
  induction N with
  | zero => simp [freq] at h
  | succ N ih =>
    by_cases hr : r < freq N x
    · obtain ⟨i,hi,hg,he⟩ := ih hr
      exact ⟨i,mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self _)),hg,he⟩
    rw [freqSucc] at h
    exact ⟨N,mem_range.mpr (by omega),by split at h <;> first | assumption | omega,by split at h <;> omega⟩

lemma many_starts (N K d U x k : ℕ) (hf : freq N x = 10*U)
    (hu : K ≤ U) (hk : 4 ≤ k) (hkl : k ≤ K) :
    U ≤ k*((starts N K d U x k).card + (faults N K d).card) := by
  let A := starts N K d U x k ∪ faults N K d
  let r := 22*U/k + 1
  have sub : Ico r (r+U/k+1) ⊆ A.image (fun i => freq i x) := by
    intro v hv
    obtain ⟨hl,hh⟩ := mem_Ico.mp hv
    have hlo : 22*U ≤ k*v := by
      by_contra! ht
      have he := (Nat.le_div_iff_mul_le (show 0 < k by omega)).mpr
        (show v*k ≤ 22*U by nlinarith)
      unfold r at hl
      omega
    have hhi : k*v ≤ 24*U := by
      unfold r at hh
      nlinarith only [Nat.div_mul_le_self (22*U) k,Nat.div_mul_le_self U k,
        Nat.mul_le_mul_left k (show v ≤ 22*U/k+1+U/k by omega),hkl,hu]
    have hr : v < freq N x := by
      rw [hf]
      nlinarith [Nat.mul_le_mul_right v hk]
    obtain ⟨i,hi,hg,he⟩ := rank_hit N x v hr
    refine mem_image.mpr ⟨i,?_,he⟩
    by_cases h : reliable N K d i
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hg,he.symm ▸ hlo,he.symm ▸ hhi,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  have hh := (card_le_card sub).trans (card_image_le.trans (card_union_le _ _))
  rw [Nat.card_Ico] at hh
  by_contra! h
  have ht := (Nat.le_div_iff_mul_le (show 0 < k by omega)).mpr
    (show ((starts N K d U x k).card + (faults N K d).card)*k ≤ U by nlinarith)
  omega

lemma offset_sum (f : ℕ → ℕ) (n d N : ℕ) (hd : n+d ≤ N) :
    ∑ i ∈ range n, f (i+d) ≤ ∑ i ∈ range N, f i := by
  have hi : Set.InjOn (fun i : ℕ => i+d) ↑(range n) :=
    fun _ _ _ _ e => Nat.add_right_cancel e
  have sub : (range n).image (fun i => i+d) ⊆ range N := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    exact mem_range.mpr (by omega)
  have h := sum_le_sum_of_subset (f := f) sub
  rw [sum_image hi] at h
  exact h


def account (n S d : ℕ) :=
  d*(n*(1+S)+3*L n) + (6*(n+1)*L n+12*n*(n+1)+1)

lemma charge (n S d : ℕ) (hs : n ≤ S^2) :
    ∑ i ∈ range n, tollAt d i ≤ account n S d := by
  unfold tollAt account
  rw [sum_add_distrib, ← mul_sum,sum_add_distrib]
  have h := overlap_bound n S hs
  unfold L at *
  exact Nat.add_le_add (Nat.mul_le_mul_left d (by omega)) (variation n)

lemma faults_bound (n N K d S : ℕ) (hn : N ≤ n) (hs : n ≤ S^2) :
    (faults N K d).card*d^2 ≤ 2*K*(account n S d+d^2) := by
  let A := (range (N-2*K)).filter fun i => ¬ reliable N K d i
  have sub : faults N K d ⊆ A ∪ Ico (N-2*K) N := by
    intro i hi
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    by_cases h : i < N-2*K
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h,he⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,mem_range.mp hi'⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at hc
  have ht : ∑ _i ∈ A, d^2 ≤ ∑ i ∈ A, noise K d i := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    have := mem_range.mp hi'
    unfold reliable at he
    omega
  rw [sum_const,smul_eq_mul] at ht
  have hu : ∑ i ∈ A, noise K d i ≤ ∑ i ∈ range (N-2*K), noise K d i :=
    sum_le_sum_of_subset (filter_subset _ _)
  have hv : ∀ j ∈ range (2*K), (∑ i ∈ range (N-2*K), tollAt d (i+j)) ≤ account n S d := by
    intro j hj
    have := mem_range.mp hj
    by_cases h : 2*K ≤ N
    · exact (offset_sum (tollAt d) (N-2*K) j n (by omega)).trans (charge n S d hs)
    · simp [show N-2*K=0 by omega]
  have hl := sum_le_sum hv
  rw [sum_comm,sum_const,card_range,smul_eq_mul] at hl
  unfold noise at hu ht
  have hb : (faults N K d).card ≤ A.card + 2*K := by omega
  nlinarith only [ht,hu,hl,Nat.mul_le_mul_right (d^2) hb]

lemma dyadic32 (U h : ℕ) (f : ℕ → ℕ)
    (hf : ∀ k ∈ Ico 32 (32*2^h), U ≤ 2*k*f k) :
    h*U ≤ 4*∑ k ∈ Ico 32 (32*2^h), f k := by
  induction h with
  | zero => simp
  | succ h ih =>
    let b := 32*2^h
    have hb : 32 ≤ b := Nat.mul_le_mul_left 32 (show 1 ≤ 2^h from Nat.one_le_pow _ _ (by omega))
    rw [show 32*2^(h+1) = b+b by unfold b; rw [pow_succ]; omega] at hf ⊢
    have h0 := ih (fun k hk => hf k (mem_Ico.mpr
      ⟨(mem_Ico.mp hk).1,lt_of_lt_of_le (mem_Ico.mp hk).2 (Nat.le_add_right _ _)⟩))
    have h1 : ∀ k ∈ Ico b (b+b), U ≤ b*(4*f k) := by
      intro k hk
      obtain ⟨hl,hu⟩ := mem_Ico.mp hk
      have he := hf k (mem_Ico.mpr ⟨by omega,hu⟩)
      nlinarith only [he,Nat.mul_le_mul_right (f k) hu.le]
    have hu := sum_le_sum h1
    rw [sum_const,Nat.card_Ico,show b+b-b=b by omega,smul_eq_mul,← mul_sum,← mul_sum] at hu
    have hx := Nat.le_of_mul_le_mul_left hu (show 0 < b by omega)
    rw [← sum_Ico_consecutive f hb (Nat.le_add_right b b)]
    change h*U ≤ 4*∑ k ∈ Ico 32 b, f k at h0
    rw [Nat.succ_mul h U]
    omega


lemma first_level (n M : ℕ) (he : ∃ x, M ≤ freq n x) :
    ∃ N ≤ n, ∃ x, freq N x = M ∧ ∀ y, freq N y ≤ M := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := he
    simp [freq] at hx
    exact ⟨0,le_rfl,x,by simp [freq,hx],by simp [freq]⟩
  | succ n ih =>
    by_cases h : ∃ x, M ≤ freq n x
    · obtain ⟨N,hN,x,hx,hu⟩ := ih h
      exact ⟨N,by omega,x,hx,hu⟩
    push Not at h
    have hv : ∀ y, freq (n+1) y ≤ M := by
      intro y
      rw [freqSucc]
      have := h y
      split <;> omega
    obtain ⟨x,hx⟩ := he
    exact ⟨n+1,le_rfl,x,le_antisymm (hv x) hx,hv⟩

lemma enough (n N K d U x S h : ℕ)
    (hn : N ≤ n) (hs : n ≤ S^2) (he : K = 32*2^h)
    (hf : freq N x = 10*U) (hd : 0 < d) (hK : 10*K^2*d ≤ U)
    (ha : 4*K^2*(account n S d + d^2) ≤ U*d^2) :
    h*U ≤ 4*∑ k ∈ Ico 32 K, (starts N K d U x k).card := by
  have hp : 0 < K := by rw [he]; positivity
  have hu : K ≤ U := by nlinarith [Nat.mul_le_mul_left (K^2) (show 1 ≤ d from hd)]
  have hbad : 2*K*(faults N K d).card ≤ U := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < d^2 by positivity)
    nlinarith only [ha,Nat.mul_le_mul_left (2*K) (faults_bound n N K d S hn hs)]
  have hl : ∀ k ∈ Ico 32 K, U ≤ 2*k*(starts N K d U x k).card := by
    intro k hk
    obtain ⟨hk',hlt⟩ := mem_Ico.mp hk
    have hh := many_starts N K d U x k hf hu (by omega) hlt.le
    nlinarith only [hh,hbad,Nat.mul_le_mul_right (faults N K d).card hlt.le]
  simpa only [← he] using dyadic32 U h (fun k => (starts N K d U x k).card)
    (by rw [← he]; exact hl)

abbrev Sample := Σ _ : ℕ, ℕ
def interval (j : ℕ) (z : Sample) := (z.2+j,z.2+2*z.1)
def spanAt (j : ℕ) (z : Sample) := a (z.2+2*z.1) - a (z.2+j)

lemma interval_inj (j : ℕ) : Function.Injective (interval j) := by
  rintro ⟨k,i⟩ ⟨l,r⟩ h
  simp only [interval,Prod.mk.injEq] at h
  have hi : i = r := by omega
  have hk : k = l := by omega
  subst i k
  rfl

lemma pair_inj (A : Finset Sample) (x : ℕ)
    (hr : ∀ z ∈ A, gap z.2 = x ∧ 2 ≤ z.1) :
    Set.InjOn (fun z => (spanAt 1 z, spanAt 2 z)) ↑A := by
  rintro ⟨k,i⟩ hi ⟨l,j⟩ hj he
  obtain ⟨hx,hk⟩ := hr _ hi
  obtain ⟨hy,hl⟩ := hr _ hj
  change 2 ≤ k at hk
  change 2 ≤ l at hl
  simp only [spanAt,Prod.mk.injEq] at he
  have ha : a (i+2) ≤ a (i+2*k) := monoA.monotone (by omega)
  have hb : a (j+2) ≤ a (j+2*l) := monoA.monotone (by omega)
  have hc : a (i+1) ≤ a (i+2) := monoA.monotone (by omega)
  have hd : a (j+1) ≤ a (j+2) := monoA.monotone (by omega)
  have hg : gap (i+1) = gap (j+1) := by
    change a (i+2) - a (i+1) = a (j+2) - a (j+1)
    omega
  have eq : i = j := adjacent_unique (Prod.ext (hx.trans hy.symm) hg)
  subst j
  have eq' := monoA.injective (show a (i+2*k) = a (i+2*l) by omega)
  have hh : k = l := by omega
  subst l
  rfl

lemma cheap (A : Finset Sample) (N M p j : ℕ)
    (hr : ∀ z ∈ A, j < 2*z.1 ∧ z.2+2*z.1 ≤ N ∧
      2*M+2 ≤ spanAt j z ∧ spanAt j z < 3*M ∧ spanAt j z ∉ crowded N M p) :
    A.card ≤ 3*M*p := by
  have hm : ∀ z ∈ A, spanAt j z ∈ range (3*M) := fun z hz =>
    mem_range.mpr (hr z hz).2.2.2.1
  have aux : ∀ q ∈ range (3*M), (A.filter fun z => spanAt j z = q).card ≤ p := by
    intro q hq
    by_cases hb : (hits N q).card < p
    · apply le_trans _ hb.le
      apply card_le_card_of_injOn (interval j) _ (interval_inj j).injOn
      intro z hz
      obtain ⟨ha,he⟩ := mem_filter.mp hz
      obtain ⟨h1,h2,_⟩ := hr z ha
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by simp [interval]; omega),
        mem_range.mpr (by simp [interval]; omega)⟩,by simp [interval]; omega,he⟩
    · have empty : (A.filter fun z => spanAt j z = q) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨ha,rfl⟩ := mem_filter.mp hz
        obtain ⟨_,_,hl,_,hn⟩ := hr z ha
        exact hn (mem_filter.mpr ⟨hq,hl,by omega⟩)
      simp [empty]
  have h := sum_le_sum aux
  rw [sum_const,card_range,smul_eq_mul, sum_card_fiberwise_eq_card_filter] at h
  simpa only [filter_true_of_mem hm] using h

theorem pair_count (A : Finset Sample) (N M p x : ℕ)
    (hr : ∀ z ∈ A, gap z.2 = x ∧ 2 ≤ z.1 ∧ z.2+2*z.1 ≤ N)
    (hw : ∀ z ∈ A, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      2*M+2 ≤ spanAt j z ∧ spanAt j z < 3*M) :
    A.card ≤ 6*M*p + (crowded N M p).card^2 := by
  let C := crowded N M p
  let bad := fun j => A.filter fun z => spanAt j z ∉ C
  let both := A.filter fun z => spanAt 1 z ∈ C ∧ spanAt 2 z ∈ C
  have hb : ∀ j, 1 ≤ j → j ≤ 2 → (bad j).card ≤ 3*M*p := by
    intro j lo hi
    apply cheap _ N M p j
    intro z hz
    obtain ⟨ha,hn⟩ := mem_filter.mp hz
    obtain ⟨_,h1,h2⟩ := hr z ha
    obtain ⟨h3,h4⟩ := hw z ha j lo hi
    exact ⟨by omega,h2,h3,h4,hn⟩
  have hc : both.card ≤ C.card^2 := by
    rw [sq, ← card_product]
    apply card_le_card_of_injOn (fun z => (spanAt 1 z,spanAt 2 z))
    · intro z hz
      exact mem_product.mpr (mem_filter.mp hz).2
    · apply pair_inj _ x
      intro z hz
      have h := hr _ (mem_filter.mp hz).1
      exact ⟨h.1,h.2.1⟩
  have sub : A ⊆ bad 1 ∪ bad 2 ∪ both := by
    intro z hz
    simp only [bad,both,mem_union,mem_filter]
    tauto
  have le := (card_le_card sub).trans (card_union_le _ _)
  change A.card ≤ 6*M*p + C.card^2
  linarith only [le,card_union_le (bad 1) (bad 2),hb 1 le_rfl (by decide),hb 2 (by decide) le_rfl,hc]

lemma full_lower (N K d U x k i : ℕ) (hd : 0 < d) (hK : 10*K^2*d ≤ U)
    (hk : 0 < k) (hkl : k ≤ K) (hi : i ∈ starts N K d U x k) :
    21*U ≤ width k i := by
  have hu : 2 ≤ U := by
    have h : 1 ≤ K^2*d := Nat.mul_pos (by nlinarith) hd
    nlinarith only [h,hK]
  have aux : ∀ j ≤ k, j*(21*U) ≤ k*width j i ∧ k*width j i ≤ j*(26*U) := by
    intro j hj
    induction j with
    | zero => simp [width]
    | succ j ih =>
      have hv := peak_band N K d U x k i j hd hK hk hkl hi (by omega)
      have hl := (peak_letter N N K d U x k i j le_rfl hd hK hk hkl hi (by omega)).2
      have ha : k*d ≤ K^2*d := Nat.mul_le_mul_right d (by nlinarith)
      have hh := ih (by omega)
      rw [width_next]
      constructor <;> nlinarith only [hh.1,hh.2,hv.1,hv.2,ha,hK,
        Nat.mul_le_mul_left k hl,Nat.zero_le (k*gap (i+2*j)),Nat.zero_le U]
  have ht := aux k le_rfl
  have hh := Nat.le_of_mul_le_mul_left ht.1 hk
  exact hh

lemma shifted_band (N K d U x k i j : ℕ) (hd : 0 < d) (hK : 10*K^2*d ≤ U)
    (hk : 32 ≤ k) (hkl : k ≤ K) (hi : i ∈ starts N K d U x k) (hj : j ≤ 2) :
    2*(10*U)+2 ≤ spanAt j ⟨k,i⟩ ∧ spanAt j ⟨k,i⟩ < 3*(10*U) := by
  have h1 := full_lower N K d U x k i hd hK (by omega) hkl hi
  have h2 := (width_band N K d U x k i hd hK (by omega) hkl hi).2
  have h3 := (peak_band N K d U x k i 0 hd hK (by omega) hkl hi (by omega)).2
  have h4 := (peak_letter N N K d U x k i 0 le_rfl hd hK (by omega) hkl hi (by omega)).2
  simp only [mul_zero,add_zero] at h3 h4
  have h5 : 32*gap (i+1) ≤ 25*U := (Nat.mul_le_mul_right _ hk).trans h3
  have h6 : 100*d ≤ U := (Nat.mul_le_mul_right d (show 100 ≤ 10*K^2 by nlinarith)).trans hK
  have h7 : a (i+j) ≤ a (i+2) := monoA.monotone (by omega)
  have h8 : a i ≤ a (i+j) := monoA.monotone (by omega)
  change 2*(10*U)+2 ≤ a (i+2*k) - a (i+j) ∧ a (i+2*k) - a (i+j) < 3*(10*U)
  change 32*(a (i+2)-a (i+1)) ≤ 25*U at h5
  unfold gap at h4
  unfold width at h1 h2
  omega

theorem paired_escape (n p U K h d S : ℕ)
    (hm : 40*U ≤ freq n p) (he : K = 32*2^h)
    (hs : n ≤ S^2) (hd : 0 < d) (hK : 10*K^2*d ≤ U)
    (ha : 4*K^2*(account n S d + d^2) ≤ U*d^2) :
    25*h*U^3 ≤ 6000*p*U^3 + (2*L n+3*n+1)^2 := by
  obtain ⟨N,hn,x,hx,hf⟩ := first_level n (10*U) ⟨p,by omega⟩
  let A : Finset Sample := (Ico 32 K).sigma (starts N K d U x)
  have hr : ∀ z ∈ A, gap z.2 = x ∧ 2 ≤ z.1 ∧ z.2+2*z.1 ≤ N := by
    rintro ⟨k,i⟩ h
    obtain ⟨hk,hi⟩ := mem_sigma.mp h
    obtain ⟨lo,hl⟩ := mem_Ico.mp hk
    obtain ⟨_,e,_,_,h1,_⟩ := mem_filter.mp hi
    exact ⟨e,by omega,by omega⟩
  have hw : ∀ z ∈ A, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      2*(10*U)+2 ≤ spanAt j z ∧ spanAt j z < 3*(10*U) := by
    rintro ⟨k,i⟩ h j _ hj
    obtain ⟨hk,hi⟩ := mem_sigma.mp h
    obtain ⟨lo,hl⟩ := mem_Ico.mp hk
    exact shifted_band N K d U x k i j hd hK lo hl.le hi hj
  have upper := pair_count A N (10*U) p x hr hw
  have lower : h*U ≤ 4*A.card := by
    unfold A
    rw [card_sigma]
    exact enough n N K d U x S h hn hs he hx hd hK ha
  have hc := crowded_bound n N (10*U) p (by omega) hf
  have hsq := Nat.pow_le_pow_left hc 2
  have hle : h*U ≤ 4*(6*(10*U)*p + (crowded N (10*U) p).card^2) := by omega
  nlinarith only [hsq,Nat.mul_le_mul_left (25*U^2) hle]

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

theorem holes_local (n p U : ℕ) (B : Finset ℕ)
    (hm : ∀ x ∈ B, x ≤ U ∧ x ∉ incomingSet n p) :
    2*B.card*freq n p ≤ 2*B.card*(U+1) + slack n p := by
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
  nlinarith only [h,hb,slack_eq n p,Nat.zero_le (B.card^2)]


lemma early_local (n N M p q : ℕ) (hc : q ∈ crowded N M p)
    (hr : q ∈ incomingSet n p) (hf : ∀ d, freq N d ≤ M) :
    ∃ i ∈ range n, M ≤ extra i ∧ gap (i+1) = q ∧ gap (i+2) = p := by
  obtain ⟨_,hlo,hh⟩ := mem_filter.mp hc
  obtain ⟨j,hj,he⟩ := mem_image.mp hr
  obtain ⟨hi,hp⟩ := mem_filter.mp hj
  have lt := mem_range.mp hi
  cases j with
  | zero => change 0 = q at he; omega
  | succ j =>
    change gap j = q at he
    have ht : j+1 < N := by
      by_contra h
      have hu := hh.trans (hits_mono N (j+1) q (by omega))
      change a (j+2) - a (j+1) = p at hp
      rw [step,he] at hp
      omega
    cases j with
    | zero => rw [show gap 0 = 1 from rfl] at he; omega
    | succ i =>
      have hm := (freq_mono i N (gap i) (by omega)).trans (hf _)
      have hr := response_eq i
      exact ⟨i,mem_range.mpr (by omega),by omega,he,hp⟩

theorem crowded_local (n N M p : ℕ) (hm : 4*M ≤ freq n p)
    (hf : ∀ d, freq N d ≤ M) :
    2*M*(crowded N M p).card ≤ 2*(∑ i ∈ (range n).filter (fun i => gap (i+2) = p), extra i) + slack n p := by
  let C := crowded N M p
  let R := incomingSet n p
  let A := ((range n).filter (fun i => gap (i+2) = p)).filter fun i => M ≤ extra i
  have sub : C ∩ R ⊆ A.image (fun i => gap (i+1)) := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_inter.mp hq
    obtain ⟨i,hi,he,hg,hp⟩ := early_local n N M p q h1 h2 hf
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hp⟩,he⟩,hg⟩
  have hu : ∑ _i ∈ A, M ≤ ∑ i ∈ A, extra i :=
    sum_le_sum (fun _ hi => (mem_filter.mp hi).2)
  rw [sum_const,smul_eq_mul] at hu
  have hw : (C ∩ R).card * M ≤ ∑ i ∈ (range n).filter (fun i => gap (i+2) = p), extra i :=
    (Nat.mul_le_mul_right M ((card_le_card sub).trans card_image_le)).trans
      (hu.trans (sum_le_sum_of_subset (filter_subset _ _)))
  have hb := holes_local n p (3*M-1) (C \ R) (by
    intro q hq
    obtain ⟨hc,hr⟩ := mem_sdiff.mp hq
    have ht := mem_range.mp (mem_filter.mp hc).1
    exact ⟨by omega,hr⟩)
  by_cases hz : M = 0
  · simp [hz]
  rw [show 3*M-1+1=3*M by omega] at hb
  change 2*M*C.card ≤ _
  nlinarith only [hw,hb,Nat.mul_le_mul_left (C \ R).card hm,
    congrArg (fun z : ℕ => M*z) (card_sdiff_add_card_inter C R),Nat.zero_le n]

theorem crowded_pool (n N M P : ℕ) (J : Finset ℕ)
    (hr : ∀ p ∈ J, p ≤ P ∧ 4*M ≤ freq n p) (hf : ∀ d, freq N d ≤ M) :
    2*M*J.card*(crowded N M P).card ≤ 4*L n + 5*n + 2 := by
  let F := fun p => ∑ i ∈ (range n).filter (fun i => gap (i+2) = p), extra i
  have h : ∀ p ∈ J, 2*M*(crowded N M P).card ≤ 2*F p + slack n p := by
    intro p hp
    apply le_trans _ (crowded_local n N M p (hr p hp).2 hf)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro q hq
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨h1,h2,(hr p hp).1.trans h3⟩
  have he : (∑ p ∈ J, F p) ≤ L n := by
    let T := J ∪ (range n).image (fun i => gap (i+2))
    have hm : ∀ i ∈ range n, gap (i+2) ∈ T :=
      fun i hi => mem_union_right _ (mem_image_of_mem (fun j => gap (j+2)) hi)
    apply le_trans (show (∑ p ∈ J, F p) ≤ ∑ p ∈ T, F p from
      sum_le_sum_of_subset subset_union_left)
    exact (sum_fiberwise_of_maps_to hm extra).le
  have hu := sum_le_sum h
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at hu
  nlinarith only [hu,he,slack_pool n J]
theorem pooled_escape (n p U K h d S : ℕ) (J : Finset ℕ)
    (hrj : ∀ r ∈ J, r ≤ p ∧ 40*U ≤ freq n r)
    (hm : 40*U ≤ freq n p) (he : K = 32*2^h)
    (hs : n ≤ S^2) (hd : 0 < d) (hK : 10*K^2*d ≤ U)
    (ha : 4*K^2*(account n S d + d^2) ≤ U*d^2) :
    100*h*U^3*J.card^2 ≤ 24000*p*U^3*J.card^2 + (4*L n+5*n+2)^2 := by
  obtain ⟨N,hn,x,hx,hf⟩ := first_level n (10*U) ⟨p,by omega⟩
  let A : Finset Sample := (Ico 32 K).sigma (starts N K d U x)
  have hr : ∀ z ∈ A, gap z.2 = x ∧ 2 ≤ z.1 ∧ z.2+2*z.1 ≤ N := by
    rintro ⟨k,i⟩ h
    obtain ⟨hk,hi⟩ := mem_sigma.mp h
    obtain ⟨lo,hl⟩ := mem_Ico.mp hk
    obtain ⟨_,e,_,_,h1,_⟩ := mem_filter.mp hi
    exact ⟨e,by omega,by omega⟩
  have hw : ∀ z ∈ A, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      2*(10*U)+2 ≤ spanAt j z ∧ spanAt j z < 3*(10*U) := by
    rintro ⟨k,i⟩ h j _ hj
    obtain ⟨hk,hi⟩ := mem_sigma.mp h
    obtain ⟨lo,hl⟩ := mem_Ico.mp hk
    exact shifted_band N K d U x k i j hd hK lo hl.le hi hj
  have upper := pair_count A N (10*U) p x hr hw
  have lower : h*U ≤ 4*A.card := by
    unfold A
    rw [card_sigma]
    exact enough n N K d U x S h hn hs he hx hd hK ha
  have hc := crowded_pool n N (10*U) p J (fun r h => ⟨(hrj r h).1,by have := (hrj r h).2; omega⟩) hf
  have hsq := Nat.pow_le_pow_left hc 2
  have hle : h*U ≤ 4*(6*(10*U)*p + (crowded N (10*U) p).card^2) := by omega
  nlinarith only [hsq,Nat.mul_le_mul_left (100*U^2*J.card^2) hle]

def tops (n P U : ℕ) := (range P).filter fun p => 40*U ≤ freq n p

lemma tail_sum (n P B V : ℕ) (hb : 0 < B)
    (hc : ∀ U ≥ B, U^3*(tops n P U).card^2 ≤ B*V^2) :
    (∑ p ∈ tops n P B, freq n p) ≤ 320*V := by
  have aux : ∀ m U w : ℕ, 0 < w → U = B*w^2 → n < U+m →
      w*(∑ p ∈ tops n P U, freq n p) ≤ 320*V := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro U w hw he hn
      have hu : B ≤ U := by
        rw [he]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      by_cases e : n < U
      · have emp : tops n P U = ∅ := by
          apply eq_empty_of_forall_notMem
          intro p hp
          have h := (mem_filter.mp hp).2
          have hh : freq n p ≤ n := (card_filter_le _ _).trans (card_range n).le
          omega
        simp [emp]
      have next := ih (m-1) (by omega) (4*U) (2*w) (by omega)
        (by rw [he]; ring) (by omega)
      have small : w*U*(tops n P U).card ≤ V := by
        have sq : B*(w*U*(tops n P U).card)^2 ≤ B*V^2 := by
          apply le_trans _ (hc U hu)
          rw [he]
          exact le_of_eq (by ring)
        have := Nat.le_of_mul_le_mul_left sq hb
        nlinarith
      have hh : (∑ p ∈ tops n P U, freq n p) ≤
          (tops n P U).card * (160*U) + ∑ p ∈ tops n P (4*U), freq n p := by
        have sub : tops n P (4*U) ⊆ tops n P U := by
          intro p hp
          obtain ⟨h,h'⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨h,by omega⟩
        have h1 : ∀ p ∈ tops n P U \ tops n P (4*U), freq n p ≤ 160*U := by
          intro p hp
          simp only [tops,mem_sdiff,mem_filter,mem_range] at hp
          omega
        have h2 := sum_le_sum h1
        rw [sum_const,smul_eq_mul] at h2
        rw [← sum_sdiff (f := freq n) sub]
        exact Nat.add_le_add_right (h2.trans (Nat.mul_le_mul_right _ (card_le_card sdiff_subset))) _
      nlinarith only [Nat.mul_le_mul_left w hh,next,small]
  simpa using aux (n+1) B 1 (by decide) (by simp) (by omega)

theorem low_population (n P B V K h d S : ℕ)
    (hb : 0 < B) (hh : 240*P < h) (he : K = 32*2^h)
    (hs : n ≤ S^2) (hd : 0 < d) (hK : 10*K^2*d ≤ B)
    (ha : 4*K^2*(account n S d + d^2) ≤ B*d^2)
    (hv : (4*L n+5*n+2)^2 ≤ 100*(h-240*P)*B*V^2) :
    (∑ p ∈ range P, freq n p) ≤ 40*B*P + 320*V := by
  have hc : ∀ U ≥ B, U^3*(tops n P U).card^2 ≤ B*V^2 := by
    intro U hu
    by_cases hJ : (tops n P U).Nonempty
    · let p := (tops n P U).max' hJ
      have hp : p ∈ tops n P U := max'_mem _ _
      obtain ⟨hlt,hm⟩ := mem_filter.mp hp
      have hpp := mem_range.mp hlt
      have hr : ∀ r ∈ tops n P U, r ≤ p ∧ 40*U ≤ freq n r := fun r h =>
        ⟨le_max' _ r h, (mem_filter.mp h).2⟩
      have h1 := pooled_escape n p U K h d S _ hr hm he hs hd (hK.trans hu)
        (ha.trans (Nat.mul_le_mul_right _ hu))
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 100*(h-240*P) by omega)
      have h2 := Nat.mul_le_mul_right (U^3*(tops n P U).card^2)
        (show 100*(h-240*P)+24000*p ≤ 100*h by omega)
      nlinarith only [h1,h2,hv]
    · simp [not_nonempty_iff_eq_empty.mp hJ]
  have h1 : ∀ p ∈ range P \ tops n P B, freq n p ≤ 40*B := by
    intro p hp
    simp only [tops,mem_sdiff,mem_filter,mem_range] at hp
    omega
  have h2 := sum_le_sum h1
  rw [sum_const,smul_eq_mul] at h2
  have le : (range P \ tops n P B).card ≤ P :=
    (card_le_card sdiff_subset).trans (card_range P).le
  rw [← sum_sdiff (f := freq n) (show tops n P B ⊆ range P from filter_subset _ _)]
  linarith only [h2,Nat.mul_le_mul_right (40*B) le,tail_sum n P B V hb hc]

def supported (i : ℕ) : Prop :=
  ∃ j, gap j = gap i ∧ gap (j+1) = gap (i+1) - gap i

lemma missing_ascents (J : Finset ℕ) (r H : ℕ)
    (h : ∀ i ∈ J, gap i = r ∧ r < gap (i+1) ∧ ¬ supported i ∧ extra i < H) :
    J.card ≤ H := by
  by_cases hn : J.Nonempty
  · obtain ⟨t,ht,hm⟩ := exists_max_image J (fun i => i) hn
    obtain ⟨he,_,_,hc⟩ := h t ht
    let F := (range (t+1)).filter fun i => gap i = r
    let S := F.image fun i => gap (i+1)
    let B := J.image fun i => gap (i+1) - r
    have dis : Disjoint S B := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      obtain ⟨j,hj,hj'⟩ := mem_image.mp hx
      apply (h i hi).2.2.1
      exact ⟨j, (mem_filter.mp hj).2.trans (h i hi).1.symm,by rw [(h i hi).1]; exact hj'⟩
    have ca : S.card = freq (t+1) r := by
      apply card_image_of_injOn
      intro i hi j hj e
      exact adjacent_unique (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e)
    have cb : B.card = J.card := by
      apply card_image_of_injOn
      intro i hi j hj e
      have h1 := (h i hi).2.1
      have h2 := (h j hj).2.1
      change gap (i+1) - r = gap (j+1) - r at e
      have he : gap (i+1) = gap (j+1) := by omega
      exact adjacent_unique (Prod.ext ((h i hi).1.trans (h j hj).1.symm) he)
    have top : ∀ i ≤ t, gap i = r → gap (i+1) ≤ gap (t+1) := by
      intro i hl hi
      rcases hl.eq_or_lt with e|e
      · subst i; exact le_rfl
      exact (row i t e (hi.trans he.symm)).le
    have sub : S ∪ B ⊆ Icc 1 (gap (t+1)) := by
      intro x hx
      rcases mem_union.mp hx with a|b
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp a
        obtain ⟨h1,h2⟩ := mem_filter.mp hi
        exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self (i+1))),
          top i (Nat.le_of_lt_succ (mem_range.mp h1)) h2⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp b
        exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (h i hi).2.1,
          (Nat.sub_le _ _).trans (top i (hm i hi) (h i hi).1)⟩
    have le := card_le_card sub
    rw [card_union_of_disjoint dis,ca,cb,Nat.card_Icc] at le
    have eq := response_eq t
    rw [he] at eq
    rw [freqSucc,if_pos he] at le
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

lemma paid_ascents (J : Finset ℕ) (x H : ℕ)
    (h : ∀ i ∈ J, gap (i+1) = x ∧ supported i ∧ extra (i+1) < H) :
    J.card ≤ H := by
  by_cases hn : J.Nonempty
  · obtain ⟨t,ht,hm⟩ := exists_max_image J (fun i => i) hn
    obtain ⟨he,_,hc⟩ := h t ht
    have hex : ∀ i ∈ J, ∃ j, gap j = gap i ∧ gap (j+1) = x - gap i := by
      intro i hi
      obtain ⟨j,hj,eq⟩ := (h i hi).2.1
      rw [(h i hi).1] at eq
      exact ⟨j,hj,eq⟩
    choose! f hf using hex
    have inj : Set.InjOn f ↑J := by
      intro i hi j hj e
      have eq := (hf i hi).1
      rw [e] at eq
      exact adjacent_unique (Prod.ext (eq.symm.trans (hf j hj).1)
        ((h i hi).1.trans (h j hj).1.symm))
    let A := (range (t+2)).filter fun i => gap i = x
    have hr := rowCost (t+1) x (x+gap (t+1+1)) A (J.image f) he le_rfl
      (fun i hi => ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1),(mem_filter.mp hi).2⟩)
      (by
        intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        refine ⟨i,Nat.add_le_add_right (hm i hi) 1,(hf i hi).1.symm,?_,(h i hi).1⟩
        rw [(hf i hi).1]
        exact (hf i hi).2)
    rw [card_image_of_injOn inj] at hr
    have ca : A.card = freq (t+1) x + 1 := by
      change freq (t+1+1) x = _
      rw [freqSucc,if_pos he]
    have eq := response_eq (t+1)
    rw [he] at eq
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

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

def startsAt (n p : ℕ) := (range n).filter fun i => gap i = p
def exits (n p : ℕ) := (startsAt n p).image fun i => gap (i+1)
open Classical in
noncomputable def rebateAt (i : ℕ) :=
  if gap i < gap (i+1) ∧ ¬ supported i then gap i else 0

def out (i : ℕ) := gap (i+1)
noncomputable def reduced (i : ℕ) := out i - rebateAt i
noncomputable def fee : ℕ → ℕ
  | 0 => 0
  | i+1 => rebateAt i

lemma recovered (i : ℕ) : reduced i + rebateAt i = out i := by
  unfold reduced out rebateAt
  split <;> omega

lemma reduce_inj (n p : ℕ) : Set.InjOn reduced ↑(startsAt n p) := by
  intro i hi j hj e
  have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  apply adjacent_unique
  apply Prod.ext he
  change gap (i+1) = gap (j+1)
  unfold reduced out rebateAt at e
  split at e <;> split at e
  · omega
  · rename_i h _
    exact False.elim (h.2 ⟨j,he.symm,by omega⟩)
  · rename_i _ h
    exact False.elim (h.2 ⟨i,he,by omega⟩)
  · omega

lemma out_injective (n p : ℕ) : Set.InjOn out ↑(startsAt n p) := by
  intro i hi j hj e
  exact adjacent_unique (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e)

lemma output_account (n p : ℕ) :
    2*(∑ i ∈ startsAt n p, out i) =
    (freq n p)^2+3*freq n p+2*(∑ i ∈ startsAt n p, extra i) := by
  induction n with
  | zero => simp [startsAt,freq]
  | succ n ih =>
    unfold startsAt at *
    rw [freqSucc,range_add_one,filter_insert]
    by_cases he : gap n = p
    · simp only [if_pos he]
      rw [sum_insert (by simp),sum_insert (by simp)]
      have hx : out n = freq n p+2+extra n := by unfold out; rw [response_eq,he]
      nlinarith only [ih,hx]
    · simp only [if_neg he,add_zero]; exact ih

theorem shift_cost (n p : ℕ) :
    ∑ i ∈ startsAt n p, rebateAt i ≤ 2*freq n p + ∑ i ∈ startsAt n p, extra i := by
  have h := triangular ((startsAt n p).image reduced)
  unfold mass at h
  rw [card_image_of_injOn (reduce_inj n p),sum_image (reduce_inj n p)] at h
  have he := sum_congr (s₁ := startsAt n p) (s₂ := startsAt n p) rfl (fun i _ => recovered i)
  rw [sum_add_distrib] at he
  have hc : (startsAt n p).card = freq n p := rfl
  rw [hc] at h
  linarith only [output_account n p,he,h]

lemma pool (n : ℕ) (g : ℕ → ℕ) :
    (∑ p ∈ (range n).image gap, ∑ i ∈ startsAt n p, g i) = ∑ i ∈ range n, g i :=
  sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem gap hi) g

theorem fee_bound (n : ℕ) :
    ∑ i ∈ range n, fee i ≤ 2*n + L n := by
  have h := sum_le_sum (s := (range n).image gap) (fun p _ => shift_cost n p)
  have hf : (∑ p ∈ (range n).image gap, freq n p) = n :=
    by simpa using (regroup n (fun _ => 1)).symm
  rw [pool,sum_add_distrib,← mul_sum,hf,pool] at h
  have e : (∑ i ∈ range (n+1),fee i) = ∑ i ∈ range n, rebateAt i := by
    rw [sum_range_succ']; simp [fee]
  rw [sum_range_succ] at e
  unfold L
  omega

open Classical
noncomputable def linked (n p : ℕ) :=
  (startsAt n p).filter fun i => prior i < p ∧ 0 < i ∧ supported (i-1)

lemma linked_low (n p H : ℕ) :
    ((linked n p).filter fun i => extra i < H).card ≤ H := by
  let J := (linked n p).filter fun i => extra i < H
  have inj : Set.InjOn (fun i : ℕ => i-1) ↑J := by
    intro i hi j hj he
    have := (mem_filter.mp (mem_filter.mp hi).1).2.2.1
    have := (mem_filter.mp (mem_filter.mp hj).1).2.2.1
    change i-1 = j-1 at he
    omega
  rw [← card_image_of_injOn inj]
  apply paid_ascents _ p H
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨hj,hc⟩ := mem_filter.mp hj
  obtain ⟨hj,_,hp,hs⟩ := mem_filter.mp hj
  rw [Nat.sub_add_cancel hp]
  exact ⟨(mem_filter.mp hj).2,hs,hc⟩

lemma linked_square (n p : ℕ) : (linked n p).card^2 ≤
    4*(∑ i ∈ startsAt n p, extra i)+2*freq n p := by
  let J := linked n p
  let H := J.card/2
  let T := J.filter fun i => ¬ extra i < H
  have sub : T ⊆ startsAt n p := (filter_subset _ _).trans (filter_subset _ _)
  have h : (∑ _ ∈ T, H) ≤ ∑ i ∈ T, extra i := sum_le_sum fun i hi =>
    le_of_not_gt (mem_filter.mp hi).2
  rw [sum_const,smul_eq_mul] at h
  have hu := h.trans (sum_le_sum_of_subset sub)
  have hc : (J.filter fun i => extra i < H).card + T.card = J.card :=
    card_filter_add_card_filter_not (s := J) _
  have he : (J.filter fun i => extra i < H).card ≤ H := linked_low n p H
  have h1 : J.card ≤ 2*T.card := by unfold H at *; omega
  have h2 : J.card ≤ 2*H+1 := by unfold H; omega
  have h3 : J.card ≤ freq n p := card_le_card (filter_subset _ _)
  change J.card^2 ≤ _
  nlinarith only [hu,h3,Nat.mul_le_mul h1 h2,card_le_card sub,
    show T.card ≤ freq n p from card_le_card sub]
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
  nlinarith only [h,hb,slack_eq n p,Nat.zero_le (B.card^2)]


def coreSize (n p : ℕ) := min (freq n p) p

lemma core_row (n p : ℕ) :
    coreSize n p ^ 2 ≤ 3 * (slack n p + 4*(∑ i ∈ startsAt n p, extra i)
      + 3*freq n p + 2*(∑ i ∈ startsAt n p, fee i)) := by
  let m := coreSize n p
  let B := range m \ incomingSet n p
  let J := (startsAt n p).filter fun i => prior i < p
  let W := J \ linked n p
  have hb : B.card^2 ≤ slack n p := by
    by_cases h : m = 0
    · simp [B,h]
    have hm : m ≤ freq n p := min_le_left _ _
    have h1 := holes_square n p (m-1) B (by
      intro x hx
      obtain ⟨lo,hi⟩ := mem_sdiff.mp hx
      exact ⟨by have := mem_range.mp lo; omega,hi⟩)
    rw [show m-1+1=m by omega] at h1
    linarith only [h1,Nat.mul_le_mul_left (2*B.card) hm]
  have hw : W.card^2 ≤ 2*(∑ i ∈ startsAt n p, fee i) + freq n p := by
    have sub : W ⊆ startsAt n p := sdiff_subset.trans (filter_subset _ _)
    have inj : Set.InjOn prior ↑W :=
      fun _ hi _ hj e => prior_inj n p (sub hi) (sub hj) e
    have ht := triangular (W.image prior)
    unfold mass at ht
    rw [card_image_of_injOn inj,sum_image inj] at ht
    have he : (∑ i ∈ W, prior i) = ∑ i ∈ W, fee i := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨ha,hc⟩ := mem_sdiff.mp hi
      obtain ⟨hr,hl⟩ := mem_filter.mp ha
      cases i with
      | zero => rfl
      | succ i =>
        have hn : ¬ supported i := fun h => hc (mem_filter.mpr ⟨hr,hl,by omega,h⟩)
        have hp := (mem_filter.mp hr).2
        change gap i < p at hl
        rw [prior,fee,rebateAt,if_pos ⟨by omega,hn⟩]
    change W.card^2 ≤ 2*(∑ i ∈ W, prior i) + W.card at ht
    rw [he] at ht
    exact ht.trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub)) (card_le_card sub))
  have hsub : range m ⊆ B ∪ J.image prior := by
    intro x hx
    by_cases h : x ∈ incomingSet n p
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,
        lt_of_lt_of_le (mem_range.mp hx) (min_le_right _ _)⟩,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have hc := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [card_range] at hc
  have hj : J.card ≤ W.card + (linked n p).card := by
    have := card_sdiff_add_card_inter J (linked n p)
    have := card_le_card (inter_subset_right (s₁:=J) (s₂:=linked n p))
    unfold W
    omega
  have hsum := Nat.pow_le_pow_left (hc.trans (Nat.add_le_add_left hj _)) 2
  have aux : ∀ a b c : ℕ, (a+(b+c))^2 ≤ 3*(a^2+b^2+c^2) := by
    intro a b c
    have sq : ∀ x y : ℕ, 2*x*y ≤ x^2+y^2 := by
      intro x y
      rcases le_total x y with h|h <;> nlinarith
    linarith only [sq a b,sq b c,sq a c]
  apply le_trans hsum
  apply le_trans (aux _ _ _)
  linarith only [hb,hw,linked_square n p]

theorem core_total (n : ℕ) :
    ∑ p ∈ (range n).image gap, (coreSize n p)^2 ≤ 24*L n + 36*n + 6 := by
  let A := (range n).image gap
  have h := sum_le_sum (s := A) (fun p _ => core_row n p)
  have hf : (∑ p ∈ A, freq n p) = n := by simpa using (regroup n (fun _ => 1)).symm
  unfold A at *
  simp only [sum_add_distrib,← mul_sum,pool,hf] at h
  have he : (∑ i ∈ range n, extra i) = L n := rfl
  linarith only [he,h,slack_pool n ((range n).image gap),fee_bound n]
def incomingLow (i : ℕ) := if prior i ≤ gap i then prior i else 0
def outgoingLow (i : ℕ) := if out i ≤ gap i then out i else 0

lemma clipped_mass (J : Finset ℕ) (p : ℕ) (g : ℕ → ℕ) (hg : Set.InjOn g ↑J) :
    2*(∑ i ∈ J, if g i ≤ p then g i else 0) ≤ p^2+p := by
  rw [← sum_filter]
  have hinj : Set.InjOn g ↑(J.filter fun i => g i ≤ p) :=
    fun _ hi _ hj h => hg (mem_filter.mp hi).1 (mem_filter.mp hj).1 h
  have sub : (J.filter fun i => g i ≤ p).image g ⊆ range (p+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  have h := sum_le_sum_of_subset (f := fun x => x) sub
  rw [sum_image hinj] at h
  have e : ∀ m : ℕ, 2*(∑ i ∈ range (m+1), i) = m^2+m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ]; nlinarith
  linarith only [h,e p]

lemma low_row (n p : ℕ) :
    2*(∑ i ∈ startsAt n p, (incomingLow i + outgoingLow i)) ≤
    2*(coreSize n p)^2+3*freq n p + slack n p + 2*(∑ i ∈ startsAt n p, extra i) := by
  rw [sum_add_distrib]
  unfold coreSize
  rcases le_total (freq n p) p with h|h
  · rw [min_eq_left h]
    have h1 : (∑ i ∈ startsAt n p, incomingLow i) ≤ income n p := by
      apply sum_le_sum
      intro i _
      unfold incomingLow
      split <;> omega
    have h2 : (∑ i ∈ startsAt n p, outgoingLow i) ≤ ∑ i ∈ startsAt n p, out i := by
      apply sum_le_sum
      intro i _
      unfold outgoingLow
      split <;> omega
    linarith only [h1,h2,slack_eq n p,output_account n p,Nat.zero_le (freq n p)]
  · rw [min_eq_right h]
    have aux : ∀ g : ℕ → ℕ, Set.InjOn g ↑(startsAt n p) →
        2*(∑ i ∈ startsAt n p, if g i ≤ gap i then g i else 0) ≤ p^2+p := by
      intro g hg
      apply le_trans _ (clipped_mass _ p g hg)
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro i hi
      rw [(mem_filter.mp hi).2]
    have h1 := aux prior (prior_inj n p)
    have h2 := aux out (out_injective n p)
    unfold incomingLow outgoingLow
    omega

theorem overlap_linear (n : ℕ) :
    (∑ i ∈ range n, overlap i) ≤ 26*L n + 41*n + 8 := by
  let A := (range n).image gap
  have h := sum_le_sum (s := A) (fun p _ => low_row n p)
  have hf : (∑ p ∈ A, freq n p) = n := by simpa [A] using (regroup n (fun _ => 1)).symm
  unfold A at *
  simp only [sum_add_distrib,← mul_sum,pool,hf] at h
  have h1 : ∀ i ∈ range n, overlap i ≤ outgoingLow i + incomingLow (i+1) := by
    intro i _
    unfold overlap incomingLow outgoingLow out
    rw [prior]
    split_ifs <;> omega
  have h2 := sum_le_sum h1
  rw [sum_add_distrib] at h2
  have h3 := sum_range_succ' incomingLow n
  rw [sum_range_succ] at h3
  have h4 : incomingLow n ≤ n := by
    cases n with
    | zero => simp [incomingLow,prior]
    | succ t =>
      have hh : gap t ≤ t+1 := by
        cases t with
        | zero => exact le_rfl
        | succ t =>
          have ht : (hits (t+1) (gap t)).card ≤ t+1 := by
            apply le_trans _ (card_range (t+1)).le
            apply card_le_card_of_injOn Prod.fst
            · intro z hz
              obtain ⟨hm,hl,_⟩ := mem_filter.mp hz
              have := mem_range.mp (mem_product.mp hm).2
              exact mem_range.mpr (by omega)
            · intro u hu v hv he
              obtain ⟨_,hl,hd⟩ := mem_filter.mp hu
              obtain ⟨_,hl',hd'⟩ := mem_filter.mp hv
              have := monoA hl
              have := monoA hl'
              exact Prod.ext he (monoA.injective (by rw [he] at hd; omega))
          rw [gap,step]
          omega
      rw [incomingLow,prior]
      split <;> omega
  have hl : (∑ i ∈ range n, extra i) = L n := rfl
  linarith only [h,h2,h3,h4,hl,core_total n,slack_pool n ((range n).image gap),
    Nat.zero_le (incomingLow 0)]

def Bsum (n : ℕ) := ∑ i ∈ range n, overlap i
def fibre (n s : ℕ) := (range n).filter fun i => overlap i = s
def pairCode (i : ℕ) :=
  if gap i ≤ gap (i+1) then 2*gap (i+1) else 2*gap i-1

lemma gapPos (i : ℕ) : 0 < gap i := Nat.sub_pos_of_lt (monoA (Nat.lt_succ_self i))

lemma pairCode_inj (n s : ℕ) : Set.InjOn pairCode ↑(fibre n s) := by
  intro i hi j hj he
  have h := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  unfold overlap at h
  unfold pairCode at he
  have := gapPos i
  have := gapPos j
  apply adjacent_unique
  change (gap i,gap (i+1)) = (gap j,gap (j+1))
  rw [Prod.mk.injEq]
  split_ifs at he <;> omega

lemma fibre_square (n s : ℕ) :
    (fibre n s).card^2 + 4*(∑ i ∈ fibre n s, overlap i) ≤
      4*(∑ i ∈ fibre n s, (gap i + gap (i+1))) := by
  have h := square_card ((fibre n s).image pairCode) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have := gapPos i
    have := gapPos (i+1)
    unfold pairCode
    split <;> omega)
  rw [card_image_of_injOn (pairCode_inj n s),sum_image (pairCode_inj n s)] at h
  have he : ∀ i ∈ fibre n s, 2*pairCode i + 4*overlap i ≤ 4*(gap i+gap (i+1)) := by
    intro i _
    unfold pairCode overlap
    split <;> omega
  have hh := sum_le_sum he
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hh
  omega

def labels (n : ℕ) := (range n).image overlap

lemma fibre_sum (n : ℕ) (g : ℕ → ℕ) :
    (∑ s ∈ labels n, ∑ i ∈ fibre n s, g i) = ∑ i ∈ range n, g i :=
  sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem overlap hi) g

lemma fibre_energy (n : ℕ) :
    (∑ s ∈ labels n, (fibre n s).card^2) + 4*Bsum n ≤ 8*a (n+1) := by
  have h := sum_le_sum (s := labels n) (fun s _ => fibre_square n s)
  rw [sum_add_distrib,← mul_sum,← mul_sum,fibre_sum,fibre_sum,sum_add_distrib,total_gap] at h
  have he := total_gap (n+1)
  rw [sum_range_succ'] at he
  have : a n < a (n+1) := monoA (Nat.lt_succ_self n)
  unfold Bsum
  omega

def cap (n B s : ℕ) := 3*B-n*s

lemma cap_sum (n B m : ℕ) :
    3*n*(∑ i ∈ range m, (cap n B (i+1))^2) + (cap n B m)^3 ≤ (3*B)^3 := by
  induction m with
  | zero => simp [cap]
  | succ m ih =>
    rw [sum_range_succ]
    by_cases h : 3*B ≤ n*(m+1)
    · have e : cap n B (m+1) = 0 := Nat.sub_eq_zero_of_le h
      rw [e]
      simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero]
      omega
    · have e : cap n B m = cap n B (m+1)+n := by
        unfold cap; rw [Nat.mul_add] at *; omega
      rw [e] at ih
      nlinarith only [ih,Nat.zero_le (n^3),Nat.zero_le (n^2*cap n B (m+1))]

lemma cap_square (n : ℕ) :
    3*n*(∑ s ∈ labels n, (cap n (Bsum n) s)^2) ≤ (3*Bsum n)^3 := by
  have sub : labels n ⊆ (range (Bsum n)).image (fun i => i+1) := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    have hle : overlap i ≤ Bsum n := single_le_sum (f := overlap) (fun _ _ => Nat.zero_le _) hi
    have hp : 0 < overlap i := lt_min (gapPos _) (gapPos _)
    exact mem_image.mpr ⟨overlap i-1,mem_range.mpr (by omega),by omega⟩
  have h := sum_le_sum_of_subset (f := fun s => (cap n (Bsum n) s)^2) sub
  rw [sum_image (by intro i _ j _ h;exact Nat.add_right_cancel h)] at h
  apply (Nat.mul_le_mul_left _ h).trans
  exact (Nat.le_add_right _ _).trans (cap_sum n (Bsum n) (Bsum n))

lemma cap_first (n : ℕ) :
    2*n*Bsum n ≤ ∑ s ∈ labels n, cap n (Bsum n) s * (fibre n s).card := by
  let f := fun i => cap n (Bsum n) (overlap i)
  have he : (∑ s ∈ labels n, cap n (Bsum n) s * (fibre n s).card) =
      ∑ i ∈ range n, f i := by
    rw [← fibre_sum n f]
    apply sum_congr rfl
    intro s _
    rw [mul_comm,← Nat.nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    unfold f
    rw [(mem_filter.mp hi).2]
  have h : ∀ i ∈ range n, 3*Bsum n ≤ f i + n*overlap i := by
    intro i _
    unfold f cap
    omega
  have hh := sum_le_sum h
  rw [sum_const,smul_eq_mul,card_range,sum_add_distrib,← mul_sum] at hh
  change n*(3*Bsum n) ≤ (∑ i ∈ range n, f i) + n*Bsum n at hh
  rw [he]
  linarith only [hh]

theorem adjacent_product (n : ℕ) :
    n^3+9*(Bsum n)^2 ≤ 18*Bsum n*a (n+1) := by
  have he := fibre_energy n
  have h1 := cap_first n
  have h2 := cap_square n
  have hc := sum_mul_sq_le_sq_mul_sq (labels n) (cap n (Bsum n)) (fun s => (fibre n s).card)
  have hu := (Nat.pow_le_pow_left h1 2).trans hc
  by_cases h : n = 0
  · subst n; simp [Bsum]
  have hp : 0 < Bsum n := lt_of_lt_of_le (lt_min (gapPos 0) (gapPos 1))
    (single_le_sum (f := overlap) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega)))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 12*(Bsum n)^2 by positivity)
  linarith only [Nat.mul_le_mul_left (3*n) hu,
    Nat.mul_le_mul_right (∑ s ∈ labels n, (fibre n s).card^2) h2,
    Nat.mul_le_mul_left (27*(Bsum n)^3) he]

theorem product_cost (n : ℕ) :
    n^3 ≤ 18*(26*L n+41*n+8)*a (n+1) := by
  have h : Bsum n ≤ 26*L n+41*n+8 := overlap_linear n
  exact (Nat.le_add_right _ (9*(Bsum n)^2)).trans ((adjacent_product n).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)))


lemma linked_energy (n p : ℕ) :
    (linked n p).card^2 + (linked n p).card ≤
      2*(∑ i ∈ startsAt n p, extra i) + 2*(linked n p).card := by
  let J := linked n p
  have h : ∀ k : ℕ, 2*k*J.card ≤
      2*(∑ i ∈ J, min k (extra i)) + k*(k+1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have a : (∑ i ∈ J, (min k (extra i)+1)) ≤
          ∑ i ∈ J, (min (k+1) (extra i)+(if extra i < k+1 then 1 else 0)) := by
        apply sum_le_sum
        intro i _
        split <;> omega
      simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_boole,Nat.cast_id] at a
      have b : (J.filter fun i => extra i < k+1).card ≤ k+1 := linked_low n p _
      linarith
  have c : (∑ i ∈ J, min J.card (extra i)) ≤ ∑ i ∈ startsAt n p, extra i :=
    (sum_le_sum fun _ _ => min_le_right _ _).trans
      (sum_le_sum_of_subset (show J ⊆ startsAt n p from filter_subset _ _))
  change J.card^2 + J.card ≤ _ + 2*J.card
  linarith only [h J.card,c]

theorem triangle_row (n p d : ℕ) :
    (linked n p).card^2 + 2*d*freq n p + d ≤
      2*(∑ i ∈ startsAt n p, out i) + d^2 := by
  have hs : (linked n p).card ≤ freq n p := card_le_card (filter_subset _ _)
  rw [output_account]
  rcases le_total d (freq n p) with h|h
  · nlinarith [linked_energy n p]
  · by_cases he : d = freq n p
    · subst d; nlinarith [linked_energy n p]
    have h' : freq n p + 1 ≤ d := by omega
    nlinarith [linked_energy n p, Nat.mul_le_mul h' h]

def price (D r x : ℕ) := min (min (3*x) (D-x)) (3*(D-x-r))

lemma price_capacity (D r y : ℕ) :
    price D r y + price D r (y+r) ≤ 3*(D-r-y) := by
  unfold price
  omega

#print axioms triangle_row
#print axioms price_capacity

def required (D r : ℕ) := (range (D+1)).filter fun x => r < x ∧ r+x ≤ D
def vacant (n D r : ℕ) := Icc 1 (D-r) \ exits n r

theorem missing_price (n D r : ℕ) :
    (∑ x ∈ required D r, if x ∈ exits n r ∧ x-r ∈ exits n r then 0 else price D r x)
    ≤ 3*(∑ y ∈ vacant n D r, (D-r-y)) := by
  let J := required D r
  let H := vacant n D r
  let g := fun x : ℕ => x-r
  let u := fun y => if y ∈ H then price D r y else 0
  let v := fun y => if y ∈ H then price D r (y+r) else 0
  have hj : ∀ x ∈ J, r < x ∧ r+x ≤ D := fun x hx => (mem_filter.mp hx).2
  have inj : Set.InjOn g ↑J := by
    intro x hx y hy e
    unfold g at e
    have := hj x hx
    have := hj y hy
    omega
  have bound : ∀ (K : Finset ℕ) (w : ℕ → ℕ),
      (∑ y ∈ K, if y ∈ H then w y else 0) ≤ ∑ y ∈ H, w y := by
    intro K w
    rw [← sum_filter]
    exact sum_le_sum_of_subset fun y hy => (mem_filter.mp hy).2
  calc
    _ ≤ ∑ x ∈ J, (u x + v (g x)) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨a,b⟩ := hj x hx
      unfold u v g
      rw [Nat.sub_add_cancel a.le]
      by_cases h : x ∈ exits n r
      · by_cases k : x-r ∈ exits n r
        · simp [h,k]
        have e : x-r ∈ H := mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),k⟩
        simp [h,k,e]
      have e : x ∈ H := mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),h⟩
      simp [h,e]
    _ ≤ (∑ y ∈ H, price D r y) + ∑ y ∈ H, price D r (y+r) := by
      rw [sum_add_distrib,← sum_image inj]
      exact Nat.add_le_add (bound J _) (bound _ _)
    _ ≤ _ := by
      rw [← sum_add_distrib,mul_sum]
      exact sum_le_sum fun y _ => price_capacity D r y

#print axioms missing_price

def bothEdges (n r x : ℕ) := x ∈ exits n r ∧ x-r ∈ exits n r
instance (n r x : ℕ) : Decidable (bothEdges n r x) := by unfold bothEdges; infer_instance
def good (n D x : ℕ) := (Icc 1 D).filter fun r => x ∈ required D r ∧ bothEdges n r x

lemma good_card (n D x : ℕ) : (good n D x).card ≤ (linked n x).card + 1 := by
  have sub : good n D x ⊆ insert (prior n) ((linked n x).image prior) := by
    intro r hr
    obtain ⟨_,hx,h1,h2⟩ := mem_filter.mp hr
    have hlt := (mem_filter.mp hx).2.1
    obtain ⟨i,hi,ei⟩ := mem_image.mp h1
    obtain ⟨j,hj,ej⟩ := mem_image.mp h2
    obtain ⟨it,ir⟩ := mem_filter.mp hi
    have jt := (mem_filter.mp hj).2
    have hi' := mem_range.mp it
    by_cases e : i+1 = n
    · exact mem_insert.mpr (Or.inl (by rw [← e,prior,ir]))
    apply mem_insert.mpr
    right
    refine mem_image.mpr ⟨i+1,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),ei⟩,
      by rw [prior,ir]; exact hlt,by omega,?_⟩,ir⟩
    simp only [Nat.add_sub_cancel]
    exact ⟨j,jt.trans ir.symm,by rw [ej,ir,ei]⟩
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le _))

def twiceZ (n D p : ℕ) :=
  2*(∑ i ∈ startsAt n p, out i) + (D-p)^2 - (2*(D-p)*freq n p + (D-p))

lemma hole_cost (n D p : ℕ) :
    2*(∑ y ∈ vacant n D p, (D-p-y)) ≤ twiceZ n D p := by
  let d := D-p
  let K := Icc 1 d
  let E := exits n p
  let w := fun y : ℕ => d-y
  have t : 2*(∑ y ∈ K, w y) + d = d^2 := by
    have ke : insert 0 K = range (d+1) := by
      ext y; simp [K]; omega
    have km : 0 ∉ K := by simp [K]
    have a := Finset.sum_range_id_mul_two (d+1)
    rw [← ke,sum_insert km] at a
    have b : (∑ y ∈ K, (w y + y)) = d*d := by
      calc
        _ = ∑ _ ∈ K, d := sum_congr rfl fun y hy => Nat.sub_add_cancel (mem_Icc.mp hy).2
        _ = _ := by simp [K]
    rw [sum_add_distrib] at b
    simp only [Nat.add_sub_cancel,zero_add] at a
    linarith
  have a : (∑ y ∈ K \ E, w y) + (∑ y ∈ K ∩ E, w y) = ∑ y ∈ K, w y := by
    rw [← sum_union (by simp [disjoint_left]; tauto : Disjoint (K \ E) (K ∩ E))]
    congr 1; ext; simp; tauto
  have b : (∑ y ∈ K ∩ E, w y) = ∑ y ∈ E, w y := by
    apply sum_subset inter_subset_right
    intro y hy h
    obtain ⟨i,_,ei⟩ := mem_image.mp hy
    have hp : 0 < y := ei ▸ gapPos (i+1)
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun lt => h (mem_inter.mpr ⟨mem_Icc.mpr ⟨hp,lt.le⟩,hy⟩))
  rw [b] at a
  have c : (∑ y ∈ E, w y) = ∑ i ∈ startsAt n p, w (out i) := sum_image (out_injective n p)
  rw [c] at a
  have e : (∑ _ ∈ startsAt n p, d) ≤ ∑ i ∈ startsAt n p, (w (out i)+out i) :=
    sum_le_sum fun i _ => by unfold w; omega
  rw [sum_const,smul_eq_mul,sum_add_distrib] at e
  change freq n p * d ≤ _ at e
  change 2*(∑ y ∈ K \ E, w y) ≤ 2*(∑ i ∈ startsAt n p, out i)+d^2-(2*d*freq n p+d)
  apply Nat.le_sub_of_add_le
  linarith

#print axioms good_card
#print axioms hole_cost

def capPrice (D x : ℕ) := min (3*x) (D-x)
def correction (D x : ℕ) :=
  (if 2*x ≤ D then 2 else 1)*(capPrice D x)^2 + 12*capPrice D x
def badBill (n D p : ℕ) :=
  ∑ x ∈ required D p, if bothEdges n p x then 0 else price D p x

lemma balance_row (n D p : ℕ) :
    12*(badBill n D p + (good n D p).card*capPrice D p) ≤
    36*twiceZ n D p + correction D p := by
  let c := capPrice D p
  let s := (linked n p).card
  have a : s^2 ≤ twiceZ n D p :=
    Nat.le_sub_of_add_le (by rw [← add_assoc]; exact triangle_row n p _)
  have b : (good n D p).card*c ≤ (s+1)*c := Nat.mul_le_mul_right _ (good_card n D p)
  change 12*(badBill n D p + (good n D p).card*c) ≤
    36*twiceZ n D p + ((if 2*p ≤ D then 2 else 1)*c^2 + 12*c)
  split
  · have h : badBill n D p ≤ 3*(∑ y ∈ vacant n D p, (D-p-y)) := by
      simpa only [badBill,bothEdges] using missing_price n D p
    have t : 12*s*c ≤ 18*s^2 + 2*c^2 := by nlinarith [sq_nonneg ((3:ℤ)*s-c)]
    linarith only [a,b,h,hole_cost n D p,t]
  · rename_i h
    have e : required D p = ∅ := by ext; simp [required]; omega
    have z : badBill n D p = 0 := by simp [badBill,e]
    have t : 12*s*c ≤ 36*s^2 + c^2 := by nlinarith [sq_nonneg ((6:ℤ)*s-c)]
    linarith only [a,b,z,t]

theorem weighted_triangle (n D : ℕ) :
    12*(∑ r ∈ Icc 1 D, ∑ x ∈ required D r, price D r x) ≤
      ∑ p ∈ Icc 1 D, (36*twiceZ n D p + correction D p) := by
  let W := Icc 1 D
  let g := fun r x => if x ∈ required D r ∧ bothEdges n r x then capPrice D x else 0
  have h : ∀ r, (∑ x ∈ required D r, price D r x) ≤ badBill n D r + ∑ x ∈ W, g r x := by
    intro r
    have sub : required D r ⊆ W := by
      intro x hx
      obtain ⟨a,b⟩ := (mem_filter.mp hx).2
      exact mem_Icc.mpr (by omega)
    apply le_trans _ (Nat.add_le_add_left (sum_le_sum_of_subset (f := g r) sub) _)
    unfold badBill
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    by_cases t : bothEdges n r x
    · simp [g,hx,t,price,capPrice]
    · simp [g,t]
  have e : (∑ r ∈ W, ∑ x ∈ W, g r x) = ∑ x ∈ W, (good n D x).card * capPrice D x := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    unfold g
    rw [← sum_filter,sum_const,smul_eq_mul]
    rfl
  have t := sum_le_sum (s := W) fun r _ => h r
  rw [sum_add_distrib,e,← sum_add_distrib] at t
  apply le_trans (Nat.mul_le_mul_left 12 t)
  rw [mul_sum]
  exact sum_le_sum fun p _ => balance_row n D p

#print axioms weighted_triangle

theorem finite_lower (n D : ℕ) :
    72*D*n + 12*(∑ r ∈ Icc 1 D, ∑ x ∈ required D r, price D r x) ≤
      144*a (n+1) + ∑ p ∈ Icc 1 D, (36*(D-p)^2 + correction D p) := by
  let W := Icc 1 D
  let S := W ∪ (range n).image gap
  let g := fun i => 2*out i + 2*gap i
  have hg : (∑ p ∈ S, ∑ i ∈ startsAt n p, g i) ≤ 4*a (n+1) := by
    rw [show (∑ p ∈ S, ∑ i ∈ startsAt n p, g i) = ∑ i ∈ range n, g i from
      sum_fiberwise_of_maps_to (fun _ hi => mem_union_right W (mem_image_of_mem gap hi)) g]
    unfold g out
    rw [sum_add_distrib,← mul_sum,← mul_sum,total_gap]
    have he := total_gap (n+1)
    rw [sum_range_succ'] at he
    have : a n < a (n+1) := monoA (Nat.lt_succ_self n)
    omega
  have hf : (∑ p ∈ S, freq n p) = n := by
    have e : (∑ p ∈ S, ∑ _ ∈ startsAt n p, (1 : ℕ)) = ∑ _ ∈ range n, 1 :=
      sum_fiberwise_of_maps_to (fun _ hi => mem_union_right W (mem_image_of_mem gap hi)) _
    simpa [startsAt,freq] using e
  have hd : (∑ p ∈ S, (D-p)^2) = ∑ p ∈ W, (D-p)^2 := by
    symm
    apply sum_subset (show W ⊆ S from subset_union_left)
    intro p hp h
    have pos : 0 < p := by
      obtain ⟨i,_,e⟩ := mem_image.mp ((mem_union.mp hp).resolve_left h)
      exact e ▸ gapPos i
    have t : D ≤ p := le_of_not_gt fun lt => h (mem_Icc.mpr ⟨pos,lt.le⟩)
    simp [Nat.sub_eq_zero_of_le t]
  have hr : ∀ p, twiceZ n D p + 2*D*freq n p ≤ (∑ i ∈ startsAt n p, g i) + (D-p)^2 := by
    intro p
    have e : (∑ i ∈ startsAt n p, g i) = 2*(∑ i ∈ startsAt n p, out i) + 2*p*freq n p := by
      unfold g
      rw [sum_add_distrib,← mul_sum,show (∑ i ∈ startsAt n p, 2*gap i) =
        ∑ _ ∈ startsAt n p, 2*p from sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]]
      rw [sum_const,smul_eq_mul,mul_comm (startsAt n p).card]
      rfl
    rw [e]
    have h := triangle_row n p (D-p)
    have t : twiceZ n D p + (2*(D-p)*freq n p + (D-p)) =
        2*(∑ i ∈ startsAt n p, out i) + (D-p)^2 := Nat.sub_add_cancel (by omega)
    have k := Nat.mul_le_mul_right (freq n p) (show D ≤ (D-p)+p by omega)
    linarith only [t,k,Nat.zero_le (D-p)]
  have t := sum_le_sum (s := S) fun p _ => hr p
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum,hf,hd] at t
  have h := weighted_triangle n D
  rw [sum_add_distrib,← mul_sum] at h
  have z : (∑ p ∈ Icc 1 D, twiceZ n D p) ≤ ∑ p ∈ S, twiceZ n D p :=
    sum_le_sum_of_subset subset_union_left
  rw [sum_add_distrib,← mul_sum]
  unfold W at t
  linarith only [h,t,z,hg]

#print axioms finite_lower

/- Algebra certificates for the evaluation at D = 20*k.
   The subdivision and reindexing from finite_lower are on paper. -/
def quad (m : ℕ) (a b c : ℚ) :=
  ∑ i ∈ range m, (a*(i:ℚ)^2 + b*i + c)

lemma quad_eq (m : ℕ) (a b c : ℚ) :
    quad m a b c = a*m*(m-1:ℚ)*(2*m-1:ℚ)/6 + b*m*(m-1:ℚ)/2 + c*m := by
  unfold quad
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

def gain20 (k : ℕ) : ℚ :=
  quad (5*k) 3 3 0 +
  (quad (8*k) (-1) (20*k-1) 0 - quad (5*k) (-1) (20*k-1) 0) +
  quad (4*k) (45/2) (21/2) 2 - quad (2*k) 6 3 0

def cost20 (k : ℕ) : ℚ :=
  quad (20*k) 36 0 0 + quad (5*k) 18 72 54 +
  (quad (15*k) 2 12 0 - quad (10*k) 2 12 0) + quad (10*k) 1 12 0

theorem polynomial20 (k : ℕ) :
    3*(cost20 k - 12*gain20 k) = 265400*(k:ℚ)^3 - 11730*(k:ℚ)^2 + 451*k := by
  unfold cost20 gain20
  simp only [quad_eq]
  push_cast
  ring

theorem round20 (N A k t : ℝ) (ht : 36*N = 6635*t^2) (hk : 18 ≤ k)
    (hl : k - 1/2 ≤ t) (hu : t ≤ k + 1/2)
    (h : 4320*k*(N-1) ≤ 432*A + (265400*k^3 - 11730*k^2 + 451*k)) :
    530800*t^3 ≤ 432*A := by
  have e : (k-t)^2 ≤ 1/4 := by nlinarith
  have f : (k-t)^2*(k+2*t) ≤ 1/4*(3*k+1) :=
    mul_le_mul e (by linarith) (by linarith) (by norm_num)
  have z : 66350*(3*k+1) ≤ 11730*k^2 - 4771*k := by nlinarith
  linarith only [h,f,z,congrArg (fun u : ℝ => k*u) ht]

#print axioms polynomial20
#print axioms round20
#print axioms product_cost
#print axioms shift_cost
#print axioms linked_square
#print axioms core_total
#print axioms overlap_linear
#print axioms adjacent_product
end OMA.S_oeis_a399492
