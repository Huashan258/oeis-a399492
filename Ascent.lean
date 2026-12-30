import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sigma

/-
Nonsingleton costs of ascents for OEIS A399492. Finite estimates, not a proof of the conjecture.
The sequence definition below is from lefttosolve2/open-math-agents,
statements/oeis-a399492.lean (credit @gblacher2).
The adjacent sum counting argument is related to the work of @Mikurox,
Left to Solve notes #3237079 and #3240401.
Extends Paired.lean (1d2798e) and Cut.lean (#3369887). Author account: Huashan258. Developed with Codex.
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
def lost (n p : ℕ) := (incomingSet n p \ exits n p).card

lemma loss_row (n p : ℕ) :
    (freq n p)^2+(lost n p)^2 ≤ mass (incomingSet n p) + mass (exits n p) + freq n p := by
  let S := incomingSet n p
  let T := exits n p
  let f := freq n p
  let r := lost n p
  have hs : S.card = f := card_image_of_injOn (prior_inj n p)
  have ht : T.card = f := by
    apply card_image_of_injOn
    intro i hi j hj e
    exact adjacent_unique (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e)
  have h1 : (S ∩ T).card + r = f := by
    change (S ∩ T).card + (S \ T).card = f
    rw [card_sdiff,inter_comm T S]
    have := card_le_card (inter_subset_left (s₁:=S) (s₂:=T))
    omega
  have h2 : (S ∪ T).card = f+r := by
    have := card_union_add_card_inter S T
    omega
  have h3 : mass (S ∪ T) + mass (S ∩ T) = mass S + mass T := by
    unfold mass; exact sum_union_inter
  have hu := triangular (S ∪ T)
  have hi := triangular (S ∩ T)
  rw [h2] at hu
  change f^2+r^2 ≤ mass S + mass T + f
  rw [← h1] at hu ⊢
  nlinarith

theorem loss_total (n : ℕ) :
    ∑ p ∈ (range n).image gap, (lost n p)^2 ≤ 2+4*n+2*L n := by
  let A := (range n).image gap
  have hm : ∀ i ∈ range n, gap i ∈ A := fun i hi => mem_image_of_mem gap hi
  have hs : (∑ p ∈ A, mass (incomingSet n p)) = ∑ i ∈ range n, prior i := by
    rw [← sum_fiberwise_of_maps_to hm prior]
    exact sum_congr rfl fun p _ => sum_image (prior_inj n p)
  have ht : (∑ p ∈ A, mass (exits n p)) = ∑ i ∈ range n, gap (i+1) := by
    rw [← sum_fiberwise_of_maps_to hm (fun i => gap (i+1))]
    apply sum_congr rfl
    intro p _
    apply sum_image
    intro i hi j hj e
    exact adjacent_unique (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e)
  have hp : (∑ i ∈ range (n+1), prior i) = a n := by
    rw [sum_range_succ']; simp [prior,total_gap]
  rw [sum_range_succ] at hp
  have hg := total_gap (n+1)
  rw [sum_range_succ'] at hg
  have h := sum_le_sum (s := A) (fun p _ => loss_row n p)
  have hf : (∑ p ∈ A, freq n p) = n := by simpa [A] using (regroup n (fun _ => 1)).symm
  simp only [sum_add_distrib,hs,ht,hf] at h
  have he : 2*a (n+1) = 2+3*n+E n+2*L n := identity n
  rw [E_sq] at he
  have ha : a n < a (n+1) := monoA (by omega)
  unfold A at *
  omega

def asc (n : ℕ) := (range n).filter fun i => gap i < gap (i+1)

lemma group_size (J X : Finset ℕ) (f : ℕ → ℕ) (H : ℕ)
    (hm : ∀ i ∈ J, f i ∈ X)
    (hb : ∀ p ∈ X, (J.filter fun i => f i = p).card ≤ H) : J.card ≤ X.card*H := by
  have hh := sum_le_sum hb
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem hm,sum_const,smul_eq_mul] at hh
  exact hh

theorem ascent_good (J X : Finset ℕ) (H : ℕ)
    (h : ∀ i ∈ J, gap i < gap (i+1) ∧ gap i ∈ X ∧ gap (i+1) ∈ X ∧
      extra i < H ∧ extra (i+1) < H) : J.card ≤ 2*X.card*H := by
  classical
  have h1 : (J.filter supported).card ≤ X.card*H := by
    apply group_size _ _ (fun i => gap (i+1)) _ (fun i hi => (h i (mem_filter.mp hi).1).2.2.1)
    intro x _
    apply paid_ascents _ x H
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    exact ⟨he,hs,(h i hi).2.2.2.2⟩
  have h2 : (J.filter fun i => ¬ supported i).card ≤ X.card*H := by
    apply group_size _ _ gap _ (fun i hi => (h i (mem_filter.mp hi).1).2.1)
    intro x _
    apply missing_ascents _ x H
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    exact ⟨he,he ▸ (h i hi).1,hs,(h i hi).2.2.2.1⟩
  have := card_filter_add_card_filter_not (s := J) supported
  linarith
lemma reverse_count (n : ℕ) (J X : Finset ℕ)
    (hj : ∀ i ∈ J, i+1 < n ∧ gap (i+1) ∈ X ∧ gap i ∉ exits n (gap (i+1))) :
    J.card ≤ ∑ p ∈ X, lost n p := by
  have hm : ∀ i ∈ J, gap (i+1) ∈ X := fun i hi => (hj i hi).2.1
  have h : ∀ p ∈ X, (J.filter fun i => gap (i+1) = p).card ≤ lost n p := by
    intro p _
    apply card_le_card_of_injOn gap
    · intro i hi
      obtain ⟨hiJ,he⟩ := mem_filter.mp hi
      subst p
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨i+1,mem_filter.mpr
        ⟨mem_range.mpr (hj i hiJ).1,rfl⟩,rfl⟩,(hj i hiJ).2.2⟩
    · intro i hi j hj h
      exact adjacent_unique (Prod.ext h ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  have hh := sum_le_sum h
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem hm] at hh
  exact hh

lemma good_positions (n H : ℕ) (J X : Finset ℕ)
    (hj : ∀ i ∈ J, i+1 < n ∧ gap i ∈ X ∧ gap (i+1) ∈ X ∧
      extra i < H ∧ extra (i+1) < H) :
    2*J.card ≤ n + 4*X.card*H + X.card + ∑ p ∈ X, lost n p := by
  let A := J.filter fun i => gap i < gap (i+1)
  let E := J.filter fun i => gap i = gap (i+1)
  let D := J.filter fun i => gap (i+1) < gap i ∧ gap i ∉ exits n (gap (i+1))
  let R := J.filter fun i => gap (i+1) < gap i ∧ gap i ∈ exits n (gap (i+1))
  have ha : A.card ≤ 2*X.card*H := by
    apply ascent_good
    intro i hi
    exact ⟨(mem_filter.mp hi).2,(hj i (mem_filter.mp hi).1).2⟩
  have he : E.card ≤ X.card := by
    apply card_le_card_of_injOn gap (fun i hi => (hj i (mem_filter.mp hi).1).2.1)
    intro i hi j hj h
    exact adjacent_unique (Prod.ext h
      ((mem_filter.mp hi).2.symm.trans (h.trans (mem_filter.mp hj).2)))
  have hd : D.card ≤ ∑ p ∈ X, lost n p := by
    apply reverse_count n
    intro i hi
    obtain ⟨hi,_,hne⟩ := mem_filter.mp hi
    exact ⟨(hj i hi).1,(hj i hi).2.2.1,hne⟩
  have hr : R.card ≤ (asc n).card := by
    have h : ∀ i ∈ R, ∃ j ∈ asc n, gap j = gap (i+1) ∧ gap (j+1) = gap i := by
      intro i hi
      obtain ⟨_,hlt,hx⟩ := mem_filter.mp hi
      obtain ⟨j,hj,he⟩ := mem_image.mp hx
      obtain ⟨hj,he'⟩ := mem_filter.mp hj
      change gap (j+1) = gap i at he
      exact ⟨j,mem_filter.mpr ⟨hj,by omega⟩,he',he⟩
    choose! f hf using h
    apply card_le_card_of_injOn f (fun i hi => (hf i hi).1)
    intro i hi j hj h
    have h1 := (hf i hi).2
    rw [h] at h1
    exact adjacent_unique (Prod.ext (h1.2.symm.trans (hf j hj).2.2)
      (h1.1.symm.trans (hf j hj).2.1))
  have sub : J ⊆ A ∪ E ∪ D ∪ R := by
    intro i hi
    simp only [A,E,D,R,mem_union,mem_filter,hi,true_and]
    by_cases h : gap i ∈ exits n (gap (i+1)) <;> simp [h] <;> omega
  have hsub : J ⊆ range n := fun i hi => mem_range.mpr (by have := (hj i hi).1; omega)
  have hs : asc n ⊆ A ∪ (range n \ J) := by
    intro i hi
    obtain ⟨hr,he⟩ := mem_filter.mp hi
    by_cases h : i ∈ J
    · exact mem_union_left _ (mem_filter.mpr ⟨h,he⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hr,h⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hsub,card_range] at hh
  have := card_le_card hsub
  rw [card_range] at this
  have := card_union_le A E
  have := card_union_le (A ∪ E) D
  have := (card_le_card sub).trans (card_union_le _ _)
  have hmul : 4*X.card*H = 2*(2*X.card*H) := by ring
  omega

def lowCount (n P : ℕ) := ∑ p ∈ range P, freq n p

theorem feedback (n H T : ℕ) (hh : 0 < H) :
    H*n ≤ 4*H*lowCount n (T+H+2) + 6*L n + 4*n+2 + 6*H +
      6*H^2*(heavy n T).card := by
  let X := heavy n T
  let B := (range n).filter fun i => gap i ∉ X ∨ H ≤ extra i
  let Z := (range n).filter fun i => H ≤ extra i
  let Y := (range n).filter fun i => gap i < T+H+2
  have hy : Y.card = lowCount n (T+H+2) := by
    unfold lowCount freq
    rw [sum_card_fiberwise_eq_card_filter]
    simp [Y]
  have hz : H*Z.card ≤ L n := by
    have h : (∑ _i ∈ Z, H) ≤ ∑ i ∈ Z, extra i := sum_le_sum (fun _ hi => (mem_filter.mp hi).2)
    rw [sum_const,smul_eq_mul,mul_comm] at h
    exact h.trans (sum_le_sum_of_subset (filter_subset _ _))
  have sub : B.image (fun i => i+1) ⊆ (Z.image (fun i => i+1)) ∪ Y ∪ {n} := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    by_cases h : H ≤ extra i
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hi,h⟩)))
    have hf : freq n (gap i) < T := by
      by_contra! he
      exact (hb.resolve_right h) (mem_filter.mpr ⟨mem_image_of_mem gap hi,he⟩)
    have hlt := mem_range.mp hi
    have := freq_mono i n (gap i) hlt.le
    have := response_eq i
    by_cases e : i+1 = n
    · exact mem_union_right _ (mem_singleton.mpr e)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩))
  have hb : B.card ≤ Z.card + Y.card + 1 := by
    have hi : Function.Injective (fun i : ℕ => i+1) := fun _ _ e => Nat.add_right_cancel e
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [card_image_of_injective _ hi,card_singleton] at h
    have h' := card_union_le (Z.image (fun i => i+1)) Y
    rw [card_image_of_injective _ hi] at h'
    omega
  let J := (range n).filter fun i => i+1 < n ∧ i ∉ B ∧ i+1 ∉ B
  have hJ : n ≤ J.card + 2*B.card + 1 := by
    have sub' : range n ⊆ J ∪ B ∪ B.image (fun i => i-1) ∪ {n-1} := by
      intro i hi
      have := mem_range.mp hi
      by_cases e : i+1 ∈ B
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i+1,e,by simp⟩))
      simp only [J,mem_union,mem_filter,mem_singleton,hi]
      by_cases h : i ∈ B <;> simp [h,e]; omega
    have h := (card_le_card sub').trans (card_union_le _ _)
    rw [card_range,card_singleton] at h
    have := card_union_le (J ∪ B) (B.image (fun i => i-1))
    have := card_union_le J B
    have := card_image_le (s := B) (f := fun i => i-1)
    omega
  have good : ∀ i ∈ range n, i ∉ B → gap i ∈ X ∧ extra i < H := by
    intro i hi hn
    simpa [B,hi] using hn
  have hj := good_positions n H J X (by
    intro i hi
    obtain ⟨hi,h1,h2,h3⟩ := mem_filter.mp hi
    have a := good i hi h2
    have b := good _ (mem_range.mpr h1) h3
    exact ⟨h1,a.1,b.1,a.2,b.2⟩)
  have h1 : ∀ p ∈ X, H*lost n p ≤ H^2 + (lost n p)^2 := by
    intro p _
    nlinarith [sq_nonneg ((H : ℤ) - (lost n p : ℤ))]
  have h2 := sum_le_sum h1
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at h2
  have h3 := (sum_le_sum_of_subset (f := fun p => (lost n p)^2)
    (show X ⊆ (range n).image gap from filter_subset _ _)).trans (loss_total n)
  rw [hy] at hb
  change H*n ≤ _ + 6*H^2*X.card
  have h4 : H*X.card ≤ H^2*X.card := Nat.mul_le_mul_right _ (by nlinarith)
  nlinarith only [Nat.mul_le_mul_left H hj,Nat.mul_le_mul_left H hJ,
    Nat.mul_le_mul_left H hb,hz,h2,h3,h4]

theorem lower_test (n H B V K h d S : ℕ)
    (hh : 64 ≤ H) (hn : 128 ≤ n) (hb : 0 < B) (hd : 0 < d)
    (hp : 240*(25*H+2) < h) (he : K = 32*2^h) (hs : n ≤ S^2)
    (hK : 10*K^2*d ≤ B) (hc : 16*(40*B*(25*H+2)+320*V) ≤ n)
    (ha : 4*K^2*(d*(n*(1+S)+3*(H*n)) +
      (6*(n+1)*(H*n)+12*n*(n+1)+1) + d^2) ≤ B*d^2)
    (hv : (4*(H*n)+5*n+2)^2 ≤ 100*(h-240*(25*H+2))*B*V^2) :
    H*n ≤ 24*L n := by
  by_contra! contra
  have hl : L n ≤ H*n := by omega
  have ha' : 4*K^2*(account n S d+d^2) ≤ B*d^2 := by
    apply le_trans _ ha
    unfold account
    gcongr
  have hv' : (4*L n+5*n+2)^2 ≤ 100*(h-240*(25*H+2))*B*V^2 :=
    by apply le_trans _ hv; gcongr
  have hlow : 16*lowCount n (25*H+2) ≤ n :=
    (Nat.mul_le_mul_left 16 (low_population n (25*H+2) B V K h d S hb hp he hs hd hK ha' hv')).trans hc
  have hu := feedback n H (24*H) (by omega)
  rw [show 24*H+H+2 = 25*H+2 by omega] at hu
  nlinarith only [hu,contra,Nat.mul_le_mul_left H hlow,
    Nat.mul_le_mul_left H (heavy_card n (24*H)),Nat.mul_le_mul_right n hh,
    Nat.mul_le_mul_left H hn,hn]

#print axioms missing_ascents
#print axioms paid_ascents
#print axioms loss_total
#print axioms ascent_good
#print axioms good_positions
#print axioms feedback
#print axioms low_population
#print axioms lower_test
end OMA.S_oeis_a399492
