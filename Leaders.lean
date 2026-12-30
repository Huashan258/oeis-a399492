import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sigma

/-
Simultaneous frequency thresholds for OEIS A399492. Finite estimates, not a proof of the conjecture.
The sequence definition below is from lefttosolve2/open-math-agents,
statements/oeis-a399492.lean (credit @gblacher2).
The adjacent sum counting argument is related to the work of @Mikurox,
Left to Solve notes #3237079 and #3240401.
Building on Crowd.lean and Paired.lean, commit 1d2798e. Author account: Huashan258. Developed with Codex.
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

theorem pack_common (N M p : ℕ) (T R : Finset ℕ) (F : ℕ → Finset ℕ)
    (hk : ∀ k ∈ T, 0 < k)
    (hn : ∀ k ∈ T, ∀ i ∈ F k, i+2*k ≤ N)
    (hr : ∀ k ∈ T, ∀ i ∈ F k, ∀ l < k, gap (i+2*l) ∈ R)
    (hw : ∀ k ∈ T, ∀ i ∈ F k, 2*M+2 ≤ width k i ∧ width k i < 3*M) :
    (∑ k ∈ T, (F k).card) ≤
      3*M*p + (crowded N M p).card*(∑ k ∈ T, R.card^k) := by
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
  exact hh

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

lemma many_starts (N K d U x k : ℕ) (hf : 10*U ≤ freq N x)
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
      apply lt_of_lt_of_le _ hf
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

lemma dyadic (U h : ℕ) (f : ℕ → ℕ)
    (hf : ∀ k ∈ Ico 4 (4*2^h), U ≤ 2*k*f k) :
    h*U ≤ 4*∑ k ∈ Ico 4 (4*2^h), f k := by
  induction h with
  | zero => simp
  | succ h ih =>
    let b := 4*2^h
    have hb : 4 ≤ b := Nat.mul_le_mul_left 4 (show 1 ≤ 2^h from Nat.one_le_pow _ _ (by omega))
    rw [show 4*2^(h+1) = b+b by unfold b; rw [pow_succ]; omega] at hf ⊢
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
    change h*U ≤ 4*∑ k ∈ Ico 4 b, f k at h0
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
    (hn : N ≤ n) (hs : n ≤ S^2) (he : K = 4*2^h)
    (hf : 10*U ≤ freq N x) (hd : 0 < d) (hK : 10*K^2*d ≤ U)
    (ha : 4*K^2*(account n S d + d^2) ≤ U*d^2) :
    h*U ≤ 4*∑ k ∈ Ico 4 K, (starts N K d U x k).card := by
  have hp : 0 < K := by rw [he]; positivity
  have hu : K ≤ U := by nlinarith [Nat.mul_le_mul_left (K^2) (show 1 ≤ d from hd)]
  have hbad : 2*K*(faults N K d).card ≤ U := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < d^2 by positivity)
    nlinarith only [ha,Nat.mul_le_mul_left (2*K) (faults_bound n N K d S hn hs)]
  have hl : ∀ k ∈ Ico 4 K, U ≤ 2*k*(starts N K d U x k).card := by
    intro k hk
    obtain ⟨hk',hlt⟩ := mem_Ico.mp hk
    have hh := many_starts N K d U x k hf hu hk' hlt.le
    nlinarith only [hh,hbad,Nat.mul_le_mul_right (faults N K d).card hlt.le]
  simpa only [← he] using dyadic U h (fun k => (starts N K d U x k).card)
    (by rw [← he]; exact hl)

lemma words_budget (n K d R : ℕ) (hd : 0 < d) (hR : n ≤ R*d) (hr : 0 < R) :
    (∑ k ∈ Ico 4 K, (heavy n d).card^k) ≤ K*R^K := by
  have hc := Nat.le_of_mul_le_mul_right ((heavy_card n d).trans hR) hd
  have hu : ∀ k ∈ Ico 4 K, (heavy n d).card^k ≤ R^K := by
    intro k hk
    exact (Nat.pow_le_pow_left hc k).trans (Nat.pow_le_pow_right hr (mem_Ico.mp hk).2.le)
  have hh := sum_le_sum hu
  rw [sum_const,smul_eq_mul,Nat.card_Ico] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (by omega))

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


lemma early_source (n N M p q : ℕ) (hc : q ∈ crowded N M p)
    (hr : q ∈ incomingSet n p) :
    ∃ i ∈ range n, (M ≤ extra i ∨ M < freq N (gap i)) ∧ gap (i+1) = q ∧ gap (i+2) = p := by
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
      have hm := freq_mono i N (gap i) (by omega)
      have hr := response_eq i
      exact ⟨i,mem_range.mpr (by omega),by omega,he,hp⟩

lemma heavy_iff (n M x : ℕ) (hm : 0 < M) :
    x ∈ heavy n M ↔ M ≤ freq n x := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
  obtain ⟨i,hi,he,_⟩ := rank_hit n x 0 (hm.trans_le h)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨i,hi,he⟩,h⟩

lemma threshold (n M j : ℕ) (hm : 0 < M) (hj : 0 < j)
    (hn : j ≤ (heavy n M).card) :
    ∃ N ≤ n, j ≤ (heavy N M).card ∧ (heavy N (M+1)).card < j := by
  induction n with
  | zero => simp [heavy] at hn; omega
  | succ n ih =>
    by_cases h : j ≤ (heavy n M).card
    · obtain ⟨N,hl,he⟩ := ih h
      exact ⟨N,by omega,he⟩
    have sub : heavy (n+1) (M+1) ⊆ heavy n M := by
      intro x hx
      rw [heavy_iff _ _ _ (by omega),freqSucc] at hx
      rw [heavy_iff _ _ _ hm]
      split at hx <;> omega
    exact ⟨n+1,le_rfl,hn,lt_of_le_of_lt (card_le_card sub) (by omega)⟩

lemma early_collision (n N M P q : ℕ) (J : Finset ℕ)
    (hj : (heavy N (M+1)).card < J.card)
    (hr : ∀ p ∈ J, p ≤ P) (hc : q ∈ crowded N M P)
    (hs : ∀ p ∈ J, q ∈ incomingSet n p) :
    ∃ i ∈ range n, M ≤ extra i ∧ gap (i+1) = q := by
  by_contra! he
  have aux : ∀ p ∈ J, ∃ i, gap i ∈ heavy N (M+1) ∧ gap (i+1) = q ∧ gap (i+2) = p := by
    intro p hp
    obtain ⟨hq,lo,hi⟩ := mem_filter.mp hc
    have hq' : q ∈ crowded N M p := mem_filter.mpr ⟨hq,lo,(hr p hp).trans hi⟩
    obtain ⟨i,hi,h,eq,ep⟩ := early_source n N M p q hq' (hs p hp)
    refine ⟨i,(heavy_iff _ _ _ (by omega)).mpr ?_,eq,ep⟩
    exact h.resolve_left (fun h' => he i hi h' eq)
  choose! f hf using aux
  have le : J.card ≤ (heavy N (M+1)).card := by
    apply card_le_card_of_injOn (fun p => gap (f p)) (fun p hp => (hf p hp).1)
    intro p hp r hr' e
    have h : f p = f r := adjacent_unique
      (Prod.ext e ((hf p hp).2.1.trans (hf r hr').2.1.symm))
    rw [← (hf p hp).2.2, ← (hf r hr').2.2,h]
  omega

theorem many_crowded (n N M P : ℕ) (J : Finset ℕ)
    (hj : (heavy N (M+1)).card < J.card)
    (hr : ∀ p ∈ J, p ≤ P ∧ 4*M ≤ freq n p) (hm : 0 < M) :
    2*M*(crowded N M P).card ≤ 4*L n + 5*n + 2 := by
  let C := crowded N M P
  let B := fun p => C \ incomingSet n p
  let A := (range n).filter fun i => M ≤ extra i
  have sub : C ⊆ A.image (fun i => gap (i+1)) ∪ J.biUnion B := by
    intro q hq
    apply mem_union.mpr
    by_cases h : ∀ p ∈ J, q ∈ incomingSet n p
    · obtain ⟨i,hi,he,hg⟩ := early_collision n N M P q J hj
        (fun p hp => (hr p hp).1) hq h
      exact Or.inl (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,hg⟩)
    · push Not at h
      obtain ⟨p,hp,hn⟩ := h
      exact Or.inr (mem_biUnion.mpr ⟨p,hp,mem_sdiff.mpr ⟨hq,hn⟩⟩)
  have hu : ∑ _i ∈ A, M ≤ ∑ i ∈ A, extra i :=
    sum_le_sum (fun _ hi => (mem_filter.mp hi).2)
  rw [sum_const,smul_eq_mul] at hu
  have hw : A.card * M ≤ L n := hu.trans (sum_le_sum_of_subset (filter_subset _ _))
  have hh : ∀ p ∈ J, 2*M*(B p).card ≤ slack n p := by
    intro p hp
    have hb := holes_local n p (3*M-1) (B p) (by
      intro q hq
      obtain ⟨hc,hr⟩ := mem_sdiff.mp hq
      have ht := mem_range.mp (mem_filter.mp hc).1
      exact ⟨by omega,hr⟩)
    rw [show 3*M-1+1=3*M by omega] at hb
    nlinarith only [hb,Nat.mul_le_mul_left (B p).card (hr p hp).2]
  have le := (sum_le_sum hh).trans (slack_pool n J)
  rw [← mul_sum] at le
  have hc : C.card ≤ A.card + ∑ p ∈ J, (B p).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_biUnion_le))
  change 2*M*C.card ≤ _
  nlinarith only [hw,le,Nat.mul_le_mul_left (2*M) hc]

def samples (N K d U : ℕ) (X : Finset ℕ) (k : ℕ) :=
  X.biUnion fun x => starts N K d U x k

lemma simultaneous (n N K d U S h : ℕ) (X : Finset ℕ)
    (hn : N ≤ n) (hs : n ≤ S^2) (he : K = 4*2^h)
    (hf : ∀ x ∈ X, 10*U ≤ freq N x) (hd : 0 < d) (hK : 10*K^2*d ≤ U)
    (ha : 4*K^2*(account n S d + d^2) ≤ U*d^2) :
    X.card*(h*U) ≤ 4*∑ k ∈ Ico 4 K, (samples N K d U X k).card := by
  have eq : ∀ k, (samples N K d U X k).card = ∑ x ∈ X, (starts N K d U x k).card := by
    intro k
    apply card_biUnion
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro i hi hi'
    exact ne ((mem_filter.mp hi).2.1.symm.trans (mem_filter.mp hi').2.1)
  have le := sum_le_sum (s := X) (fun x hx => enough n N K d U x S h hn hs he
    (hf x hx) hd hK ha)
  rw [sum_const,smul_eq_mul,← mul_sum,sum_comm] at le
  simp only [eq]
  exact le

theorem leaders (n P U K h d S R : ℕ) (J : Finset ℕ)
    (hj : 0 < J.card) (hm : ∀ p ∈ J, p ≤ P ∧ 40*U ≤ freq n p)
    (he : K = 4*2^h) (hs : n ≤ S^2) (hd : 0 < d) (hK : 10*K^2*d ≤ U)
    (hR : n ≤ R*d) (hr : 0 < R)
    (ha : 4*K^2*(account n S d + d^2) ≤ U*d^2) :
    5*J.card*h*U^2 ≤ 600*P*U^2 + (4*L n+5*n+2)*(K*R^K) := by
  have hp : 0 < K := by rw [he]; positivity
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hK
  have sub : J ⊆ heavy n (10*U) := by
    intro p h
    exact (heavy_iff _ _ _ (by omega)).mpr (by have := (hm p h).2; omega)
  obtain ⟨N,hn,hj',hf⟩ := threshold n (10*U) J.card (by omega) hj (card_le_card sub)
  let X := heavy N (10*U)
  let F := samples N K d U X
  have hk : ∀ k ∈ Ico 4 K, 0 < k := fun k ht => by have := (mem_Ico.mp ht).1; omega
  have hl : ∀ k ∈ Ico 4 K, k ≤ K := fun k ht => (mem_Ico.mp ht).2.le
  have hg := pack_common N (10*U) P (Ico 4 K) (heavy n d) F hk
    (by
      intro k ht i hi
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp hi
      have := (mem_filter.mp hx).2.2.2.2.1
      have := hl k ht
      omega)
    (by
      intro k ht i hi l hj
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp hi
      exact (peak_letter n N K d U x k i l hn hd hK (hk k ht) (hl k ht) hx hj).1)
    (by
      intro k ht i hi
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp hi
      exact width_band N K d U x k i hd hK (hk k ht) (hl k ht) hx)
  have low := (Nat.mul_le_mul_right (h*U) hj').trans
    (simultaneous n N K d U S h X hn hs he (fun x hx =>
      (heavy_iff N (10*U) x (by omega)).mp hx) hd hK ha)
  have cost := many_crowded n N (10*U) P J hf (by
    intro p h
    exact ⟨(hm p h).1,by have := (hm p h).2; omega⟩) (by omega)
  have size := words_budget n K d R hd hR hr
  have hh := low.trans (Nat.mul_le_mul_left 4 hg)
  nlinarith only [Nat.mul_le_mul_left (5*U) hh,Nat.mul_le_mul cost size]

theorem priced (n N M P : ℕ) (J : Finset ℕ) (b : ℕ)
    (hj : (heavy N (M+1)).card + b ≤ J.card)
    (hr : ∀ p ∈ J, p ≤ P ∧ 4*M ≤ freq n p) (hm : 0 < M) :
    2*M*b*(crowded N M P).card ≤ 4*L n + 5*n + 2 := by
  let C := crowded N M P
  let A := fun p => ((range n).filter fun i => gap (i+2) = p).filter fun i => M ≤ extra i
  let B := fun p => (C \ incomingSet n p) ∪ (A p).image (fun i => gap (i+1))
  have cover : ∀ q ∈ C, b ≤ (J.filter fun p => q ∈ B p).card := by
    intro q hq
    let T := J.filter fun p => q ∉ B p
    have sub : T ⊆ J := filter_subset _ _
    have le : T.card ≤ (heavy N (M+1)).card := by
      by_contra! e
      have hs : ∀ p ∈ T, ∃ i, gap i ∈ heavy N (M+1) ∧ gap (i+1) = q ∧ gap (i+2) = p := by
        intro p hp
        have hn := (mem_filter.mp hp).2
        have hi : q ∈ incomingSet n p := by
          by_contra h
          exact hn (mem_union_left _ (mem_sdiff.mpr ⟨hq,h⟩))
        obtain ⟨h1,h2,h3⟩ := mem_filter.mp hq
        obtain ⟨i,hi,he,hg,ht⟩ := early_source n N M p q
          (mem_filter.mpr ⟨h1,h2,(hr p (sub hp)).1.trans h3⟩) hi
        refine ⟨i,(heavy_iff _ _ _ (by omega)).mpr ?_,hg,ht⟩
        exact he.resolve_left (fun h => hn (mem_union_right _
          (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,ht⟩,h⟩,hg⟩)))
      choose! f hf using hs
      apply (not_le_of_gt e)
      apply card_le_card_of_injOn (fun p => gap (f p)) (fun p hp => (hf p hp).1)
      intro p hp r hr' he
      have h : f p = f r := adjacent_unique
        (Prod.ext he ((hf p hp).2.1.trans (hf r hr').2.1.symm))
      rw [← (hf p hp).2.2, ← (hf r hr').2.2,h]
    have eq : (J.filter fun p => q ∈ B p).card + T.card = J.card :=
      card_filter_add_card_filter_not (s := J) (fun p => q ∈ B p)
    omega
  let F := fun p => ∑ i ∈ (range n).filter (fun i => gap (i+2) = p), extra i
  have bound : ∀ p ∈ J, 2*M*(B p).card ≤ slack n p + 2*F p := by
    intro p hp
    have hh := holes_local n p (3*M-1) (C \ incomingSet n p) (by
      intro q hq
      obtain ⟨hc,hr⟩ := mem_sdiff.mp hq
      have ht := mem_range.mp (mem_filter.mp hc).1
      exact ⟨by omega,hr⟩)
    rw [show 3*M-1+1=3*M by omega] at hh
    have hu : ∑ _i ∈ A p, M ≤ ∑ i ∈ A p, extra i :=
      sum_le_sum (fun _ hi => (mem_filter.mp hi).2)
    rw [sum_const,smul_eq_mul] at hu
    have hw : (A p).card * M ≤ F p := hu.trans (sum_le_sum_of_subset (filter_subset _ _))
    have hc : (B p).card ≤ (C \ incomingSet n p).card + (A p).card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    nlinarith only [hh,hw,Nat.mul_le_mul_left (2*M) hc,
      Nat.mul_le_mul_left (C \ incomingSet n p).card (hr p hp).2]
  have he : (∑ p ∈ J, F p) ≤ L n := by
    let T := J ∪ (range n).image (fun i => gap (i+2))
    have hm : ∀ i ∈ range n, gap (i+2) ∈ T :=
      fun i hi => mem_union_right _ (mem_image_of_mem (fun j => gap (j+2)) hi)
    apply le_trans (show (∑ p ∈ J, F p) ≤ ∑ p ∈ T, F p from
      sum_le_sum_of_subset subset_union_left)
    exact (sum_fiberwise_of_maps_to hm extra).le
  have upper := sum_le_sum bound
  rw [sum_add_distrib,← mul_sum,← mul_sum] at upper
  have low := sum_le_sum cover
  rw [sum_const,smul_eq_mul] at low
  have swap : (∑ q ∈ C, (J.filter fun p => q ∈ B p).card) =
      ∑ p ∈ J, (C.filter fun q => q ∈ B p).card := by
    trans ∑ q ∈ C, ∑ p ∈ J, if q ∈ B p then 1 else 0
    · simp only [sum_boole,Nat.cast_id]
    rw [sum_comm]
    simp only [sum_boole,Nat.cast_id]
  rw [swap] at low
  have hle := low.trans (sum_le_sum (s := J) (fun p _ =>
    card_le_card (show (C.filter fun q => q ∈ B p) ⊆ B p from fun _ h => (mem_filter.mp h).2)))
  change 2*M*b*C.card ≤ _
  nlinarith only [upper,he,slack_pool n J,Nat.mul_le_mul_left (2*M) hle]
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

theorem many_pairs (A : Finset Sample) (N M p : ℕ) (X : Finset ℕ)
    (hr : ∀ z ∈ A, gap z.2 ∈ X ∧ 2 ≤ z.1 ∧ z.2+2*z.1 ≤ N)
    (hw : ∀ z ∈ A, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      2*M+2 ≤ spanAt j z ∧ spanAt j z < 3*M) :
    A.card ≤ 6*M*p + X.card*(crowded N M p).card^2 := by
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
  have hc : both.card ≤ X.card*C.card^2 := by
    rw [sq, ← card_product, ← card_product]
    apply card_le_card_of_injOn (fun z => (gap z.2,spanAt 1 z,spanAt 2 z))
    · intro z hz
      obtain ⟨ha,h⟩ := mem_filter.mp hz
      exact mem_product.mpr ⟨(hr _ ha).1,mem_product.mpr h⟩
    · intro z hz y hy e
      let D := A.filter fun w => gap w.2 = gap z.2
      have h : ∀ w ∈ D, gap w.2 = gap z.2 ∧ 2 ≤ w.1 := fun w hw =>
        ⟨(mem_filter.mp hw).2,(hr _ (mem_filter.mp hw).1).2.1⟩
      exact pair_inj D _ h (mem_filter.mpr ⟨(mem_filter.mp hz).1,rfl⟩)
        (mem_filter.mpr ⟨(mem_filter.mp hy).1,(congrArg Prod.fst e).symm⟩) (congrArg Prod.snd e)
  have sub : A ⊆ bad 1 ∪ bad 2 ∪ both := by
    intro z hz
    simp only [bad,both,mem_union,mem_filter]
    tauto
  have le := (card_le_card sub).trans (card_union_le _ _)
  change A.card ≤ 6*M*p + X.card*C.card^2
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


lemma enough32 (n N K d U x S h : ℕ)
    (hn : N ≤ n) (hs : n ≤ S^2) (he : K = 32*2^h)
    (hf : 10*U ≤ freq N x) (hd : 0 < d) (hK : 10*K^2*d ≤ U)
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

lemma simultaneous32 (n N K d U S h : ℕ) (X : Finset ℕ)
    (hn : N ≤ n) (hs : n ≤ S^2) (he : K = 32*2^h)
    (hf : ∀ x ∈ X, 10*U ≤ freq N x) (hd : 0 < d) (hK : 10*K^2*d ≤ U)
    (ha : 4*K^2*(account n S d + d^2) ≤ U*d^2) :
    X.card*(h*U) ≤ 4*∑ k ∈ Ico 32 K, (samples N K d U X k).card := by
  have eq : ∀ k, (samples N K d U X k).card = ∑ x ∈ X, (starts N K d U x k).card := by
    intro k
    apply card_biUnion
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro i hi hi'
    exact ne ((mem_filter.mp hi).2.1.symm.trans (mem_filter.mp hi').2.1)
  have le := sum_le_sum (s := X) (fun x hx => enough32 n N K d U x S h hn hs he
    (hf x hx) hd hK ha)
  rw [sum_const,smul_eq_mul,← mul_sum,sum_comm] at le
  simp only [eq]
  exact le

theorem paired_leaders (n P U K h d S j b : ℕ) (J : Finset ℕ)
    (hj : 0 < j) (hle : j ≤ J.card) (hb : j+b ≤ J.card+1)
    (hm : ∀ p ∈ J, p ≤ P ∧ 40*U ≤ freq n p)
    (he : K = 32*2^h) (hs : n ≤ S^2) (hd : 0 < d) (hK : 10*K^2*d ≤ U)
    (ha : 4*K^2*(account n S d + d^2) ≤ U*d^2) :
    100*j*h*U^3*b^2 ≤ 24000*P*U^3*b^2 + j*(4*L n+5*n+2)^2 := by
  have hpos : 0 < K := by rw [he]; positivity
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hK
  have sub : J ⊆ heavy n (10*U) := by
    intro p h
    exact (heavy_iff _ _ _ (by omega)).mpr (by have := (hm p h).2; omega)
  obtain ⟨N,hn,hj',hf⟩ := threshold n (10*U) j (by omega) hj (hle.trans (card_le_card sub))
  obtain ⟨X,hX,eq⟩ := exists_subset_card_eq hj'
  have hfreq : ∀ x ∈ X, 10*U ≤ freq N x :=
    fun x hx => (heavy_iff N (10*U) x (by omega)).mp (hX hx)
  let A : Finset Sample := (Ico 32 K).sigma (samples N K d U X)
  have hr : ∀ z ∈ A, gap z.2 ∈ X ∧ 2 ≤ z.1 ∧ z.2+2*z.1 ≤ N := by
    rintro ⟨k,i⟩ h
    obtain ⟨hk,hi⟩ := mem_sigma.mp h
    obtain ⟨lo,hl⟩ := mem_Ico.mp hk
    obtain ⟨x,hx,hg⟩ := mem_biUnion.mp hi
    obtain ⟨_,e,_,_,h1,_⟩ := mem_filter.mp hg
    exact ⟨e.symm ▸ hx,by omega,by omega⟩
  have hw : ∀ z ∈ A, ∀ t : ℕ, 1 ≤ t → t ≤ 2 →
      2*(10*U)+2 ≤ spanAt t z ∧ spanAt t z < 3*(10*U) := by
    rintro ⟨k,i⟩ h t _ ht
    obtain ⟨hk,hi⟩ := mem_sigma.mp h
    obtain ⟨lo,hl⟩ := mem_Ico.mp hk
    obtain ⟨x,_,hg⟩ := mem_biUnion.mp hi
    exact shifted_band N K d U x k i t hd hK lo hl.le hg ht
  have upper := many_pairs A N (10*U) P X hr hw
  have lower : X.card*(h*U) ≤ 4*A.card := by
    unfold A
    rw [card_sigma]
    exact simultaneous32 n N K d U S h X hn hs he hfreq hd hK ha
  have hc := priced n N (10*U) P J b (by omega)
    (fun r h => ⟨(hm r h).1,by have := (hm r h).2; omega⟩) (by omega)
  rw [eq] at upper lower
  have le := lower.trans (Nat.mul_le_mul_left 4 upper)
  nlinarith only [Nat.mul_le_mul_left j (Nat.pow_le_pow_left hc 2),
    Nat.mul_le_mul_left (100*U^2*b^2) le]

#print axioms early_collision
#print axioms many_crowded
#print axioms simultaneous
#print axioms leaders
#print axioms priced
#print axioms many_pairs
#print axioms paired_leaders
end OMA.S_oeis_a399492
