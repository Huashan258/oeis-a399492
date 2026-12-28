import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-
One-sided overflow and aggregate mass for OEIS A399492. Sparse exceptional arrivals, not a proof of the conjecture.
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

def exceptional (S i : ℕ) : ℕ :=
  if 100*S < gap i ∧ prior i < 21*gap i/20 ∧ gap i < 4*loss i then 1 else 0

def weight (n S i : ℕ) := freq n (gap i) * exceptional S i
def W (n S : ℕ) := ∑ i ∈ range (n+1), weight (n+1) S i

lemma short_count (n p S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    let T := (range n).filter fun i => gap i = p
    (T.filter fun i => prior i < 21*p/20).card ≤
      105*S + ∑ i ∈ T, exceptional S i := by
  intro T
  let B := T.filter fun i => prior i < 21*p/20
  by_cases h : p ≤ 100*S
  · have hinj : Set.InjOn prior ↑B := fun _ hi _ hj =>
      prior_inj n p (mem_filter.mp hi).1 (mem_filter.mp hj).1
    have sub : B.image prior ⊆ range (105*S) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have := (mem_filter.mp hi).2
      exact mem_range.mpr (by omega)
    have hc := card_le_card sub
    rw [card_image_of_injOn hinj,card_range] at hc
    exact hc.trans (Nat.le_add_right _ _)
  have pt : ∀ i ∈ B, S ≤ freq n (prior i) + S * exceptional S i := by
    intro i hi
    obtain ⟨ht,hr⟩ := mem_filter.mp hi
    obtain ⟨hi',he⟩ := mem_filter.mp ht
    have hh := band_cost i n (mem_range.mp hi')
    unfold toll at hh
    unfold exceptional
    split
    · omega
    · omega
  have hu := sum_le_sum pt
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at hu
  have hb : B ⊆ T := filter_subset _ _
  have hf : ∑ i ∈ B, freq n (prior i) ≤ n :=
    (sum_le_sum_of_subset hb).trans (freqBudget n p)
  have he : ∑ i ∈ B, exceptional S i ≤ ∑ i ∈ T, exceptional S i :=
    sum_le_sum_of_subset hb
  change B.card ≤ _
  apply Nat.le_of_mul_le_mul_left _ hs
  nlinarith only [hu,hf,hn,Nat.mul_le_mul_left S he,Nat.zero_le (S^2)]

def shifted (p i : ℕ) :=
  if prior i < 21*p/20 then 0 else prior i - 21*p/20 + 1

lemma price_shifted (p i : ℕ) (he : gap i = p) :
    20*shifted p i + 21*earned i ≤ 20*prior i + 3*loss i + 40 := by
  have hw : earned i ≤ gap i := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      change extra i ≤ a (i+2) - a (i+1)
      rw [step]
      unfold extra
      omega
  have hc : 10*earned i ≤ 9*prior i + loss i := by
    cases i <;> simp only [earned,prior,loss,dev] <;> omega
  unfold shifted
  split <;> omega

theorem shifted_square (n p S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    let T := (range n).filter fun i => gap i = p
    T.card^2 ≤ 2*(∑ i ∈ T, shifted p i) + T.card*(210*S) +
      2*(∑ i ∈ T, weight n S i) := by
  intro T
  let G := T.filter fun i => ¬ prior i < 21*p/20
  let B := T.filter fun i => prior i < 21*p/20
  have hg : B.card + G.card = T.card := card_filter_add_card_filter_not _
  have hinj : Set.InjOn (shifted p) ↑G := by
    intro i hi j hj he
    obtain ⟨hit,hri⟩ := mem_filter.mp hi
    obtain ⟨hjt,hrj⟩ := mem_filter.mp hj
    apply prior_inj n p hit hjt
    simp only [shifted,if_neg hri,if_neg hrj] at he
    omega
  have hp : ∀ x ∈ G.image (shifted p), 0 < x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    simp only [shifted,if_neg (mem_filter.mp hi).2]
    omega
  have hsq := square_card _ hp
  rw [card_image_of_injOn hinj,sum_image hinj] at hsq
  have hsub : ∑ i ∈ G, shifted p i ≤ ∑ i ∈ T, shifted p i :=
    sum_le_sum_of_subset (filter_subset _ _)
  have hw : ∑ i ∈ T, weight n S i = T.card * ∑ i ∈ T, exceptional S i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    unfold weight
    rw [(mem_filter.mp hi).2]
    rfl
  rw [hw]
  have hb : B.card ≤ 105*S + ∑ i ∈ T, exceptional S i := short_count n p S hs hn
  have he : T.card^2 ≤ G.card^2 + 2*T.card*B.card := by
    rw [← hg]
    nlinarith
  nlinarith only [he,hsq,hsub,Nat.mul_le_mul_left T.card hb]



lemma row_shifted (n p S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    10*(freq n p)^2 +
      (∑ i ∈ (range n).filter (fun i => gap i = p), 21*earned i) ≤
      ∑ i ∈ (range n).filter (fun i => gap i = p),
        (20*prior i + 3*loss i + 2140*S + 20*weight n S i) := by
  let T := (range n).filter fun i => gap i = p
  have hc := sum_le_sum (s := T) (fun i hi => price_shifted p i (mem_filter.mp hi).2)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, ← mul_sum, sum_const,smul_eq_mul] at hc
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← mul_sum,← mul_sum,
    ← mul_sum]
  have hh := shifted_square n p S hs hn
  change T.card^2 ≤ 2*(∑ i ∈ T, shifted p i) + T.card*(210*S) +
      2*(∑ i ∈ T, weight n S i) at hh
  change 10*T.card^2 + 21*(∑ i ∈ T, earned i) ≤
    20*(∑ i ∈ T, prior i) + 3*(∑ i ∈ T, loss i) + T.card*(2140*S) +
      20*(∑ i ∈ T, weight n S i)
  nlinarith only [hc,hh,Nat.mul_le_mul_left T.card (show 1 ≤ S from hs)]

theorem linear_flow (n S : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) :
    10*E n + 21*L n ≤ 20*a n + 3*D n + (n+1)*(2140*S) + 20*W n S := by
  have hm : ∀ i ∈ range (n+1), gap i ∈ (range (n+1)).image gap :=
    fun i hi => mem_image_of_mem gap hi
  have hh := sum_le_sum (s := (range (n+1)).image gap)
    (fun p _ => row_shifted (n+1) p S hs hn)
  rw [sum_add_distrib, ← mul_sum, ← E_sq, sum_fiberwise_of_maps_to hm,
    sum_fiberwise_of_maps_to hm, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_const, card_range,smul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at hh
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
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hc) _) hh

theorem linear_bound (n S : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) :
    L n ≤ 3*D n + 20*W n S + 2170*(n+1)*S := by
  have h := linear_flow n S hs hn
  unfold L at *
  have ha : a n ≤ a (n+1) := monoA.monotone (by omega)
  nlinarith only [ha,identity n,h,Nat.mul_le_mul_left (n+1) (show 1 ≤ S from hs)]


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


def jump (k i : ℕ) := gap (i+1) - k * prior i
def Z (n k : ℕ) := ∑ i ∈ range n, jump k i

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




-- A repeated input has increasing outputs. One can reuse the suffix
-- estimate at that input rather than charging another downward edge.
def stepCost (H K i : ℕ) := H * change2 (i+2) + 2*K*H*extra i
def pathCost (H K h i : ℕ) := ∑ j ∈ range h, stepCost H K (i+2*j)

lemma next_cost (H K h i : ℕ) :
    pathCost H K (h+1) i = stepCost H K i + pathCost H K h (i+2) := by
  unfold pathCost
  rw [sum_range_succ', add_comm]
  simp only [mul_zero,add_zero]
  apply congrArg (fun v => stepCost H K i + v)
  apply sum_congr rfl
  intro j _
  rw [show i+2*(j+1)=i+2+2*j by omega]

lemma edge_cost (H K N i : ℕ) (hf : H ≤ freq N (gap i)) :
    2*K*H*gap (i+1) ≤ 2*K*H*gap (i+3) + K^2*freq N (gap i) + stepCost H K i := by
  let d := delta (gap (i+1)) (gap (i+3))
  have hu : gap (i+1) ≤ gap (i+3) + d := by unfold d delta; omega
  have hq : 2*K*d ≤ K^2+d^2 := by
    rcases le_total K d with h|h
    · obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h
      rw [hx]
      nlinarith
    · obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h
      rw [hx]
      nlinarith
  change _ ≤ _ + _ + (H*d^2 + 2*K*H*extra i)
  nlinarith only [Nat.mul_le_mul_left (2*K*H) hu, Nat.mul_le_mul_left H hq,
    Nat.mul_le_mul_left (K^2) hf,Nat.zero_le (2*K*H*extra i)]


def budget (H K N h i : ℕ) (T : Finset ℕ) :=
  2*K*H*(chain h (i+1)+H+2) + K^2*(∑ p ∈ T, freq N p) + pathCost H K h i

lemma erase_rows (H K N h i : ℕ) (hi : i+2*h ≤ N) :
    ∃ T : Finset ℕ,
      2*K*H*gap (i+1) ≤ budget H K N h i T ∧
      ∀ p ∈ T, ∃ j, i ≤ j ∧ j < N ∧ gap j = p ∧
        2*K*H*gap (j+1) ≤ budget H K N h i T := by
  induction h generalizing i with
  | zero =>
    refine ⟨∅, ?_, by simp⟩
    unfold budget
    rw [chain]
    exact le_trans (Nat.mul_le_mul_left _ (show gap (i+1) ≤ gap (i+1)+H+2 by omega)) (by omega)
  | succ h ih =>
    by_cases ht : gap (i+1) ≤ chain h (i+2+1)
    · refine ⟨∅, ?_, by simp⟩
      unfold budget
      rw [chain,show i+1+2=i+2+1 by omega,min_eq_left ht]
      exact le_trans (Nat.mul_le_mul_left _ (show gap (i+1) ≤ gap (i+1)+H+2 by omega)) (by omega)
    have eq : chain (h+1) (i+1) = chain h (i+2+1) := by
      rw [chain,show i+1+2=i+2+1 by omega,min_eq_right (by omega)]
    by_cases hf : freq N (gap i) < H
    · refine ⟨∅, ?_, by simp⟩
      have hh : freq i (gap i) ≤ freq N (gap i) := by
        apply card_le_card
        exact filter_subset_filter _ (range_mono (by omega))
      have he : gap (i+1) ≤ chain (h+1) (i+1)+H+2+extra i := by
        rw [response_eq]
        omega
      unfold budget
      rw [next_cost, stepCost]
      have hu := Nat.mul_le_mul_left (2*K*H) he
      rw [Nat.mul_add] at hu
      omega
    obtain ⟨T,hc,hw⟩ := ih (i+2) (by omega)
    have grow : budget H K N h (i+2) T + stepCost H K i = budget H K N (h+1) i T := by
      unfold budget
      rw [eq,next_cost]
      omega
    by_cases hm : gap i ∈ T
    · obtain ⟨j,hj,_,he,hu⟩ := hw (gap i) hm
      have hs := Nat.mul_le_mul_left (2*K*H) (row i j (by omega) he.symm).le
      refine ⟨T, by omega, ?_⟩
      intro p hp
      obtain ⟨l,hl,hl',he',hz⟩ := hw p hp
      exact ⟨l,by omega,hl',he',by omega⟩
    have inc : budget H K N (h+1) i (insert (gap i) T) =
        budget H K N (h+1) i T + K^2*freq N (gap i) := by
      unfold budget
      rw [sum_insert hm,Nat.mul_add (K^2)]
      omega
    have eg := edge_cost H K N i (by omega)
    change 2*K*H*gap (i+3) ≤ budget H K N h (i+2) T at hc
    have main : 2*K*H*gap (i+1) ≤ budget H K N (h+1) i (insert (gap i) T) := by omega
    refine ⟨insert (gap i) T, main, ?_⟩
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨i,le_rfl,by omega,rfl,main⟩
    obtain ⟨l,hl,hl',he',hz⟩ := hw p hp
    exact ⟨l,by omega,hl',he',by omega⟩


theorem descent (H K N h i : ℕ) (hi : i+2*h ≤ N) :
    2*K*H*gap (i+1) ≤ 2*K*H*(chain h (i+1)+H+2) + K^2*N + pathCost H K h i := by
  obtain ⟨T,hu,hw⟩ := erase_rows H K N h i hi
  have sub : T ⊆ (range N).image gap := by
    intro p hp
    obtain ⟨j,_,hj,he,_⟩ := hw p hp
    exact mem_image.mpr ⟨j,mem_range.mpr hj,he⟩
  have hf : ∑ p ∈ (range N).image gap, freq N p = N := by
    have hm : Set.MapsTo gap ↑(range N) ↑((range N).image gap) :=
      fun i hi => mem_image_of_mem gap hi
    simpa [freq] using (card_eq_sum_card_fiberwise hm).symm
  have ht : ∑ p ∈ T, freq N p ≤ N := (sum_le_sum_of_subset sub).trans hf.le
  exact hu.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (K^2) ht) _) _)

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

def V (N : ℕ) := ∑ i ∈ range N, change2 i

lemma paths (H K N h n : ℕ) (hn : n+2*h ≤ N) :
    ∑ i ∈ range n, pathCost H K h i ≤ h*(H*V N + 2*K*H*L N) := by
  unfold pathCost
  rw [sum_comm]
  have hh : ∀ j ∈ range h, (∑ i ∈ range n, stepCost H K (i+2*j)) ≤
      H*V N + 2*K*H*L N := by
    intro j hj
    have := mem_range.mp hj
    unfold stepCost
    simp only [Nat.add_assoc]
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_left H (offset_sum change2 n (2*j+2) N (by omega)))
      (Nat.mul_le_mul_left (2*K*H) (offset_sum extra n (2*j) N (by omega)))
  simpa only [sum_const,card_range,smul_eq_mul] using sum_le_sum hh


theorem long_chains (H K N h n : ℕ) (hn : n+2*h ≤ N) :
    2*K*H*a (n+1) ≤
      2*K*H*(mass h (n+1) + 1 + n*(H+2)) +
      n*(K^2*N) + h*(H*V N + 2*K*H*L N) := by
  have hp : ∀ i ∈ range n, 2*K*H*gap (i+1) ≤
      2*K*H*(chain h (i+1)+H+2) + K^2*N + pathCost H K h i := by
    intro i hi
    have := mem_range.mp hi
    exact descent H K N h i (by omega)
  have hu := sum_le_sum hp
  simp only [sum_add_distrib,← mul_sum, sum_const,card_range,smul_eq_mul] at hu
  rw [← total_gap,sum_range_succ',show gap 0 = 1 from rfl]
  unfold mass
  rw [sum_range_succ']
  nlinarith only [hu,paths H K N h n hn,Nat.zero_le (2*K*H*chain h 0)]

theorem clean_long (H K N h n S b : ℕ) (hn : n+2*h ≤ N) (hs : n+1 ≤ S^2) :
    2*K*H*a (n+1) ≤
      2*K*H*(cleanMass h b (n+1) +
        b*(2*h*((n+1)*(1+S)+2*L (n+1)+2*h*(n+1+2*h))) + 1 + n*(H+2)) +
      n*(K^2*N) + h*(H*V N + 2*K*H*L N) := by
  have ht : ∀ i ∈ range (n+1), chain h i ≤ clean h b i + b*tax (2*h) i := by
    intro i _
    unfold clean
    omega
  have hh := sum_le_sum ht
  rw [sum_add_distrib,← mul_sum] at hh
  have hu := Nat.mul_le_mul_left b (tax_bound (2*h) (n+1) S hs)
  have he := long_chains H K N h n hn
  unfold mass at he
  unfold cleanMass
  nlinarith only [he,Nat.mul_le_mul_left (2*K*H) hh,Nat.mul_le_mul_left (2*K*H) hu]


-- A sandwich is a peak x with both neighbors equal to p.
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

theorem missed (n p D : ℕ) (B : Finset ℕ)
    (hf : ∀ u, u ≠ p → freq n u ≤ D)
    (hm : ∀ x ∈ B, 2*D+2 ≤ x ∧ x ∈ incomingSet n p ∧ ¬ sandwich p x) :
    B.card * D ≤ L n := by
  let A := (range n).filter fun i => D ≤ extra i
  have sub : B ⊆ A.image (fun i => gap (i+1)) := by
    intro x hx
    obtain ⟨hl,hr,hs⟩ := hm x hx
    obtain ⟨j,hj,he⟩ := mem_image.mp hr
    obtain ⟨hi,hp⟩ := mem_filter.mp hj
    have lt := mem_range.mp hi
    cases j with
    | zero => change 0 = x at he; omega
    | succ j =>
      change gap j = x at he
      cases j with
      | zero => rw [show gap 0 = 1 from rfl] at he; omega
      | succ i =>
        have hne : gap i ≠ p := fun h => hs ⟨i,h,he,hp⟩
        have hq : freq i (gap i) ≤ freq n (gap i) := by
          apply card_le_card
          exact filter_subset_filter _ (range_mono (by omega))
        have hu := hf _ hne
        have hv := response_eq i
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,he⟩
  have ha := (card_le_card sub).trans card_image_le
  have hu : ∑ _i ∈ A, D ≤ ∑ i ∈ A, extra i :=
    sum_le_sum (fun _ hi => (mem_filter.mp hi).2)
  rw [sum_const,smul_eq_mul] at hu
  exact (Nat.mul_le_mul_right D ha).trans (hu.trans (sum_le_sum_of_subset (filter_subset _ _)))

#print axioms linear_bound
#print axioms variation
#print axioms descent
#print axioms long_chains
#print axioms clean_long
#print axioms forced_lengths
#print axioms holes
#print axioms missed
end OMA.S_oeis_a399492
