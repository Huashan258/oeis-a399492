import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-
One-sided overflow and aggregate mass for OEIS A399492. The final hypothesis is OPEN.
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

def credit (p r : ℕ) :=
  let b := 10*p/9
  if b ≤ r then (r-b) + (r-b)/99 + 1 else 100*(b-r)

lemma credit_inj (p : ℕ) : Function.Injective (credit p) := by
  intro r s h
  simp only [credit] at h
  split at h <;> split at h <;> omega

lemma credit_cost (n i : ℕ) (hi : i < n) :
    891 * credit (gap i) (prior i) + 1000 * earned i ≤
      900 * prior i + 10000 * toll n i := by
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
  simp only [credit]
  split <;> omega

lemma group_flow (n p S : ℕ) (hs : 0 < S) (hn : n ≤ S^2) :
    891 * (freq n p)^2 +
      (∑ i ∈ (range n).filter (fun i => gap i = p), 2000 * earned i) ≤
      ∑ i ∈ (range n).filter (fun i => gap i = p),
        (1800 * prior i + 20000 * loss i + 400000*S) := by
  let T := (range n).filter fun i => gap i = p
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_const]
  change 891 * T.card^2 + 2000 * (∑ i ∈ T, earned i) ≤
      1800 * (∑ i ∈ T, prior i) + 20000 * (∑ i ∈ T, loss i) + T.card*(400000*S)
  by_cases h : T.card ≤ S
  · have he : ∀ i ∈ T, 10 * earned i ≤ 9 * prior i + loss i := by
      intro i _
      cases i <;> simp only [earned, prior, loss, dev] <;> omega
    have hh := sum_le_sum he
    rw [← mul_sum, sum_add_distrib, ← mul_sum] at hh
    nlinarith only [hh, Nat.mul_le_mul_left T.card h, Nat.zero_le (T.card*S),
      Nat.zero_le (∑ i ∈ T, loss i)]
  let F := fun i => credit p (prior i)
  have hinj : Set.InjOn F ↑T :=
    fun i hi j hj he => prior_inj n p hi hj (credit_inj p he)
  have hpos : ∀ z ∈ T.image F, 0 < z := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    simp only [F, credit]
    split <;> omega
  have hsq := square_card _ hpos
  rw [card_image_of_injOn hinj, sum_image hinj] at hsq
  have hc : ∀ i ∈ T, 891 * F i + 1000 * earned i ≤ 900 * prior i + 10000 * toll n i := by
    intro i hi
    obtain ⟨hl,he⟩ := mem_filter.mp hi
    unfold F
    rw [← he]
    exact credit_cost n i (mem_range.mp hl)
  have hu := sum_le_sum hc
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at hu
  have htoll : (∑ i ∈ T, toll n i) = ∑ i ∈ T, (loss i + 10 * freq n (prior i) + 10) := rfl
  rw [htoll, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const] at hu
  have hb : ∑ i ∈ T, freq n (prior i) ≤ n := freqBudget n p
  have hx : n ≤ T.card*S := hn.trans (by nlinarith)
  have hm : T.card • (10 : ℕ) = T.card * 10 := rfl
  rw [hm] at hu
  nlinarith only [hx, hb, hsq, hu, Nat.mul_le_mul_left T.card (show 1 ≤ S from hs)]


def L (n : ℕ) := ∑ i ∈ range n, extra i

theorem flow_bound (n S : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) :
    891 * E n + 2000 * L n ≤
      1800 * a n + 20000 * D n + (n+1)*(400000*S) := by
  have hm : ∀ i ∈ range (n+1), gap i ∈ (range (n+1)).image gap :=
    fun i hi => mem_image_of_mem gap hi
  have hh := sum_le_sum (s := (range (n+1)).image gap)
    (fun p _ => group_flow (n+1) p S hs hn)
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
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 891 hc) _) hh

theorem one_sided (n S : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) :
    218 * L n ≤ 18 * a n + 20000 * D n + (n+1)*(400000*S) + 2673*n + 1782 := by
  have h := flow_bound n S hs hn
  unfold L at *
  have ha : a n ≤ a (n+1) := monoA.monotone (by omega)
  linarith [identity n]

def FlowTest : Prop := ∃ K : ℕ, ∀ n : ℕ,
  D n ≤ K*n*(n.sqrt+1) ∧ a n ≤ 10*L n + K*n*(n.sqrt+1)

lemma mass_bound (K n S : ℕ) (hs : 0 < S) (hn : n+1 ≤ S^2) (h : 1 ≤ n)
    (ht : D n ≤ K*n*S ∧ a n ≤ 10*L n + K*n*S) :
    a n ≤ (6000*K + 220000) * n * S := by
  have he := one_sided n S hs hn
  nlinarith only [he, ht.1, ht.2, h, Nat.mul_le_mul_right S h,
    Nat.mul_le_mul_left n (show 1 ≤ S from hs), Nat.zero_le (K*n*S)]

open Filter
open scoped Asymptotics



theorem flow_reduction (test : FlowTest) :
    (fun n : ℕ => (a n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  apply Asymptotics.isBigO_iff.mpr
  obtain ⟨K,hK⟩ := test
  refine ⟨2 * (6000 * (K : ℝ) + 220000), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hs : n+1 ≤ (n.sqrt+1)^2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt n
  have hc := mass_bound K n (n.sqrt+1) (by omega) hs hn (hK n)
  have hc' : (a n : ℝ) ≤ (6000 * (K : ℝ) + 220000) * (n : ℝ) * ((n.sqrt : ℝ) + 1) := by exact_mod_cast hc
  have hr : (n.sqrt : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have hq : (n.sqrt : ℝ) + 1 ≤ 2 * Real.sqrt n := by
    linarith [Real.one_le_sqrt.mpr h]
  have he : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp,
      Real.rpow_one, Real.sqrt_eq_rpow]
  change ‖(a n : ℝ)‖ ≤ 2 * (6000 * (K : ℝ) + 220000) * ‖(n : ℝ) ^ (3 / 2 : ℝ)‖
  rw [he, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hm := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (6000*(K : ℝ)+220000)*(n : ℝ))
  nlinarith only [hc', hm]



#print axioms one_sided
#print axioms flow_reduction
end OMA.S_oeis_a399492

