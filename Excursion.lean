import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sigma

/-
Moving to sublinear height bands for OEIS A399492. Finite estimates, not a proof of the conjecture.
The sequence definition below is from lefttosolve2/open-math-agents,
statements/oeis-a399492.lean (credit @gblacher2).
The adjacent sum counting argument is related to the work of @Mikurox,
Left to Solve notes #3237079 and #3240401.
Extends the sequence setup of Stream.lean (ee7cb83). Author account: Huashan258. Developed with Codex.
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



def height (i : ℕ) := gap (i+1)
def dest (i : ℕ) := gap (i+2)
def events (n x : ℕ) := (range n).filter fun i => height i = x
def src (n x : ℕ) := (events n x).image gap
def dst (n x : ℕ) := (events n x).image dest
def full (n : ℕ) (S : Finset ℕ) (x : ℕ) := src n x = S ∧ dst n x = S

lemma src_mem {n x p : ℕ} :
    p ∈ src n x ↔ ∃ j, j < n ∧ height j = x ∧ gap j = p := by
  simp only [src,events,mem_image,mem_filter,mem_range,and_assoc]

lemma src_size (n x : ℕ) : (src n x).card = (events n x).card := by
  apply card_image_of_injOn
  intro i hi j hj e
  exact adjacent_unique (Prod.ext e ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))

lemma dest_order {i j : ℕ} (h : height i = height j) :
    dest i < dest j ↔ i < j := by
  constructor
  · intro e
    by_contra bad
    rcases lt_or_eq_of_le (le_of_not_gt bad) with lt|eq
    · exact (not_lt_of_ge (show dest j ≤ dest i from
        (row (j+1) (i+1) (by omega) h.symm).le)) e
    · subst j; omega
  · intro e
    exact row (i+1) (j+1) (by omega) h

lemma dst_size (n x : ℕ) : (dst n x).card = (events n x).card := by
  apply card_image_of_injOn
  intro i hi j hj e
  have t := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have := dest_order t
  have := dest_order t.symm
  omega

lemma rank_eq {n i : ℕ} {S : Finset ℕ} (hn : i < n)
    (h : full n S (height i)) :
    (src i (height i)).card = (S.filter fun q => q < dest i).card := by
  rw [src_size,← dst_size,← h.2]
  congr 1
  ext q
  simp only [dst,events,mem_filter,mem_image,mem_range]
  constructor
  · rintro ⟨j,⟨a,b⟩,rfl⟩
    exact ⟨⟨j,⟨by omega,b⟩,rfl⟩,(dest_order b).mpr a⟩
  · rintro ⟨⟨j,⟨_,b⟩,rfl⟩,t⟩
    exact ⟨j,⟨(dest_order b).mp t,b⟩,rfl⟩

lemma before_of_lower {i j : ℕ} (h : gap i = gap j)
    (t : height i < height j) : i < j := by
  by_contra bad
  rcases lt_or_eq_of_le (le_of_not_gt bad) with lt|eq
  · exact t.not_ge (row j i lt h.symm).le
  · subst j; omega

lemma new_src (i : ℕ) :
    (src (i+1) (height i)).card = (src i (height i)).card + 1 := by
  rw [src_size,src_size]
  unfold events
  rw [range_add_one,filter_insert,if_pos rfl,card_insert_of_notMem (by simp)]

lemma rank_collision {n i j : ℕ} {S : Finset ℕ} (hi : i < j) (hj : j < n)
    (fi : full n S (height i)) (fj : full n S (height j))
    (e : dest i = dest j) :
    height i < height j ∧ ∃ u v, i ≤ u ∧ u < v ∧ v ≤ j ∧
      height u = height i ∧ height v = height j ∧ gap u = gap v := by
  have eq : (src i (height i)).card = (src j (height j)).card := by
    rw [rank_eq (hi.trans hj) fi,rank_eq hj fj,e]
  have lt : height i < height j := by
    rcases lt_trichotomy (height i) (height j) with l|l|l
    · exact l
    · exact False.elim ((dest_order l).mpr hi |>.ne <| e)
    have sub : src (i+1) (height i) ⊆ src j (height j) := by
      intro p hp
      obtain ⟨u,hu,a,b⟩ := src_mem.mp hp
      have m : p ∈ src n (height j) := by
        rw [fj.1,← fi.1]
        exact src_mem.mpr ⟨u,by omega,a,b⟩
      obtain ⟨v,_,c,d⟩ := src_mem.mp m
      have := before_of_lower (d.trans b.symm) (by rw [c,a]; exact l)
      exact src_mem.mpr ⟨v,by omega,c,d⟩
    have := card_le_card sub
    have := new_src i
    omega
  refine ⟨lt,?_⟩
  by_contra bad
  have sub : src (j+1) (height j) ⊆ src i (height i) := by
    intro p hp
    obtain ⟨v,hv,a,b⟩ := src_mem.mp hp
    have m : p ∈ src n (height i) := by
      rw [fi.1,← fj.1]
      exact src_mem.mpr ⟨v,by omega,a,b⟩
    obtain ⟨u,_,c,d⟩ := src_mem.mp m
    have t := before_of_lower (d.trans b.symm) (by rw [c,a]; exact lt)
    have u0 : u < i := by
      by_contra h
      exact bad ⟨u,v,by omega,t,by omega,c,a,d.trans b.symm⟩
    exact src_mem.mpr ⟨u,u0,c,d⟩
  have := card_le_card sub
  have := new_src j
  omega


def loc (a k : ℕ) := a + 2*k
def low (a k : ℕ) := gap (loc a k)
def peak (a k : ℕ) := height (loc a k)
lemma nextLow (a k : ℕ) : low a (k+1) = dest (loc a k) := by
  unfold low loc dest
  rw [show a+2*(k+1)=a+2*k+2 by omega]

structure Run (n a T D : ℕ) (S : Finset ℕ) : Prop where
  small : ∀ k ≤ T, low a k ≤ D
  high : ∀ k < T, D < peak a k
  limit : ∀ k < T, loc a k < n
  complete : ∀ k < T, full n S (peak a k)

def distinct (a l d : ℕ) := ∀ u v, l ≤ u → u < v → v < l+d → low a u ≠ low a v

section Runs
variable {n a T D : ℕ} {S : Finset ℕ}

lemma toSlot (h : Run n a T D S) {s i j : ℕ}
    (lo : loc a i ≤ s) (hi : s ≤ loc a j) (hj : j < T) (ht : D < height s) :
    ∃ t, i ≤ t ∧ t ≤ j ∧ loc a t = s := by
  unfold loc at lo hi
  let k := (s-a)/2
  by_cases e : a+2*k = s
  · exact ⟨k,by unfold k; omega,by unfold k; omega,e⟩
  have t : s+1 = loc a (k+1) := by unfold loc k; omega
  have w := h.small (k+1) (by unfold k; omega)
  unfold height at ht
  rw [t] at ht
  exact False.elim (ht.not_ge w)

lemma slide (h : Run n a T D S) {l d : ℕ} (hd : l+d ≤ T)
    (f : distinct a l d) : distinct a (l+1) d := by
  rintro (_|i) (_|j) hi ij hj he
  all_goals try omega
  rw [nextLow,nextLow] at he
  have ji : loc a i < loc a j := by unfold loc; omega
  obtain ⟨_,u,v,u0,uv,v0,ue,ve,ee⟩ :=
    rank_collision ji (h.limit j (by omega)) (h.complete i (by omega))
      (h.complete j (by omega)) he
  obtain ⟨r,ri,_,re⟩ := toSlot h u0 (uv.le.trans v0) (by omega)
    (by rw [ue]; exact h.high _ (by omega))
  obtain ⟨s,_,sj,se⟩ := toSlot h (u0.trans uv.le) v0 (by omega)
    (by rw [ve]; exact h.high _ (by omega))
  have rs : r < s := by unfold loc at re se; omega
  exact f r s (by omega) rs (by omega) (by unfold low; rw [re,se,ee])

lemma propagate (h : Run n a T D S) {l d : ℕ} (f : distinct a l d)
    (j : ℕ) (hj : l ≤ j) (he : j+d ≤ T+1) : distinct a j d := by
  induction j, hj using Nat.le_induction with
  | base => exact f
  | succ j _ ih => exact slide h (by omega) (ih (by omega))

lemma low_mem (h : Run n a T D S) {j : ℕ} (hj : j < T) : low a j ∈ S := by
  rw [← (h.complete j hj).1]
  exact src_mem.mpr ⟨loc a j,h.limit j hj,rfl,rfl⟩

lemma length_bound (h : Run n a T D S) {l d : ℕ}
    (hd : l+d ≤ T) (f : distinct a l d) : d ≤ S.card := by
  have q : (Ico l (l+d)).card ≤ S.card := by
    apply card_le_card_of_injOn (low a)
    · intro j hj
      exact low_mem h (lt_of_lt_of_le (mem_Ico.mp hj).2 hd)
    intro i hi j hj e
    obtain ⟨u,v⟩ := mem_Ico.mp hi
    obtain ⟨x,y⟩ := mem_Ico.mp hj
    rcases lt_trichotomy i j with t|t|t
    · exact False.elim (f i j u t y e)
    · exact t
    · exact False.elim (f j i x t v e.symm)
  simpa using q

lemma closeCycle (h : Run n a T D S) {l d : ℕ} (hd : l+d ≤ T)
    (f : distinct a l d) (bad : ¬ distinct a l (d+1)) :
    low a l = low a (l+d) := by
  unfold distinct at bad
  push Not at bad
  obtain ⟨i,j,u,v,w,e⟩ := bad
  have b : j = l+d := by
    by_contra neq
    exact f i j u v (by omega) e
  have c : i = l := by
    by_contra neq
    exact slide h hd f i j (by omega) v (by omega) e
  rw [c,b] at e
  exact e


lemma wider (h : Run n a T D S) {u v : ℕ} (hu : u < v) (hv : v ≤ T)
    (e : low a u = low a v) (ne : ∀ t, u < t → t < v → low a t ≠ low a u) :
    peak a v = peak a u + 1 := by
  let x := low a u
  let i := loc a u
  let j := loc a v
  have ij : i < j := by unfold i j loc; omega
  have xp : x ≤ D := h.small u (by omega)
  have high : ∀ k, i < k → k < j → gap k ≤ x →
      x < gap (k-1) ∧ gap k ≠ x := by
    intro k l r b
    unfold i at l; unfold j at r; unfold loc at l r
    let t := (k-a)/2
    have kl : loc a t = k := by
      by_contra bad
      unfold loc at bad
      have w : k = loc a t+1 := by unfold loc; unfold t at *; omega
      have s := h.high t (by unfold t; omega)
      change D < gap (loc a t+1) at s
      rw [← w] at s
      omega
    have t1 : u < t := by unfold loc at kl; omega
    have t2 : t < v := by unfold loc at kl; omega
    have s := h.high (t-1) (by omega)
    change D < gap (loc a (t-1)+1) at s
    rw [show loc a (t-1)+1 = k-1 by unfold loc at *; omega] at s
    exact ⟨by omega,by rw [← kl]; exact ne t t1 t2⟩
  have eq : hits (j+1) x = insert (j,j+1) (hits (i+1) x) := by
    ext z
    obtain ⟨s,t⟩ := z
    simp only [hits,mem_filter,mem_product,mem_range,mem_insert,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨b1,b2⟩,st,d⟩
      by_cases ht : t ≤ i+1
      · right; omega
      have as0 := monoA st
      have w : OMA.S_oeis_a399492.a t = OMA.S_oeis_a399492.a s+x := by omega
      by_cases ht2 : t = j+1
      · have a1 : OMA.S_oeis_a399492.a j < OMA.S_oeis_a399492.a (j+1) := monoA (by omega)
        have a2 : OMA.S_oeis_a399492.a (j+1)-OMA.S_oeis_a399492.a j = x := e.symm
        subst t
        exact Or.inl ⟨monoA.injective (by omega),rfl⟩
      let k := t-1
      have kt : t = k+1 := by unfold k; omega
      have c := monoA.monotone (show s ≤ k by omega)
      rw [kt] at d
      obtain ⟨p,q⟩ := high k (by omega) (by omega) (by unfold gap; omega)
      by_cases sk : s = k
      · subst s; exact False.elim (q d)
      have c1 := monoA.monotone (show s ≤ k-1 by omega)
      have c2 : OMA.S_oeis_a399492.a k < OMA.S_oeis_a399492.a (k+1) := monoA (by omega)
      unfold gap at p
      rw [show k-1+1=k by omega] at p
      omega
    · rintro (⟨rfl,rfl⟩|h0)
      · exact ⟨⟨by omega,by omega⟩,by omega,e.symm⟩
      · omega
  have hn : (j,j+1) ∉ hits (i+1) x := by simp [hits]; omega
  have b := step i
  have c := step j
  rw [show gap i = x from rfl] at b
  rw [show gap j = x from e.symm,eq,card_insert_of_notMem hn] at c
  change OMA.S_oeis_a399492.a (j+2) - OMA.S_oeis_a399492.a (j+1) = OMA.S_oeis_a399492.a (i+2) - OMA.S_oeis_a399492.a (i+1) + 1
  omega

def translates (a l d H : ℕ) :=
  distinct a l d ∧ ∀ j, l ≤ j → j < l+H →
     low a (j+d) = low a j ∧ peak a (j+d) = peak a j + 1

lemma block (h : Run n a T D S) (l d H : ℕ) (pos : 0 < d)
    (end0 : l+H+d ≤ T) (f : distinct a l d)
    (b : ∀ j, l ≤ j → j < l+H → ¬ distinct a j (d+1)) :
    translates a l d H := by
  refine ⟨f,?_⟩
  intro j u v
  have y := propagate h f j u (by omega)
  have e := closeCycle h (by omega : j+d ≤ T) y (b j u v)
  refine ⟨e.symm,wider h (by omega) (by omega) e ?_⟩
  intro t t0 t1
  exact (y j t le_rfl t0 t1).symm

theorem periodic (h : Run n a T D S) (H : ℕ) (_hp : 0 < H) (hs : 0 < S.card)
    (ht : S.card*(H+1) ≤ T) :
    ∃ l d, 1 ≤ d ∧ d ≤ S.card ∧ l+H+d ≤ T ∧ translates a l d H := by
  by_contra bad
  have aux : ∀ k, k ≤ S.card → ∃ l, l ≤ k*H ∧ distinct a l (k+1) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0,by simp,by unfold distinct; intros; omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨l,e,f⟩ := ih (by omega)
      have b : l+H+(k+1) ≤ T := by
        have := Nat.mul_le_mul_right (H+1) hk
        rw [Nat.succ_mul,mul_add k H 1] at this
        omega
      by_cases g : ∃ j, l ≤ j ∧ j < l+H ∧ distinct a j (k+1+1)
      · obtain ⟨j,u,v,w⟩ := g
        exact ⟨j,by rw [Nat.succ_mul]; omega,w⟩
      exact False.elim (bad ⟨l,k+1,by omega,hk,b,block h l (k+1) H (by omega) b f
        (fun j u v e => g ⟨j,u,v,e⟩)⟩)
  obtain ⟨l,t,f⟩ := aux S.card le_rfl
  rw [mul_add,mul_one] at ht
  by_cases e : l+S.card+1 ≤ T
  · have := length_bound h (by omega : l+(S.card+1) ≤ T) f
    omega
  have h1 : ∀ k, k < T → low a (k+1) ∈ S := by
    intro k hk
    rw [nextLow,← (h.complete k hk).2]
    exact mem_image.mpr ⟨loc a k,mem_filter.mpr ⟨mem_range.mpr (h.limit k hk),rfl⟩,rfl⟩
  have b : (Ico l (l+(S.card+1))).card ≤ S.card := by
    apply card_le_card_of_injOn (low a)
    · intro j hj
      have := mem_Ico.mp hj
      by_cases u : j < T
      · exact low_mem h u
      rw [show j = (j-1)+1 by omega]
      exact h1 _ (by omega)
    intro i hi j hj eq
    obtain ⟨u,v⟩ := mem_Ico.mp hi
    obtain ⟨x,y⟩ := mem_Ico.mp hj
    rcases lt_trichotomy i j with q|q|q
    · exact False.elim (f i j u q y eq)
    · exact q
    · exact False.elim (f j i x q v eq.symm)
  rw [Nat.card_Ico] at b
  omega

end Runs
/- Frequency and slack accounting from ReturnBand.lean. -/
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




lemma arrived {n p x : ℕ} (h : x ∈ incomingSet n p) (hx : 0 < x) :
    ∃ i, i+1 < n ∧ gap i = x ∧ gap (i+1) = p := by
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  obtain ⟨g,t⟩ := mem_filter.mp hi
  cases i with
  | zero => simp [prior] at e; omega
  | succ k => exact ⟨k,mem_range.mp g,e,t⟩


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



def rows (n : ℕ) := (range n).image gap
def costly (n t : ℕ) := (range n).filter fun i => t ≤ extra i
def vacancy (n t p : ℕ) := range (freq n p - t) \ incomingSet n p
def exceptional (n t : ℕ) :=
  (costly n t).image height ∪ (rows n).biUnion (vacancy n t)

lemma vacancy_price (n t p : ℕ) :
    2*t*(vacancy n t p).card ≤ slack n p := by
  by_cases e : t < freq n p
  · have g := holes_square n p (freq n p-t-1) (vacancy n t p) (by
      intro x hx
      obtain ⟨a,b⟩ := mem_sdiff.mp hx
      exact ⟨Nat.le_sub_one_of_lt (mem_range.mp a),b⟩)
    have h : freq n p-t-1+1+t = freq n p := by omega
    linarith only [g,congrArg (fun z => (vacancy n t p).card*z) h,
      Nat.zero_le ((vacancy n t p).card^2)]
  · simp [vacancy,Nat.sub_eq_zero_of_le (le_of_not_gt e)]

theorem exceptional_bound (n t : ℕ) :
    2*t*(exceptional n t).card ≤ 4*L n+5*n+2 := by
  have a : t*(costly n t).card ≤ L n := by
    have h : (∑ _ ∈ costly n t, t) ≤ ∑ i ∈ costly n t, extra i :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2
    rw [sum_const,smul_eq_mul,mul_comm] at h
    exact h.trans (sum_le_sum_of_subset (filter_subset _ _))
  have b := (sum_le_sum (s := rows n) fun p _ => vacancy_price n t p).trans (slack_pool n (rows n))
  rw [← mul_sum] at b
  have h : (exceptional n t).card ≤
      (costly n t).card + ∑ p ∈ rows n, (vacancy n t p).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_biUnion_le)
  linarith only [a,b,Nat.mul_le_mul_left (2*t) h]

def separates (n t x : ℕ) (S : Finset ℕ) :=
  (∀ p ∈ S, p ∈ rows n ∧ x+t < freq n p) ∧
  (∀ p ∈ rows n, p ∉ S → freq n p+t+2 ≤ x)

theorem saturated {n t x : ℕ} {S : Finset ℕ}
    (hx : 1 < x) (good : x ∉ exceptional n t) (hs : separates n t x S) :
    full n S x := by
  have u : src n x ⊆ S := by
    intro p hp
    obtain ⟨i,hi,e,g⟩ := src_mem.mp hp
    have b : extra i < t := by
      by_contra bad
      exact good (mem_union_left _ (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,by omega⟩,e⟩))
    have a := freq_mono i n p hi.le
    unfold height at e
    rw [response_eq,g] at e
    by_contra bad
    have := hs.2 p (mem_image.mpr ⟨i,mem_range.mpr hi,g⟩) bad
    omega
  have v : S ⊆ dst n x := by
    intro p hp
    obtain ⟨m,f⟩ := hs.1 p hp
    have k : x ∈ incomingSet n p := by
      by_contra bad
      exact good (mem_union_right _ (mem_biUnion.mpr
        ⟨p,m,mem_sdiff.mpr ⟨mem_range.mpr (by omega),bad⟩⟩))
    obtain ⟨i,hi,a,b⟩ := arrived k (by omega)
    cases i with
    | zero => have : gap 0 = 1 := rfl; omega
    | succ j => exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩,b⟩
  have eq : (src n x).card = (dst n x).card := (src_size n x).trans (dst_size n x).symm
  exact ⟨eq_of_subset_of_card_le u ((card_le_card v).trans eq.ge),
    (eq_of_subset_of_card_le v (eq.ge.trans (card_le_card u))).symm⟩


section Count

def follows (a l m H : ℕ) : Prop :=
  ∃ d, 1 ≤ d ∧ d ≤ m ∧ translates a l d H

open Classical

noncomputable def failed (a T m H : ℕ) :=
  (range (T-(H+m))).filter fun l => ¬ follows a l m H

noncomputable def advances (a T m H d : ℕ) :=
  (range (T-(H+m))).filter fun l => ¬ distinct a l (d+1) ∧ distinct a (l+H) (d+1)

variable {n a T D : ℕ} {S : Finset ℕ}

lemma progress (h : Run n a T D S) (H : ℕ) :
    failed a T S.card H ⊆ (Icc 1 S.card).biUnion (advances a T S.card H) := by
  intro l hl
  obtain ⟨ht,bad⟩ := mem_filter.mp hl
  have u := mem_range.mp ht
  let A := (Icc 1 (S.card+1)).filter fun d => distinct a l d
  have t : 1 ∈ A := mem_filter.mpr ⟨mem_Icc.mpr (by omega),by unfold distinct; intros; omega⟩
  have ne : A.Nonempty := ⟨_,t⟩
  let d := A.max' ne
  have b : d ∈ A := max'_mem _ ne
  obtain ⟨m,f⟩ := mem_filter.mp b
  obtain ⟨dp,dm⟩ := mem_Icc.mp m
  have e : d ≤ S.card := length_bound h (by omega) f
  have z : ¬ distinct a l (d+1) := by
    intro x
    have g : d+1 ∈ A := mem_filter.mpr ⟨mem_Icc.mpr (by omega),x⟩
    have : d+1 ≤ d := le_max' A _ g
    omega
  apply mem_biUnion.mpr
  refine ⟨d,mem_Icc.mpr ⟨dp,e⟩,mem_filter.mpr ⟨ht,z,?_⟩⟩
  by_contra q
  apply bad
  refine ⟨d,dp,e,block h l d H dp (by omega) f ?_⟩
  intro j _ hj g
  exact q (propagate h g _ hj.le (by omega))

lemma advance_bound (h : Run n a T D S) (H d : ℕ) (hd : d ≤ S.card) :
    (advances a T S.card H d).card ≤ H := by
  let A := advances a T S.card H d
  by_cases e : A.Nonempty
  · let l := A.min' e
    have hl : l ∈ A := min'_mem _ e
    have sub : A ⊆ Ico l (l+H) := by
      intro i hi
      apply mem_Ico.mpr
      refine ⟨min'_le _ _ hi,?_⟩
      by_contra b
      have t := mem_range.mp (mem_filter.mp hi).1
      exact (mem_filter.mp hi).2.1
        (propagate h (mem_filter.mp hl).2.2 i (by omega) (by omega))
    have t := card_le_card sub
    simpa [A] using t
  · change A.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp e]

theorem few_failed (h : Run n a T D S) (H : ℕ) :
    (failed a T S.card H).card ≤ S.card*H := by
  have e := (card_le_card (progress h H)).trans card_biUnion_le
  have b := sum_le_sum (s := Icc 1 S.card) fun d hd =>
    advance_bound h H d (mem_Icc.mp hd).2
  simpa using e.trans b

end Count

def common (n b : ℕ) := (rows n).filter fun p => b ≤ freq n p

lemma common_count (n b : ℕ) : (common n b).card*b ≤ n := by
  have h : (∑ _ ∈ common n b, b) ≤ ∑ p ∈ common n b, freq n p :=
    sum_le_sum fun _ hi => (mem_filter.mp hi).2
  rw [sum_const,smul_eq_mul] at h
  have e : (∑ p ∈ rows n, freq n p) = n := by
    simpa [rows] using (regroup n (fun _ => 1)).symm
  exact h.trans ((sum_le_sum_of_subset (filter_subset _ _)).trans e.le)

lemma costly_count (n t : ℕ) : (costly n t).card*t ≤ L n := by
  have h : (∑ _ ∈ costly n t, t) ≤ ∑ i ∈ costly n t, extra i :=
    sum_le_sum fun _ hi => (mem_filter.mp hi).2
  rw [sum_const,smul_eq_mul] at h
  exact h.trans (sum_le_sum_of_subset (filter_subset _ _))

lemma common_before {n t b i : ℕ} (hi : i < n) (he : i ∉ costly n t)
    (h : b+t+1 ≤ height i) : gap i ∈ common n b := by
  have m := freq_mono i n (gap i) hi.le
  have u : extra i < t := by
    by_contra bad
    exact he (mem_filter.mpr ⟨mem_range.mpr hi,by omega⟩)
  unfold height at h
  rw [response_eq] at h
  exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr hi),by omega⟩

lemma stream_price (n t b : ℕ) (U : Finset ℕ)
    (hb : ∀ x ∈ U, b+t+1 ≤ x) :
    ((range n).filter fun i => height i ∈ U).card ≤
      (costly n t).card + (common n b).card*U.card := by
  let J := (range n).filter fun i => height i ∈ U
  have c : (J \ costly n t).card ≤ ((common n b) ×ˢ U).card := by
    apply card_le_card_of_injOn (fun i => (gap i,height i))
    · intro i hi
      obtain ⟨h,e⟩ := mem_sdiff.mp hi
      obtain ⟨v,w⟩ := mem_filter.mp h
      exact mem_product.mpr ⟨common_before (mem_range.mp v) e (hb _ w),w⟩
    · exact adjacent_unique.injOn
  rw [card_product] at c
  have sub : J ⊆ costly n t ∪ (J \ costly n t) := by
    intro i hi
    by_cases h : i ∈ costly n t
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left c _))

def badHeights (n t b : ℕ) := (exceptional n t).filter fun x => b+t+1 ≤ x

theorem bad_slots (n t b : ℕ) :
    2*t*((range n).filter fun i => height i ∈ badHeights n t b).card ≤
      2*L n+(common n b).card*(4*L n+5*n+2) := by
  have h := stream_price n t b (badHeights n t b) fun _ hi => (mem_filter.mp hi).2
  have g : (badHeights n t b).card ≤ (exceptional n t).card := card_filter_le _ _
  linarith only [Nat.mul_le_mul_left (2*t) h,costly_count n t,
    Nat.mul_le_mul_left (common n b).card
      ((Nat.mul_le_mul_left (2*t) g).trans (exceptional_bound n t))]

lemma high_freq (n t b p : ℕ) (hp : b+t+1 ≤ p) :
    freq n p ≤ 1+(costly n t).card+(common n b).card := by
  have h := stream_price n t b {p} (by simp; omega)
  rw [card_singleton,mul_one] at h
  have sub : ((range n).filter fun i => gap i = p) ⊆ insert 0
      (((range n).filter fun i => height i ∈ ({p} : Finset ℕ)).image Nat.succ) := by
    intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp hi
    cases i with
    | zero => exact mem_insert_self _ _
    | succ k =>
      have := mem_range.mp u
      exact mem_insert_of_mem (mem_image.mpr
        ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),mem_singleton.mpr v⟩,rfl⟩)
  have g := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_image_of_injective _ Nat.succ_injective] at g
  unfold freq
  omega

def upperRows (n x : ℕ) := (rows n).filter fun p => x < freq n p

theorem separated_band {n t b x y : ℕ} (ht : 0 < t) (hx : b+3*t+3 ≤ x)
    (hy : y ≤ x+t ∧ x ≤ y+t)
    (sep : ∀ p ∈ common n b, freq n p+2*t+2 ≤ x ∨ x+2*t < freq n p)
    (good : y ∉ exceptional n t) : full n (upperRows n x) y := by
  apply saturated (by omega) good
  constructor
  · intro p hp
    obtain ⟨e,u⟩ := mem_filter.mp hp
    have := sep p (mem_filter.mpr ⟨e,by omega⟩)
    exact ⟨e,by omega⟩
  · intro p e u
    have a : freq n p ≤ x := le_of_not_gt fun k => u (mem_filter.mpr ⟨e,k⟩)
    by_cases h : b ≤ freq n p
    · have := sep p (mem_filter.mpr ⟨e,h⟩)
      omega
    omega


theorem band_periods {n t b x a T : ℕ} (H : ℕ)
    (ht : 0 < t) (hx : b+3*t+3 ≤ x)
    (sep : ∀ p ∈ common n b, freq n p+2*t+2 ≤ x ∨ x+2*t < freq n p)
    (few : 1+(costly n t).card+(common n b).card ≤ x)
    (end0 : ∀ j < T, loc a j < n)
    (near : ∀ j < T, peak a j ≤ x+t ∧ x ≤ peak a j+t)
    (good : ∀ j < T, peak a j ∉ exceptional n t) :
    (failed a T (upperRows n x).card H).card ≤ (upperRows n x).card * H := by
  by_cases h0 : T = 0
  · simp [failed,h0]
  have full0 : ∀ j < T, full n (upperRows n x) (peak a j) :=
    fun j hj => separated_band ht hx (near j hj) sep (good j hj)
  have small : ∀ p ∈ upperRows n x, p ≤ b+t := by
    intro p hp
    have f := (mem_filter.mp hp).2
    by_contra bad
    have := high_freq n t b p (by omega)
    omega
  have run : Run n a T (b+t) (upperRows n x) := by
    refine ⟨?_,fun k hk => by have := near k hk; omega,end0,full0⟩
    intro k hk
    apply small
    by_cases h : k < T
    · rw [← (full0 k h).1]
      exact src_mem.mpr ⟨loc a k,end0 k h,rfl,rfl⟩
    have e : T-1 < T := by omega
    rw [show k = T-1+1 by omega,nextLow,← (full0 (T-1) e).2]
    exact mem_image.mpr ⟨loc a (T-1),mem_filter.mpr
      ⟨mem_range.mpr (end0 _ e),rfl⟩,rfl⟩
  exact few_failed run H


/- Response bound from Window.lean. -/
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
theorem row_lipschitz (i j : ℕ) (hl : i < j) (he : gap i = gap j) :
    gap (j+1) ≤ gap (i+1) + (j-i) := by
  let T := hits (j+1) (gap j)
  let S := hits (i+1) (gap j)
  have hb : (T \ S).card ≤ j-i := by
    apply le_trans _ (show (Ico (i+2) (j+2)).card ≤ j-i by rw [Nat.card_Ico]; omega)
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      obtain ⟨ht,hs⟩ := mem_sdiff.mp hz
      obtain ⟨ha,hb,_⟩ := hinfo ht
      have : i+1 < z.2 := by
        by_contra! hx
        exact hs (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
          mem_range.mpr (by omega)⟩,(mem_filter.mp ht).2⟩)
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · intro z hz w hw h
      exact target_inj _ _ (mem_sdiff.mp hz).1 (mem_sdiff.mp hw).1 h
  have ht : T.card ≤ (T \ S).card + S.card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    by_cases h : z ∈ S
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
  rw [gap_rec j.succ,gap_rec i.succ,prior,prior,he]
  change 1 + T.card ≤ 1 + S.card + (j-i)
  omega


/- Squared variation from Variation.lean. -/
def bank (N i : ℕ) := ∑ p ∈ range (N+2), freq i p * slack i p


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



def potential (N i : ℕ) := bank N i + (prior i)^2 + (gap i)^2
def delta (x y : ℕ) := (x-y)+(y-x)
def change2 (i : ℕ) := (delta (prior i) (gap (i+1)))^2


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


/- Discard loops of the same label before paying for changes of height. -/
lemma shortcut (z color : ℕ → ℕ) (l r : ℕ) (hl : l ≤ r) (A : Finset ℕ)
    (labels : ∀ i ∈ Icc l r, color i ∈ A)
    (same : ∀ i j, l ≤ i → i ≤ j → j ≤ r → color i = color j →
      delta (z i) (z j) ≤ 2*(j-i)) :
    ∃ J : Finset ℕ, J ⊆ Ico l r ∧ J.card ≤ A.card ∧
      delta (z l) (z r) ≤ 2*(r-l) + ∑ j ∈ J, delta (z j) (z (j+1)) := by
  induction A using Finset.strongInductionOn generalizing l with
  | _ A ih =>
    let P := (Icc l r).filter fun i => color i = color l
    have e : P.Nonempty := ⟨l,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hl⟩,rfl⟩⟩
    let k := P.max' e
    have g : k ∈ P := max'_mem _ _
    obtain ⟨v,c⟩ := mem_filter.mp g
    obtain ⟨kl,kr⟩ := mem_Icc.mp v
    have y := same l k le_rfl kl kr c.symm
    by_cases q : k = r
    · rw [q] at y
      exact ⟨∅,empty_subset _,by simp,by simpa using y⟩
    have t := labels l (mem_Icc.mpr ⟨le_rfl,hl⟩)
    have sub := erase_ssubset t
    have good : ∀ j ∈ Icc (k+1) r, color j ∈ A.erase (color l) := by
      intro j hj
      have m := mem_Icc.mp hj
      have j0 : j ∈ Icc l r := mem_Icc.mpr (by omega)
      apply mem_erase.mpr
      refine ⟨?_,labels j j0⟩
      intro eq
      have : j ≤ k := le_max' P _ (mem_filter.mpr ⟨j0,eq⟩)
      omega
    obtain ⟨J,hJ,w,b⟩ := ih _ sub (k+1) (by omega) good
      (fun i j i0 => same i j (by omega))
    have kn : k ∉ J := fun h => by have := mem_Ico.mp (hJ h); omega
    refine ⟨insert k J,?_,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact mem_Ico.mpr (by omega)
      · have := mem_Ico.mp (hJ h); exact mem_Ico.mpr (by omega)
    · rw [card_insert_of_notMem kn]
      have := card_erase_add_one t
      omega
    rw [sum_insert kn]
    unfold delta at *

    omega

theorem excursion (z color : ℕ → ℕ) (l r : ℕ) (hl : l ≤ r) (A : Finset ℕ)
    (labels : ∀ i ∈ Icc l r, color i ∈ A)
    (same : ∀ i j, l ≤ i → i ≤ j → j ≤ r → color i = color j →
      delta (z i) (z j) ≤ 2*(j-i)) :
    (delta (z l) (z r) - 2*(r-l))^2 ≤
      A.card * ∑ j ∈ Ico l r, (delta (z j) (z (j+1)))^2 := by
  obtain ⟨J,sub,c,b⟩ := shortcut z color l r hl A labels same
  have cs := sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℕ)) (fun j => delta (z j) (z (j+1)))
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
  exact (Nat.pow_le_pow_left (show delta (z l) (z r)-2*(r-l) ≤
    ∑ j ∈ J, delta (z j) (z (j+1)) by omega) 2).trans
    (cs.trans (Nat.mul_le_mul c (sum_le_sum_of_subset sub)))

#print axioms excursion

def trouble (n t b : ℕ) :=
  costly n t ∪ ((range n).filter fun i => height i ∈ badHeights n t b)

def fare (n t b i : ℕ) :=
  4*t + 4*((common n b).card+1)*change2 i + if i ∈ trouble n t b then t^2 else 0

def tint (n b i : ℕ) := if gap i ∈ common n b then gap i+1 else 0

lemma tint_mem (n b i : ℕ) : tint n b i ∈ insert 0 ((common n b).image Nat.succ) := by
  unfold tint
  split
  · exact mem_insert_of_mem (mem_image_of_mem _ (by assumption))
  · exact mem_insert_self _ _

lemma clipped_row {n t b a T : ℕ}
    (h : ∀ k < T, loc a k < n ∧ loc a k ∉ trouble n t b)
    {i j : ℕ} (hij : i ≤ j) (hj : j < T)
    (e : tint n b (loc a i) = tint n b (loc a j)) :
    delta (max (b+t) (peak a i)) (max (b+t) (peak a j)) ≤ 2*(j-i) := by
  have w (k : ℕ) (hk : k < T) (c : gap (loc a k) ∉ common n b) : peak a k ≤ b+t := by
    by_contra bad
    have g : loc a k ∉ costly n t := fun m => (h k hk).2 (mem_union_left _ m)
    exact c (common_before (h k hk).1 g (by change b+t+1 ≤ peak a k; omega))
  unfold tint at e
  unfold delta
  split_ifs at e with u v
  · have g : gap (loc a i) = gap (loc a j) := by omega
    rcases hij.eq_or_lt with p|p
    · subst j; omega
    have t0 : loc a i < loc a j := by unfold loc; omega
    have a1 := row_lipschitz _ _ t0 g
    have a2 := row _ _ t0 g
    change peak a j ≤ peak a i + (loc a j - loc a i) at a1
    change peak a i < peak a j at a2
    rw [show loc a j - loc a i = 2*(j-i) by unfold loc; omega] at a1
    omega
  · have := w i (hij.trans_lt hj) u
    have := w j hj (by assumption)
    omega

theorem confined {n t b a T : ℕ}
    (end0 : ∀ j < T, loc a j < n)
    (budget : (∑ j ∈ range T, fare n t b (loc a j)) < t^2)
    (i j : ℕ) (hi : i < T) (hj : j < T) :
    delta (max (b+t) (peak a i)) (max (b+t) (peak a j)) ≤ t := by
  let z := fun k => max (b+t) (peak a k)
  let m := (common n b).card+1
  let A := insert 0 ((common n b).image Nat.succ)
  have c : A.card ≤ m := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have good : ∀ k < T, loc a k < n ∧ loc a k ∉ trouble n t b := by
    intro k hk
    refine ⟨end0 k hk,?_⟩
    intro g
    have w := single_le_sum (f := fun j => fare n t b (loc a j))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
    have q : fare n t b (loc a k) < t^2 := w.trans_lt budget
    rw [fare,if_pos g] at q
    omega
  have lim : 4*t*T + 4*m*(∑ j ∈ range T, change2 (loc a j)) < t^2 := by
    have u : (∑ j ∈ range T, (4*t + 4*m*change2 (loc a j))) < t^2 :=
      lt_of_le_of_lt (sum_le_sum fun j _ => Nat.le_add_right _ _) budget
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_range,mul_comm T,← mul_sum] at u
    exact u
  have len : 4*T < t := by
    by_contra bad
    have := Nat.mul_le_mul_left t (le_of_not_gt bad)
    nlinarith only [this,lim,Nat.zero_le (4*m*(∑ j ∈ range T, change2 (loc a j)))]
  have aux : ∀ u v, u ≤ v → v < T → delta (z u) (z v) ≤ t := by
    intro u v uv vt
    have e := excursion z (fun k => tint n b (loc a k)) u v uv A
      (fun i _ => tint_mem _ _ _) (fun i j _ ij jv eq => clipped_row good ij (by omega) eq)
    have g : (∑ j ∈ Ico u v, (delta (z j) (z (j+1)))^2) ≤
        ∑ j ∈ range T, change2 (loc a j) := by
      have h : (∑ j ∈ Ico u v, (delta (z j) (z (j+1)))^2) ≤
          ∑ j ∈ Ico u v, change2 (loc a (j+1)) := by
        apply sum_le_sum
        intro j _
        unfold change2
        rw [show prior (loc a (j+1)) = gap (loc a j+1) by
          rw [show loc a (j+1)=loc a j+1+1 by unfold loc; omega,prior]]
        change _ ≤ (delta (peak a j) (peak a (j+1)))^2
        apply Nat.pow_le_pow_left
        unfold z delta
        omega
      have sub : (Ico u v).image Nat.succ ⊆ range T := by
        intro k hk
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
        have := mem_Ico.mp hj
        exact mem_range.mpr (by omega)
      have w := sum_le_sum_of_subset (f := fun j => change2 (loc a j)) sub
      rw [sum_image Nat.succ_injective.injOn] at w
      exact h.trans w
    have f := e.trans (Nat.mul_le_mul c g)
    have z1 : 2*(delta (z u) (z v)-2*(v-u)) < t := by
      by_contra bad
      have := Nat.pow_le_pow_left (le_of_not_gt bad) 2
      linarith only [this,f,lim,Nat.zero_le (4*t*T)]
    omega
  rcases le_total i j with q|q
  · exact aux i j q hj
  · have := aux j i q hi
    change delta (z i) (z j) ≤ t
    unfold delta at *
    omega

#print axioms confined

lemma rebase {a j m M H : ℕ} (hm : m ≤ M) (h : follows a j m H) :
    follows (loc a j) 0 M H := by
  obtain ⟨d,p,q,r,s⟩ := h
  have w (k : ℕ) : loc (loc a j) k = loc a (j+k) := by unfold loc; omega
  refine ⟨d,p,q.trans hm,?_,?_⟩
  · intro u v _ hu hv
    unfold low
    rw [w,w]
    exact r _ _ (by omega) (by omega) (by omega)
  · intro k _ hk
    unfold low peak
    rw [w,w,← add_assoc]
    exact s _ (by omega) (by omega)

def eligible (n t b i : ℕ) : Prop :=
  b+3*t+3 ≤ height i ∧ 1+(costly n t).card+(common n b).card ≤ height i ∧
  ∀ p ∈ common n b, freq n p+2*t+2 ≤ height i ∨ height i+2*t < freq n p

open Classical
noncomputable def miss (n t b H i : ℕ) : ℕ :=
  if eligible n t b i ∧ ¬ follows i 0 (common n b).card H then 1 else 0

theorem seg_bound {n t b a T : ℕ} (H : ℕ) (ht : 0 < t)
    (end0 : ∀ j < T, loc a j < n)
    (budget : (∑ j ∈ range T, fare n t b (loc a j)) < t^2) :
    (∑ j ∈ range T, miss n t b H (loc a j)) ≤ ((common n b).card+1)*(H+1) := by
  by_cases ex : ∃ i < T, eligible n t b (loc a i)
  swap
  · rw [sum_eq_zero]
    · omega
    intro i hi
    unfold miss
    exact if_neg fun h => ex ⟨i,mem_range.mp hi,h.1⟩
  obtain ⟨i,hi,hx,few,sep⟩ := ex
  let x := peak a i
  change b+3*t+3 ≤ x at hx
  have near (j : ℕ) (hj : j < T) : peak a j ≤ x+t ∧ x ≤ peak a j+t := by
    have := confined end0 budget i j hi hj
    unfold delta at this
    unfold x at *
    omega
  have good (j : ℕ) (hj : j < T) (bad : peak a j ∈ exceptional n t) : False := by
    have := near j hj
    have g : loc a j ∈ trouble n t b := mem_union_right _ (mem_filter.mpr
      ⟨mem_range.mpr (end0 j hj),mem_filter.mpr ⟨bad,by change b+t+1 ≤ peak a j; omega⟩⟩)
    have w := single_le_sum (f := fun k => fare n t b (loc a k))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
    have q : fare n t b (loc a j) < t^2 := w.trans_lt budget
    rw [fare,if_pos g] at q
    omega
  let m := (upperRows n x).card
  have sub : m ≤ (common n b).card := by
    apply card_le_card
    intro p hp
    obtain ⟨u,v⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨u,by omega⟩
  have bound := band_periods H ht hx sep few end0 near good
  let S := (range T).filter fun j => eligible n t b (loc a j) ∧
    ¬ follows (loc a j) 0 (common n b).card H
  have inc : S ⊆ failed a T m H ∪ Ico (T-(H+m)) T := by
    intro j hj
    obtain ⟨u,_,v⟩ := mem_filter.mp hj
    rcases lt_or_ge j (T-(H+m)) with w|w
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr w,fun h => v (rebase sub h)⟩)
    exact mem_union_right _ (mem_Ico.mpr ⟨w,mem_range.mp u⟩)
  unfold miss
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  refine (card_le_card inc).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ico]
  change (failed a T m H).card ≤ m*H at bound
  nlinarith [show T-(T-(H+m)) ≤ H+m by omega]

#print axioms seg_bound


theorem cut_budget (f g : ℕ → ℕ) (N B K : ℕ) (pos : 0 < B)
    (one : ∀ j, f j ≤ 1)
    (seg : ∀ a T, a+T ≤ N → (∑ i ∈ range T, g (a+i)) < B →
      (∑ i ∈ range T, f (a+i)) ≤ K) :
    B*(∑ i ∈ range N, f i) ≤ (K+1)*(B+∑ i ∈ range N, g i) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases small : (∑ i ∈ range N, g i) < B
    · have v := seg 0 N (by omega) (by simpa using small)
      simp only [zero_add] at v
      rw [mul_comm B]
      exact Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
    let S := (range (N+1)).filter fun j => (∑ i ∈ range j, g i) + B ≤ ∑ i ∈ range N, g i
    have ne : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa using le_of_not_gt small⟩⟩
    let j := S.max' ne
    have jm : j ∈ S := max'_mem S ne
    obtain ⟨jj,paid⟩ := mem_filter.mp jm
    have jn : j < N := by
      have := mem_range.mp jj
      by_contra bad
      rw [show j = N by omega] at paid
      omega
    let T := N-(j+1)
    have eq : j+1+T = N := by unfold T; omega
    have split (v : ℕ → ℕ) : (∑ i ∈ range N, v i) =
        (∑ i ∈ range (j+1), v i) + ∑ i ∈ range T, v (j+1+i) := by
      rw [← sum_range_add,eq]
    have last : (∑ i ∈ range T, g (j+1+i)) < B := by
      by_contra bad
      have u : j+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by
        rw [split g]; omega⟩
      exact Nat.not_succ_le_self j (le_max' S _ u)
    have v := seg _ _ eq.le last
    have w := ih j jn fun a t e => seg a t (by omega)
    rw [split f,sum_range_succ]
    have u := Nat.mul_le_mul_left (K+1) paid
    have z := Nat.mul_le_mul_left B (show f j + (∑ i ∈ range T, f (j+1+i)) ≤ K+1 by
      have := one j; omega)
    linarith only [u,z,w]

theorem parity_bound {n t b a T : ℕ} (H : ℕ) (ht : 0 < t)
    (end0 : ∀ j < T, loc a j < n) :
    t^2*(∑ j ∈ range T, miss n t b H (loc a j)) ≤
      (((common n b).card+1)*(H+1)+1)*(t^2+∑ j ∈ range T, fare n t b (loc a j)) := by
  refine cut_budget (fun j => miss n t b H (loc a j)) (fun j => fare n t b (loc a j))
    T (t^2) _ (by positivity) (by intro j; unfold miss; split <;> omega) ?_
  intro u v uv budget
  have w (i : ℕ) : loc a (u+i) = loc (loc a u) i := by unfold loc; omega
  simp only [w] at budget ⊢
  exact seg_bound H ht (fun j hj => by rw [← w]; exact end0 _ (by omega)) budget

#print axioms parity_bound


lemma split_parities (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, f i) =
      (∑ i ∈ range ((n+1)/2), f (loc 0 i)) + ∑ i ∈ range (n/2), f (loc 1 i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases e : n%2 = 0
    · rw [show (n+1+1)/2 = (n+1)/2+1 by omega,sum_range_succ,
        show loc 0 ((n+1)/2) = n by unfold loc; omega,
        show (n+1)/2 = n/2 by omega]
      omega
    · rw [show (n+1+1)/2 = (n+1)/2 by omega,
        show (n+1)/2 = n/2+1 by omega]
      simp only [sum_range_succ,show loc 1 (n/2) = n by unfold loc; omega]
      omega

lemma fare_bound (n t b : ℕ) :
    (∑ i ∈ range n, fare n t b i) ≤
      4*t*n + 4*((common n b).card+1)*(6*(n+1)*L n + 12*n*(n+1)+1) +
      (trouble n t b).card*t^2 := by
  unfold fare
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul,card_range,← mul_sum,mul_comm n]
  refine Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (variation n)) _) ?_
  exact Nat.mul_le_mul_right _ (card_le_card fun i hi => (mem_filter.mp hi).2)

theorem trouble_bound (n t b : ℕ) :
    2*t*(trouble n t b).card ≤ 4*L n+(common n b).card*(4*L n+5*n+2) := by
  unfold trouble
  refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
  linarith only [costly_count n t,bad_slots n t b]

def edges (n t b : ℕ) := ((common n b).biUnion fun p =>
    Icc (freq n p-2*t) (freq n p+2*t+2)).filter (fun x => b+t+1 ≤ x)

lemma edges_card (n t b : ℕ) : (edges n t b).card ≤ (common n b).card*(4*t+3) := by
  unfold edges
  refine ((card_filter_le _ _).trans card_biUnion_le).trans ?_
  have h := sum_le_sum (s := common n b) (f := fun p =>
    (Icc (freq n p-2*t) (freq n p+2*t+2)).card) (g := fun _ => 4*t+3)
    (fun p _ => by rw [Nat.card_Icc]; omega)
  simpa using h

lemma edge_bound (n t b : ℕ) :
    ((range n).filter fun i => height i ∈ edges n t b).card ≤
      (costly n t).card + (common n b).card*((common n b).card*(4*t+3)) := by
  refine (stream_price n t b _ (fun _ hi => (mem_filter.mp hi).2)).trans ?_
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left

  exact edges_card n t b

def threshold (n t b : ℕ) := max (b+3*t+3) (1+(costly n t).card+(common n b).card)

noncomputable def failures (n t b H : ℕ) := (range n).filter fun i =>
  threshold n t b ≤ height i ∧ ¬ follows i 0 (common n b).card H

lemma failures_count (n t b H : ℕ) :
    (failures n t b H).card ≤
      (costly n t).card + (common n b).card*((common n b).card*(4*t+3)) +
      ∑ i ∈ range n, miss n t b H i := by
  unfold miss
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  refine le_trans ?_ (Nat.add_le_add_right (edge_bound n t b) _)
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  obtain ⟨u,h,v⟩ := mem_filter.mp hi
  obtain ⟨hx,few⟩ := max_le_iff.mp h
  by_cases e : ∀ p ∈ common n b, freq n p+2*t+2 ≤ height i ∨ height i+2*t < freq n p
  · exact mem_union_right _ (mem_filter.mpr ⟨u,⟨hx,few,e⟩,v⟩)
  push Not at e
  obtain ⟨p,hp,w,z⟩ := e
  exact mem_union_left _ (mem_filter.mpr ⟨u,mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨p,hp,mem_Icc.mpr (by omega)⟩,by omega⟩⟩)


theorem global_miss (n t b H : ℕ) (ht : 0 < t) :
    t^2 * (∑ i ∈ range n, miss n t b H i) ≤
      (((common n b).card+1)*(H+1)+1) *
        (2*t^2 + (4*t*n + 4*((common n b).card+1)*(6*(n+1)*L n + 12*n*(n+1)+1) +
         (trouble n t b).card*t^2)) := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.add_le_add_left (fare_bound n t b) _))
  rw [split_parities (miss n t b H),split_parities (fare n t b)]
  have e := parity_bound (n := n) (b := b) (a := 0) (T := (n+1)/2) H ht
    (fun j hj => by unfold loc; omega)
  have o := parity_bound (n := n) (b := b) (a := 1) (T := n/2) H ht
    (fun j hj => by unfold loc; omega)
  rw [mul_add]
  refine (Nat.add_le_add e o).trans ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem excursion_periods (n t b H : ℕ) (ht : 0 < t) :
    t^2 * (failures n t b H).card ≤
      t^2 * ((costly n t).card + (common n b).card*((common n b).card*(4*t+3))) +
      (((common n b).card+1)*(H+1)+1) *
        (2*t^2 + (4*t*n + 4*((common n b).card+1)*(6*(n+1)*L n + 12*n*(n+1)+1) +
         (trouble n t b).card*t^2)) := by
  refine (Nat.mul_le_mul_left _ (failures_count n t b H)).trans ?_
  rw [mul_add]
  apply Nat.add_le_add_left
  exact global_miss n t b H ht

#print axioms common_count
#print axioms costly_count
#print axioms trouble_bound
#print axioms excursion_periods


noncomputable def rowFailures (n b H p : ℕ) := (range n).filter fun i =>
  gap i = p ∧ ¬ (i+2*(H+(common n b).card) ≤ n ∧ follows i 0 (common n b).card H)

theorem uniform_row (n t b H p : ℕ) (ht : 0 < t) :
    t^2 * (rowFailures n b H p).card ≤
      t^2 * (threshold n t b + (common n b).card*(4*t+3) + 2*(H+(common n b).card)) +
      (((common n b).card+1)*(H+1)+1) *
        (2*t^2 + (4*t*n + 4*((common n b).card+1)*(6*(n+1)*L n + 12*n*(n+1)+1) +
         (trouble n t b).card*t^2)) := by
  let A := range (threshold n t b) ∪ edges n t b
  let S := (range n).filter fun i => gap i = p ∧ height i ∈ A
  let T := 2*(H+(common n b).card)
  have c : S.card ≤ A.card := by
    apply card_le_card_of_injOn height
    · intro i hi
      exact (mem_filter.mp hi).2.2
    · intro i hi j hj e
      exact adjacent_unique (Prod.ext
        ((mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm) e)
  have g : (S ∪ Ico (n-T) n).card ≤ threshold n t b + (common n b).card*(4*t+3) + T := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (c.trans (card_union_le _ _)).trans ?_
      rw [card_range]
      exact Nat.add_le_add_left (edges_card n t b) _
    · rw [Nat.card_Ico]; omega
  have w : (rowFailures n b H p).card ≤
      threshold n t b + (common n b).card*(4*t+3) + T + ∑ i ∈ range n, miss n t b H i := by
    unfold miss
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    refine le_trans ?_ (Nat.add_le_add_right g _)
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro i hi
    obtain ⟨u,r,v⟩ := mem_filter.mp hi
    by_cases h : height i ∈ A
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨u,r,h⟩))
    by_cases tail0 : i+T ≤ n
    swap
    · exact mem_union_left _ (mem_union_right _ (mem_Ico.mpr ⟨by omega,mem_range.mp u⟩))
    refine mem_union_right _ (mem_filter.mpr ⟨u,?_,fun hf => v ⟨tail0,hf⟩⟩)
    have q : threshold n t b ≤ height i := le_of_not_gt fun h0 =>
      h (mem_union_left _ (mem_range.mpr h0))
    obtain ⟨hx,few⟩ := max_le_iff.mp q
    refine ⟨hx,few,?_⟩
    intro z hz
    by_contra! bad
    exact h (mem_union_right _ (mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨z,hz,mem_Icc.mpr (by omega)⟩,by omega⟩))
  refine (Nat.mul_le_mul_left _ w).trans ?_
  rw [mul_add]
  exact Nat.add_le_add_left (global_miss n t b H ht) _

#print axioms uniform_row


lemma consecutive_response {i j : ℕ} (ij : i < j) (e : gap i = gap j)
    (h : height j = height i + 1) :
    (∀ k, i < k → k < j → gap k ≠ gap i) ∧ extra j = extra i := by
  have no (k : ℕ) (ik : i < k) (kj : k < j) (q : gap k = gap i) : False := by
    have u := row _ _ ik q.symm
    have v := row _ _ kj (q.trans e)
    unfold height at h
    omega
  refine ⟨no,?_⟩
  have count (k : ℕ) (ik : i < k) (kj : k ≤ j) : freq k (gap i) = freq i (gap i)+1 := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [freqSucc]
      by_cases eq : k = i
      · simp [eq]
      rw [if_neg (no k (by omega) (by omega)),ih (by omega) (by omega),add_zero]
  have c := count j ij le_rfl
  unfold height at h
  rw [response_eq j,response_eq i,← e] at h
  omega

theorem phase_returns {i d H : ℕ} (hd : 1 ≤ d) (tr : translates i 0 d H)
    (k : ℕ) (hk : k*d < H) :
    let j := loc i (k*d)
    gap j = gap i ∧ height j = height i + k ∧ extra j = extra i ∧
    gap (j+2*d) = gap i ∧ height (j+2*d) = height j+1 ∧ extra (j+2*d) = extra i ∧
    ∀ u, j < u → u < j+2*d → gap u ≠ gap i := by
  induction k with
  | zero =>
    have s := tr.2 0 le_rfl (by omega)
    simp only [low,peak,loc,zero_mul,add_zero,zero_add] at s ⊢
    have c := consecutive_response (i := i) (j := i+2*d) (by omega) s.1.symm s.2
    exact ⟨rfl,rfl,rfl,s.1,s.2,c.2,c.1⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    obtain ⟨_,h,_,g,u,v,_⟩ := ih (by omega)
    have s := tr.2 (k*d+d) (by omega) (by omega)
    have w (j : ℕ) : loc i (j+d) = loc i j + 2*d := by unfold loc; omega
    simp only [Nat.succ_mul k d,low,peak,w] at s ⊢
    have c := consecutive_response (i := loc i (k*d)+2*d)
      (j := loc i (k*d)+2*d+2*d) (by omega) s.1.symm s.2
    exact ⟨g,by omega,v,s.1.trans g,s.2,c.2.trans v,by rw [← g]; exact c.1⟩

#print axioms phase_returns


def cycles (a l m Q : ℕ) : Prop :=
  ∃ d, 1 ≤ d ∧ d ≤ m ∧ translates a l d (Q*d)

noncomputable def delayed (a T m Q p d : ℕ) :=
  (range (T-(Q*m+m))).filter fun l => low a l = p ∧ distinct a l d ∧
    ¬ distinct a l (d+1) ∧ distinct a (l+Q*d) (d+1)

section Cycles
variable {n a T D : ℕ} {S : Finset ℕ}

lemma delayed_bound (h : Run n a T D S) (Q p d : ℕ) (dp : 1 ≤ d) (dm : d ≤ S.card) :
    (delayed a T S.card Q p d).card ≤ Q := by
  let A := delayed a T S.card Q p d
  by_cases ne : A.Nonempty
  swap
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)).trans_le (Nat.zero_le _)
  let l := A.min' ne
  have hl : l ∈ A := min'_mem _ _
  have small (i : ℕ) (hi : i ∈ A) : i-l < Q*d := by
    obtain ⟨u,_,_,z,_⟩ := mem_filter.mp hi
    have := mem_range.mp u
    by_contra bad
    have w := Nat.mul_le_mul_left Q dm
    have lo : l ≤ i := min'_le _ _ hi
    exact z (propagate h (mem_filter.mp hl).2.2.2.2 i (by omega) (by omega))
  let bucket := fun i : ℕ => (i-l)/d
  have aux (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (e : bucket i = bucket j) : j ≤ i := by
    by_contra bad
    obtain ⟨_,g,f,_⟩ := mem_filter.mp hi
    have il : l ≤ i := min'_le _ _ hi
    have u : bucket i*d ≤ i-l := Nat.div_mul_le_self _ _
    have v : j-l < (bucket j+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)
    rw [← e,add_mul,one_mul] at v
    exact f i j le_rfl (by omega) (by omega) (g.trans (mem_filter.mp hj).2.1.symm)
  have w : A.card ≤ (range Q).card := by
    apply card_le_card_of_injOn bucket
    · intro i hi
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul dp).mpr (small i hi))
    · intro i hi j hj e
      exact le_antisymm (aux j i hj hi e.symm) (aux i j hi hj e)
  exact w.trans (card_range Q).le

theorem row_cycles (h : Run n a T D S) (Q p : ℕ) :
    ((range (T-(Q*S.card+S.card))).filter fun l =>
      low a l = p ∧ ¬ cycles a l S.card Q).card ≤ S.card * Q := by
  refine le_trans (card_le_card (t := (Icc 1 S.card).biUnion (delayed a T S.card Q p)) ?_) ?_
  · intro l hl
    obtain ⟨ht,eq,bad⟩ := mem_filter.mp hl
    have u := mem_range.mp ht
    let A := (Icc 1 (S.card+1)).filter fun d => distinct a l d
    have t : 1 ∈ A := mem_filter.mpr ⟨mem_Icc.mpr (by omega),by unfold distinct; intros; omega⟩
    have ne : A.Nonempty := ⟨_,t⟩
    let d := A.max' ne
    have b : d ∈ A := max'_mem _ ne
    obtain ⟨m,f⟩ := mem_filter.mp b
    obtain ⟨dp,dm⟩ := mem_Icc.mp m
    have e : d ≤ S.card := length_bound h (by omega) f
    have z : ¬ distinct a l (d+1) := by
      intro x
      have g : d+1 ∈ A := mem_filter.mpr ⟨mem_Icc.mpr (by omega),x⟩
      have : d+1 ≤ d := le_max' A _ g
      omega
    apply mem_biUnion.mpr
    refine ⟨d,mem_Icc.mpr ⟨dp,e⟩,mem_filter.mpr ⟨ht,eq,f,z,?_⟩⟩
    by_contra q
    apply bad
    have w := Nat.mul_le_mul_left Q e
    refine ⟨d,dp,e,block h l d (Q*d) dp (by omega) f ?_⟩
    intro j _ hj g
    exact q (propagate h g _ hj.le (by omega))
  · have b := sum_le_sum (s := Icc 1 S.card) fun d hd =>
      delayed_bound h Q p d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
    simpa using (card_biUnion_le.trans b)

end Cycles
#print axioms row_cycles


theorem band_run {n t b x a T : ℕ} (pos : 0 < T)
    (ht : 0 < t) (hx : b+3*t+3 ≤ x)
    (sep : ∀ p ∈ common n b, freq n p+2*t+2 ≤ x ∨ x+2*t < freq n p)
    (few : 1+(costly n t).card+(common n b).card ≤ x)
    (end0 : ∀ j < T, loc a j < n)
    (near : ∀ j < T, peak a j ≤ x+t ∧ x ≤ peak a j+t)
    (good : ∀ j < T, peak a j ∉ exceptional n t) :
    Run n a T (b+t) (upperRows n x) := by
  have h0 : T ≠ 0 := by omega
  have full0 : ∀ j < T, full n (upperRows n x) (peak a j) :=
    fun j hj => separated_band ht hx (near j hj) sep (good j hj)
  have small : ∀ p ∈ upperRows n x, p ≤ b+t := by
    intro p hp
    have f := (mem_filter.mp hp).2
    by_contra bad
    have := high_freq n t b p (by omega)
    omega
  have run : Run n a T (b+t) (upperRows n x) := by
    refine ⟨?_,fun k hk => by have := near k hk; omega,end0,full0⟩
    intro k hk
    apply small
    by_cases h : k < T
    · rw [← (full0 k h).1]
      exact src_mem.mpr ⟨loc a k,end0 k h,rfl,rfl⟩
    have e : T-1 < T := by omega
    rw [show k = T-1+1 by omega,nextLow,← (full0 (T-1) e).2]
    exact mem_image.mpr ⟨loc a (T-1),mem_filter.mpr
      ⟨mem_range.mpr (end0 _ e),rfl⟩,rfl⟩
  exact run

lemma rebase_cycles {a j m M H : ℕ} (hm : m ≤ M) (h : cycles a j m H) :
    cycles (loc a j) 0 M H := by
  obtain ⟨d,p,q,r,s⟩ := h
  have w (k : ℕ) : loc (loc a j) k = loc a (j+k) := by unfold loc; omega
  refine ⟨d,p,q.trans hm,?_,?_⟩
  · intro u v _ hu hv
    unfold low
    rw [w,w]
    exact r _ _ (by omega) (by omega) (by omega)
  · intro k _ hk
    unfold low peak
    rw [w,w,← add_assoc]
    exact s _ (by omega) (by omega)

noncomputable def cycleMiss (n t b H p i : ℕ) : ℕ :=
  if eligible n t b i ∧ gap i = p ∧ ¬ cycles i 0 (common n b).card H then 1 else 0

theorem cycle_seg {n t b a T : ℕ} (H p : ℕ) (ht : 0 < t)
    (end0 : ∀ j < T, loc a j < n)
    (budget : (∑ j ∈ range T, fare n t b (loc a j)) < t^2) :
    (∑ j ∈ range T, cycleMiss n t b H p (loc a j)) ≤ (2*H+1)*(common n b).card := by
  by_cases ex : ∃ i < T, eligible n t b (loc a i)
  swap
  · rw [sum_eq_zero]
    · omega
    intro i hi
    unfold cycleMiss
    exact if_neg fun h => ex ⟨i,mem_range.mp hi,h.1⟩
  obtain ⟨i,hi,hx,few,sep⟩ := ex
  let x := peak a i
  change b+3*t+3 ≤ x at hx
  have near (j : ℕ) (hj : j < T) : peak a j ≤ x+t ∧ x ≤ peak a j+t := by
    have := confined end0 budget i j hi hj
    unfold delta at this
    unfold x at *
    omega
  have good (j : ℕ) (hj : j < T) (bad : peak a j ∈ exceptional n t) : False := by
    have := near j hj
    have g : loc a j ∈ trouble n t b := mem_union_right _ (mem_filter.mpr
      ⟨mem_range.mpr (end0 j hj),mem_filter.mpr ⟨bad,by change b+t+1 ≤ peak a j; omega⟩⟩)
    have w := single_le_sum (f := fun k => fare n t b (loc a k))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
    have q : fare n t b (loc a j) < t^2 := w.trans_lt budget
    rw [fare,if_pos g] at q
    omega
  let m := (upperRows n x).card
  have sub : m ≤ (common n b).card := by
    apply card_le_card
    intro p hp
    obtain ⟨u,v⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨u,by omega⟩
  have run := band_run (by omega : 0 < T) ht hx sep few end0 near good
  let B := (range (T-(H*m+m))).filter fun l => low a l = p ∧ ¬ cycles a l m H
  have bound : B.card ≤ m*H := row_cycles run H p
  let S := (range T).filter fun j => eligible n t b (loc a j) ∧
    gap (loc a j) = p ∧ ¬ cycles (loc a j) 0 (common n b).card H
  have inc : S ⊆ B ∪ Ico (T-(H*m+m)) T := by
    intro j hj
    obtain ⟨u,_,q,v⟩ := mem_filter.mp hj
    rcases lt_or_ge j (T-(H*m+m)) with w|w
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr w,q,fun h => v (rebase_cycles sub h)⟩)
    exact mem_union_right _ (mem_Ico.mpr ⟨w,mem_range.mp u⟩)
  unfold cycleMiss
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  refine (card_le_card inc).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ico]
  nlinarith only [bound, show T-(T-(H*m+m)) ≤ H*m+m by omega, sub, Nat.mul_le_mul_left H sub]

theorem cycle_parity {n t b a T : ℕ} (H p : ℕ) (ht : 0 < t)
    (end0 : ∀ j < T, loc a j < n) :
    t^2*(∑ j ∈ range T, cycleMiss n t b H p (loc a j)) ≤
      ((2*H+1)*(common n b).card+1)*(t^2+∑ j ∈ range T, fare n t b (loc a j)) := by
  refine cut_budget (fun j => cycleMiss n t b H p (loc a j)) (fun j => fare n t b (loc a j))
    T (t^2) _ (by positivity) (by intro j; unfold cycleMiss; split <;> omega) ?_
  intro u v uv budget
  have w (i : ℕ) : loc a (u+i) = loc (loc a u) i := by unfold loc; omega
  simp only [w] at budget ⊢
  exact cycle_seg H p ht (fun j hj => by rw [← w]; exact end0 _ (by omega)) budget

theorem cycle_global (n t b H p : ℕ) (ht : 0 < t) :
    t^2 * (∑ i ∈ range n, cycleMiss n t b H p i) ≤
      ((2*H+1)*(common n b).card+1) *
        (2*t^2 + (4*t*n + 4*((common n b).card+1)*(6*(n+1)*L n + 12*n*(n+1)+1) +
         (trouble n t b).card*t^2)) := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.add_le_add_left (fare_bound n t b) _))
  rw [split_parities (cycleMiss n t b H p),split_parities (fare n t b)]
  have e := cycle_parity (n := n) (b := b) (a := 0) (T := (n+1)/2) H p ht
    (fun j hj => by unfold loc; omega)
  have o := cycle_parity (n := n) (b := b) (a := 1) (T := n/2) H p ht
    (fun j hj => by unfold loc; omega)
  rw [mul_add]
  refine (Nat.add_le_add e o).trans ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

noncomputable def cycleFailures (n b H p : ℕ) := (range n).filter fun i =>
  gap i = p ∧ ¬ (i+2*((H+1)*(common n b).card) ≤ n ∧ cycles i 0 (common n b).card H)

theorem uniform_cycles (n t b H p : ℕ) (ht : 0 < t) :
    t^2 * (cycleFailures n b H p).card ≤
      t^2 * (threshold n t b + (common n b).card*(4*t+3) + 2*((H+1)*(common n b).card)) +
      ((2*H+1)*(common n b).card+1) *
        (2*t^2 + (4*t*n + 4*((common n b).card+1)*(6*(n+1)*L n + 12*n*(n+1)+1) +
         (trouble n t b).card*t^2)) := by
  let A := range (threshold n t b) ∪ edges n t b
  let S := (range n).filter fun i => gap i = p ∧ height i ∈ A
  let T := 2*((H+1)*(common n b).card)
  have c : S.card ≤ A.card := by
    apply card_le_card_of_injOn height
    · intro i hi
      exact (mem_filter.mp hi).2.2
    · intro i hi j hj e
      exact adjacent_unique (Prod.ext
        ((mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm) e)
  have g : (S ∪ Ico (n-T) n).card ≤ threshold n t b + (common n b).card*(4*t+3) + T := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (c.trans (card_union_le _ _)).trans ?_
      rw [card_range]
      exact Nat.add_le_add_left (edges_card n t b) _
    · rw [Nat.card_Ico]; omega
  have w : (cycleFailures n b H p).card ≤
      threshold n t b + (common n b).card*(4*t+3) + T + ∑ i ∈ range n, cycleMiss n t b H p i := by
    unfold cycleMiss
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    refine le_trans ?_ (Nat.add_le_add_right g _)
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro i hi
    obtain ⟨u,r,v⟩ := mem_filter.mp hi
    by_cases h : height i ∈ A
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨u,r,h⟩))
    by_cases tail0 : i+T ≤ n
    swap
    · exact mem_union_left _ (mem_union_right _ (mem_Ico.mpr ⟨by omega,mem_range.mp u⟩))
    refine mem_union_right _ (mem_filter.mpr ⟨u,?_,r,fun hf => v ⟨tail0,hf⟩⟩)
    have q : threshold n t b ≤ height i := le_of_not_gt fun h0 =>
      h (mem_union_left _ (mem_range.mpr h0))
    obtain ⟨hx,few⟩ := max_le_iff.mp q
    refine ⟨hx,few,?_⟩
    intro z hz
    by_contra! bad
    exact h (mem_union_right _ (mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨z,hz,mem_Icc.mpr (by omega)⟩,by omega⟩))
  refine (Nat.mul_le_mul_left _ w).trans ?_
  rw [mul_add]
  exact Nat.add_le_add_left (cycle_global n t b H p ht) _

#print axioms uniform_cycles
end OMA.S_oeis_a399492
