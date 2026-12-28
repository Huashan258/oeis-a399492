import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Scalar estimates for the A399492 signed criterion. Partial results.
   Based on @Mikurox, Left to Solve #3306983, #3307098, #3307485.
   The arithmetic hypotheses on the sequence remain open. -/

namespace EchoRebate
open Real Finset
noncomputable section

def slope : ℝ := 13 * log 9 / 9
def rebate : ℝ := 26 - slope
def base (x : ℝ) := 3/17*(x-1)^2
def G (x : ℝ) := if x ≤ 9 then base x else base 9 + slope*(x-9)
def F (x : ℝ) := x + G x

lemma slope_bounds : 3 < slope ∧ slope < 13/4 := by
  have h : log 9 = log 3 + log 3 := by
    rw [← Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)]
    norm_num
  unfold slope
  constructor <;> linarith [Real.log_three_lt_d9,Real.log_three_gt_d9]

lemma log_bound (q : ℝ) (hp : 0 < q) (hu : q ≤ 9) :
    log q ≤ q-1-(q-1)^2/16 := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hp)
  rw [Real.log_sqrt hp.le] at h
  have a := Real.sq_sqrt hp.le
  have b : √q ≤ 3 := by nlinarith
  have c : (√q+1)^2 ≤ 16 := by nlinarith [Real.sqrt_nonneg q]
  have d : (q-1)^2 ≤ (√q-1)^2*16 := by
    calc
      _ = (√q-1)^2*(√q+1)^2 := by rw [← mul_pow,show (√q-1)*(√q+1)=q-1 by nlinarith]
      _ ≤ _ := mul_le_mul_of_nonneg_left c (sq_nonneg _)
  nlinarith

lemma core (x q : ℝ) (hp : 0 < q) (hu : q ≤ 9) :
    26*log q + (x-1)*(q-1) + base q ≤ 26*(q-1) + base x := by
  unfold base
  nlinarith only [log_bound q hp hu,sq_nonneg (6*(x-1)-17*(q-1)),sq_nonneg (q-1)]

theorem transport (x q : ℝ) (hx : x ≤ 27) (hp : 0 < q) (hu : q ≤ 9) :
    26*log q + (x-1)*(q-1) + G q ≤ 26*(q-1) + G x := by
  unfold G
  rw [if_pos hu]
  split
  · exact core x q hp hu
  · rename_i h
    have hq := Real.log_le_log hp hu
    have hb : base q ≤ base 9 := by unfold base; nlinarith
    have atEnd : 26*log q + 26*(q-1) + base q ≤
        26*(q-1) + base 9 + slope*18 := by unfold slope; linarith
    nlinarith only [mul_le_mul_of_nonneg_left (core 9 q hp hu) (sub_nonneg.mpr hx),
      mul_le_mul_of_nonneg_left atEnd (sub_nonneg.mpr (le_of_not_ge h))]

lemma change_bound (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) :
    -(y-x) ≤ G y-G x ∧ G y-G x ≤ slope*(y-x) := by
  have lo := slope_bounds.1
  have aux : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 9 →
      -(b-a) ≤ base b-base a ∧ base b-base a ≤ slope*(b-a) := by
    intro a b ha hab hb
    unfold base
    constructor <;> nlinarith
  unfold G
  split_ifs with hy hx' hx'
  · exact aux x y hx h hy
  · linarith
  · have e := aux x 9 hx hx' le_rfl
    constructor <;> nlinarith
  · constructor <;> nlinarith

theorem signed_step (x y q d s : ℝ) (hx : x ≤ 27) (hy : 0 ≤ y)
    (hp : 0 < q) (hu : q ≤ 9) (hd : 0 ≤ d) (hs : 0 ≤ s) (ht : s ≤ y-q+d) :
    26*log q + F y ≤ F x + (27*(y-1)-q*(x-1)-rebate*s) + 27*d := by
  have h := transport x q hx hp hu
  have h1 := slope_bounds
  unfold F rebate
  rcases le_total q y with hq|hq
  · have hh := (change_bound q y hp.le hq).2
    nlinarith [mul_nonneg (show 0 ≤ 26-slope by linarith) (show 0 ≤ y-q+d-s by linarith)]
  · have hh := (change_bound y q hy hq).1
    nlinarith [mul_nonneg (show 0 ≤ 26-slope by linarith) (show 0 ≤ d-(q-y)-s by linarith)]

theorem optimal (C : ℝ) (P : ℝ → ℝ)
    (bound : ∀ x y q : ℝ, 0 ≤ x → x ≤ 27 → 0 < q → q ≤ 9 → q ≤ y → y ≤ 27 →
      26*log q + P y ≤ P x + (27*(y-1)-q*(x-1)-C*(y-q))) :
    C ≤ rebate := by
  unfold rebate slope
  linarith [bound 27 27 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]


def saving (y : ℝ) := max 0 (base y - G y)
def adapt (y q : ℝ) := 26 - 3/17*(y+q-2)
def Pstar (x : ℝ) := x + min (base x) (G x)

def credit (x q : ℝ) :=
  if x ≤ 9 then (6*(x-1)-17*(q-1))^2/204 + 13*(q-1)^2/408 else 0

lemma credit_nonneg (x q : ℝ) : 0 ≤ credit x q := by
  unfold credit
  split <;> positivity

theorem adaptive_step (x y q d s : ℝ) (hx : x ≤ 27) (hy : 0 ≤ y) (hy' : y ≤ 27)
    (hp : 0 < q) (hu : q ≤ 9) (hd : 0 ≤ d) (ht : s ≤ y-q+d) :
    26*log q + Pstar y ≤ Pstar x + (27*(y-1)-q*(x-1)-adapt y q*s-saving y-credit x q) + 27*d := by
  have h : 26*log q + (x-1)*(q-1) + base q + credit x q ≤ 26*(q-1)+min (base x) (G x) := by
    by_cases hx9 : x ≤ 9
    · rw [show G x = base x by simp [G,hx9],min_self,credit,if_pos hx9]
      unfold base
      linarith only [log_bound q hp hu]
    rw [credit,if_neg hx9,add_zero]
    have h1 := transport x q hx hp hu
    rw [show G q = base q by simp [G,hu]] at h1
    rcases le_total (base x) (G x) with h|h
    · rw [min_eq_left h]; exact core x q hp hu
    · rw [min_eq_right h]; exact h1
  have e : min (base y) (G y) + saving y = base y := by
    unfold saving
    rcases le_total (base y) (G y) with h|h
    · rw [min_eq_left h,max_eq_left (by linarith),add_zero]
    · rw [min_eq_right h,max_eq_right (by linarith)]; ring
  have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ adapt y q by unfold adapt; linarith)
  have he := mul_le_mul_of_nonneg_right (show adapt y q ≤ 27 by unfold adapt; linarith) hd
  unfold Pstar
  unfold base adapt at *
  linarith only [h,e,hh,he]

theorem total (X Q D C : ℕ → ℝ) (P : ℝ → ℝ)
    (step : ∀ i, 26*log (Q i)+P (X (i+1)) ≤ P (X i)+C i+27*D i)
    (n : ℕ) :
    26*(∑ i ∈ range n, log (Q i))+P (X n) ≤
      P (X 0)+(∑ i ∈ range n, C i)+27*(∑ i ∈ range n, D i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    linarith [step n]

theorem adaptive_total (X Q S D : ℕ → ℝ)
    (x : ∀ i, 0 ≤ X i ∧ X i ≤ 27)
    (q : ∀ i, 0 < Q i ∧ Q i ≤ 9)
    (d : ∀ i, 0 ≤ D i)
    (s : ∀ i, S i ≤ X (i+1) - Q i + D i) (n : ℕ) :
    26*(∑ i ∈ range n, log (Q i)) ≤ Pstar (X 0) +
    (∑ i ∈ range n, (27*(X (i+1)-1) - Q i*(X i-1) -
      adapt (X (i+1)) (Q i)*S i - saving (X (i+1)) - credit (X i) (Q i))) + 27*(∑ i ∈ range n, D i) := by
  have nonneg : 0 ≤ Pstar (X n) := by
    have h := (x n).1
    have hg : 0 ≤ G (X n) := by
      unfold G
      split
      · unfold base; positivity
      · rename_i he
        have hs := slope_bounds.1
        have hp : 0 ≤ base 9 := by unfold base; positivity
        exact add_nonneg hp (mul_nonneg (by linarith) (by linarith))
    exact add_nonneg h (le_min (by unfold base; positivity) hg)
  apply le_trans (le_add_of_nonneg_right nonneg)
  apply total
  intro i
  exact adaptive_step _ _ _ _ _ (x i).2 (x (i+1)).1 (x (i+1)).2
    (q i).1 (q i).2 (d i) (s i)


/-- A constant abstract path that separates the two signed tests.
No claim that the sequence itself realizes this path. -/
theorem separation :
    27*(2-1)-1*(2-1)-adapt 2 1*1 = 3/17 ∧
    27*(2-1)-1*(2-1)-adapt 2 1*1-saving 2-credit 2 1 = 0 := by
  norm_num [adapt,saving,credit,G,base]

lemma lower (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Pstar x := by
  have hg : 0 ≤ G x := by
    unfold G
    split
    · unfold base; positivity
    · rename_i he
      exact add_nonneg (by unfold base; positivity)
        (mul_nonneg (by linarith [slope_bounds.1]) (by linarith))
  exact add_nonneg hx (le_min (by unfold base; positivity) hg)

/-- Variables n and t represent the two mean-crossing times.
    A is the earlier value a(n), u and v are the two clipped areas. -/
theorem crossing (h r n t A u v : ℝ) (hh : 0 < h) (hlo : 3*h ≤ r)
    (hhi : r ≤ 5*h) (hn : h ≤ n) (ht : n ≤ t) (ha : A ≤ h*n+n)
    (hu' : u ≤ h*n) (hv : 0 ≤ v) (hv' : v ≤ r*t) :
    let X := 27*u/(h*n)
    let Y := 27*v/(r*t)
    let q := 27*h*n/(r*t)
    let E := 27*(v-u)+h*n-r*t
    let U := v-r*(n-1)+2*A
    26*log q + Pstar Y ≤ Pstar X +
      (27*(E-adapt Y q*U)/(r*t)-saving Y-credit X q) + 1701/h := by
  have hr : 0 < r := by linarith
  have hn' : 0 < n := by linarith
  have ht' : 0 < t := by linarith
  have pr : 0 < r*t := by positivity
  let q := 27*h*n/(r*t)
  have pq : 0 < q := by unfold q; positivity
  have hq : q ≤ 9 := by
    unfold q
    apply (div_le_iff₀ pr).2
    nlinarith [mul_le_mul_of_nonneg_right hlo hn'.le,mul_le_mul_of_nonneg_left ht hr.le]
  have hs : 27*(v-r*(n-1)+2*A)/(r*t) ≤ 27*v/(r*t)-q+63/h := by
    unfold q
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hlo hn'.le,
      mul_le_mul_of_nonneg_right hlo ht'.le,
      mul_le_mul_of_nonneg_left ht hh.le,
      mul_le_mul_of_nonneg_left ha hh.le,
      mul_le_mul_of_nonneg_left hhi hh.le,
      mul_le_mul_of_nonneg_left hn hh.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo hn'.le) hh.le]
  have h1 := adaptive_step (27*u/(h*n)) (27*v/(r*t)) q (63/h)
    (27*(v-r*(n-1)+2*A)/(r*t))
    ((div_le_iff₀ (by positivity : 0 < h*n)).2 (by nlinarith))
    (by positivity) ((div_le_iff₀ pr).2 (by nlinarith)) pq hq (by positivity) hs
  dsimp only
  apply le_trans h1
  apply le_of_eq
  change Pstar _ + (27*(_-1)-q*(_-1)-adapt _ q*_-saving _-credit _ q)+_ =
    Pstar _ + (27*(_-adapt _ q*_)/_-saving _-credit _ q)+_
  have e : q*(27*u/(h*n)-1) = (729*u-27*h*n)/(r*t) := by
    unfold q
    field_simp
    ring
  rw [e]
  field_simp
  ring

#print axioms signed_step
#print axioms optimal
#print axioms adaptive_step
#print axioms adaptive_total
#print axioms separation
#print axioms crossing
end
end EchoRebate
