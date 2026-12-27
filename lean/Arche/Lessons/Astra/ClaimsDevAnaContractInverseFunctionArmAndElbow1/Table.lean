import Mathlib
open Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow1.Table

def dx (z : ℝ × ℝ) := 1.2 - (cos z.1 + cos (z.1+z.2))
def dy (z : ℝ × ℝ) := 1.1 - (sin z.1 + sin (z.1+z.2))
-- The two rows of the inverse in m1 send (dx,dy) to (dy,-dx-dy).
def arm : ℕ → ℝ × ℝ
  | 0 => (0,π/2)
  | n+1 => let z := arm n; (z.1 + dy z, z.2 - dx z - dy z)

def err (n : ℕ) := 250 * √(dx (arm n)^2 + dy (arm n)^2)
-- Track the shoulder angle and the forearm angle relative to the vertical.
-- This keeps both trigonometric arguments in the alternating-series range.
def near (n : ℕ) (a t r : ℝ) : Prop :=
  |(arm n).1 - a| ≤ r ∧ |((arm n).1 + (arm n).2 - π/2) - t| ≤ r

def cp (x : ℝ) := ∑ m ∈ Finset.range 5, (-1:ℝ)^m * x^(2*m) / (Nat.factorial (2*m) : ℝ)
def sp (x : ℝ) := ∑ m ∈ Finset.range 5, (-1:ℝ)^m * x^(2*m+1) / (Nat.factorial (2*m+1) : ℝ)
def tol : ℝ := 0.0000000001

lemma approx {x a r s c : ℝ} (h : |x-a| ≤ r) (ha : |a| ≤ 1)
    (hs : |sp a - s| + |a|^11 / 39916800 ≤ tol)
    (hc : |cp a - c| + |a|^10 / 3628800 ≤ tol) :
    |sin x - s| ≤ r+tol ∧ |cos x - c| ≤ r+tol := by
  have u : |sin a - sp a| ≤ |a|^11 / 39916800 := by
    simpa only [sp,show 2*5+1 = 11 by rfl,show Nat.factorial 11 = 39916800 by decide,
      Nat.cast_ofNat] using Real.abs_sin_sub_sum_range_le ha 5
  have v : |cos a - cp a| ≤ |a|^10 / 3628800 := by
    simpa only [cp,show 2*5 = 10 by rfl,show Nat.factorial 10 = 3628800 by decide,
      Nat.cast_ofNat] using Real.abs_cos_sub_sum_range_le ha 5
  constructor
  · exact (abs_sub_le _ (sin a) _).trans (add_le_add ((Real.abs_sin_sub_sin_le x a).trans h)
      ((abs_sub_le _ (sp a) _).trans (by linarith)))
  · exact (abs_sub_le _ (cos a) _).trans (add_le_add ((Real.abs_cos_sub_cos_le x a).trans h)
      ((abs_sub_le _ (cp a) _).trans (by linarith)))

-- At centres a,t use sine/cosine estimates (s,c),(u,v). The residual
-- lies within q of (x,y) in each coordinate. Test the squared error
-- against the rounding endpoints l,j and propagate radius w to (b,m).
lemma frame {n : ℕ} {a t r : ℝ} (h : near n a t r) (s c u v x y q b m w l j : ℝ)
    (hs : |sp a - s| + |a|^11 / 39916800 ≤ tol)
    (hc : |cp a - c| + |a|^10 / 3628800 ≤ tol)
    (hu : |sp t - u| + |t|^11 / 39916800 ≤ tol)
    (hv : |cp t - v| + |t|^10 / 3628800 ≤ tol)
    (ha : |a| ≤ 1) (ht : |t| ≤ 1)
    (hx : |1.2-c+u-x| + 2*(r+tol) ≤ q)
    (hy : |1.1-s-v-y| + 2*(r+tol) ≤ q)
    (hb : |a+y-b| + r+q ≤ w) (hw : |t-x-m| + r+q ≤ w)
    (px : 0 < x-q) (py : 0 < y-q)
    (_pl : 0 < l) (pj : 0 < j)
    (lo : l^2 < 250^2*((x-q)^2+(y-q)^2))
    (hi : 250^2*((x+q)^2+(y+q)^2) < j^2) :
    (l < err n ∧ err n < j) ∧ near (n+1) b m w := by
  let z := arm n
  let T := z.1+z.2-π/2
  obtain ⟨h₁,h₂⟩ := approx h.1 ha hs hc
  obtain ⟨h₃,h₄⟩ := approx h.2 ht hu hv
  have cx : dx z = 1.2 - cos z.1 + sin T := by
    unfold dx T
    rw [sin_sub]; simp; ring
  have cy : dy z = 1.1 - sin z.1 - cos T := by
    unfold dy T
    rw [cos_sub]; simp; ring
  have ex : x-q ≤ dx z ∧ dx z ≤ x+q := by
    rw [cx]
    constructor <;> linarith only [abs_le.mp h₂,abs_le.mp h₃,abs_le.mp
      (show |1.2-c+u-x| ≤ q-2*(r+tol) by linarith)]
  have ey : y-q ≤ dy z ∧ dy z ≤ y+q := by
    rw [cy]
    constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₄,abs_le.mp
      (show |1.1-s-v-y| ≤ q-2*(r+tol) by linarith)]
  constructor
  · have eq : err n ^ 2 = 250^2*(dx z^2+dy z^2) := by
      rw [err,mul_pow,Real.sq_sqrt (by positivity)]
    have ep : 0 ≤ err n := by unfold err; positivity
    have e1 := pow_le_pow_left₀ px.le ex.1 2
    have e2 := pow_le_pow_left₀ py.le ey.1 2
    have e3 := pow_le_pow_left₀ (px.le.trans ex.1) ex.2 2
    have e4 := pow_le_pow_left₀ (py.le.trans ey.1) ey.2 2
    constructor <;> nlinarith only [lo,hi,eq,e1,e2,e3,e4,ep,_pl,pj]
  · have aa := abs_le.mp h.1
    have tt := abs_le.mp h.2
    have bb := abs_le.mp (show |a+y-b| ≤ w-r-q by linarith)
    have ww := abs_le.mp (show |t-x-m| ≤ w-r-q by linarith)
    unfold near
    rw [arm]
    dsimp only
    unfold z at *
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [aa,tt,bb,ww,ex,ey]


set_option maxHeartbeats 2000000 in
private lemma row0 : (55.85 < err 0 ∧ err 0 < 55.95) ∧
    near 1 0.10000000000 (-0.20000000000) 0.00000000050 := by
  have prev : near 0 0.00000000000 0.00000000000 0.00000000000 := by norm_num [near,arm]
  apply frame prev 0.00000000000 1.00000000000 0.00000000000 1.00000000000 0.20000000000 0.10000000000 0.00000000040 0.10000000000 (-0.20000000000) 0.00000000050
  all_goals norm_num [sp,cp,tol,Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 2000000 in
private lemma row1 : (5.25 < err 1 ∧ err 1 < 5.35) ∧
    near 2 0.12010000551 (-0.20632650393) 0.00000000200 := by
  have prev : near 1 0.10000000000 (-0.20000000000) 0.00000000050 := row0.2
  apply frame prev 0.09983341665 0.99500416528 (-0.19866933080) 0.98006657784 0.00632650393 0.02010000551 0.00000000140 0.12010000551 (-0.20632650393) 0.00000000200
  all_goals norm_num [sp,cp,tol,Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 2000000 in
private lemma row2 : (0.675 < err 2 ∧ err 2 < 0.685) ∧
    near 3 0.12149842191 (-0.20866413625) 0.00000000650 := by
  have prev : near 2 0.12010000551 (-0.20632650393) 0.00000000200 := row1.2
  apply frame prev 0.11981149303 0.99279665901 (-0.20486570866) 0.97879009058 0.00233763233 0.00139841640 0.00000000440 0.12149842191 (-0.20866413625) 0.00000000650
  all_goals norm_num [sp,cp,tol,Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 2000000 in
private lemma row3 : (0.125 < err 3 ∧ err 3 < 0.135) ∧
    near 4 0.12199018736 (-0.20888279610) 0.00000002000 := by
  have prev : near 3 0.12149842191 (-0.20866413625) 0.00000000650 := row2.2
  apply frame prev 0.12119971855 0.99262814197 (-0.20715319819) 0.97830851600 0.00021865984 0.00049176545 0.00000001340 0.12199018736 (-0.20888279610) 0.00000002000
  all_goals norm_num [sp,cp,tol,Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 2000000 in
private lemma row4 : (0.015 < err 4 ∧ err 4 < 0.025) ∧
    near 5 0.12203914673 (-0.20894726596) 0.00000006050 := by
  have prev : near 4 0.12199018736 (-0.20888279610) 0.00000002000 := row3.2
  apply frame prev 0.12168784410 0.99256842011 (-0.20736711002) 0.97826319653 0.00006446987 0.00004895937 0.00000004040 0.12203914673 (-0.20894726596) 0.00000006050
  all_goals norm_num [sp,cp,tol,Finset.sum_range_succ,Nat.factorial]

theorem rounded :
    (55.85 < err 0 ∧ err 0 < 55.95) ∧
    (5.25 < err 1 ∧ err 1 < 5.35) ∧
    (0.675 < err 2 ∧ err 2 < 0.685) ∧
    (0.125 < err 3 ∧ err 3 < 0.135) ∧
    (0.015 < err 4 ∧ err 4 < 0.025) :=
  ⟨row0.1,row1.1,row2.1,row3.1,row4.1⟩

end Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow1.Table
