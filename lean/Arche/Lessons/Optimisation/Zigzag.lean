import Mathlib
namespace Arche.Lessons.Optimisation.Zigzag
noncomputable section
variable (m L : ℝ)
def f (x y : ℝ) := (m*x^2 + L*y^2)/2
def q := (L-m)/(L+m)
def line (x y s : ℝ) := f m L (x-s*(m*x)) (y-s*(L*y))

variable {m L : ℝ}
lemma search (hm : 0 < m) (hl : m < L) (c d : ℝ) (hd : d^2 = c^2) (hc : c ≠ 0) :
    let a := 2/(m+L)
    0 < a ∧ (∀ s : ℝ, line m L (c/m) (d/L) a ≤ line m L (c/m) (d/L) s) ∧
    (∀ s : ℝ, line m L (c/m) (d/L) s ≤ line m L (c/m) (d/L) a → s = a) := by
  have hp := hm.trans hl
  let a := 2/(m+L)
  have form : line m L (c/m) (d/L) = fun s =>
      c^2/2 * ((1-s*m)^2/m + (1-s*L)^2/L) := by
    ext s
    unfold line f
    field_simp
    ring_nf
    rw [hd]
    ring
  have slope (s : ℝ) : HasDerivAt (line m L (c/m) (d/L))
      (c^2/2 * (-4+2*s*(m+L))) s := by
    rw [form]
    have h := (((((hasDerivAt_id' s).mul_const m).const_sub 1).pow 2).div_const m).add
      ((((hasDerivAt_id' s).mul_const L).const_sub 1).pow 2 |>.div_const L)
    convert h.const_mul (c^2/2) using 1
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul]
    field_simp
    ring
  have root : -4+2*a*(m+L) = 0 := by unfold a; field_simp; ring
  have stationary := slope a
  rw [root,mul_zero] at stationary
  have gap (s : ℝ) : line m L (c/m) (d/L) s - line m L (c/m) (d/L) a =
      c^2/2*(m+L)*(s-a)^2 := by
    rw [form]
    unfold a
    field_simp
    ring
  refine ⟨by positivity,fun s => sub_nonneg.mp ((gap s).symm ▸ (by positivity :
    0 ≤ c^2/2*(m+L)*(s-a)^2)),?_⟩
  intro s h
  by_contra ne
  have u := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  have v : 0 < c^2/2*(m+L)*(s-a)^2 := by positivity
  rw [← gap] at v
  exact v.not_ge (sub_nonpos.mpr h)

/-- x.ana.optimisation.zigzag.solution, exact ray minimisation and objective ratio. -/
theorem zigzag (hm : 0 < m) (hl : m < L) (x y s : ℕ → ℝ)
    (hx : x 0 = 1/m) (hy : y 0 = 1/L)
    (best : ∀ k t, 0 ≤ t → line m L (x k) (y k) (s k) ≤ line m L (x k) (y k) t)
    (ux : ∀ k, x (k+1) = x k-s k*(m*x k)) (uy : ∀ k, y (k+1) = y k-s k*(L*y k))
    (k : ℕ) :
    x k = q m L ^ k/m ∧ y k = (-q m L)^k/L ∧
    f m L (x (k+1)) (y (k+1)) = q m L ^ 2 * f m L (x k) (y k) := by
  have hp := hm.trans hl
  have hq : 0 < q m L := div_pos (sub_pos.mpr hl) (by positivity)
  have pts (n : ℕ) : x n = q m L ^ n/m ∧ y n = (-q m L)^n/L := by
    induction n with
    | zero => simp [hx,hy]
    | succ n ih =>
      have u := search hm hl (q m L ^ n) ((-q m L)^n)
        (by rw [← pow_mul, Nat.mul_comm, pow_mul,neg_sq,← pow_mul,Nat.mul_comm,pow_mul])
        (by positivity)
      have b := best n _ u.1.le
      rw [ih.1,ih.2] at b
      have a := u.2.2 _ b
      rw [ux,uy,a,ih.1,ih.2,pow_succ,pow_succ]
      have r : 1-2/(m+L)*m = q m L := by unfold q; field_simp; ring
      have t : 1-2/(m+L)*L = -q m L := by unfold q; field_simp; ring
      constructor
      · linear_combination (q m L ^ n/m)*r
      · linear_combination ((-q m L)^n/L)*t
  refine ⟨(pts k).1,(pts k).2,?_⟩
  rw [(pts k).1,(pts k).2,(pts (k+1)).1,(pts (k+1)).2,pow_succ,pow_succ]
  unfold f
  ring

/-- x.ana.optimisation.zigzag.solution, two CG updates from the given start. -/
theorem cg (hm : 0 < m) (hl : m < L) :
    let a := 2/(m+L)
    let r := -1+a*m
    let t := -1+a*L
    let b := (r^2+t^2)/2
    let u := r-b
    let v := t-b
    let d := (r^2+t^2)/(m*u^2+L*v^2)
    1/m-a+d*u = 0 ∧ 1/L-a+d*v = 0 := by
  have hp := hm.trans hl
  dsimp
  have diff : m-L ≠ 0 := sub_ne_zero.mpr hl.ne
  generalize he : -1+2/(m+L)*m = r
  generalize ht : -1+2/(m+L)*L = t
  have e : r = (m-L)/(m+L) := by rw [← he]; field_simp; ring
  have g : t = -r := by rw [← ht,e]; field_simp; ring
  rw [g,neg_sq]
  have nz : r ≠ 0 := by rw [e]; exact div_ne_zero diff (by positivity)
  have nu : r-r^2 ≠ 0 := by
    rw [show r-r^2 = r*(2*L/(m+L)) by rw [e]; field_simp; ring]
    exact mul_ne_zero nz (by positivity)
  rw [show (r^2+r^2)/2 = r^2 by ring]
  have den : 0 < m*(r-r^2)^2+L*(-r-r^2)^2 := by positivity
  have alpha : (r^2+r^2)/(m*(r-r^2)^2+L*(-r-r^2)^2) = (m+L)/(2*m*L) := by
    apply (div_eq_div_iff den.ne' (by positivity)).mpr
    rw [e]
    field_simp
    ring
  rw [alpha]
  constructor <;> field_simp <;> rw [e] <;> field_simp <;> ring


open Real
/-- x.ana.optimisation.zigzag.solution, real threshold for reducing f by exp 2. -/
theorem count (hm : 0 < m) (hl : m < L) :
    ∃ T : ℝ, (L-m)/(2*m) ≤ T ∧ T ≤ (L+m)/(2*m) ∧
      ∀ k : ℕ, (q m L ^ 2)^k ≤ exp (-2) ↔ T ≤ k := by
  have hp := hm.trans hl
  have hn := sub_pos.mpr hl
  have pos : 0 < q m L := div_pos hn (by positivity)
  have lt : q m L < 1 := (div_lt_one (by positivity : 0 < L+m)).mpr (by linarith)
  have neg := log_neg pos lt
  have t : 0 < -log (q m L) := by linarith
  refine ⟨1/(-log (q m L)),?_,?_,?_⟩
  · have u := log_le_sub_one_of_pos (inv_pos.mpr pos)
    rw [log_inv] at u
    apply (le_div_iff₀ t).mpr
    apply (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (L-m)/(2*m))).trans
    unfold q
    rw [inv_div]
    exact le_of_eq (by field_simp; ring)
  · apply (div_le_iff₀ t).mpr
    have u := log_le_sub_one_of_pos pos
    calc
      _ = (L+m)/(2*m)*(1-q m L) := by unfold q; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro k
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_pow,log_exp,div_le_iff₀ t]
    push_cast
    constructor <;> intro h <;> linarith
