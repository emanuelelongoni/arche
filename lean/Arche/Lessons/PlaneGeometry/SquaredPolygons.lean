import Mathlib

noncomputable section
namespace Arche.Lessons.PlaneGeometry.SquaredPolygons

open Complex

def grid (z : ℂ) := ∃ x y : ℤ, z.re = x ∧ z.im = y

lemma diff {z w} (h : grid z) (k : grid w) : grid (z-w) := by
  obtain ⟨a,b,p,q⟩ := h
  obtain ⟨c,d,r,s⟩ := k
  exact ⟨a-c,b-d,by simp [p,r],by simp [q,s]⟩

lemma quarter {z w} (h : grid z) (k : grid w) : grid (z+I*w) := by
  obtain ⟨a,b,p,q⟩ := h
  obtain ⟨c,d,r,s⟩ := k
  exact ⟨a-d,b+c,by simp [p,s,sub_eq_add_neg],by simp [q,r]⟩

lemma integral {z} (h : grid z) : ∃ n : ℕ, ‖z‖^2 = n := by
  obtain ⟨a,b,p,q⟩ := h
  refine ⟨(a^2+b^2).toNat,?_⟩
  rw [← normSq_eq_norm_sq,normSq_apply,p,q,← Int.cast_natCast,
    Int.toNat_of_nonneg (by positivity)]
  push_cast
  ring

def root (n : ℕ) := exp (2*Real.pi*I/n)
def polygon (n : ℕ) (m w : ℂ) :=
  w ≠ 0 ∧ ∀ k : ℕ, grid (m+root n^k*w)

lemma square : ∃ m w, polygon 4 m w := by
  have e : root 4 = I := by
    unfold root
    push_cast
    rw [show 2*(Real.pi:ℂ)*I/4 = ↑(Real.pi/2)*I by push_cast; ring,
      exp_mul_I,← ofReal_cos,← ofReal_sin,Real.cos_pi_div_two,Real.sin_pi_div_two]
    simp
  refine ⟨0,1,one_ne_zero,?_⟩
  intro k
  simp only [e,mul_one,zero_add]
  induction k with
  | zero => exact ⟨1,0,by simp,by simp⟩
  | succ k ih =>
    simpa [pow_succ'] using quarter (z := 0) ⟨0,0,by simp,by simp⟩ ih

-- Consecutive sides of an equilateral lattice triangle would have quotient
-- a primitive cube root with rational imaginary part.
lemma triangle (m w ρ : ℂ) (hw : w ≠ 0) (p : IsPrimitiveRoot ρ 3)
    (a : grid (m+w)) (b : grid (m+ρ*w)) (c : grid (m+ρ^2*w)) : False := by
  let u := (ρ-1)*w
  have nz : u ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (p.ne_one (by decide))) hw
  have gu : grid u := by
    rw [show u = (m+ρ*w)-(m+w) by unfold u; ring]
    exact diff b a
  have gv : grid (ρ*u) := by
    rw [show ρ*u = (m+ρ^2*w)-(m+ρ*w) by unfold u; ring]
    exact diff c b
  obtain ⟨x,y,hx,hy⟩ := gu
  obtain ⟨z,t,hz,ht⟩ := gv
  have eq : ρ = (ρ*u)/u := (mul_div_cancel_right₀ _ nz).symm
  have rat : ∃ q : ℚ, (q:ℝ) = ρ.im := by
    refine ⟨((t:ℚ)*x-z*y)/(x*x+(y:ℚ)*y),?_⟩
    rw [eq,div_im,normSq_apply,hz,ht,hx,hy]
    push_cast
    ring
  have poly := p.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ,pow_two,Complex.ext_iff] at poly
  have norm : ρ.re*ρ.re+ρ.im*ρ.im = 1 := by
    rw [← normSq_apply,normSq_eq_norm_sq,p.norm'_eq_one (by decide),one_pow]
  have re : ρ.re = -1/2 := by
    have ne := p.ne_one (by decide)
    by_contra h
    have i : ρ.im = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr h)
      linarith [poly.2]
    apply ne
    apply Complex.ext
    · simp only [one_re]; rw [i] at norm poly; nlinarith [poly.1]
    · exact i
  have sq : |2*ρ.im| = Real.sqrt 3 := by
    apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,Real.sq_sqrt (by norm_num)]
    rw [re] at norm
    linarith
  obtain ⟨q,hq⟩ := rat
  have irr : Irrational (Real.sqrt 3) := by
    simpa using (show Nat.Prime 3 by decide).irrational_sqrt
  exact irr ⟨|2*q|,by push_cast; rw [hq,sq]⟩

def factor (n : ℕ) := 1+I*(root n-1)

lemma shrink (n : ℕ) (h : 4 < n) : factor n ≠ 0 ∧ ‖factor n‖^2 < 1 := by
  let φ : ℝ := 2*Real.pi/n
  have hn : (4:ℝ) < n := by exact_mod_cast h
  have lo : 0 < φ := by unfold φ; positivity
  have hi : φ < Real.pi/2 := by
    unfold φ
    rw [div_lt_iff₀ (by linarith : 0 < (n:ℝ))]
    nlinarith [Real.pi_pos]
  have s := Real.sin_pos_of_pos_of_lt_pi lo (by linarith)
  have c := Real.cos_pos_of_mem_Ioo (show φ ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2)
    from ⟨by linarith,hi⟩)
  have unit := Real.sin_sq_add_cos_sq φ
  have rootEq : root n = (Real.cos φ : ℂ)+Real.sin φ*I := by
    unfold root
    rw [show 2*(Real.pi:ℂ)*I/n = (φ:ℂ)*I by unfold φ; push_cast; ring,
      exp_mul_I,ofReal_cos,ofReal_sin]
  have formula : ‖factor n‖^2 = (1-Real.sin φ)^2+(1-Real.cos φ)^2 := by
    rw [← normSq_eq_norm_sq,normSq_apply]
    simp [factor,rootEq,-ofReal_sin,-ofReal_cos]
    ring
  have sum : 1 < Real.sin φ + Real.cos φ := by
    nlinarith [mul_pos s c]
  constructor
  · intro e
    rw [e,norm_zero] at formula
    have a : 1-Real.sin φ = 0 := by nlinarith [sq_nonneg (1-Real.cos φ)]
    have b : 1-Real.cos φ = 0 := by nlinarith [sq_nonneg (1-Real.sin φ)]
    nlinarith
  · rw [formula]
    nlinarith

lemma descend (n : ℕ) (h : 4 < n) (existsP : ∃ m w, polygon n m w) : False := by
  classical
  let side := fun w : ℂ => (root n-1)*w
  let P := fun j : ℕ => ∃ m w, polygon n m w ∧ ‖side w‖^2 = j
  have size (m w) (g : polygon n m w) : ∃ j : ℕ, ‖side w‖^2 = j := by
    apply integral
    rw [show side w = (m+root n^1*w)-(m+root n^0*w) by unfold side; ring]
    exact diff (g.2 1) (g.2 0)
  have ex : ∃ j, P j := by
    obtain ⟨m,w,g⟩ := existsP
    obtain ⟨j,e⟩ := size m w g
    exact ⟨j,m,w,g,e⟩
  obtain ⟨m,w,g,e⟩ := Nat.find_spec ex
  obtain ⟨nz,small⟩ := shrink n h
  have smaller : polygon n m (factor n*w) := by
    refine ⟨mul_ne_zero nz g.1,fun k => ?_⟩
    have construction := quarter (g.2 k) (diff (g.2 (k+1)) (g.2 k))
    rw [show m+root n^k*(factor n*w) =
      m+root n^k*w+I*((m+root n^(k+1)*w)-(m+root n^k*w)) by
        unfold factor; ring]
    exact construction
  obtain ⟨j,ej⟩ := size _ _ smaller
  have least : (Nat.find ex : ℝ) ≤ j := by
    exact_mod_cast Nat.find_min' ex (show P j from ⟨_,_,smaller,ej⟩)
  have pos : 0 < ‖side w‖^2 := by
    have nz' : side w ≠ 0 := mul_ne_zero (sub_ne_zero.mpr
      ((isPrimitiveRoot_exp n (by omega)).ne_one (by omega))) g.1
    positivity
  rw [← e,← ej,show side (factor n*w) = factor n*side w by unfold side; ring,
    norm_mul (factor n),mul_pow ‖factor n‖] at least
  exact (not_lt.mpr least) (by nlinarith)

/-- x.geo.plane.squared-polygons.solution -/
theorem onlySquare (n : ℕ) (hn : 3 ≤ n) : (∃ m w, polygon n m w) ↔ n = 4 := by
  refine ⟨?_,fun h => h.symm ▸ square⟩
  rintro ⟨m,w,g⟩
  by_cases cases : n = 3 ∨ n = 6
  · exfalso
    obtain ⟨k,hk⟩ : ∃ k : ℕ, n = k*3 := by
      rcases cases with h|h
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    have p : IsPrimitiveRoot (root n ^ k) 3 :=
      (isPrimitiveRoot_exp n (by omega)).pow (by omega) hk
    exact triangle m w _ g.1 p (by simpa using g.2 0) (g.2 k)
      (by rw [← pow_mul]; exact g.2 _)
  · by_contra ne
    exact descend n (by omega) ⟨m,w,g⟩

end Arche.Lessons.PlaneGeometry.SquaredPolygons
