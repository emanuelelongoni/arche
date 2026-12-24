import Arche.Lessons.CharacteristicClasses.Turning

/-! A continuous map from the triangle to the closed unit disc that runs once around the circle in
the positive direction on the border: for Step 5 of top.bundles.line-classes.proof. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Real ComplexConjugate
local notation "I" => unitInterval
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.Disc
open Function Arche.Lessons.Singular.Chains Arche.Lessons.CharacteristicClasses.Turning
open Arche.Lessons.Loops.Lifting (e)

lemma e_neg (a : ℝ) : e (-a) = (e a)⁻¹ := by
  rw [← zero_sub,Arche.Lessons.Loops.Lifting.esub,Arche.Lessons.Loops.Lifting.e0,one_div]
lemma ang_conj {z : ℂ} {a : ℝ} (h : Ang z a) : Ang (conj z) (-a) := by
  unfold Ang at *
  rw [e_neg,Circle.coe_inv_eq_conj,Complex.norm_conj]
  exact (congrArg conj h).trans (by rw [map_mul,Complex.conj_ofReal])
lemma turn_conj {γ : I → ℂ} {x : ℝ} (h : Turn γ x) : Turn (fun s => conj (γ s)) (-x) := by
  obtain ⟨a,ha,ha',rfl⟩ := h
  exact ⟨fun s => -a s,ha.neg,fun s => ang_conj (ha' s),by ring⟩
lemma turn_const {z : ℂ} (h : z ≠ 0) : Turn (fun _ => z) 0 := by
  obtain ⟨a,ha⟩ := ang_exists h
  exact ⟨fun _ => a,continuous_const,fun _ => ha,sub_self a⟩
lemma turn_pos {r : I → ℝ} (h : ∀ s, 0 < r s) : Turn (fun s => (r s : ℂ)) 0 := by
  refine ⟨fun _ => 0,continuous_const,fun s => ?_,sub_self _⟩
  simp [Ang,Arche.Lessons.Loops.Lifting.e0,abs_of_pos (h s)]

/-- A third root of unity. -/
def ω : ℂ := ⟨-1/2,√3/2⟩
/-- The corners of a regular triangle. -/
def cor : Fin 3 → ℂ := ![1,ω,conj ω]
/-- The affine map to the regular triangle. -/
def L (z : Δ 3) : ℂ := (z.1 0 : ℂ) * 1 + (z.1 1 : ℂ) * ω + (z.1 2 : ℂ) * conj ω
def q (z : Δ 3) : ℝ := Complex.normSq (L z) + z.1 0 * z.1 1 * z.1 2
lemma s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
lemma L_sq (z : Δ 3) : Complex.normSq (L z) =
    ((z.1 0 - z.1 1)^2 + (z.1 1 - z.1 2)^2 + (z.1 0 - z.1 2)^2) / 2 := by
  rw [Complex.normSq_apply]
  simp only [L,ω,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im]
  linear_combination ((z.1 1 - z.1 2)^2 / 4) * s3
lemma q_pos (z : Δ 3) : 0 < q z := by
  have h := z.2.2
  rw [Fin.sum_univ_three] at h
  have h0 := z.2.1 0; have h1 := z.2.1 1; have h2 := z.2.1 2
  have hp : 0 ≤ z.1 0 * z.1 1 * z.1 2 := by positivity
  rw [q,L_sq]
  by_contra hn
  have a := sq_nonneg (z.1 0 - z.1 1); have b := sq_nonneg (z.1 1 - z.1 2); have c := sq_nonneg (z.1 0 - z.1 2)
  have a' : z.1 0 - z.1 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have b' : z.1 1 - z.1 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have e0 : z.1 0 = 1/3 := by linarith
  have e1 : z.1 1 = 1/3 := by linarith
  have e2 : z.1 2 = 1/3 := by linarith
  rw [e0,e1,e2] at hn
  norm_num at hn
lemma continuous_L : Continuous L := by
  have h (i : Fin 3) : Continuous fun z : Δ 3 => (z.1 i : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtypeVal)
  exact (((h 0).mul continuous_const).add ((h 1).mul continuous_const)).add ((h 2).mul continuous_const)
lemma continuous_q : Continuous q := by
  have h (i : Fin 3) : Continuous fun z : Δ 3 => z.1 i := (continuous_apply i).comp continuous_subtypeVal
  exact (Complex.continuous_normSq.comp continuous_L).add (((h 0).mul (h 1)).mul (h 2))
/-- The map to the disc. -/
def D : C(Δ 3,ℂ) := ⟨fun z => L z * (((√(q z))⁻¹ : ℝ) : ℂ),continuous_L.mul
  (Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp continuous_q).inv₀ fun z => (Real.sqrt_pos.mpr (q_pos z)).ne'))⟩
lemma D_sq (z : Δ 3) : ‖D z‖^2 = Complex.normSq (L z) / q z := by
  change ‖L z * _‖^2 = _
  rw [norm_mul,mul_pow,Complex.sq_norm,Complex.norm_real,norm_inv,inv_pow,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (q_pos z).le,div_eq_mul_inv]
lemma D_le (z : Δ 3) : ‖D z‖ ≤ 1 := by
  rw [← abs_of_nonneg (norm_nonneg (D z)),← sq_le_one_iff_abs_le_one,D_sq,div_le_one (q_pos z)]
  have h0 := z.2.1 0; have h1 := z.2.1 1; have h2 := z.2.1 2
  have hp : 0 ≤ z.1 0 * z.1 1 * z.1 2 := by positivity
  unfold q; linarith
lemma D_border {z : Δ 3} (h : z ∈ border) : ‖D z‖ = 1 := by
  have hp : z.1 0 * z.1 1 * z.1 2 = 0 := by
    obtain ⟨i,hi⟩ := h
    fin_cases i
    · have : z.1 0 = 0 := hi
      rw [this]; ring
    · have : z.1 1 = 0 := hi
      rw [this]; ring
    · have : z.1 2 = 0 := hi
      rw [this]; ring
  have hq : q z = Complex.normSq (L z) := by rw [q,hp,add_zero]
  have := D_sq z
  rw [← hq,div_self (q_pos z).ne'] at this
  rwa [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,one_pow]

lemma edge_at (a b : Fin 3) (s : I) (i : Fin 3) : (edge a b s).1 i =
    (1 - (s:ℝ)) * (Pi.single a (1:ℝ) : Fin 3 → ℝ) i + (s:ℝ) * (Pi.single b (1:ℝ) : Fin 3 → ℝ) i := by
  change ∑ j : Fin 2, (ed s).1 j * (corner (![a,b] j) : Δ 3).1 i = _
  rw [Fin.sum_univ_two]; rfl
/-- The segment from `1` to `ω`. -/
def seg (s : I) : ℂ := (1 - (s:ℝ) : ℝ) * 1 + (s:ℝ) * ω
lemma ω_sq : ω * ω = conj ω := by
  apply Complex.ext
  · simp only [ω,Complex.mul_re,Complex.conj_re]; linear_combination (-1/4) * s3
  · simp only [ω,Complex.mul_im,Complex.conj_im]; ring
lemma ω_ne : ω ≠ 0 := fun h => by have := congrArg Complex.re h; norm_num [ω] at this
lemma L01 (s : I) : L (edge 0 1 s) = seg s := by simp [L,edge_at,seg]
lemma L12 (s : I) : L (edge 1 2 s) = ω * seg s := by
  simp only [L,edge_at,seg,← ω_sq]; simp; ring
lemma L02 (s : I) : L (edge 0 2 s) = conj (seg s) := by
  simp only [L,edge_at,seg]; simp

lemma ω_polar : ω = Complex.cos ((2*π/3 : ℝ)) + Complex.sin ((2*π/3 : ℝ)) * Complex.I := by
  have h : (2*π/3 : ℝ) = π - π/3 := by ring
  rw [h,← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_three,Real.sin_pi_div_three]
  apply Complex.ext
  · simp [ω]; norm_num
  · simp [ω]
lemma ang_arg {z : ℂ} : Ang z (z.arg / (2*π)) := by
  have : (e (z.arg / (2*π)) : ℂ) = Complex.exp (z.arg * Complex.I) := by
    change (Circle.exp _ : ℂ) = _
    rw [Circle.coe_exp,div_mul_cancel₀ _ (by positivity)]
  rw [Ang,this,Complex.norm_mul_exp_arg_mul_I]
lemma seg_turn : Turn seg (1/3) := by
  have hs (s : I) : seg s ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    have hr : (seg s).re = 1 - (s:ℝ) - s/2 := by simp [seg,ω]; ring
    have hi : (seg s).im = s * (√3/2) := by simp [seg,ω]
    rw [hr,hi]
    by_cases h : (s:ℝ) = 0
    · left; rw [h]; norm_num
    · right
      have : √3 ≠ 0 := fun h => by have := s3; rw [h] at this; norm_num at this
      exact mul_ne_zero h (div_ne_zero this two_ne_zero)
  have hc : Continuous seg := by unfold seg; fun_prop
  refine ⟨fun s => (seg s).arg / (2*π),?_,fun s => ang_arg,?_⟩
  · refine Continuous.div_const ?_ _
    exact continuous_iff_continuousAt.mpr fun s => (Complex.continuousAt_arg (hs s)).comp hc.continuousAt
  · have h1 : seg 1 = ω := by simp [seg]
    have h0 : seg 0 = 1 := by simp [seg]
    have : ω.arg = 2*π/3 := by
      rw [ω_polar]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
    change (seg 1).arg / (2*π) - (seg 0).arg / (2*π) = _
    rw [h1,h0,this,Complex.arg_one]
    field_simp
    norm_num

/-- `D` runs once around the circle in the positive direction. -/
theorem D_turn : Turn (D ∘ bord) 1 := by
  have r (z : Δ 3) : 0 < (√(q z))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (q_pos z))
  have t {a b x} {γ : I → ℂ} (h : ∀ s, L (edge a b s) = γ s) (g : Turn γ x) : Turn (D ∘ edge a b) x := by
    have := turn_mul g (turn_pos fun s => r (edge a b s))
    rw [add_zero] at this
    refine (congrArg (fun γ => Turn γ _) (funext fun s => ?_)).mp this
    rw [← h]; rfl
  have nz (a : Fin 3) : D (corner a) ≠ 0 := fun h => by
    have := D_border (z := corner a) (by
      obtain ⟨j,hj⟩ := exists_ne a
      exact ⟨j,by simp [corner,hj]⟩)
    rw [h,norm_zero] at this; exact zero_ne_one this
  have t₁ := t L01 seg_turn
  have t₂ := t L12 (turn_mul (turn_const ω_ne) seg_turn)
  have t₃ := t L02 (turn_conj seg_turn)
  have := turn_trans (nz 2) (turn_trans (nz 1) t₁ t₂) (turn_symm t₃)
  rwa [show (1/3 + (0 + 1/3) + - -(1/3) : ℝ) = 1 by norm_num] at this
end Arche.Lessons.CharacteristicClasses.Disc
