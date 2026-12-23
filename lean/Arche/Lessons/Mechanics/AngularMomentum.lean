import Arche.Lessons.Mechanics.Poisson
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-!
The bracket of two components of the angular momentum is the third component. If two components
are conserved in a field of forces with a potential, the force is parallel to the position.
-/

open Set Filter Topology Matrix

namespace Arche.Lessons.Mechanics.AngularMomentum

open Shared Poisson

/-- The position in the point `(q, p)` of the phase space. -/
def pos (x : Ix 3 → ℝ) : Fin 3 → ℝ := fun j => x (.inl j)

/-- The momentum in the point `(q, p)` of the phase space. -/
def mom (x : Ix 3 → ℝ) : Fin 3 → ℝ := fun j => x (.inr j)

/-- The components of `L = q × p`. -/
def L (i : Fin 3) (x : Ix 3 → ℝ) : ℝ := (pos x ⨯₃ mom x) i

/-- The energy `|p|²/(2m) + V(q)`. -/
noncomputable def energy (m : ℝ) (V : (Fin 3 → ℝ) → ℝ) (x : Ix 3 → ℝ) : ℝ :=
  (∑ j, mom x j ^ 2) / (2 * m) + V (pos x)

/-- The gradient `∇V(q)`. -/
noncomputable def gradient (V : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => fderiv ℝ V q (Pi.single j 1)

lemma fderiv_minor (a b c d : Ix 3) (x v : Ix 3 → ℝ) :
    fderiv ℝ (fun x : Ix 3 → ℝ => x a * x b - x c * x d) x v =
      x a * v b + v a * x b - (x c * v d + v c * x d) := by
  have p : ∀ i : Ix 3, HasFDerivAt (fun x : Ix 3 → ℝ => x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ix 3 => ℝ) i) x := fun i =>
    hasFDerivAt_apply i x
  have h := ((p a).mul (p b)).sub ((p c).mul (p d))
  have h' : HasFDerivAt (fun x : Ix 3 → ℝ => x a * x b - x c * x d) _ x := h
  rw [h'.fderiv]
  simp
  ring

lemma L_zero : L 0 = fun x => x (.inl 1) * x (.inr 2) - x (.inl 2) * x (.inr 1) := by
  funext x
  simp [L, pos, mom, cross_apply]

lemma L_one : L 1 = fun x => x (.inl 2) * x (.inr 0) - x (.inl 0) * x (.inr 2) := by
  funext x
  simp [L, pos, mom, cross_apply]

lemma L_two : L 2 = fun x => x (.inl 0) * x (.inr 1) - x (.inl 1) * x (.inr 0) := by
  funext x
  simp [L, pos, mom, cross_apply]

lemma L_contDiff (i : Fin 3) {k : WithTop ℕ∞} : ContDiff ℝ k (L i) := by
  fin_cases i
  · change ContDiff ℝ k (L 0)
    rw [L_zero]
    fun_prop
  · change ContDiff ℝ k (L 1)
    rw [L_one]
    fun_prop
  · change ContDiff ℝ k (L 2)
    rw [L_two]
    fun_prop

/-- Step 1: `{L₁, L₂} = L₃`. Only the third index occurs with a position in one factor and a
momentum in the other. -/
lemma bracket_L (x : Ix 3 → ℝ) : bracket (L 0) (L 1) x = L 2 x := by
  rw [bracket, L_zero, L_one, L_two]
  simp only [fderiv_minor, Fin.sum_univ_three]
  simp
  ring

section
variable {m : ℝ} {V : (Fin 3 → ℝ) → ℝ} {W : Set (Fin 3 → ℝ)}

lemma pos_contDiff {k : WithTop ℕ∞} : ContDiff ℝ k pos := by
  unfold pos
  fun_prop

lemma energy_contDiffOn (hV : ContDiffOn ℝ 2 V W) :
    ContDiffOn ℝ 2 (energy m V) (pos ⁻¹' W) := by
  have k : ContDiff ℝ 2 fun x : Ix 3 → ℝ => (∑ j, mom x j ^ 2) / (2 * m) := by
    unfold mom
    fun_prop
  exact k.contDiffOn.add (hV.comp pos_contDiff.contDiffOn fun _ hx => hx)

lemma fderiv_energy (hW : IsOpen W) (hV : ContDiffOn ℝ 2 V W) {x : Ix 3 → ℝ} (hx : pos x ∈ W)
    (v : Ix 3 → ℝ) : fderiv ℝ (energy m V) x v =
      (∑ j, mom x j * mom v j) / m + fderiv ℝ V (pos x) (pos v) := by
  have dpos : HasFDerivAt pos (ContinuousLinearMap.pi fun j =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ix 3 => ℝ) (Sum.inl j)) x :=
    hasFDerivAt_pi.mpr fun j => hasFDerivAt_apply (Sum.inl j) x
  have dV := ((hV.differentiableOn two_ne_zero).differentiableAt
    (hW.mem_nhds hx)).hasFDerivAt.comp x dpos
  have dK := (HasFDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    (hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr j : Ix 3) x).pow 2).mul_const (2 * m)⁻¹
  have h : HasFDerivAt (energy m V) _ x := dK.add dV
  rw [h.fderiv, add_apply]
  congr 1
  simp only [Fin.sum_univ_three, mom]
  simp
  ring

/-- Step 2, the computation `d/dt (q × p) = (p/m) × p + q × (-∇V) = -q × ∇V`. By part (a) of
geo.mechanics.poisson the derivative of `L_i` along a motion is the bracket with the energy. -/
lemma rate_L (hW : IsOpen W) (hV : ContDiffOn ℝ 2 V W) {x : Ix 3 → ℝ} (hx : pos x ∈ W)
    (i : Fin 3) : bracket (L i) (energy m V) x = ((m⁻¹ • mom x) ⨯₃ mom x) i +
      (pos x ⨯₃ (-gradient V (pos x))) i ∧
      bracket (L i) (energy m V) x = -(pos x ⨯₃ gradient V (pos x)) i := by
  have hp : ∀ j, fderiv ℝ (energy m V) x (Pi.single (.inr j) 1) = mom x j / m := by
    intro j
    have e : pos (Pi.single (.inr j) 1 : Ix 3 → ℝ) = 0 := by
      funext l
      simp [pos]
    rw [fderiv_energy hW hV hx, e]
    simp [mom, Pi.single_apply]
  have hq : ∀ j, fderiv ℝ (energy m V) x (Pi.single (.inl j) 1) = gradient V (pos x) j := by
    intro j
    have e : pos (Pi.single (.inl j) 1 : Ix 3 → ℝ) = Pi.single j 1 := by
      funext l
      simp [pos, Pi.single_apply]
    rw [fderiv_energy hW hV hx, e]
    simp [mom, gradient]
  have first : bracket (L i) (energy m V) x = ((m⁻¹ • mom x) ⨯₃ mom x) i +
      (pos x ⨯₃ (-gradient V (pos x))) i := by
    simp only [bracket, hp, hq]
    fin_cases i
    · change ∑ j, (fderiv ℝ (L 0) x _ * _ - fderiv ℝ (L 0) x _ * _) = _
      simp only [L_zero, fderiv_minor, Fin.sum_univ_three]
      simp [cross_apply, pos, mom]
      ring
    · change ∑ j, (fderiv ℝ (L 1) x _ * _ - fderiv ℝ (L 1) x _ * _) = _
      simp only [L_one, fderiv_minor, Fin.sum_univ_three]
      simp [cross_apply, pos, mom]
      ring
    · change ∑ j, (fderiv ℝ (L 2) x _ * _ - fderiv ℝ (L 2) x _ * _) = _
      simp only [L_two, fderiv_minor, Fin.sum_univ_three]
      simp [cross_apply, pos, mom]
      ring
  refine ⟨first, ?_⟩
  rw [first]
  simp

end

/-- A vector whose cross product with `q ≠ 0` is zero is a multiple of `q`. -/
lemma parallel {q F : Fin 3 → ℝ} (hq : q ≠ 0) (h : q ⨯₃ F = 0) : ∃ c : ℝ, F = c • q := by
  have hqq : q ⬝ᵥ q ≠ 0 := mt dotProduct_self_eq_zero.mp hq
  refine ⟨(q ⬝ᵥ F) / (q ⬝ᵥ q), ?_⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cross_apply, cons_val_zero, cons_val_one, cons_val, Pi.zero_apply] at h0 h1 h2
  funext j
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hqq]
  simp only [dotProduct, Fin.sum_univ_three]
  fin_cases j
  · simp
    linear_combination q 2 * h1 - q 1 * h2
  · simp
    linear_combination q 0 * h2 - q 2 * h0
  · simp
    linear_combination q 1 * h0 - q 0 * h1

/-- x.geo.mechanics.angular-momentum.solution. The bracket of `L₁` and `L₂` is `L₃`. If `L₁` and
`L₂` are constant along all motions in the potential `V` on `W`, then so is `L₃`, and at every
point `q ≠ 0` of `W` the force `-∇V(q)` is a multiple of `q`. -/
theorem solution : (∀ x, bracket (L 0) (L 1) x = L 2 x) ∧
    ∀ (m : ℝ) (W : Set (Fin 3 → ℝ)) (V : (Fin 3 → ℝ) → ℝ), 0 < m → IsOpen W →
      ContDiffOn ℝ 2 V W →
      Conserved (energy m V) (pos ⁻¹' W) (L 0) → Conserved (energy m V) (pos ⁻¹' W) (L 1) →
      Conserved (energy m V) (pos ⁻¹' W) (L 2) ∧
      ∀ q ∈ W, q ⨯₃ gradient V q = 0 ∧ (q ≠ 0 → ∃ c : ℝ, -gradient V q = c • q) := by
  refine ⟨bracket_L, fun m W V _ hW hV c0 c1 => ?_⟩
  have hU : IsOpen (pos ⁻¹' W) := hW.preimage (pos_contDiff (k := 0)).continuous
  have hH := energy_contDiffOn (m := m) hV
  have c2 : Conserved (energy m V) (pos ⁻¹' W) (L 2) := by
    have := (poisson hU).2.2 _ _ _ hH (L_contDiff 0).contDiffOn (L_contDiff 1).contDiffOn c0 c1
    rwa [funext bracket_L] at this
  refine ⟨c2, fun q hq => ?_⟩
  -- the motion that starts at `q` with the momentum `0`
  let x : Ix 3 → ℝ := Sum.elim q 0
  have hx : x ∈ pos ⁻¹' W := hq
  have zero : ∀ i, Conserved (energy m V) (pos ⁻¹' W) (L i) → (q ⨯₃ gradient V q) i = 0 := by
    intro i ci
    have b := (((poisson hU).1 _ _ hH (L_contDiff i).contDiffOn).2.mp ci) x hx
    rw [(rate_L hW hV hx i).2, neg_eq_zero] at b
    exact b
  have cross : q ⨯₃ gradient V q = 0 := by
    funext i
    fin_cases i
    · exact zero 0 c0
    · exact zero 1 c1
    · exact zero 2 c2
  exact ⟨cross, fun hq0 => parallel hq0 (by rw [map_neg, cross, neg_zero])⟩

end Arche.Lessons.Mechanics.AngularMomentum
