import Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight1.Graph

namespace Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight1.Shared
open scoped RealInnerProductSpace
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev V := Fin 3 × Bool
abbrev P := Equiv.Perm (Fin 3) × Bool
def act (g : P) (v : V) : V := (g.1 v.1, xor g.2 v.2)
def parity (g : P) : ℝ := (g.1.sign : ℤ) * (if g.2 then (-1:ℝ) else 1)

def axis : E := WithLp.toLp 2 fun _ => 1
def corner (i : Fin 3) : E := EuclideanSpace.single i 1 - (1/3:ℝ) • axis
/-- Base side √2; the height is 2√3 h, in the direction (1,1,1). -/
def point (h : ℝ) (v : V) : E := corner v.1 + (if v.2 then h else -h) • axis
abbrev Sym (h : ℝ) := {f : E ≃ᵃⁱ[ℝ] E // Set.MapsTo f (Set.range (point h)) (Set.range (point h))}

lemma axis_sq : ⟪axis,axis⟫ = 3 := by
  rw [PiLp.inner_apply]
  norm_num [axis, Fin.sum_univ_succ]

lemma perpendicular (i : Fin 3) : ⟪axis,corner i⟫ = 0 := by
  rw [corner, inner_sub_right, real_inner_smul_right, axis_sq, EuclideanSpace.inner_single_right]
  norm_num [axis]

lemma distance (h : ℝ) (v w : V) :
    dist (point h v) (point h w) ^ 2 =
    (if v.1 = w.1 then 0 else 2) + (if v.2 = w.2 then 0 else 12*h^2) := by
  have hc : ‖corner v.1 - corner w.1‖ ^ 2 = if v.1 = w.1 then 0 else 2 := by
    by_cases e : v.1 = w.1
    · simp [e]
    simp [corner, norm_sub_sq_real, EuclideanSpace.inner_single_left, e]
    norm_num
  rw [point, point, dist_eq_norm, add_sub_add_comm, ← sub_smul, norm_add_sq_real,
    hc, real_inner_smul_right, real_inner_comm, inner_sub_right, perpendicular, perpendicular,
    ← real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_smul_left, axis_sq]
  cases v.2 <;> cases w.2 <;> simp <;> ring

lemma injective (h : ℝ) (hh : 0 < h) : Function.Injective (point h) := by
  intro v w e
  have b := distance h v w
  rw [e, dist_self] at b
  apply Prod.ext <;> split_ifs at b <;> first | assumption | nlinarith [sq_pos_of_pos hh]

private def perm (p : Equiv.Perm (Fin 3)) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p

private lemma pa (p : Equiv.Perm (Fin 3)) : perm p axis = axis := by
  ext i
  rfl

private lemma pe (p : Equiv.Perm (Fin 3)) (i : Fin 3) :
    perm p (EuclideanSpace.single i 1) = EuclideanSpace.single (p i) 1 :=
  LinearIsometryEquiv.piLpCongrLeft_single p i 1

private def flip : E ≃ₗᵢ[ℝ] E := (ℝ ∙ axis)ᗮ.reflection

private def spatial (g : P) : E ≃ₗᵢ[ℝ] E :=
  (perm g.1).trans (if g.2 then flip else LinearIsometryEquiv.refl ℝ E)

private lemma action (h : ℝ) (g : P) (v : V) : spatial g (point h v) = point h (act g v) := by
  have a : perm g.1 (corner v.1) = corner (g.1 v.1) := by
    simp [corner, pe, pa]
  have b : flip (corner (g.1 v.1)) = corner (g.1 v.1) :=
    Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (perpendicular _))
  have c : flip axis = -axis := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  rw [spatial, LinearIsometryEquiv.trans_apply, point, map_add, map_smul, a, pa, point, act]
  cases g.2 <;> cases v.2 <;> simp [b, c]

private lemma dp (p : Equiv.Perm (Fin 3)) : LinearMap.det (perm p).toLinearMap =
    ((p.sign : ℤ) : ℝ) := by
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B]
  have a : LinearMap.toMatrix B B (perm p).toLinearMap = (p.permMatrix ℝ).transpose := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change ((EuclideanSpace.basisFun (Fin 3) ℝ).repr
      (perm p ((EuclideanSpace.basisFun (Fin 3) ℝ) j))) i = _
    rw [EuclideanSpace.basisFun_apply, pe, EuclideanSpace.basisFun_repr]
    simp [PiLp.single_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix, eq_comm]
  rw [a, Matrix.det_transpose, Matrix.det_permutation]

private lemma df : LinearMap.det flip.toLinearMap = -1 := by
  have hn : axis ≠ 0 := by intro h; have := axis_sq; simp [h] at this
  rw [flip, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hn, pow_one]

private lemma ds (g : P) : LinearMap.det (spatial g).toLinearMap = parity g := by
  change LinearMap.det ((if g.2 then flip else LinearIsometryEquiv.refl ℝ E).toLinearMap.comp
    (perm g.1).toLinearMap) = _
  rw [LinearMap.det_comp, dp, parity, mul_comm]
  cases g.2 <;> simp [df]

private lemma separate (h : ℝ) (hh : 0 < h) (x y : E)
    (e : ∀ v, dist x (point h v) = dist y (point h v)) : x = y := by
  have eq (i : Fin 3) (b : Bool) : ‖x‖ ^ 2 - ‖y‖ ^ 2 =
      2 * (⟪x-y,corner i⟫ + (if b then h else -h) * ⟪x-y,axis⟫) := by
    have u := congrArg (fun t : ℝ => t ^ 2) (e (i,b))
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real] at u
    rw [← real_inner_smul_right, ← inner_add_right, inner_sub_left]
    unfold point at u
    dsimp only at u
    linarith
  have a : ⟪x-y,axis⟫ = 0 := by
    have b := eq 0 true
    have c := eq 0 false
    simp only [ite_true, Bool.false_eq_true, ite_false] at b c
    exact (mul_eq_zero.mp (show h * ⟪x-y,axis⟫ = 0 by linarith)).resolve_left hh.ne'
  have e' (i : Fin 3) : ‖x‖ ^ 2 - ‖y‖ ^ 2 = 2 * (x-y) i := by
    simpa [corner, inner_sub_right, real_inner_smul_right, a, EuclideanSpace.inner_single_right]
      using eq i true
  simp [PiLp.inner_apply, axis, Fin.sum_univ_succ] at a
  ext i
  have d := e' i
  have d₀ := e' 0
  have d₁ := e' 1
  have d₂ := e' 2
  simp only [PiLp.sub_apply] at d d₀ d₁ d₂
  linarith

private def symmOf (h : ℝ) (g : P) : Sym h :=
  ⟨(spatial g).toAffineIsometryEquiv, by
    rintro _ ⟨v,rfl⟩
    exact ⟨act g v, (action h g v).symm⟩⟩

private theorem bij (h : ℝ) (hh : 0 < h) : Function.Bijective (symmOf h) := by
  constructor
  · intro g k e
    have a (v : V) : act g v = act k v := by
      apply injective h hh
      rw [← action, ← action]
      exact congrArg (fun z : Sym h => z.val (point h v)) e
    apply Prod.ext
    · ext i : 1
      exact congrArg Prod.fst (a (i,false))
    · simpa [act] using congrArg Prod.snd (a (0,false))
  intro f
  choose u hu using fun i => f.property (Set.mem_range_self (f := point h) i)
  have inj : Function.Injective u := by
    intro i j a
    apply injective h hh
    apply f.val.injective
    rw [← hu, ← hu, a]
  let σ := Equiv.ofBijective u (Finite.injective_iff_bijective.mp inj)
  have hu' (i : V) : point h (σ i) = f.val (point h i) := hu i
  have far (i j : V) : Graph.far i j ↔ dist (point h i) (point h j) ^ 2 = 2 + 12 * h ^ 2 := by
    rw [distance, Graph.far]
    by_cases a : i.1 = j.1 <;> by_cases b : i.2 = j.2 <;> simp [a, b] <;> nlinarith [sq_pos_of_pos hh]
  obtain ⟨p,s,he⟩ := Graph.classify σ (by
    intro i j
    rw [far,far,hu',hu',f.val.isometry.dist_eq])
  refine ⟨(p,s), Subtype.ext ?_⟩
  have eq (v : V) : (symmOf h (p,s)).val (point h v) = f.val (point h v) := by
    rw [← hu', he]
    exact action h (p,s) v
  ext x : 1
  apply separate h hh
  intro v
  obtain ⟨i,rfl⟩ := σ.surjective v
  rw [hu', ← eq, (symmOf h (p,s)).val.isometry.dist_eq, eq, f.val.isometry.dist_eq]

def equiv (h : ℝ) (hh : 0 < h) : P ≃ Sym h := Equiv.ofBijective _ (bij h hh)

theorem moves (h : ℝ) (hh : 0 < h) (g : P) (v : V) :
    (equiv h hh g).val (point h v) = point h (act g v) := action h g v

theorem det (h : ℝ) (hh : 0 < h) (g : P) :
    LinearMap.det (equiv h hh g).val.toAffineEquiv.linear.toLinearMap = parity g := ds g

theorem identity (h : ℝ) (hh : 0 < h) :
    (equiv h hh (1,false)).val = AffineIsometryEquiv.refl ℝ E := by
  ext x
  rfl

end
end Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight1.Shared
