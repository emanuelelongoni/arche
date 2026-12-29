import Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Sphere

open Arche.Lessons.Singular Pairs Chains Excision Homotopy
open Metric Real Function
open scoped ContinuousMap
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Pairs

abbrev M (n : ℕ) := {p : Eu n × Eu n // p.1 ≠ p.2}

variable {n : ℕ}

def direction (n : ℕ) : C(M n,Sph n) :=
  ⟨fun p => Excision.unit ⟨p.val.2 - p.val.1, sub_ne_zero.mpr p.property.symm⟩,
    continuous_unit.comp (by fun_prop)⟩

def sectionMap (n : ℕ) : C(Sph n,M n) :=
  ⟨fun u => ⟨(0,u.val), by
    have h := mem_sphere_zero_iff_norm.mp u.property
    exact (norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero)).symm⟩, by fun_prop⟩

def equiv (n : ℕ) : M n ≃ₕ ↥(Sph n) where
  toFun := direction n
  invFun := sectionMap n
  left_inv := by
    have ne (s : unitInterval) (p : M n) :
        s.val • p.val.1 ≠ s.val • p.val.2 + (1-s.val) • (direction n p).val := by
      have hn := sub_ne_zero.mpr p.property.symm
      have h : 0 < ‖p.val.2 - p.val.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hn)
      have hp : 0 < s.val + (1-s.val) * ‖p.val.2 - p.val.1‖⁻¹ := by
        rcases s.property.1.eq_or_lt with e|e
        · simpa [← e] using h
        exact add_pos_of_pos_of_nonneg e (mul_nonneg (sub_nonneg.mpr s.property.2) h.le)
      intro he
      apply smul_ne_zero hp.ne' hn
      change s.val • p.val.1 = s.val • p.val.2 +
        (1-s.val) • (‖p.val.2 - p.val.1‖⁻¹ • (p.val.2 - p.val.1)) at he
      rw [add_smul, mul_smul, smul_sub s.val, he]
      abel
    exact ⟨{
      toFun := fun p => ⟨(p.1.val • p.2.val.1,
        p.1.val • p.2.val.2 + (1-p.1.val) • (direction n p.2).val), ne _ _⟩
      continuous_toFun := by fun_prop
      map_zero_left := by intro x; apply Subtype.ext; simp [sectionMap]
      map_one_left := by intro x; apply Subtype.ext; simp }⟩
  right_inv := by
    convert ContinuousMap.Homotopic.refl _
    ext y : 2
    simp [direction,sectionMap,Excision.unit,mem_sphere_zero_iff_norm.mp y.property]

def angle : C(M 2,Circle) where
  toFun p := ⟨Complex.orthonormalBasisOneI.repr.symm (direction 2 p).val,
    mem_sphere_zero_iff_norm.mpr (by rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp (direction 2 p).property)⟩
  continuous_toFun := by fun_prop

def lifts {k : ℕ} (σ : C(Δ k,M 2)) (g : C(Δ k,ℝ)) : Prop :=
  ∀ x, Circle.exp (g x) = angle (σ x)

lemma liftExists {k : ℕ} (σ : C(Δ (k+1),M 2)) : ∃ g, lifts σ g := by
  let : ContractibleSpace (Δ (k+1)) := (convex_splx _).contractibleSpace
    ⟨_,(corner (0 : Fin (k+1))).property⟩
  let : LocallyPathConnectedSpace (Δ (k+1)) := (convex_splx _).locallyPathConnectedSpace
  obtain ⟨t,ht⟩ := Circle.exp_surjective ((angle.comp σ) (corner 0))
  obtain ⟨g,⟨_,he⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (angle.comp σ) (corner 0) t ht
  exact ⟨g,fun x => congrFun he x⟩

/-- Integral winding on a single edge. A different lift translates both endpoint
turns by the same integer. A lift of a triangle gives compatible lifts on all its sides. -/
def deg (g : C(Δ 2,ℝ)) : ℤ := ⌊g (corner 1)/(2*π)⌋ - ⌊g (corner 0)/(2*π)⌋
def turns (σ : C(Δ 2,M 2)) := deg (liftExists σ).choose

lemma turn_rule {σ : C(Δ 2,M 2)} {g : C(Δ 2,ℝ)} (h : lifts σ g) :
    turns σ = deg g := by
  let : ContractibleSpace (Δ 2) := (convex_splx 2).contractibleSpace
    ⟨_,(corner (0 : Fin 2)).property⟩
  let f := (liftExists σ).choose
  have hf : lifts σ f := (liftExists σ).choose_spec
  obtain ⟨m,he⟩ := Circle.exp_eq_exp.mp ((hf (corner 0)).trans (h (corner 0)).symm)
  have eq : (fun t => f t) = fun t => g t + m * (2*π) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq f.continuous
      (g.continuous.add continuous_const) ?_ (corner 0) he
    funext x
    exact ((hf x).trans (h x).symm).trans (Circle.exp_eq_exp.mpr ⟨m,rfl⟩).symm
  have fl (x : Δ 2) : ⌊f x/(2*π)⌋ = ⌊g x/(2*π)⌋ + m := by
    have e : f x = g x + m * (2*π) := congrFun eq x
    rw [e,add_div,mul_div_cancel_right₀ _ (by positivity),Int.floor_add_intCast]
  change deg f = deg g
  rw [deg,deg,fl,fl]
  omega

def count : (C(Δ 2,M 2) →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ turns

lemma cancel (σ : C(Δ 3,M 2)) : count (bd ℤ (M 2) 2 (Finsupp.single σ 1)) = 0 := by
  obtain ⟨g,hg⟩ := liftExists σ
  have faceTurn (i : Fin 3) : turns (σ.comp (face i)) =
      ⌊g (corner (i.succAbove 1))/(2*π)⌋ - ⌊g (corner (i.succAbove 0))/(2*π)⌋ := by
    rw [turn_rule (σ := σ.comp (face i)) (g := g.comp (face i)) (fun x => hg (face i x))]
    simp only [deg,ContinuousMap.comp_apply,face,aff_corner]
  rw [bd_single, map_sum, Fin.sum_univ_three]
  simp only [count,map_smul,Finsupp.linearCombination_single,one_smul,faceTurn]
  norm_num [Fin.succAbove]

abbrev cycles := Z (all (Sing ℤ (M 2))) (within ℤ ∅) 2
abbrev borders := B (all (Sing ℤ (M 2))) (within ℤ ∅) 2

def winding : HAbs ℤ (M 2) 1 →ₗ[ℤ] ℤ := by
  refine (borders.comap cycles.subtype).liftQ (count.comp cycles.subtype) ?_
  intro x hx
  change x.val ∈ borders at hx
  obtain ⟨a,_,q,hq,ha⟩ := mem_B.mp hx
  change count x.val = 0
  have z : q = 0 := by
    change q ∈ Finsupp.supported ℤ ℤ {σ : C(Δ 2,M 2) | ∀ t, σ t ∈ (∅ : Set (M 2))} at hq
    apply Finsupp.ext (α := C(Δ 2,M 2)) (M := ℤ)
    intro σ
    let q' : C(Δ 2,M 2) →₀ ℤ := q
    change q' σ = 0
    by_contra hn
    exact hq (Finsupp.mem_support_iff.mpr hn) (corner 0)
  rw [← ha,z,add_zero]
  exact hom_ext (f := count.comp (bd ℤ (M 2) 2)) (g := 0) cancel a

def rot (z : Circle) : Eu 2 := Complex.orthonormalBasisOneI.repr z.val
lemma nrot (z : Circle) : ‖rot z‖ = 1 := by
  rw [rot, LinearIsometryEquiv.norm_map]
  exact z.norm_coe

def both (z : Circle) : M 2 :=
  ⟨(-rot z,rot z), by
    intro h
    change -rot z = rot z at h
    have e : (2:ℝ) • rot z = 0 := by
      rw [two_smul]
      simpa only [h] using neg_add_cancel (rot z)
    exact smul_ne_zero two_ne_zero (norm_ne_zero_iff.mp (by rw [nrot]; norm_num)) e⟩

lemma angle_both (z : Circle) : angle (both z) = z := by
  have h : (direction 2 (both z)).val = rot z := by
    change ‖rot z - -rot z‖⁻¹ • (rot z - -rot z) = rot z
    rw [sub_neg_eq_add,← two_smul ℝ, norm_smul, nrot, Real.norm_eq_abs,
      abs_of_pos (by norm_num), mul_one, inv_smul_smul₀ two_ne_zero]
  apply Subtype.ext
  change Complex.orthonormalBasisOneI.repr.symm (direction 2 (both z)).val = z.val
  rw [h,rot,LinearIsometryEquiv.symm_apply_apply]

def arc : C(Δ 2,ℝ) :=
  ⟨fun x => x.val 1 * (2*π), ((continuous_apply 1).comp continuous_subtypeVal).mul continuous_const⟩

lemma arc_apply (x : Δ 2) : arc x = x.val 1 * (2*π) := rfl

/-- The two points move through one full turn on opposite ends of a diameter. -/
def loop : C(Δ 2,M 2) :=
  ⟨fun x => both (Circle.exp (arc x)), by
    have cr : Continuous rot := Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtypeVal
    have cb : Continuous both := (cr.neg.prodMk cr).subtype_mk _
    exact cb.comp (Circle.exp.continuous.comp arc.continuous)⟩

lemma once : turns loop = 1 := by
  rw [turn_rule (σ := loop) (g := arc) (fun x => (angle_both (Circle.exp (arc x))).symm)]
  simp [deg,arc_apply,corner,pi_ne_zero]

lemma cycle : (Finsupp.single loop 1 : C(Δ 2,M 2) →₀ ℤ) ∈ cycles := by
  have e : loop.comp (face 0) = loop.comp (face 1) := by
    ext x : 1
    have hx : x = corner 0 := by
      ext i
      fin_cases i
      simpa [corner] using x.property.2
    rw [hx]
    simp only [ContinuousMap.comp_apply,face,aff_corner]
    change loop (corner 1) = loop (corner 0)
    simp [loop,arc_apply,corner]
  refine ⟨trivial,?_⟩
  change bd ℤ (M 2) 1 (Finsupp.single loop 1) ∈ (within ℤ (∅ : Set (M 2))).S 1
  rw [bd_single,Fin.sum_univ_two,e]
  simp
  exact Submodule.zero_mem _

def cl : HAbs ℤ (M 2) 1 := cls cycle

lemma cl_one : winding cl = 1 := by
  change count (Finsupp.single loop 1) = 1
  simp [count,once]

def he (n : ℕ) : HAbs ℤ (M n) 1 ≃ₗ[ℤ] HAbs ℤ (Sph n) 1 :=
  LinearEquiv.ofBijective _ (partB (R := ℤ) (equiv n) 1)

lemma primitive {A : Type} [AddCommGroup A] [Module ℤ A] (e : A ≃ₗ[ℤ] ℤ)
    (w : A →ₗ[ℤ] ℤ) (a : A) (ha : w a = 1) : Bijective w := by
  constructor
  · have scale (x : A) : e x * w (e.symm 1) = w x := by
      rw [← smul_eq_mul,← w.map_smul,← e.symm.map_smul]
      simp
    have hn : w (e.symm 1) ≠ 0 := by
      intro z
      have eq := scale a
      rw [z,mul_zero,ha] at eq
      contradiction
    intro x y h
    apply e.injective
    exact mul_right_cancel₀ hn ((scale x).trans (h.trans (scale y).symm))
  · intro y
    exact ⟨y • a,by simp [ha]⟩

theorem certificate :
    (∀ n : ℕ, 2 ≤ n → ∃ h : M n ≃ₕ ↥(Sph n), h.toFun = direction n ∧ h.invFun = sectionMap n) ∧
    Subsingleton (HAbs ℤ (M 3) 1) ∧
    (∃ h : HAbs ℤ (M 2) 1 ≃ₗ[ℤ] ℤ, h cl = 1) := by
  refine ⟨fun n _ => ⟨equiv n,rfl,rfl⟩,?_,?_⟩
  · have := (Sphere.ordinary 2 (by decide)).2.2 1 (by decide) (by decide)
    exact (he 3).injective.subsingleton
  obtain ⟨e⟩ := (Sphere.ordinary 1 le_rfl).2.1
  exact ⟨LinearEquiv.ofBijective winding (primitive ((he 2).trans e) winding cl cl_one),cl_one⟩

end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Pairs
