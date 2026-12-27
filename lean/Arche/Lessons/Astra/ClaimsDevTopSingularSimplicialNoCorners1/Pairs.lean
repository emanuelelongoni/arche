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
    rw [turn_rule (g := g.comp (face i)) (fun x => hg _)]
    simp only [deg,ContinuousMap.comp_apply,face,aff_corner]
  rw [bd_single, map_sum, Fin.sum_univ_three]
  simp only [count,map_smul,Finsupp.linearCombination_single,one_smul,faceTurn]
  norm_num [Fin.succAbove] <;> ring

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
    ext σ
    by_contra hn
    exact hq (Finsupp.mem_support_iff.mpr hn) (corner 0)
  rw [← ha,z,add_zero]
  exact hom_ext (f := count.comp (bd ℤ (M 2) 2)) (g := 0) cancel a
