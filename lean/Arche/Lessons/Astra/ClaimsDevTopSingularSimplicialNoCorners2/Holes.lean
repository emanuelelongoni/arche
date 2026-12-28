import Arche.Lessons.Singular.Excision

open Arche.Lessons.Singular Arche.Lessons.Singular.Chains
open Arche.Lessons.Singular.Excision
open scoped ContinuousMap

namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners2.Holes

noncomputable section

abbrev puncture (n : ℕ) := ↥({0}ᶜ : Set (Eu n))

private lemma empty_chains (X : Type) [TopologicalSpace X] (k : ℕ) :
    (within ℤ (∅ : Set X)).S (k+1) = ⊥ := by
  have h : {σ : C(Δ (k+1),X) | ∀ t, σ t ∈ (∅ : Set X)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => h (corner 0)
  change Finsupp.supported ℤ ℤ {σ : C(Δ (k+1),X) | ∀ t, σ t ∈ (∅ : Set X)} = ⊥
  rw [h,Finsupp.supported_empty]

lemma positive (X : Type) [TopologicalSpace X] (n : ℕ) :
    Nonempty (HAbs ℤ X (n+1) ≃ₗ[ℤ] HRed ℤ X (n+2)) := by
  let C := Sing ℤ X
  let A := within ℤ (∅ : Set X)
  have hz : Pairs.Z (Pairs.all C) A (n+2) = Pairs.Z (Pairs.all C) (Pairs.none C) (n+2) := by
    rw [Pairs.Z,Pairs.Z,show A.S (n+1) = ⊥ from empty_chains X n]
    rfl
  have hb : Pairs.B (Pairs.all C) A (n+2) = Pairs.B (Pairs.all C) (Pairs.none C) (n+2) := by
    unfold Pairs.B
    rw [show A.S (n+2) = ⊥ from empty_chains X (n+1)]
    rfl
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hz) ?_⟩
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  exact Iff.of_eq (congrArg (fun B => x.val ∈ B) hb)

def retract (n k : ℕ) : HAbs ℤ (puncture n) (k+1) ≃ₗ[ℤ] HRed ℤ (Sph n) (k+2) :=
  (positive _ k).some.trans (LinearEquiv.ofBijective _ (Homotopy.partB_red (radial n) (k+2)))

theorem which_dimension (n : ℕ) :
    (Nonempty (HAbs ℤ (puncture n) 4 ≃ₗ[ℤ] ℤ) ↔ n = 5) ∧
    (n ≠ 5 → Subsingleton (HAbs ℤ (puncture n) 4)) := by
  have hn (h : n ≠ 5) : Subsingleton (HAbs ℤ (puncture n) 4) := by
    have := (sphere (R := ℤ) n).2 5 h.symm
    exact (retract n 3).injective.subsingleton
  refine ⟨⟨?_,?_⟩,hn⟩
  · rintro ⟨e⟩
    by_contra h
    have := hn h
    exact zero_ne_one (Subsingleton.elim (α := ℤ) (h := e.surjective.subsingleton) 0 1)
  · rintro rfl
    exact ⟨(retract 5 3).trans (sphere 5).1.some⟩


private def one (p : Eu 2) : HAbs ℤ ↥({p}ᶜ : Set (Eu 2)) 1 ≃ₗ[ℤ] ℤ := by
  let e : ↥({p}ᶜ : Set (Eu 2)) ≃ₜ puncture 2 :=
    (Homeomorph.subRight p).subtype (fun x => by
      change x ≠ p ↔ x-p ≠ 0
      rw [sub_ne_zero])
  exact (LinearEquiv.ofBijective _ (Homotopy.partB e.toHomotopyEquiv 1)).trans
    ((retract 2 0).trans (sphere 2).1.some)

private def mv {U V : Set (Eu 2)} (hu : IsOpen U) (hv : IsOpen V)
    (h : U ∪ V = Set.univ) :
    HAbs ℤ ↥(U ∩ V) 1 ≃ₗ[ℤ] HAbs ℤ U 1 × HAbs ℤ V 1 := by
  have cov : interior U ∪ interior V = Set.univ := by rwa [hu.interior_eq,hv.interior_eq]
  have hz (n : ℕ) : Subsingleton (HRed ℤ (Eu 2) n) :=
    zero_of_convex (convex_univ (𝕜 := ℝ) (E := Eu 2)) ⟨0,trivial⟩ (Homeomorph.Set.univ _).symm n
  have hi : Function.Bijective (Small.diffs ℤ U V true 2) := by
    obtain ⟨δ,h₁,_,h₃,_⟩ := Small.partD (R := ℤ) cov true
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y,rfl⟩ := (h₃ 2 x).mp hx
      rw [show y = 0 from Subsingleton.elim (h := hz 3) _ _,map_zero]
    · intro x
      exact (h₁ 2 x).mp (Subsingleton.elim (h := hz 2) _ _)
  exact (positive _ 0).some.trans ((LinearEquiv.ofBijective _ hi).trans
    (((positive _ 0).some.symm).prodCongr (positive _ 0).some.symm))


private def three (a b c : Eu 2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HAbs ℤ ↥({a,b,c}ᶜ : Set (Eu 2)) 1 ≃ₗ[ℤ] ℤ × ℤ × ℤ := by
  let U := ({a}ᶜ : Set (Eu 2))
  let V := ({b}ᶜ : Set (Eu 2))
  let W := ({c}ᶜ : Set (Eu 2))
  have hx : U ∪ (V ∩ W) = Set.univ := by
    ext x
    by_cases h : x = a
    · subst x; simp [U,V,W,hab,hac]
    · simp [U,h]
  have hy : V ∪ W = Set.univ := by
    ext x
    by_cases h : x = b
    · subst x; simp [V,W,hbc]
    · simp [V,h]
  have e : ({a,b,c}ᶜ : Set (Eu 2)) = U ∩ (V ∩ W) := by
    ext; simp [U,V,W,not_or]
  rw [e]
  exact (mv isOpen_compl_singleton (isOpen_compl_singleton.inter isOpen_compl_singleton) hx).trans
    ((one a).prodCongr ((mv isOpen_compl_singleton isOpen_compl_singleton hy).trans
      ((one b).prodCongr (one c))))

def offLine (p : Eu 3) (L : Submodule ℝ (Eu 3)) : Set (Eu 3) := {x | x-p ∉ L}

private def shrink (L : Submodule ℝ (Eu 3)) : (puncture 2 × L) ≃ₕ puncture 2 where
  toFun := ⟨Prod.fst, continuous_fst⟩
  invFun := ⟨fun z => (z,0), by fun_prop⟩
  left_inv := ⟨{
    toFun := fun p => (p.2.1, (p.1 : ℝ) • p.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := by intro x; simp
    map_one_left := by intro x; simp }⟩
  right_inv := ContinuousMap.Homotopic.refl _

private theorem line (p : Eu 3) (L : Submodule ℝ (Eu 3)) (hL : Module.finrank ℝ L = 1) :
    Nonempty (HAbs ℤ (offLine p L) 1 ≃ₗ[ℤ] ℤ) := by
  obtain ⟨W,hW⟩ := L.exists_isCompl
  have hd : Module.finrank ℝ W = Module.finrank ℝ (Eu 2) := by
    have h := Submodule.finrank_add_eq_of_isCompl hW
    simp [Eu,hL] at h ⊢
    omega
  let A := (W.prodEquivOfIsCompl L hW.symm).symm.toContinuousLinearEquiv
  let B := ContinuousLinearEquiv.ofFinrankEq hd
  let e : (offLine p L) ≃ₜ (puncture 2 × L) := {
    toFun := fun x => (⟨B (A (x.1-p)).1,by
      change B _ ≠ 0
      rw [map_ne_zero_iff B B.injective]
      exact mt (W.prodEquivOfIsCompl_symm_apply_fst_eq_zero L hW.symm).mp x.2⟩,
      (A (x.1-p)).2)
    invFun := fun x => ⟨A.symm (B.symm x.1.1,x.2) + p,by
      change _ + p - p ∉ L
      rw [add_sub_cancel_right]
      intro h
      have hz : (A (A.symm (B.symm x.1.1,x.2))).1 = 0 :=
        (W.prodEquivOfIsCompl_symm_apply_fst_eq_zero L hW.symm).mpr h
      rw [A.apply_symm_apply] at hz
      exact x.1.2 ((map_eq_zero_iff _ B.symm.injective).mp hz)⟩
    left_inv := by intro x; apply Subtype.ext; simp only [B.symm_apply_apply,Prod.mk.eta,A.symm_apply_apply,sub_add_cancel]
    right_inv := by intro x; ext <;> simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact ⟨(LinearEquiv.ofBijective _ (Homotopy.partB (e.toHomotopyEquiv.trans (shrink L)) 1)).trans
    (one 0)⟩

private lemma spacePoint (p : Eu 3) : Subsingleton (HAbs ℤ ↥({p}ᶜ : Set (Eu 3)) 1) := by
  let e : ↥({p}ᶜ : Set (Eu 3)) ≃ₜ puncture 3 :=
    (Homeomorph.subRight p).subtype (fun x => by
      change x ≠ p ↔ x-p ≠ 0
      rw [sub_ne_zero])
  have := (sphere (R := ℤ) 3).2 2 (by decide)
  have : Subsingleton (HAbs ℤ (puncture 3) 1) := (retract 3 0).injective.subsingleton
  exact (Homotopy.partB (R := ℤ) e.toHomotopyEquiv 1).1.subsingleton

theorem take_something_out (a b c : Eu 2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p : Eu 3) (L : Submodule ℝ (Eu 3)) (hL : Module.finrank ℝ L = 1) :
    Module.finrank ℤ (HAbs ℤ ↥({a}ᶜ : Set (Eu 2)) 1) = 1 ∧
    Module.finrank ℤ (HAbs ℤ ↥({a,b,c}ᶜ : Set (Eu 2)) 1) = 3 ∧
    Module.finrank ℤ (HAbs ℤ (offLine p L) 1) = 1 ∧
    Module.finrank ℤ (HAbs ℤ ↥({p}ᶜ : Set (Eu 3)) 1) = 0 := by
  obtain ⟨h⟩ := line p L hL
  have := spacePoint p
  rw [(one a).finrank_eq,(three a b c hab hac hbc).finrank_eq,h.finrank_eq]
  simp [Module.finrank_prod]
  exact Module.finrank_zero_of_subsingleton

end

end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners2.Holes
