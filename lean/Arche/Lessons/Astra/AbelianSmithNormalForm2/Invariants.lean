import Arche.Lessons.Astra.AbelianSmithNormalForm2.Shared
import Arche.Lessons.Astra.AbelianSmithNormalForm1.Structure
import Arche.Lessons.Astra.AbelianInvariantFactors1.Peel

namespace Arche.Lessons.Astra.AbelianSmithNormalForm2.Invariants

open Submodule LinearMap Shared
open Arche.Lessons.Astra.AbelianSmithNormalForm1
open Arche.Lessons.Astra.AbelianInvariantFactors1

noncomputable section

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

private lemma canonical (e : G ≃+ H) :
    Module.finrank ℤ (G ⧸ torsion ℤ G) = Module.finrank ℤ (H ⧸ torsion ℤ H) ∧
    Nonempty (torsion ℤ G ≃+ torsion ℤ H) := by
  let f : G ≃ₗ[ℤ] H := e.toIntLinearEquiv
  have eq : Submodule.map (f : G →ₗ[ℤ] H) (torsion ℤ G) = torsion ℤ H := by
    apply Submodule.toAddSubgroup_injective
    change ((torsion ℤ G).toAddSubgroup.map e.toAddMonoidHom) = (torsion ℤ H).toAddSubgroup
    rw [torsion_int,torsion_int]
    exact e.map_torsion
  exact ⟨(Submodule.Quotient.equiv _ _ f eq).finrank_eq,
    ⟨((f.submoduleMap _).trans (LinearEquiv.ofEq _ _ eq)).toAddEquiv⟩⟩

private lemma compute (s : ℕ) {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 1 < d i) :
    Module.finrank ℤ (Model s d ⧸ torsion ℤ (Model s d)) = s ∧
    Nonempty (torsion ℤ (Model s d) ≃+ ((i : Fin r) → ZMod (d i))) := by
  have : ∀ i, NeZero (d i) := fun i => ⟨(Nat.zero_lt_of_lt (hd i)).ne'⟩
  let V := Fin s → ℤ
  let T := (i : Fin r) → ZMod (d i)
  have : Finite T := inferInstanceAs (Finite ((i : Fin r) → ZMod (d i)))
  let p : Model s d →ₗ[ℤ] V := LinearMap.fst ℤ V T
  have onto : Function.Surjective p := fun x => ⟨(x,0),rfl⟩
  have eq : ker p = torsion ℤ (Model s d) := by
    ext x
    rw [LinearMap.mem_ker]
    change x.1 = 0 ↔ x ∈ (torsion ℤ (Model s d)).toAddSubgroup
    rw [torsion_int]
    change _ ↔ IsOfFinAddOrder x
    rw [isOfFinAddOrder_iff_zsmul_eq_zero]
    constructor
    · intro hx
      obtain ⟨m, hm, he⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp
        (isOfFinAddOrder_of_finite (x.2 : T))
      exact ⟨m,hm,Prod.ext (by simp [hx]) he⟩
    · rintro ⟨m, hm, he⟩
      have h := congrArg Prod.fst he
      simp only [Prod.smul_fst, Prod.fst_zero] at h
      exact (smul_eq_zero.mp h).resolve_left hm
  rw [← eq]
  have rank := (p.quotKerEquivOfSurjective onto).finrank_eq
  refine ⟨by simpa [V] using rank, ⟨?_⟩⟩
  exact {
    toFun := fun x => x.val.2
    invFun := fun t => ⟨(0,t),rfl⟩
    left_inv := fun x => Subtype.ext (Prod.ext (LinearMap.mem_ker.mp x.property).symm rfl)
    right_inv := fun t => rfl
    map_add' := fun _ _ => rfl
  }

theorem unique : Shared.Unique := by
  intro s t r u d e hd dd he de iso
  obtain ⟨rs,⟨a⟩⟩ := compute s d hd
  obtain ⟨rt,⟨b⟩⟩ := compute t e he
  obtain ⟨rnk,⟨f⟩⟩ := canonical iso
  let F := a.symm.trans (f.trans b)
  exact ⟨rs.symm.trans (rnk.trans rt), Peel.unique d e hd dd he de
    (((MulEquiv.piMultiplicative (fun i => ZMod (d i))).symm.trans (AddEquiv.toMultiplicative F)).trans
      (MulEquiv.piMultiplicative (fun i => ZMod (e i))))⟩

private lemma standard (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    Nonempty (G ≃+ (Fin (Module.finrank ℤ (G ⧸ torsion ℤ G)) → ℤ) × torsion ℤ G) := by
  obtain ⟨_,_,_,s,_,_,_,_,rfl,_,_,⟨f⟩,⟨e⟩⟩ := Structure.diagonalise G
  exact ⟨e.trans ((AddEquiv.refl _).prodCongr f.symm)⟩

theorem classify (G H : Type*) [AddCommGroup G] [AddCommGroup H]
    [Module.Finite ℤ G] [Module.Finite ℤ H] :
    Nonempty (G ≃+ H) ↔ Module.finrank ℤ (G ⧸ torsion ℤ G) = Module.finrank ℤ (H ⧸ torsion ℤ H) ∧
    Nonempty (torsion ℤ G ≃+ torsion ℤ H) := by
  refine ⟨fun ⟨e⟩ => canonical e, ?_⟩
  rintro ⟨rank,⟨f⟩⟩
  have g := standard G
  rw [rank] at g
  exact ⟨(g.some.trans ((AddEquiv.refl _).prodCongr f)).trans (standard H).some.symm⟩


end
end Arche.Lessons.Astra.AbelianSmithNormalForm2.Invariants
