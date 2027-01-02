import Mathlib
import Arche.Lessons.Astra.AbelianSmithNormalForm1.Structure

namespace Arche.Lessons.Astra.AbelianSmithNormalForm2.Torsion

open Submodule Arche.Lessons.Astra.AbelianSmithNormalForm1

section
variable (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] [Module.IsTorsionFree ℤ G]

theorem structureProof : ∃ s : ℕ, Nonempty (G ≃+ (Fin s → ℤ)) := by
  obtain ⟨_,_,F,s,r,d,_,_,_,hd,_,_,⟨e⟩⟩ := Structure.diagonalise G
  have empty : IsEmpty (Fin r) := by
    refine ⟨fun i => ?_⟩
    let x : ∀ j, ZMod (d j) := Pi.single (M := fun j => ZMod (d j)) i 1
    have order : addOrderOf x = d i := by
      let f := AddMonoidHom.single (fun j => ZMod (d j)) i
      have inj : Function.Injective f := by
        intro a b eq
        simpa [f] using congrFun eq i
      exact (addOrderOf_injective f inj 1).trans (ZMod.addOrderOf_one _)
    let g := e.symm (0,x)
    have mul : d i • g = 0 := by
      apply e.injective
      rw [map_nsmul, map_zero, show e g = (0,x) from e.apply_symm_apply _]
      exact Prod.ext (by simp) (by change d i • x = 0; rw [← order]; exact addOrderOf_nsmul_eq_zero _)
    have intmul : (d i : ℤ) • g = 0 := by simpa using mul
    have gz : g = 0 := (smul_eq_zero.mp intmul).resolve_left
      (by exact_mod_cast (Nat.zero_lt_of_lt (hd i)).ne')
    have xz : x = 0 := by
      have eq : e g = (0,x) := e.apply_symm_apply _
      rw [gz,map_zero] at eq
      exact congrArg Prod.snd eq.symm
    rw [xz,addOrderOf_zero] at order
    exact (hd i).ne order
  exact ⟨s, ⟨e.trans AddEquiv.prodUnique⟩⟩

theorem independent : ∃ s : ℕ, Nonempty (G ≃+ (Fin s → ℤ)) := by
  classical
  obtain ⟨n,v,hv⟩ := (Module.Finite.exists_fin : ∃ (n : ℕ) (v : Fin n → G), span ℤ (Set.range v) = ⊤)
  -- The maximal independent subfamily construction multiplies the nonzero
  -- coefficients from the dependence relations of the remaining generators.
  obtain ⟨I,hI,m,hm,all⟩ := exists_linearIndepOn_smul_mem_span hv
  let F := span ℤ (Set.range (v ∘ Subtype.val : I → G))
  let b : Module.Basis I ℤ F := Module.Basis.span hI
  let μ : G →ₗ[ℤ] G := LinearMap.lsmul ℤ G m
  have inj : Function.Injective μ := LinearMap.ker_eq_bot.mp (LinearMap.ker_lsmul hm)
  have le : LinearMap.range μ ≤ F := by
    rintro _ ⟨x,rfl⟩
    exact span_mono (Set.image_eq_range v I).subset (all x)
  obtain ⟨s,b' : Module.Basis (Fin s) ℤ (LinearMap.range μ)⟩ := Submodule.basisOfPidOfLE le b
  exact ⟨s,⟨((LinearEquiv.ofInjective μ inj).trans b'.equivFun).toAddEquiv⟩⟩


end
end Arche.Lessons.Astra.AbelianSmithNormalForm2.Torsion
