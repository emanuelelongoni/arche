import Mathlib
import Arche.Lessons.Next.N9Grid.IdealsWithoutBasis
import Arche.Lessons.Next.N1Near.TraceOne
import Arche.Lessons.Next.N1Near.RankIdempotents

namespace Arche.Lessons.Astra.ClaimsDevRingNearIdempotentBothRanks2.Trivial
open Matrix Module

/-- In a diagonal basis the basis vectors with nonzero eigenvalue
span the image and are independent. -/
private lemma free_of_diagonal {R M ι : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [IsTorsionFree R M]
    (T : M →ₗ[R] M) (ht : ∀ v, T (T v) = T v)
    (b : Basis ι R M) (d : ι → R) (diag : ∀ i, T (b i) = d i • b i) :
    Module.Free R (LinearMap.range T) := by
  let S := {i | d i ≠ 0}
  let v := fun i : S => b i
  have li : LinearIndependent R v := b.linearIndependent.comp _ Subtype.val_injective
  have fixed (i : S) : T (b i) = b i := by
    have h := ht (b i)
    rw [diag i, map_smul] at h
    exact smul_right_injective _ i.property h
  have e : LinearMap.range T = Submodule.span R (Set.range v) := by
    apply le_antisymm
    · rw [← Submodule.map_top, ← b.span_eq, Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      by_cases hi : d i = 0
      · rw [diag,hi,zero_smul]
        exact Submodule.zero_mem _
      rw [fixed ⟨i,hi⟩]
      exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨_,fixed i⟩
  rw [e]
  exact Module.Free.of_basis (Basis.span li)

abbrev D := Zsqrtd (-5)
def E : Matrix (Fin 2) (Fin 2) D := !![-2, ⟨1,-1⟩; ⟨-1,-1⟩, 3]

open Arche.Lessons.Next.N1Near Arche.Lessons.Next.N9Grid

private theorem domain : IsDomain D := by
  let : NoZeroDivisors D := ⟨by
    intro x y h
    have h1 : x.norm * y.norm = 0 := by rw [← Zsqrtd.norm_mul, h, Zsqrtd.norm_zero]
    simpa [Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0)] using h1⟩
  exact NoZeroDivisors.to_isDomain _

private theorem notFree : ¬ Module.Free D (LinearMap.range E.mulVecLin) := by
  let := domain
  obtain ⟨f,-⟩ := TraceOne.image_iso (a := (-2 : D)) (b := ⟨1,-1⟩) (c := ⟨-1,-1⟩)
    (d := 3) (by decide) (by decide) (by decide)
  have equal : (Ideal.span {(-2 : D), ⟨1,-1⟩}) = Ideal.span {2, ⟨1,1⟩} := by
    apply le_antisymm <;>
      simp only [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
        SetLike.mem_coe, Ideal.mem_span_pair]
    · exact ⟨⟨-1,0,by decide⟩, ⟨1,-1,by decide⟩⟩
    · exact ⟨⟨-1,0,by decide⟩, ⟨-1,-1,by decide⟩⟩
  intro h
  change LinearMap.range E.mulVecLin ≃ₗ[D] Ideal.span {(-2 : D), ⟨1,-1⟩} at f
  rw [equal] at f
  exact (IdealsWithoutBasis.sqrt_five _).false ((Module.Free.chooseBasis D _).map f)

def A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1,0;0,0]

theorem only_trivial_idempotents :
    (∀ (R : Type*) [CommRing R] [Nontrivial R],
      (∀ x : R, x * x = x → x = 0 ∨ x = 1) →
      ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) R), M ^ 2 = M →
        ∀ (P Q : Ideal R) [P.IsPrime] [Q.IsPrime],
        (M.map (algebraMap R P.ResidueField)).rank =
        (M.map (algebraMap R Q.ResidueField)).rank) ∧
    ((∀ x : (ZMod 2), x * x = x → x = 0 ∨ x = 1) ∧ A ^ 2 = A ∧ A ≠ 0 ∧ A ≠ 1) ∧
    (IsDomain D ∧ (∀ x : D, x * x = x → x = 0 ∨ x = 1) ∧ E ^ 2 = E ∧
      (∀ ι : Type*, ¬ ∃ (b : Basis ι D (Fin 2 → D)) (d : ι → D),
        ∀ i, E *ᵥ b i = d i • b i) ∧ ¬ Module.Free D (LinearMap.range E.mulVecLin)) := by
  let := domain
  have he : E * E = E := by decide
  refine ⟨?_, ⟨fun _ h => IsIdempotentElem.eq_zero_or_one h, by rw [sq]; decide⟩,
    domain, fun _ h => IsIdempotentElem.eq_zero_or_one h, by rw [sq,he], ?_, notFree⟩
  · intro R _ _ hR n M hm
    rw [sq] at hm
    obtain ⟨⟨e,he',-⟩,main⟩ := RankIdempotents.rank_idempotents.1 R n M hm
    exact (main e he').2.2 inferInstance hR
  · rintro ι ⟨b,d,hd⟩
    apply notFree
    apply free_of_diagonal E.mulVecLin _ b d hd
    intro v
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, he]

end Arche.Lessons.Astra.ClaimsDevRingNearIdempotentBothRanks2.Trivial
