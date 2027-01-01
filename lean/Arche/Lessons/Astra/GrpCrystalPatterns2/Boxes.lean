import Arche.Lessons.Astra.GrpCrystalPatterns2.Shared

/-! Finitely many integral matrix groups fit in a fixed box. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Boxes

open Shared Matrix
open scoped Classical
noncomputable section

variable {n : ℕ}

lemma finite_entries (n : ℕ) : {g : IntGL n | Small g}.Finite := by
  let b := ⌈entryBound n⌉
  let entries (g : IntGL n) (i : Fin n × Fin n) : ℤ := g.val i.1 i.2
  have inj : Function.Injective entries := by
    intro g h e
    apply Units.ext
    ext i j
    exact congrFun e (i,j)
  refine Set.Finite.of_injOn (f := entries) ?_ inj.injOn
    (Set.Finite.pi' fun _ : Fin n × Fin n => Set.finite_Icc (-b) b)
  intro g h i
  have u : |(entries g i : ℝ)| ≤ (b : ℝ) := (h i.1 i.2).trans (Int.le_ceil _)
  have z : |entries g i| ≤ b := by exact_mod_cast u
  exact abs_le.mp z

def groups (n : ℕ) : Set (Subgroup (IntGL n)) := {H | ∀ g ∈ H, Small g}

lemma finite_groups (n : ℕ) : (groups n).Finite := by
  apply Set.Finite.of_injOn (f := fun H : Subgroup (IntGL n) => (H : Set (IntGL n)))
    (t := 𝒫 {g : IntGL n | Small g}) _ _ (finite_entries n).powerset
  · intro H h x m; exact h x m
  · intro H _ K _ h
    exact SetLike.coe_injective h

/-- U is the matrix of the short integral basis, so H is U⁻¹ G U. -/
theorem catalogue (n : ℕ) (bound : ∀ G : Subgroup (IntGL n), Finite G →
    ∃ U : IntGL n, ∀ g ∈ G, Small (U⁻¹ * g * U)) : Catalogue (groups n) := by
  refine ⟨finite_groups n, fun H h => ⟨?_,h⟩,fun G hf => ?_⟩
  · have s : (H : Set (IntGL n)).Finite := (finite_entries n).subset fun g m => h g m
    exact s.to_subtype
  obtain ⟨U,hu⟩ := bound G hf
  let e := MulAut.conj U⁻¹
  have act (g : IntGL n) : e g = U⁻¹ * g * U := by simp [e]
  refine ⟨G.map e.toMonoidHom, ?_, U, fun g => ?_⟩
  · rintro _ ⟨g,m,rfl⟩
    change Small (e g)
    rw [act]
    exact hu _ m
  · rw [← act]
    exact (Subgroup.mem_map_iff_mem e.injective).symm

lemma abstract_iso {G H : Subgroup (IntGL n)} {U : IntGL n}
    (hu : ∀ g, g ∈ G ↔ U⁻¹ * g * U ∈ H) : Nonempty (G ≃* H) := by
  let e := MulAut.conj U⁻¹
  have eH : G.map e.toMonoidHom = H := by
    ext h
    obtain ⟨g,rfl⟩ := e.surjective h
    have act : e g = U⁻¹ * g * U := by simp [e]
    exact (Subgroup.mem_map_iff_mem e.injective).trans (by rw [hu g,act])
  exact ⟨(G.equivMapOfInjective e.toMonoidHom e.injective).trans (MulEquiv.subgroupCongr eH)⟩

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Boxes
