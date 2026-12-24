import Mathlib

namespace Arche.Lessons.Symmetric.FalseModular
noncomputable section

abbrev K := ZMod 3
abbrev V := Fin 3 → K

-- The (2,1) model in grp.symmetric.specht uses the entry in the singleton row.
def plane : Submodule K V := LinearMap.ker (show V →ₗ[K] K from
  { toFun := fun x => x 0 + x 1 + x 2
    map_add' := by intros; simp; abel
    map_smul' := by intros; simp [mul_add] })

lemma mem (x : V) : x ∈ plane ↔ x 0 + x 1 + x 2 = 0 := Iff.rfl

def act (p : Equiv.Perm (Fin 3)) (x : V) : V := x ∘ p.symm

lemma stable (p : Equiv.Perm (Fin 3)) (x : V) (hx : x ∈ plane) :
    act p x ∈ plane := by
  have e := Equiv.sum_comp p.symm x
  rw [mem] at hx ⊢
  simpa [act, Fin.sum_univ_three, hx] using e

def coords : plane ≃ₗ[K] (Fin 2 → K) where
  toFun x := ![x.val 0, x.val 1]
  invFun y := ⟨![y 0, y 1, -(y 0 + y 1)], by rw [mem]; simp⟩
  left_inv x := by
    have h := (mem x.val).mp x.property
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact (neg_eq_of_add_eq_zero_right h)
  right_inv y := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

def ones : V := fun _ => 1
def line : Submodule K V := K ∙ ones

/-- grp.symmetric.false-modular.witness. The fixed line is proper in the
two-dimensional Specht model and is invariant under every permutation. -/
theorem reducible :
    Module.finrank K plane = 2 ∧ ones ∈ plane ∧
    (∀ p, act p ones = ones) ∧ line ≠ ⊥ ∧ line < plane ∧
    ∀ p x, x ∈ line → act p x ∈ line := by
  have dim : Module.finrank K plane = 2 := by
    simpa using coords.finrank_eq
  have belongs : ones ∈ plane := by rw [mem]; decide
  have fixed : ∀ p, act p ones = ones := fun _ => rfl
  have nz : ones ≠ 0 := by
    intro h
    exact one_ne_zero (show (1 : K) = 0 from congrFun h 0)
  have rank : Module.finrank K line = 1 := finrank_span_singleton nz
  have proper : line < plane := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr belongs)) ?_
    intro e
    rw [e, dim] at rank
    contradiction
  refine ⟨dim, belongs, fixed, ?_, proper, ?_⟩
  · intro h
    exact nz (Submodule.mem_bot K |>.mp
      (h ▸ (Submodule.mem_span_singleton_self ones : ones ∈ line) : ones ∈ (⊥ : Submodule K V)))
  · intro p x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact Submodule.mem_span_singleton.mpr ⟨c,rfl⟩

end
end Arche.Lessons.Symmetric.FalseModular
