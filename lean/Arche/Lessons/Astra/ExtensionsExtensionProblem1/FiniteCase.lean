import Mathlib

namespace Arche.Lessons.Astra.ExtensionsExtensionProblem1.FiniteCase

section
variable {N Q E F : Type*} [Group N] [Group Q] [Group E] [Group F]

private theorem size (S : GroupExtension N E Q) : Nat.card E = Nat.card N * Nat.card Q := by
  have eq := Subgroup.card_ker_mul_card_range S.rightHom
  rw [← S.range_inl_eq_ker_rightHom,
    S.rightHom.range_eq_top_of_surjective S.rightHom_surjective, Subgroup.card_top,
    ← Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv] at eq
  exact eq.symm

theorem certificate [Finite E] [Finite F] (S : GroupExtension N E Q) (T : GroupExtension N F Q)
    (f : E →* F) (left : ∀ n, f (S.inl n) = T.inl n)
    (right : ∀ x, T.rightHom (f x) = S.rightHom x) :
    ∃ e : S.Equiv T, e.toMulEquiv.toMonoidHom = f ∧
      (∀ n, e.symm (T.inl n) = S.inl n) ∧ (∀ y, S.rightHom (e.symm y) = T.rightHom y) := by
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro x hx
    have mem : x ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, ← right, hx, map_one]
    obtain ⟨n, rfl⟩ := mem
    have eq : n = 1 := T.inl_injective (by rw [← left, hx, map_one])
    rw [eq, map_one]
  have bij := (Nat.bijective_iff_injective_and_card f).mpr ⟨inj, (size S).trans (size T).symm⟩
  let e : S.Equiv T := {
    toMulEquiv := MulEquiv.ofBijective f bij
    inl_comm := funext left
    rightHom_comm := funext right
  }
  exact ⟨e, rfl, e.symm.map_inl, e.symm.rightHom_map⟩


end
end Arche.Lessons.Astra.ExtensionsExtensionProblem1.FiniteCase
