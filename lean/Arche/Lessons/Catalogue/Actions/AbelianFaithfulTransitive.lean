import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-! # A faithful transitive action of an abelian group is regular

A set with a transitive action is not empty, as in the definition of the library. An action is regular
if it is transitive and free. -/

namespace Arche.Lessons.Catalogue.Actions.AbelianFaithfulTransitive

open MulAction

/-- The action is transitive on a non-empty set, and only the identity fixes a point. -/
structure Regular (G X : Type*) [Group G] [MulAction G X] : Prop where
  nonempty : Nonempty X
  transitive : ∀ x y : X, ∃ g : G, g • x = y
  free : ∀ (x : X) (g : G), g • x = x → g = 1

/-- For a regular action every orbit map is a bijection, so the set has the size of the group. -/
lemma Regular.card_eq {G X : Type*} [Group G] [MulAction G X] (h : Regular G X) :
    Nat.card X = Nat.card G := by
  obtain ⟨x⟩ := h.nonempty
  refine (Nat.card_congr (Equiv.ofBijective (fun g : G => g • x) ⟨fun a b e => ?_, h.transitive x⟩)).symm
  have e : a • x = b • x := e
  exact (inv_mul_eq_one.mp (h.free x (b⁻¹ * a) (by rw [mul_smul, e, inv_smul_smul]))).symm

/-- Atom: `grp.actions.abelian-faithful-transitive-is-regular.proof-commute-and-move`. -/
theorem by_commuting {G X : Type*} [CommGroup G] [MulAction G X] (ne : Nonempty X)
    (trans : ∀ x y : X, ∃ g : G, g • x = y)
    (faithful : ∀ g : G, (∀ x : X, g • x = x) → g = 1) :
    Regular G X ∧ (Finite G → Nat.card X = Nat.card G) := by
  have reg : Regular G X := ⟨ne, trans, fun x g hg => faithful g fun y => by
    obtain ⟨h, rfl⟩ := trans x y
    calc g • h • x = (g * h) • x := (mul_smul _ _ _).symm
      _ = (h * g) • x := by rw [mul_comm]
      _ = h • g • x := mul_smul _ _ _
      _ = h • x := by rw [hg]⟩
  exact ⟨reg, fun _ => reg.card_eq⟩

/-- Atom: `grp.actions.abelian-faithful-transitive-is-regular.proof-stabiliser-equals-kernel`. -/
theorem by_stabiliser_and_kernel {G X : Type*} [CommGroup G] [MulAction G X] (ne : Nonempty X)
    (trans : ∀ x y : X, ∃ g : G, g • x = y)
    (faithful : ∀ g : G, (∀ x : X, g • x = x) → g = 1) :
    Regular G X ∧ (Finite G → Nat.card X = Nat.card G) := by
  obtain ⟨x⟩ := ne
  -- the kernel is the intersection of the stabilisers
  have k1 : (toPermHom G X).ker = ⨅ y : X, stabilizer G y := by
    ext g
    simp [MonoidHom.mem_ker, Equiv.ext_iff, Subgroup.mem_iInf]
  -- the stabilisers are the conjugates of one of them
  have k2 : (⨅ y : X, stabilizer G y) =
      ⨅ g : G, (stabilizer G x).map (MulAut.conj g).toMonoidHom := by
    refine le_antisymm (le_iInf fun g => ?_) (le_iInf fun y => ?_)
    · rw [← stabilizer_smul_eq_stabilizer_map_conj]
      exact iInf_le _ _
    · obtain ⟨g, rfl⟩ := trans x y
      rw [stabilizer_smul_eq_stabilizer_map_conj]
      exact iInf_le (fun g : G => (stabilizer G x).map (MulAut.conj g).toMonoidHom) g
  -- in an abelian group a subgroup equals its conjugates
  have k3 : ∀ g : G, (stabilizer G x).map (MulAut.conj g).toMonoidHom = stabilizer G x := by
    intro g
    ext k
    simp [Subgroup.mem_map]
  have k4 : (toPermHom G X).ker = stabilizer G x := by
    rw [k1, k2]
    simp only [k3, iInf_const]
  have k5 : (toPermHom G X).ker = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => faithful g fun y => ?_
    exact Equiv.ext_iff.mp (MonoidHom.mem_ker.mp hg) y
  -- one trivial stabiliser makes all of them trivial
  have reg : Regular G X := ⟨⟨x⟩, trans, fun y g hg => by
    obtain ⟨h, rfl⟩ := trans x y
    have m : g ∈ stabilizer G (h • x) := hg
    rw [stabilizer_smul_eq_stabilizer_map_conj, ← k4, k5, Subgroup.map_bot] at m
    exact Subgroup.mem_bot.mp m⟩
  exact ⟨reg, fun _ => reg.card_eq⟩

end Arche.Lessons.Catalogue.Actions.AbelianFaithfulTransitive
