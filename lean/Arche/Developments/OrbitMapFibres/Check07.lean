import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.End

set_option autoImplicit false

namespace Arche.Developments.OrbitMapFibres.Check07

/-!
Certificate for the check `dev.grp.actions.orbit-map.fibres-are-cosets.check-07`.

For a subgroup `H` of a group `G`:
* `G` acting on `G ⧸ H` by left multiplication: the orbit of the point `H` is all of `G ⧸ H`
  and its stabiliser is `H`;
* `H` acting on `G` by left multiplication `h • g = h * g`: the orbit of `g` is the right coset
  `{h * g | h ∈ H}` and the stabiliser of `g` is trivial.
The wrong options are refuted in `S₃` with `H = {1, (1 2)}` (points `1, 2, 3` are `0, 1, 2`).
-/

section
variable {G : Type} [Group G] (H : Subgroup G)

/-- The orbit of the point `H` in `G ⧸ H` is everything. -/
theorem orbit_one : MulAction.orbit G ((1 : G) : G ⧸ H) = Set.univ := by
  ext q
  simp only [Set.mem_univ, iff_true]
  induction q using QuotientGroup.induction_on with
  | H g => exact ⟨g, by simp [MulAction.Quotient.smul_mk]⟩

/-- The stabiliser of the point `H` in `G ⧸ H` is `H`. -/
theorem stabilizer_one : MulAction.stabilizer G ((1 : G) : G ⧸ H) = H := by
  ext a
  rw [MulAction.mem_stabilizer_iff, MulAction.Quotient.smul_mk, QuotientGroup.eq]
  simp

/-- The action of `H` on `G` is left multiplication. -/
theorem smul_def (h : H) (g : G) : h • g = (h : G) * g := rfl

/-- The orbit of `g` under `H` is the right coset `H g`. -/
theorem orbit_eq (g : G) : MulAction.orbit H g = {y : G | ∃ h ∈ H, y = h * g} := by
  ext y
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, h.2, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨⟨h, hh⟩, rfl⟩

/-- The stabiliser of `g` in `H` is trivial. -/
theorem stabilizer_eq_bot (g : G) : MulAction.stabilizer H g = ⊥ := by
  ext a
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot, smul_def]
  constructor
  · intro e
    exact Subtype.ext (mul_eq_right.1 e)
  · rintro rfl
    simp

end

/-- The subgroup `{1, (1 2)}` of `S₃`. -/
def H12 : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {x | x = 1 ∨ x = Equiv.swap 0 1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · simp
    · simp
    · simp
    · exact Or.inl (by decide)
  inv_mem' := by
    rintro a (rfl | rfl)
    · simp
    · exact Or.inr (by decide)

theorem mem_H12 (σ : Equiv.Perm (Fin 3)) : σ ∈ H12 ↔ σ = 1 ∨ σ = Equiv.swap 0 1 := Iff.rfl

theorem swap02_not_mem : Equiv.swap (0 : Fin 3) 2 ∉ H12 := by
  rw [mem_H12]; decide

theorem swap01_mem : Equiv.swap (0 : Fin 3) 1 ∈ H12 := Or.inr rfl

/-- Blank 1, wrong option: the orbit of the point `H` is not a single point. -/
theorem blank1_wrong :
    MulAction.orbit (Equiv.Perm (Fin 3)) (((1 : Equiv.Perm (Fin 3)) : _ ⧸ H12)) ≠
      {((1 : Equiv.Perm (Fin 3)) : _ ⧸ H12)} := by
  intro e
  have hm : (Equiv.swap (0 : Fin 3) 2) • (((1 : Equiv.Perm (Fin 3)) : _ ⧸ H12)) ∈
      MulAction.orbit (Equiv.Perm (Fin 3)) (((1 : Equiv.Perm (Fin 3)) : _ ⧸ H12)) :=
    MulAction.mem_orbit _ _
  rw [e, Set.mem_singleton_iff, MulAction.Quotient.smul_mk, QuotientGroup.eq] at hm
  apply swap02_not_mem
  simpa using hm

/-- Blank 2, wrong options: `H` is neither `{e}` nor `G`, so neither is the stabiliser. -/
theorem blank2_wrong :
    H12 ≠ ⊥ ∧ H12 ≠ ⊤ ∧
    MulAction.stabilizer (Equiv.Perm (Fin 3)) (((1 : Equiv.Perm (Fin 3)) : _ ⧸ H12)) ≠ ⊥ ∧
    MulAction.stabilizer (Equiv.Perm (Fin 3)) (((1 : Equiv.Perm (Fin 3)) : _ ⧸ H12)) ≠ ⊤ := by
  have h1 : H12 ≠ ⊥ := by
    intro e
    have := swap01_mem
    rw [e, Subgroup.mem_bot] at this
    revert this; decide
  have h2 : H12 ≠ ⊤ := by
    intro e
    apply swap02_not_mem
    rw [e]; exact Subgroup.mem_top _
  rw [stabilizer_one]
  exact ⟨h1, h2, h1, h2⟩

/-- Blank 3, wrong options. -/
theorem blank3_wrong :
    {y : Equiv.Perm (Fin 3) | ∃ h ∈ H12, y = h * Equiv.swap 0 2} =
        {Equiv.swap 0 2, (finRotate 3)⁻¹} ∧
    {y : Equiv.Perm (Fin 3) | ∃ h ∈ H12, y = Equiv.swap 0 2 * h} =
        {Equiv.swap 0 2, finRotate 3} ∧
    {y : Equiv.Perm (Fin 3) | ∃ h ∈ H12, y = h * Equiv.swap 0 2} ≠
      {y : Equiv.Perm (Fin 3) | ∃ h ∈ H12, y = Equiv.swap 0 2 * h} ∧
    {y : Equiv.Perm (Fin 3) | ∃ h ∈ H12, y = h * Equiv.swap 0 2} ≠ Set.univ := by
  have hR : {y : Equiv.Perm (Fin 3) | ∃ h ∈ H12, y = h * Equiv.swap 0 2} =
      {Equiv.swap 0 2, (finRotate 3)⁻¹} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, hh, rfl⟩
      rcases (mem_H12 h).1 hh with rfl | rfl
      · left; simp
      · right; decide
    · rintro (rfl | rfl)
      · exact ⟨1, H12.one_mem, by simp⟩
      · exact ⟨Equiv.swap 0 1, swap01_mem, by decide⟩
  have hL : {y : Equiv.Perm (Fin 3) | ∃ h ∈ H12, y = Equiv.swap 0 2 * h} =
      {Equiv.swap 0 2, finRotate 3} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, hh, rfl⟩
      rcases (mem_H12 h).1 hh with rfl | rfl
      · left; simp
      · right; decide
    · rintro (rfl | rfl)
      · exact ⟨1, H12.one_mem, by simp⟩
      · exact ⟨Equiv.swap 0 1, swap01_mem, by decide⟩
  refine ⟨hR, hL, ?_, ?_⟩
  · rw [hR, hL]
    intro e
    have : finRotate 3 ∈ ({Equiv.swap 0 2, (finRotate 3)⁻¹} : Set (Equiv.Perm (Fin 3))) := by
      rw [e]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    revert this; decide
  · rw [hR]
    intro e
    have : (1 : Equiv.Perm (Fin 3)) ∈ ({Equiv.swap 0 2, (finRotate 3)⁻¹} :
        Set (Equiv.Perm (Fin 3))) := by
      rw [e]; exact Set.mem_univ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    revert this; decide

/-- Blank 4, wrong options: the stabiliser is trivial, whereas `H` is not, and for `g = 1`
the subgroup `H ⊓ g H g⁻¹` is `H`. -/
theorem blank4_wrong :
    (∀ g : Equiv.Perm (Fin 3), MulAction.stabilizer H12 g = ⊥) ∧
    (⊤ : Subgroup H12) ≠ ⊥ ∧
    H12 ⊓ H12.map (MulAut.conj (1 : Equiv.Perm (Fin 3))).toMonoidHom = H12 ∧
    H12 ⊓ H12.map (MulAut.conj (1 : Equiv.Perm (Fin 3))).toMonoidHom ≠ ⊥ := by
  have hmap : H12.map (MulAut.conj (1 : Equiv.Perm (Fin 3))).toMonoidHom = H12 := by
    ext x
    simp [Subgroup.mem_map]
  have hinf : H12 ⊓ H12.map (MulAut.conj (1 : Equiv.Perm (Fin 3))).toMonoidHom = H12 := by
    rw [hmap, inf_idem]
  refine ⟨stabilizer_eq_bot H12, ?_, hinf, ?_⟩
  · intro e
    have : (⟨Equiv.swap 0 1, swap01_mem⟩ : H12) ∈ (⊤ : Subgroup H12) := Subgroup.mem_top _
    rw [e, Subgroup.mem_bot] at this
    have := congrArg Subtype.val this
    revert this; decide
  · rw [hinf]
    intro e
    have := swap01_mem
    rw [e, Subgroup.mem_bot] at this
    revert this; decide

theorem certificate :
    (∀ (G : Type) [Group G] (H : Subgroup G),
      MulAction.orbit G ((1 : G) : G ⧸ H) = Set.univ) ∧
    (∀ (G : Type) [Group G] (H : Subgroup G),
      MulAction.stabilizer G ((1 : G) : G ⧸ H) = H) ∧
    (∀ (G : Type) [Group G] (H : Subgroup G) (h : H) (g : G), h • g = (h : G) * g) ∧
    (∀ (G : Type) [Group G] (H : Subgroup G) (g : G),
      MulAction.orbit H g = {y : G | ∃ h ∈ H, y = h * g}) ∧
    (∀ (G : Type) [Group G] (H : Subgroup G) (g : G), MulAction.stabilizer H g = ⊥) ∧
    (MulAction.orbit (Equiv.Perm (Fin 3)) (((1 : Equiv.Perm (Fin 3)) : _ ⧸ H12)) ≠
      {((1 : Equiv.Perm (Fin 3)) : _ ⧸ H12)}) ∧
    (H12 ≠ ⊥ ∧ H12 ≠ ⊤ ∧
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (((1 : Equiv.Perm (Fin 3)) : _ ⧸ H12)) ≠ ⊥ ∧
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (((1 : Equiv.Perm (Fin 3)) : _ ⧸ H12)) ≠ ⊤) ∧
    ({y : Equiv.Perm (Fin 3) | ∃ h ∈ H12, y = h * Equiv.swap 0 2} =
        {Equiv.swap 0 2, (finRotate 3)⁻¹} ∧
      {y : Equiv.Perm (Fin 3) | ∃ h ∈ H12, y = Equiv.swap 0 2 * h} =
        {Equiv.swap 0 2, finRotate 3} ∧
      {y : Equiv.Perm (Fin 3) | ∃ h ∈ H12, y = h * Equiv.swap 0 2} ≠
        {y : Equiv.Perm (Fin 3) | ∃ h ∈ H12, y = Equiv.swap 0 2 * h} ∧
      {y : Equiv.Perm (Fin 3) | ∃ h ∈ H12, y = h * Equiv.swap 0 2} ≠ Set.univ) ∧
    ((∀ g : Equiv.Perm (Fin 3), MulAction.stabilizer H12 g = ⊥) ∧
      (⊤ : Subgroup H12) ≠ ⊥ ∧
      H12 ⊓ H12.map (MulAut.conj (1 : Equiv.Perm (Fin 3))).toMonoidHom = H12 ∧
      H12 ⊓ H12.map (MulAut.conj (1 : Equiv.Perm (Fin 3))).toMonoidHom ≠ ⊥) :=
  ⟨fun _ _ H => orbit_one H, fun _ _ H => stabilizer_one H,
   fun _ _ H h g => smul_def H h g, fun _ _ H g => orbit_eq H g,
   fun _ _ H g => stabilizer_eq_bot H g,
   blank1_wrong, blank2_wrong, blank3_wrong, blank4_wrong⟩

end Arche.Developments.OrbitMapFibres.Check07
