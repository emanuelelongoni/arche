import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Shared

namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra1.Centralisers

open Matrix Subgroup
open scoped MatrixGroups

abbrev A := alternatingGroup (Fin 6)
abbrev L := GL (Fin 3) (ZMod 2)
abbrev D := DihedralGroup 4
abbrev Cent {G : Type*} [Group G] (x : G) := centralizer ({x} : Set G)

def s : A := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
  apply Equiv.Perm.mem_alternatingGroup.mpr
  decide +kernel⟩

def t : L :=
  ⟨!![1, 0, 1; 0, 1, 0; 0, 0, 1], !![1, 0, 1; 0, 1, 0; 0, 0, 1],
    by decide +kernel, by decide +kernel⟩

private def rA : A :=
  ⟨Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 4 5, by
    apply Equiv.Perm.mem_alternatingGroup.mpr
    decide +kernel⟩

private def uA : A := ⟨Equiv.swap 0 1 * Equiv.swap 4 5, by
  apply Equiv.Perm.mem_alternatingGroup.mpr
  decide +kernel⟩

private def rL : L :=
  ⟨!![1, 1, 0; 0, 1, 1; 0, 0, 1], !![1, 1, 1; 0, 1, 1; 0, 0, 1],
    by decide +kernel, by decide +kernel⟩

private def uL : L :=
  ⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], !![1, 1, 0; 0, 1, 0; 0, 0, 1],
    by decide +kernel, by decide +kernel⟩

private def representation {G : Type*} [Group G] (r u : G) : D → G
  | .r i => r ^ i.val
  | .sr i => u * r ^ i.val

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem card_cent_A : Nat.card (Cent s) = 8 := by
  let e : Cent s ≃ {x : A // x * s = s * x} :=
    Equiv.subtypeEquivRight fun _ => mem_centralizer_singleton_iff
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

private abbrev Entries := Fin 3 → Fin 3 → ZMod 2

private def determinant (a : Entries) : ZMod 2 :=
  a 0 0 * a 1 1 * a 2 2 - a 0 0 * a 1 2 * a 2 1 - a 0 1 * a 1 0 * a 2 2 +
    a 0 1 * a 1 2 * a 2 0 + a 0 2 * a 1 0 * a 2 1 - a 0 2 * a 1 1 * a 2 0

private theorem det_eq (a : Entries) : (Matrix.of a).det = determinant a :=
  Matrix.det_fin_three _

private theorem det_nonzero (g : L) : determinant (show Entries from g.val) ≠ 0 := by
  have h : (Matrix.of (show Entries from g.val)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
  rw [det_eq] at h
  exact h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem card_cent_L : Nat.card (Cent t) = 8 := by
  let e : Cent t ≃ {a : Entries // Matrix.of a * t.val = t.val * Matrix.of a ∧ determinant a ≠ 0} :=
    { toFun := fun g => ⟨g.val.val, congrArg Units.val (mem_centralizer_singleton_iff.mp g.2),
        det_nonzero g.val⟩
      invFun := fun a => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of a.1)
          (by rw [det_eq]; exact a.2.2),
        mem_centralizer_singleton_iff.mpr (Units.ext a.2.1)⟩
      left_inv := fun _ => Subtype.ext (Units.ext rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem entry_check :
    ∀ a : Entries, (Matrix.of a * t.val = t.val * Matrix.of a) ↔
      a 1 0 = 0 ∧ a 2 0 = 0 ∧ a 2 1 = 0 ∧ a 0 0 = a 2 2 := by decide +kernel

theorem gl_centraliser_entries (g : L) :
    g ∈ Cent t ↔
      g.val 1 0 = 0 ∧ g.val 2 0 = 0 ∧ g.val 2 1 = 0 ∧ g.val 0 0 = g.val 2 2 := by
  rw [mem_centralizer_singleton_iff]
  exact Iff.trans ⟨fun h => congrArg Units.val h, Units.ext⟩
    (entry_check (show Entries from g.val))

set_option maxHeartbeats 6000000 in
private theorem unitriangular_check :
    ∀ a : Entries, determinant a ≠ 0 →
      ((a 1 0 = 0 ∧ a 2 0 = 0 ∧ a 2 1 = 0 ∧ a 0 0 = a 2 2) ↔
        (a 1 0 = 0 ∧ a 2 0 = 0 ∧ a 2 1 = 0 ∧ a 0 0 = 1 ∧ a 1 1 = 1 ∧ a 2 2 = 1)) := by
  decide +kernel

theorem gl_centraliser_unitriangular (g : L) :
    g ∈ Cent t ↔
      g.val 1 0 = 0 ∧ g.val 2 0 = 0 ∧ g.val 2 1 = 0 ∧
      g.val 0 0 = 1 ∧ g.val 1 1 = 1 ∧ g.val 2 2 = 1 :=
  (gl_centraliser_entries g).trans (unitriangular_check _ (det_nonzero g))

set_option maxHeartbeats 6000000 in
private def homA : D →* Cent s where
  toFun := fun d => ⟨representation rA uA d, mem_centralizer_singleton_iff.mpr
    ((show ∀ x : D, representation rA uA x * s = s * representation rA uA x by
      decide +kernel) d)⟩
  map_one' := Subtype.ext rfl
  map_mul' := fun a b => Subtype.ext
    ((show ∀ x y : D, representation rA uA (x * y) =
      representation rA uA x * representation rA uA y by decide +kernel) a b)

set_option maxHeartbeats 6000000 in
private def homL : D →* Cent t where
  toFun := fun d => ⟨representation rL uL d, mem_centralizer_singleton_iff.mpr
    ((show ∀ x : D, representation rL uL x * t = t * representation rL uL x by
      decide +kernel) d)⟩
  map_one' := Subtype.ext rfl
  map_mul' := fun a b => Subtype.ext
    ((show ∀ x y : D, representation rL uL (x * y) =
      representation rL uL x * representation rL uL y by decide +kernel) a b)

set_option maxHeartbeats 6000000 in
noncomputable def centraliserA : D ≃* Cent s :=
  MulEquiv.ofBijective homA
    ((show Function.Injective homA by decide +kernel).bijective_of_nat_card_le
      (by rw [card_cent_A, DihedralGroup.nat_card]))

set_option maxHeartbeats 6000000 in
noncomputable def centraliserL : D ≃* Cent t :=
  MulEquiv.ofBijective homL
    ((show Function.Injective homL by decide +kernel).bijective_of_nat_card_le
      (by rw [card_cent_L, DihedralGroup.nat_card]))

theorem witness :
    IsSimpleGroup A ∧ IsSimpleGroup L ∧ ¬ IsMulCommutative A ∧ ¬ IsMulCommutative L ∧
    Nat.card A = 360 ∧ Nat.card L = 168 ∧ orderOf s = 2 ∧ orderOf t = 2 ∧
    Nat.card (Cent s) = 8 ∧ Nat.card (Cent t) = 8 ∧
    Nonempty (D ≃* Cent s) ∧ Nonempty (D ≃* Cent t) ∧
    Nonempty (Cent s ≃* Cent t) ∧ ¬ Nonempty (A ≃* L) := by
  have cardA : Nat.card A = 360 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have cardL : Nat.card L = 168 := Arche.Lessons.SmallSimple.OneSixtyEight.card_GL3
  refine ⟨alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; decide), ?_, ?_, ?_, cardA, cardL,
    orderOf_eq_prime (by decide +kernel) (by decide +kernel),
    orderOf_eq_prime (by decide +kernel) (by decide +kernel),
    card_cent_A, card_cent_L, ⟨centraliserA⟩, ⟨centraliserL⟩,
    ⟨centraliserA.symm.trans centraliserL⟩, ?_⟩
  · exact Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Shared.simple3
  · intro h
    exact (by decide +kernel : rA * uA ≠ uA * rA) ((isMulCommutative_iff.mp h) rA uA)
  · intro h
    exact (by decide +kernel : rL * uL ≠ uL * rL) ((isMulCommutative_iff.mp h) rL uL)
  · rintro ⟨e⟩
    have h := Nat.card_congr e.toEquiv
    rw [cardA, cardL] at h
    contradiction

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra1.Centralisers
