import Arche.Lessons.GroupProofs.ProductsSemidirect1.Shared
import Arche.Lessons.Cosets.ClassSize
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The conjugacy classes of a finite affine group, counted through centralisers. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect1.AffineClassesCentraliser

open Shared MulAction

variable {F : Type*} [Field F]

/-- The translations carry any point to any other. -/
instance transitive : IsPretransitive (Aff F) F :=
  ⟨fun x y => ⟨aff 1 (y - x), by rw [aff_smul, Units.val_one, one_mul, add_sub_cancel]⟩⟩

/-- Every point stabiliser has order `q - 1`, by orbit and stabiliser. -/
theorem card_stabilizer [Finite F] (x : F) : Nat.card (stabilizer (Aff F) x) = Nat.card F - 1 := by
  have h := (stabilizer (Aff F) x).index_mul_card
  rw [index_stabilizer_of_transitive, card_Aff] at h
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

/-- The stabiliser of `0` consists of the multiplications, so it is abelian. -/
theorem commute_at_zero {g h : Aff F} (hg : g ∈ stabilizer (Aff F) (0 : F))
    (hh : h ∈ stabilizer (Aff F) (0 : F)) : Commute g h := by
  obtain ⟨a, b, rfl⟩ := exists_aff g
  obtain ⟨c, d, rfl⟩ := exists_aff h
  rw [mem_stabilizer_iff, aff_smul, mul_zero, zero_add] at hg hh
  subst hg hh
  rw [commute_iff_eq, aff_mul, aff_mul, mul_zero, mul_zero, mul_comm]

/-- The stabiliser of `x` is the conjugate of that of `0` by `t_x`, so it is abelian too. -/
theorem commute_at {x : F} {g h : Aff F} (hg : g ∈ stabilizer (Aff F) x)
    (hh : h ∈ stabilizer (Aff F) x) : Commute g h := by
  have hx : aff 1 x • (0 : F) = x := by rw [aff_smul, mul_zero, zero_add]
  rw [← hx, stabilizer_smul_eq_stabilizer_map_conj] at hg hh
  obtain ⟨g', hg', rfl⟩ := hg
  obtain ⟨h', hh', rfl⟩ := hh
  exact (commute_at_zero hg' hh').map (MulAut.conj (aff 1 x)).toMonoidHom

/-- The centraliser of a map with one fixed point is the stabiliser of that point. -/
theorem centralizer_eq_stabilizer {a : Fˣ} (ha : a ≠ 1) (b : F) :
    Subgroup.centralizer {aff a b} = stabilizer (Aff F) (b / (1 - a) : F) := by
  have fixed : (aff a b).1 (b / (1 - a)) = b / (1 - a) := (fixed_iff ha b _).2 rfl
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro e
    refine (fixed_iff ha b _).1 ?_
    change (aff a b * g).1 (b / (1 - a)) = g.1 (b / (1 - a))
    rw [← e]
    exact congrArg g.1 fixed
  · intro hg
    exact (commute_at hg fixed).eq

/-- The centraliser of a translation `t_b` with `b ≠ 0` is the group of translations. -/
theorem centralizer_translation {b : F} (hb : b ≠ 0) :
    Subgroup.centralizer {aff 1 b} = (multiplier : Aff F →* Fˣ).ker := by
  ext g
  obtain ⟨c, d, rfl⟩ := exists_aff g
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, ← mul_inv_eq_iff_eq_mul, aff_conj, aff_inj,
    and_iff_right rfl, MonoidHom.mem_ker, multiplier_aff, Units.val_one, sub_self, mul_zero,
    add_zero, mul_eq_right₀ hb, Units.val_eq_one]

/-- The size of a class is the order of the group divided by that of the centraliser. -/
theorem class_size [Finite F] (g : Aff F) :
    (conjugatesOf g).ncard * Nat.card (Subgroup.centralizer {g}) =
      Nat.card F * (Nat.card F - 1) := by
  have h := (Arche.Lessons.Cosets.ClassSize.finiteClassSizeByLagrange g).2.1
  have e : conjugatesOf g = Set.range fun x => x * g * x⁻¹ := by
    ext k; exact isConj_iff
  rw [← card_Aff, ← h, e, ← Nat.card_coe_set_eq]

theorem size_fibre [Finite F] {a : Fˣ} (ha : a ≠ 1) (b : F) :
    (conjugatesOf (aff a b)).ncard = Nat.card F := by
  have h := class_size (aff a b)
  have two : 1 < Nat.card F := Finite.one_lt_card
  rw [centralizer_eq_stabilizer ha, card_stabilizer] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega) h

theorem size_translations [Finite F] {b : F} (hb : b ≠ 0) :
    (conjugatesOf (aff 1 b)).ncard = Nat.card F - 1 := by
  have h := class_size (aff 1 b)
  have ker : Nat.card (multiplier : Aff F →* Fˣ).ker = Nat.card F :=
    (Nat.card_coe_set_eq _).trans (ncard_fibre 1)
  rw [centralizer_translation hb, ker, mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

/-- Each class lies in a set of its own size, so it is that set. -/
theorem classes [Finite F] : Classes F where
  identity := by ext g; exact isConj_one_right
  translations b hb := by
    refine Set.eq_of_subset_of_ncard_le (fun g hg => ⟨?_, ?_⟩) ?_ (Set.toFinite _)
    · exact (multiplier_of_isConj hg).symm.trans (multiplier_aff 1 b)
    · rintro rfl
      exact (translation_iff.2 ⟨b, hb, rfl⟩).2 (isConj_one_left.1 hg)
    · rw [ncard_translations, size_translations hb]
  fibre a ha b := by
    refine Set.eq_of_subset_of_ncard_le (fun g hg => ?_) ?_ (Set.toFinite _)
    · exact (multiplier_of_isConj hg).symm.trans (multiplier_aff a b)
    · rw [ncard_fibre, size_fibre ha]

/-- Certifies `grp.products.affine-group-classes.proof-centraliser-is-a-point-stabiliser`, which
proves `grp.products.finite-affine-conjugacy-classes`: the list of the classes, their sizes and
number and the class equation, with the two centralisers on which the count rests. -/
theorem centraliserIsAPointStabiliser [Finite F] :
    Classes F ∧ Counts F ∧
      (∀ a : Fˣ, a ≠ 1 → ∀ b : F,
        Subgroup.centralizer {aff a b} = stabilizer (Aff F) (b / (1 - a) : F)) ∧
      ∀ b : F, b ≠ 0 → Subgroup.centralizer {aff 1 b} = (multiplier : Aff F →* Fˣ).ker :=
  ⟨classes, classes.counts, fun _ ha => centralizer_eq_stabilizer ha,
    fun _ hb => centralizer_translation hb⟩

end Arche.Lessons.GroupProofs.ProductsSemidirect1.AffineClassesCentraliser
