import Arche.Drills.Items.EightPoints
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Module.ZMod

set_option autoImplicit false

namespace Arche.Developments.ThroughAndBack.Claim8

/-!
Certificate for the claim `m8` of `dev.cat.natural.preserves.through-and-back`, stated in the problem "The
symmetries do not come along either" and its answer. `V n` is `Fin n → ZMod 2`, the rows of `n` entries `0`
or `1` with addition modulo `2`, and `Multiplicative (V n)` is this group in the notation of the general
theory. `MulAut G` is the group of the isomorphisms from `G` to itself, with composition.
-/

open CategoryTheory

universe u

/-- The rows of `n` entries `0` or `1`. -/
abbrev V (n : ℕ) : Type := Fin n → ZMod 2

/-! ### The groups `Aut(V₂)` and `Aut(V₃)` -/

/-- An isomorphism from `V n` to itself is the multiplication by exactly one invertible matrix, and
composites belong to products. -/
def matrices (n : ℕ) : MulAut (Multiplicative (V n)) ≃* GL (Fin n) (ZMod 2) :=
  MulEquiv.trans
    { toFun := fun e =>
        { (AddEquiv.toMultiplicative.symm e).toAddMonoidHom.toZModLinearMap 2 with
          invFun := (AddEquiv.toMultiplicative.symm e).symm
          left_inv := (AddEquiv.toMultiplicative.symm e).symm_apply_apply
          right_inv := (AddEquiv.toMultiplicative.symm e).apply_symm_apply }
      invFun := fun f => AddEquiv.toMultiplicative f.toAddEquiv
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (V n)).symm.trans
      Matrix.GeneralLinearGroup.toLin.symm)

theorem card_two : Nat.card (MulAut (Multiplicative (V 2))) = 6 := by
  rw [Nat.card_congr (matrices 2).toEquiv, Matrix.card_GL_field]
  simp [Fin.prod_univ_two]

theorem card_three : Nat.card (MulAut (Multiplicative (V 3))) = 168 := by
  rw [Nat.card_congr (matrices 3).toEquiv, Matrix.card_GL_field]
  simp [Fin.prod_univ_three]

theorem simple_three : IsSimpleGroup (MulAut (Multiplicative (V 3))) :=
  have := Arche.Drills.Items.EightPoints.simple_three
  (matrices 3).isSimpleGroup

/-! ### The way there and back -/

/-- `s` adds a `0` at the end. -/
def s : V 2 →+ V 3 where
  toFun v := ![v 0, v 1, 0]
  map_zero' := by decide
  map_add' := by decide

/-- `r` leaves the last entry out. -/
def r : V 3 →+ V 2 where
  toFun v := ![v 0, v 1]
  map_zero' := by decide
  map_add' := by decide

theorem r_s (v : V 2) : r (s v) = v := by
  revert v
  decide

/-- `V n` as an object of the category of groups, in the universe `u`. -/
abbrev W (n : ℕ) : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative (V n)))

/-- A homomorphism between the rows as an arrow in the category of groups. -/
def arrow {m n : ℕ} (f : V m →+ V n) : W.{u} m ⟶ W n :=
  GrpCat.ofHom (MulEquiv.ulift.symm.toMonoidHom.comp (f.toMultiplicative.comp MulEquiv.ulift.toMonoidHom))

theorem way : arrow.{u} s ≫ arrow r = 𝟙 (W 2) :=
  GrpCat.ext fun x => ULift.ext (congrArg Multiplicative.ofAdd (r_s x.down.toAdd))

/-- The universe changes nothing in the group of the automorphisms. -/
def same (n : ℕ) : MulAut (W.{u} n) ≃* MulAut (Multiplicative (V n)) :=
  MulAut.congr MulEquiv.ulift

/-- The argument of the answer: a homomorphism from a simple group with `168` elements reaches `168` elements
or one, and never exactly `6`. -/
theorem never_six {G H : Type*} [Group G] [Group H] [IsSimpleGroup G] (hG : Nat.card G = 168)
    (hH : Nat.card H = 6) (f : G →* H) : ¬ Function.Surjective f := by
  intro onto
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (H := f.ker) with h | h
  · have c := Nat.card_congr (Equiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp h, onto⟩)
    omega
  · have one (y : H) : y = 1 := by
      obtain ⟨x, rfl⟩ := onto y
      exact MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top x)
    have : Subsingleton H := ⟨fun a b => (one a).trans (one b).symm⟩
    rw [Nat.card_of_subsingleton 1] at hH
    omega

/-- Claim `m8`. In the last part `F` is any functor from groups to groups, and nothing is assumed about its
values on the homomorphisms. `IsSimpleGroup G` says that `G` has more than one element and no normal
subgroups but itself and `{e}`. -/
theorem certificate :
    Nat.card (MulAut (Multiplicative (V 2))) = 6 ∧ Nat.card (MulAut (Multiplicative (V 3))) = 168 ∧ IsSimpleGroup (MulAut (Multiplicative (V 3))) ∧
    ¬ ∃ F : GrpCat.{u} ⥤ GrpCat.{u}, ∀ G : GrpCat.{u}, Nonempty (F.obj G ≅ GrpCat.of (MulAut G)) := by
  refine ⟨card_two, card_three, simple_three, ?_⟩
  rintro ⟨F, hF⟩
  obtain ⟨i⟩ := hF (W 2)
  obtain ⟨j⟩ := hF (W 3)
  let a : F.obj (W 2) ≃* MulAut (Multiplicative (V 2)) := i.groupIsoToMulEquiv.trans (same 2)
  let b : F.obj (W 3) ≃* MulAut (Multiplicative (V 3)) := j.groupIsoToMulEquiv.trans (same 3)
  have kept : F.map (arrow s) ≫ F.map (arrow r) = 𝟙 (F.obj (W 2)) := by
    rw [← F.map_comp, way, F.map_id]
  have := simple_three
  have : IsSimpleGroup (F.obj (W 3)) := b.isSimpleGroup
  exact never_six ((Nat.card_congr b.toEquiv).trans card_three) ((Nat.card_congr a.toEquiv).trans card_two)
    (F.map (arrow r)).hom fun y => ⟨F.map (arrow s) y, ConcreteCategory.congr_hom kept y⟩

end Arche.Developments.ThroughAndBack.Claim8
