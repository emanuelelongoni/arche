import Arche.Lessons.Actions.RotationOfTuplesWithProductE
import Arche.Lessons.Catalogue.Sylow.ExistenceByClassEquation
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer

namespace Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Actions

open Arche.Lessons.Actions.RotationOfTuplesWithProductE
open Arche.Lessons.Catalogue.Sylow.ExistenceByClassEquation (dvd_center)
open Equiv.Perm VectorsProdEqOne MulAction Subgroup
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
lemma stays (t : X G p) :
    rotate t 1 = t ↔ ∃ a : G, t.val.val = List.replicate p a ∧ a ^ p = 1 := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := List.rotate_one_eq_self_iff_eq_replicate.mp
      (Subtype.ext_iff.mp (Subtype.ext_iff.mp h))
    rw [t.val.property] at ha
    refine ⟨a,ha,?_⟩
    rw [← List.prod_replicate, ← ha]
    exact t.property
  · rintro ⟨a,ha,_⟩
    apply Subtype.ext
    apply Subtype.ext
    change t.val.val.rotate 1 = t.val.val
    rw [ha,List.rotate_replicate]

theorem rings (hp : p.Prime) (hd : p ∣ Nat.card G) :
    Nat.card (X G p) = Nat.card G ^ (p-1) ∧
    Function.Bijective (fun t : X G p => rotate t 1) ∧
    (∀ t : X G p, rotate t 1 = t ↔
      ∃ a : G, t.val.val = List.replicate p a ∧ a ^ p = 1) ∧
    0 < Nat.card {t : X G p // rotate t 1 = t} ∧
    p ∣ Nat.card {t : X G p // rotate t 1 = t} := by
  let := Fintype.ofFinite G
  refine ⟨?_,?_,stays,?_⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, VectorsProdEqOne.card]
  · cases p with
    | zero => exact (hp.ne_zero rfl).elim
    | succ m => exact (turn G m).bijective
  let f : {a : G // a ^ p = 1} → {t : X G p // rotate t 1 = t} := fun a =>
    ⟨⟨List.Vector.replicate p a.val, (List.prod_replicate p a.val).trans a.property⟩,
      (stays _).mpr ⟨a.val,rfl,a.property⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (List.replicate_right_injective hp.ne_zero
        (congrArg (fun t : {t : X G p // rotate t 1 = t} => t.val.val.val) h))
    · intro t
      obtain ⟨a,ha,h⟩ := (stays t.val).mp t.property
      exact ⟨⟨a,h⟩, Subtype.ext (Subtype.ext (Subtype.ext ha.symm))⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  have : Nonempty {a : G // a ^ p = 1} := ⟨⟨1,one_pow _⟩⟩
  exact ⟨Nat.card_pos,(solutionsByFixedTuples hp hd).1⟩

theorem smallerOrCentre (hp : p.Prime) (hd : p ∣ Nat.card G)
    (h : ∀ a : G, a ∉ center G → ¬ p ∣ Nat.card (centralizer {a})) :
    p ∣ Nat.card (center G) := by
  apply dvd_center hd
  intro a ha
  have hn : a ∉ center G := fun hx => ha
    (centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hx))
  exact (hp.dvd_mul.mp ((centralizer {a}).card_mul_index ▸ hd)).resolve_left (h a hn)

theorem subsets (hp : p.Prime) {k m : ℕ} (hG : Nat.card G = p^k*m)
    (S : Set G) (hS : Nat.card S = p^k) (ho : ¬ p ∣ Nat.card (orbit G S)) :
    Nat.card (stabilizer G S) = p^k := by
  have prod := (stabilizer G S).index_mul_card
  rw [index_stabilizer, ← Nat.card_coe_set_eq, hG] at prod
  have hd : p^k ∣ Nat.card (stabilizer G S) := by
    apply ((hp.coprime_iff_not_dvd.mpr ho).pow_left k).dvd_of_dvd_mul_left
    rw [prod]
    exact dvd_mul_right _ _
  have pos : 0 < Nat.card S := hS.symm ▸ pow_pos hp.pos k
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp pos).1
  have inj : Function.Injective (fun g : stabilizer G S => g • x) :=
    fun g h he => Subtype.ext (mul_right_cancel (show g.val * x.val = h.val * x.val from
      congrArg Subtype.val he))
  exact le_antisymm ((Nat.card_le_card_of_injective _ inj).trans hS.le)
    (Nat.le_of_dvd Nat.card_pos hd)

end Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Actions
