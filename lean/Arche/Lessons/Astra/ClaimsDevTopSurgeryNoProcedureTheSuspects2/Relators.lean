import Mathlib

open Set

namespace Arche.Lessons.Astra.ClaimsDevTopSurgeryNoProcedureTheSuspects2.Relators

inductive Law where | first | second | third
  deriving DecidableEq

open Law

abbrev a : FreeGroup Bool := FreeGroup.of false
abbrev b : FreeGroup Bool := FreeGroup.of true

def left : Law → FreeGroup Bool
  | first => a
  | second => a^2
  | third => b^2

def right : Law → FreeGroup Bool
  | first => b^2
  | second => b^3
  | third => 1

def relation (j : Law) : FreeGroup Bool := left j * (right j)⁻¹

def rels (i : Law) : Set (FreeGroup Bool) := relation '' {j | j ≠ i}

abbrev After (i : Law) := PresentedGroup (rels i)

abbrev A (i : Law) : After i := PresentedGroup.of false
abbrev B (i : Law) : After i := PresentedGroup.of true

private theorem eq_of_kept {i j : Law} (h : j ≠ i) :
    PresentedGroup.mk (rels i) (left j) = PresentedGroup.mk (rels i) (right j) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨j, h, rfl⟩

private theorem eq_first {i : Law} (h : first ≠ i) : A i = B i ^ 2 := by
  simpa only [left, right, PresentedGroup.of, map_pow] using eq_of_kept h

private theorem eq_second {i : Law} (h : second ≠ i) : A i ^ 2 = B i ^ 3 := by
  simpa only [left, right, PresentedGroup.of, map_pow] using eq_of_kept h

private theorem eq_third {i : Law} (h : third ≠ i) : B i ^ 2 = 1 := by
  simpa only [left, right, PresentedGroup.of, map_pow, map_one] using eq_of_kept h

private theorem cyclic {G : Type*} [Group G] {n : ℕ} (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hp : g^n = 1) (f : G →* Multiplicative (ZMod n))
    (hf : f g = Multiplicative.ofAdd 1) : Nonempty (G ≃* Multiplicative (ZMod n)) := by
  have ho : orderOf g = n := by
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hp)
    have h := orderOf_map_dvd f g
    rwa [hf, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at h
  exact ⟨(zmodMulEquivOfGenerator hg ((orderOf_eq_card_of_forall_mem_zpowers hg).symm.trans ho)).symm⟩

private theorem omitting_first : Nonempty (After first ≃* Multiplicative (ZMod 4)) := by
  have h₃ := eq_third (i := first) (by decide)
  have he : A first ^ 2 = B first := by
    rw [eq_second (by decide), pow_succ, h₃, one_mul]
  have hw : A first ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, he, h₃]
  let image : Bool → Multiplicative (ZMod 4) :=
    fun j => if j then Multiplicative.ofAdd 2 else Multiplicative.ofAdd 1
  have hrel : ∀ w ∈ rels first, FreeGroup.lift image w = 1 := by
    rintro _ ⟨j, hj, rfl⟩
    cases j with
    | first => exact (hj rfl).elim
    | second =>
      simp only [relation, left, right, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, image,
        Bool.false_eq_true, ite_false, ite_true]
      decide
    | third =>
      simp only [relation, left, right, map_mul, map_inv, map_pow, map_one,
        FreeGroup.lift_apply_of, image, ite_true]
      decide
  refine cyclic (A first) ?_ hw (PresentedGroup.toGroup hrel) ?_
  · apply PresentedGroup.generated_by
    intro j
    have ha : A first ∈ Subgroup.zpowers (A first) := ⟨1, by simp⟩
    cases j
    · exact ha
    · rw [show (PresentedGroup.of true : After first) = (A first)^2 from he.symm]
      exact Subgroup.pow_mem _ ha 2
  · rw [PresentedGroup.toGroup.of]
    rfl

private theorem omitting_second : Nonempty (After second ≃* Multiplicative (ZMod 2)) := by
  have h₃ := eq_third (i := second) (by decide)
  have ha := (eq_first (i := second) (by decide)).trans h₃
  let image : Bool → Multiplicative (ZMod 2) :=
    fun j => if j then Multiplicative.ofAdd 1 else 1
  have hrel : ∀ w ∈ rels second, FreeGroup.lift image w = 1 := by
    rintro _ ⟨j, hj, rfl⟩
    cases j with
    | first =>
      simp only [relation, left, right, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, image,
        Bool.false_eq_true, ite_false, ite_true]
      decide
    | second => exact (hj rfl).elim
    | third =>
      simp only [relation, left, right, map_mul, map_inv, map_pow, map_one,
        FreeGroup.lift_apply_of, image, ite_true]
      decide
  refine cyclic (B second) ?_ h₃ (PresentedGroup.toGroup hrel) ?_
  · apply PresentedGroup.generated_by
    intro j
    cases j
    · rw [show (PresentedGroup.of false : After second) = 1 from ha]
      exact one_mem _
    · exact ⟨1, by simp⟩
  · rw [PresentedGroup.toGroup.of]
    rfl

private theorem omitting_third : Subsingleton (After third) := by
  have h₁ := eq_first (i := third) (by decide)
  have h₂ := eq_second (i := third) (by decide)
  rw [h₁, ← pow_mul, show (2*2 : ℕ) = 4 by decide, pow_succ] at h₂
  have hb : B third = 1 := by
    have he : B third ^ 3 * B third = B third ^ 3 * 1 := by simpa using h₂
    exact mul_left_cancel he
  have ha : A third = 1 := by simp [h₁, hb]
  have h (x : After third) : x = 1 := by
    apply Subgroup.mem_bot.mp
    apply PresentedGroup.generated_by _ _ _ x
    intro j
    cases j
    · exact Subgroup.mem_bot.mpr ha
    · exact Subgroup.mem_bot.mpr hb
  exact ⟨fun x y => (h x).trans (h y).symm⟩

theorem may_be_traded :
    (∀ i : Law, Subsingleton (After i) ↔ i = third) ∧
    Nonempty (After first ≃* Multiplicative (ZMod 4)) ∧
    Nonempty (After second ≃* Multiplicative (ZMod 2)) := by
  refine ⟨?_, omitting_first, omitting_second⟩
  intro i
  constructor
  · intro h
    cases i
    · obtain ⟨e⟩ := omitting_first
      have bad : (1 : Multiplicative (ZMod 4)) ≠ Multiplicative.ofAdd 1 := by decide
      exfalso
      apply bad
      simpa using congrArg e (h.elim (e.symm 1) (e.symm (Multiplicative.ofAdd 1)))
    · obtain ⟨e⟩ := omitting_second
      have bad : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := by decide
      exfalso
      apply bad
      simpa using congrArg e (h.elim (e.symm 1) (e.symm (Multiplicative.ofAdd 1)))
    · rfl
  · rintro rfl
    exact omitting_third

end Arche.Lessons.Astra.ClaimsDevTopSurgeryNoProcedureTheSuspects2.Relators
