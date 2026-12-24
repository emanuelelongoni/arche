import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Arche.Developments.ActionsOrbitEquationSizeAndOrbits.Check08
open MulAction
open scoped Classical

variable (P X : Type*) [Group P] [MulAction P X]
local notation "Ω" => orbitRel.Quotient P X

-- Adapted from Arche.FixedPoints.removeOnce, without finiteness of P.
theorem removeOnce [Fintype X] : Nat.card X = Nat.card (fixedPoints P X) +
    ∑ w : Ω with Nat.card w.orbit ≠ 1, Nat.card w.orbit := by
  have one (x : X) : Nat.card (orbit P x) = 1 ↔ x ∈ fixedPoints P X := by
    rw [Nat.card_eq_fintype_card, mem_fixedPoints_iff_card_orbit_eq_one]
  have singles : (∑ w : Ω with Nat.card w.orbit = 1, Nat.card w.orbit) =
      Nat.card (fixedPoints P X) := by
    rw [Nat.card_eq_fintype_card (α := ↥(fixedPoints P X)), ← Finset.card_univ, Finset.card_eq_sum_ones]
    symm
    refine Finset.sum_bij (fun x _ => ⟦x.val⟧) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (one x.val).mpr x.property⟩
    · intro x _ y _ same
      exact Subtype.ext (mem_fixedPoints'.mp y.property x.val (Quotient.exact same))
    · intro w hw
      obtain ⟨x, rfl⟩ := Quotient.exists_rep w
      exact ⟨⟨x, (one x).mp (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩
    · intro x _
      exact ((one x.val).mpr x.property).symm
  have partition := (Nat.card_congr (selfEquivSigmaOrbits' P X)).trans Nat.card_sigma
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun w : Ω => Nat.card w.orbit = 1),
    singles] at partition
  exact partition

theorem remainder [Fintype X] (k : ℕ)
    (h : ∀ x : X, 1 < Nat.card (orbit P x) → k ∣ Nat.card (orbit P x)) :
    Nat.card (fixedPoints P X) % k = Nat.card X % k := by
  have total : k ∣ ∑ w : Ω with Nat.card w.orbit ≠ 1, Nat.card w.orbit := by
    refine Finset.dvd_sum fun w hw => ?_
    have moving := (Finset.mem_filter.mp hw).2
    obtain ⟨x, rfl⟩ := Quotient.exists_rep w
    have : Nonempty (orbit P x) := ⟨⟨x, mem_orbit_self _⟩⟩
    exact h x (lt_of_le_of_ne Nat.card_pos (Ne.symm moving))
  rw [removeOnce P X, Nat.add_mod, Nat.mod_eq_zero_of_dvd total, add_zero, Nat.mod_mod]

-- a regular copies of a cyclic group, and b isolated points.
abbrev C (k : ℕ) := Multiplicative (ZMod k)
abbrev Space (k a b : ℕ) := (Fin a × C k) ⊕ Fin b

section
variable {k a b : ℕ}
local instance rotate : MulAction (C k) (Space k a b) where
  smul g := Sum.map (fun p => (p.1, g * p.2)) id
  one_smul x := by
    change Sum.map (fun p : Fin a × C k => (p.1, (1 : C k) * p.2)) id x = x
    cases x <;> simp
  mul_smul g h x := by
    let r := fun t : C k => Sum.map (fun p : Fin a × C k => (p.1,t*p.2)) (id : Fin b → Fin b)
    change r (g*h) x = r g (r h x)
    cases x <;> simp [r, mul_assoc]

def Realizes (k n a b : ℕ) :=
  Nat.card (Space k a b) = n ∧ Nat.card (fixedPoints (C k) (Space k a b)) = b ∧
  ∀ x : Space k a b, Nat.card (orbit (C k) x) = 1 ∨ Nat.card (orbit (C k) x) = k

theorem realize [NeZero k] (hk : 1 < k) : Realizes k (a*k+b) a b := by
  let : Fintype (C k) := inferInstanceAs (Fintype (ZMod k))
  have size : Nat.card (C k) = k := by
    rw [Nat.card_eq_fintype_card]
    exact ZMod.card k
  have left (i : Fin a) (g : C k) :
      Nat.card (orbit (C k) (Sum.inl (i,g) : Space k a b)) = k := by
    let f : C k → Space k a b := fun h => Sum.inl (i,h*g)
    have inj : Function.Injective f := by
      intro u v e
      exact mul_right_cancel (congrArg Prod.snd (Sum.inl.inj e))
    exact (Nat.card_congr (Equiv.ofInjective f inj).symm).trans size
  have right (j : Fin b) : (Sum.inr j : Space k a b) ∈ fixedPoints (C k) _ :=
    fun _ => rfl
  refine ⟨by rw [Nat.card_sum, Nat.card_prod, size]; simp, ?_, ?_⟩
  · let f : Fin b → fixedPoints (C k) (Space k a b) := fun j => ⟨_,right j⟩
    have bij : Function.Bijective f := by
      refine ⟨fun _ _ h => Sum.inr.inj (congrArg Subtype.val h), ?_⟩
      rintro ⟨⟨i,g⟩ | j,h⟩
      · have eq := mem_fixedPoints_iff_card_orbit_eq_one.mp h
        have l := left i g
        rw [Nat.card_eq_fintype_card] at l
        omega
      · exact ⟨j,rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans (Nat.card_fin b)
  · rintro (⟨i,g⟩ | j)
    · exact Or.inr (left i g)
    · left
      rw [Nat.card_eq_fintype_card]
      exact mem_fixedPoints_iff_card_orbit_eq_one.mp (right j)
end

abbrev T := (⊥ : Subgroup (Equiv.Perm (Fin 12)))

theorem certificate [Fintype X] (hx : Nat.card X = 12)
    (h : ∀ x : X, 1 < Nat.card (orbit P x) → 4 ∣ Nat.card (orbit P x)) :
    (let f := Nat.card (fixedPoints P X)
     4 ∣ f ∧ (f = 0 ∨ f = 4 ∨ f = 8 ∨ f = 12)) ∧
    Realizes 4 12 3 0 ∧
    (∀ x : Fin 12, Nat.card (orbit T x) = 1) ∧
    Nat.card (fixedPoints T (Fin 12)) = 12 := by
  have eq := remainder P X 4 h
  rw [hx] at eq
  have le : Nat.card (fixedPoints P X) ≤ Nat.card X :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have allFixed (x : Fin 12) : x ∈ fixedPoints T (Fin 12) :=
    fun a => by rw [Subsingleton.elim a 1, one_smul]
  refine ⟨by dsimp only; omega, realize (by decide), ?_, ?_⟩
  · intro x
    rw [Nat.card_eq_fintype_card]
    exact mem_fixedPoints_iff_card_orbit_eq_one.mp (allFixed x)
  · rw [Set.eq_univ_of_forall allFixed, Nat.card_univ, Nat.card_fin]

#print axioms certificate
end Arche.Developments.ActionsOrbitEquationSizeAndOrbits.Check08
