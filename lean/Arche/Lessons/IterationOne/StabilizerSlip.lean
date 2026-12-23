import Mathlib
namespace Arche.Lessons.IterationOne.StabilizerSlip
open MulAction
noncomputable section
variable (G X : Type*) [Group G] [MulAction G X]
abbrev Q := Quotient (orbitRel G X)
def N := Nat.card (Q G X)
def f (g : G) := Nat.card (fixedBy X g)

lemma average [Fintype G] [Finite X] :
    ∑ g : G, f G X g = N G X * Fintype.card G := by
  classical
  let _ := Fintype.ofFinite X
  simpa [f,N,Q,Nat.card_eq_fintype_card] using
    sum_card_fixedBy_eq_card_orbits_mul_card_group G X

lemma count [Fintype X] [DecidableEq X] (g : G) :
    f G X g = (Finset.univ.filter fun x : X => g • x = x).card := by
  classical
  change Nat.card {x : X // g • x = x} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma partition [Finite X] [Fintype (Q G X)] :
    Nat.card X = ∑ q : Q G X, Nat.card (orbit G q.out) := by
  classical
  let _ := Fintype.ofFinite X
  rw [Nat.card_congr (selfEquivSigmaOrbits G X), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp [Nat.card_eq_fintype_card]

/-- x.grp.actions.orbit-counting.05.solution -/
theorem diagnostic [Finite G] [Finite X] :
    (∀ x : X, Function.Surjective (fun g : G => (⟨g • x, g,rfl⟩ : orbit G x))) ∧
    (∀ (x : X) (g h : G), g • x = h • x ↔ h⁻¹*g ∈ stabilizer G x) ∧
    (∀ x : X, Function.Injective (fun g : G => g • x) ↔ stabilizer G x = ⊥) ∧
    (∀ x : X, Nat.card (orbit G x) * Nat.card (stabilizer G x) = Nat.card G) ∧
    ((∀ x : X, stabilizer G x = ⊥) → Nat.card X = Nat.card G * N G X) := by
  classical
  have S (x : X) : Function.Surjective (fun g : G => (⟨g • x,g,rfl⟩ : orbit G x)) := by
    rintro ⟨_,g,rfl⟩
    exact ⟨g,rfl⟩
  have E (x : X) (g h : G) : g • x = h • x ↔ h⁻¹*g ∈ stabilizer G x := by
    rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
  have I (x : X) : Function.Injective (fun g : G => g • x) ↔ stabilizer G x = ⊥ := by
    constructor
    · intro inj
      exact eq_bot_iff.mpr fun g hg => show g = 1 from inj
        ((mem_stabilizer_iff.mp hg).trans (one_smul G x).symm)
    · intro h g k e
      have t := (E x g k).mp e
      rw [h, Subgroup.mem_bot] at t
      exact (inv_mul_eq_one.mp t).symm
  refine ⟨S,E,I,fun x => by rw [← Nat.card_prod,
    Nat.card_congr (orbitProdStabilizerEquivGroup G x)],?_⟩
  intro free
  let _ := Fintype.ofFinite (Q G X)
  have size (x : X) : Nat.card (orbit G x) = Nat.card G :=
    (Nat.card_congr (Equiv.ofBijective _ ⟨fun _ _ h => (I x).mpr (free x)
      (congrArg Subtype.val h), S x⟩)).symm
  rw [partition G X]
  simp [size,N,Nat.card_eq_fintype_card,mul_comm]

abbrev C := Multiplicative (ZMod 2)
instance swapAction : MulAction C (Fin 3) where
  smul g x := if g = 1 then x else Equiv.swap 0 1 x
  one_smul := by decide
  mul_smul := by decide

/-- x.grp.actions.orbit-counting.05.solution, the transposition. -/
theorem swap : N C (Fin 3) = 2 ∧ Nat.card (Fin 3) ≠ Nat.card C * N C (Fin 3) := by
  have h := average C (Fin 3)
  simp_rw [count] at h
  have a : ∑ g : C, (Finset.univ.filter fun x : Fin 3 => g • x = x).card = 4 := by decide
  have b : Fintype.card C = 2 := by decide
  rw [a,b] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,b]
  omega
end
end Arche.Lessons.IterationOne.StabilizerSlip
