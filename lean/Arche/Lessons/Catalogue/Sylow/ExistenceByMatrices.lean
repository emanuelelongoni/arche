import Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim04
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

/-! # A subgroup of the full power of `p`, borrowed from a group of matrices

The order of the unitriangular group, its index in the general linear group and the descent to a
subgroup are proved in the module of the reading on flags, which is imported. -/

namespace Arche.Lessons.Catalogue.Sylow.ExistenceByMatrices

open Subgroup Pointwise Matrix
open Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim04 (U card_U index_U descend)

/-- The permutation matrices: `σ` goes to the matrix that takes `e_i` to `e_(σ i)`. -/
noncomputable def matrices (N p : ℕ) : Equiv.Perm (Fin N) →* GL (Fin N) (ZMod p) :=
  (permMatrixHom (n := Fin N) (R := ZMod p)).toHomUnits

lemma matrices_mulVec {N p : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    (matrices N p σ).1 *ᵥ Pi.single i 1 = Pi.single (σ i) 1 := by
  change (σ⁻¹).permMatrix (ZMod p) *ᵥ _ = _
  rw [permMatrix_mulVec]
  ext j
  by_cases h : j = σ i
  · subst h; simp
  · have : σ⁻¹ j ≠ i := fun e => h (by rw [← e]; simp)
    rw [Function.comp_apply, Pi.single_eq_of_ne this, Pi.single_eq_of_ne h]

lemma matrices_injective {N p : ℕ} (hp : p.Prime) : Function.Injective (matrices N p) := by
  have := Fact.mk hp
  intro σ τ h
  ext i
  have e : (Pi.single (σ i) 1 : Fin N → ZMod p) = Pi.single (τ i) 1 := by
    rw [← matrices_mulVec, ← matrices_mulVec, h]
  have c := congrFun e (σ i)
  rw [Pi.single_eq_same, Pi.single_apply] at c
  by_contra ne
  rw [ite_eq_right fun h => ne (congrArg Fin.val h)] at c
  exact one_ne_zero c

/-- Every finite group is isomorphic to a group of matrices over the integers modulo `p`. -/
lemma embed (G : Type*) [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    ∃ f : G →* GL (Fin (Nat.card G)) (ZMod p), Function.Injective f := by
  let e : G ≃ Fin (Nat.card G) := Finite.equivFin G
  let c : G →* Equiv.Perm (Fin (Nat.card G)) :=
    (e.permCongrHom : Equiv.Perm G ≃* _).toMonoidHom.comp (MulAction.toPermHom G G)
  refine ⟨(matrices _ p).comp c, (matrices_injective hp).comp ?_⟩
  exact (e.permCongrHom : Equiv.Perm G ≃* _).injective.comp MulAction.toPerm_injective

/-- A finite group of order `p ^ n * m`, where the prime `p` does not divide `m`, has a subgroup of
order `p ^ n`.
Atom: `grp.sylow.existence.proof-embed-in-gl`. -/
theorem certificate {G : Type*} [Group G] [Finite G] {p n m : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) : ∃ H : Subgroup G, Nat.card H = p ^ n := by
  have := Fact.mk hp
  obtain ⟨f, hf⟩ := embed G hp
  obtain ⟨g, k, hk, mul⟩ := descend (p := p) (U (Nat.card G) p) f.range (index_U _)
  set K : Subgroup (GL (Fin (Nat.card G)) (ZMod p)) :=
    f.range ⊓ MulAut.conj g • U (Nat.card G) p with hK
  -- the intersection has order a power of `p`
  obtain ⟨c, hc⟩ : ∃ c, Nat.card K = p ^ c := by
    have d : Nat.card K ∣ Nat.card (MulAut.conj g • U (Nat.card G) p : Subgroup _) :=
      card_dvd_of_le inf_le_right
    rw [← Nat.card_congr (equivSMul (MulAut.conj g) (U (Nat.card G) p)).toEquiv, card_U] at d
    obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp).mp d
    exact ⟨c, hc⟩
  have range : Nat.card f.range = Nat.card G :=
    (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm
  replace mul : p ^ n * m = k * p ^ c := by rw [← hG, ← range, mul, hc]
  have co (a b : ℕ) (h : ¬ p ∣ b) : (p ^ a).Coprime b :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
  have same : p ^ c = p ^ n := Nat.dvd_antisymm
    ((co c m hm).dvd_of_dvd_mul_right ⟨k, by rw [mul, mul_comm]⟩)
    ((co n k hk).dvd_of_dvd_mul_left ⟨m, mul.symm⟩)
  refine ⟨K.comap f, ?_⟩
  rw [← card_map_of_injective hf, map_comap_eq_self (inf_le_left : K ≤ f.range), hc, same]

end Arche.Lessons.Catalogue.Sylow.ExistenceByMatrices
