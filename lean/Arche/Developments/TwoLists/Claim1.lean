import Arche.Lessons.First.W2Closure.OrderFour

set_option autoImplicit false

namespace Arche.Developments.TwoLists.Claim1
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.IrreducibleGroups (abSig abAlg)
open Arche.Lessons.First.W2Laws.Derivation (Derives)
open Arche.Lessons.First.W2Closure.OrderFour
open Arche.Lessons.First.W2Closure.Models (Ident up holds_up other_variables)

/-!
Certificate for the claim `m1` of `dev.alg.closure.models-laws.two-lists`, stated in the section "Every law can
be brought to the first list".

`abAlg G` is the commutative group `G` as an algebra with the operations `+`, `-`, `0`. A law `t ≈ t'` is a pair
of terms over a set of variables, and `Holds (abAlg G) t t'` says that it holds in `G`.
-/

universe u v

/-- Put `1` for one letter and `0` for the others: if the equation holds in `ℤ/n`, then `n` divides each
coefficient. -/
theorem dvd_of_equation (n : ℕ) {m : ℕ} (k : Fin m → ℤ)
    (h : ∀ x : Fin m → ZMod n, ∑ i, k i • x i = 0) (i : Fin m) : (n : ℤ) ∣ k i := by
  have e := h (Pi.single i 1)
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, smul_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, zsmul_one] at e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp e

/-- If `n` divides each coefficient, the equation holds wherever `n x = 0`. -/
theorem equation_of_dvd (n : ℕ) {m : ℕ} (k : Fin m → ℤ) (h : ∀ i, (n : ℤ) ∣ k i) {G : Type u}
    [AddCommGroup G] (hG : ∀ g : G, n • g = 0) (x : Fin m → G) : ∑ i, k i • x i = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, hc⟩ := h i
  rw [hc, mul_smul, natCast_zsmul, hG]

/-- A commutative group with `4 x = 0` satisfies every law of `ℤ/4`, whatever the variables are. -/
theorem holds_of_four {G : Type u} [AddCommGroup G] (hG : ∀ g : G, 4 • g = 0) {X : Type v}
    {t t' : Term abSig X} (h : Holds (abAlg (ZMod 4)) t t') : Holds (abAlg G) t t' := by
  have mem : abAlg G ∈ Satisfying.{u} 4 := satisfying_eq four_means ▸ holds_laws four_means hG
  have mem' : abAlg G ∈ Arche.Lessons.First.W2Closure.Models.Mod
      (Ident ℕ {up.{0, 0, u} (abAlg (ZMod 4))}) :=
    fun e he => mem e (mem_ident.mpr (holds_up.mp (he _ rfl)))
  refine other_variables mem' X t t' fun B hB => ?_
  obtain rfl : B = _ := hB
  exact holds_up.mpr h

/-- The claim `m1`. -/
theorem certificate :
    -- if `k₁ x₁ + ⋯ + kₙ xₙ = 0` holds in `ℤ/4` for all values, then `4` divides every `kᵢ`, and the equation
    -- holds for all values in every commutative group in which `4 x = 0` for all `x`
    (∀ (n : ℕ) (k : Fin n → ℤ), (∀ x : Fin n → ZMod 4, ∑ i, k i • x i = 0) →
      (∀ i, (4 : ℤ) ∣ k i) ∧ ∀ (G : Type u) [AddCommGroup G], (∀ g : G, 4 • g = 0) →
        ∀ x : Fin n → G, ∑ i, k i • x i = 0) ∧
    -- so a commutative group satisfies all laws of `ℤ/4`, in the variables `x₀, x₁, …`, if and only if
    -- `4 x = 0` for all its elements `x`
    (∀ (G : Type u) [AddCommGroup G],
      (∀ t t' : Term abSig ℕ, Holds (abAlg (ZMod 4)) t t' → Holds (abAlg G) t t') ↔
        ∀ g : G, 4 • g = 0) ∧
    -- and then it satisfies the laws of `ℤ/4` in any other variables too
    (∀ (G : Type u) [AddCommGroup G], (∀ g : G, 4 • g = 0) → ∀ (X : Type v) (t t' : Term abSig X),
      Holds (abAlg (ZMod 4)) t t' → Holds (abAlg G) t t') ∧
    -- as the page says: the laws of commutative groups bring every term to the form `m₁ x₁ + ⋯ + mₙ xₙ`
    -- with different variables, and the laws of `ℤ/4` are exactly those that can be derived from the laws of
    -- commutative groups and `x + x + x + x ≈ 0`
    (∀ t : Tm, ∃ l : List (ℤ × ℕ), (l.map Prod.snd).Nodup ∧ Derives abLaws t (lin l)) ∧
    ∀ t t' : Tm, Holds (abAlg (ZMod 4)) t t' ↔ Derives (laws fourX) t t' := by
  refine ⟨fun n k h => ?_, fun G _ => ⟨fun h g => ?_, fun h t t' => holds_of_four h⟩,
    fun G _ h X t t' => holds_of_four h, normal_form, holds_iff four_means⟩
  · have d := dvd_of_equation 4 k h
    exact ⟨d, fun G _ hG x => equation_of_dvd 4 k d hG x⟩
  · have e : Holds (abAlg G) fourX zero :=
      h _ _ (holds_laws four_means (zmod_mul 4) (fourX, zero) (.inl rfl))
    exact (four_means G fun _ => g).symm.trans (e fun _ => g)

end Arche.Developments.TwoLists.Claim1
