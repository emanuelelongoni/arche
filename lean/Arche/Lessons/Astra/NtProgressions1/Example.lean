import Arche.Lessons.Astra.NtProgressions1.Balance

namespace Arche.Lessons.Astra.NtProgressions1.Example

open Filter Finset Topology

/-- Pair the even and odd terms before taking any limit. -/
private lemma pair (χ : DirichletCharacter ℂ 4)
    (value : ∀ n : ℕ, χ n = ((ZMod.χ₄ n : ℤ) : ℂ)) (N : ℕ) :
    (∑ j ∈ range (2 * N), χ j / (j : ℂ)) =
      ∑ k ∈ range N, (-1 : ℂ)^k / (2*k+1 : ℂ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have even : χ (↑(2*k) : ZMod 4) = 0 := by
      rw [value, ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left (by omega)]
      simp
    have odd : χ (↑(2*k+1) : ZMod 4) = (-1 : ℂ)^k := by
      rw [value, ZMod.χ₄_eq_neg_one_pow (by omega), show (2*k+1)/2 = k by omega]
      push_cast
      rfl
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, even, odd]
    simp

/-- The nonprincipal character of conductor four, its Euler factors,
and its ordered series at one. -/
theorem four : ∃ χ : DirichletCharacter ℂ 4, χ ≠ 1 ∧
    (1 - χ 2 / (2 : ℂ))⁻¹ = 1 ∧
    (∀ p : ℕ, p.Prime →
      (p % 4 = 1 → (1 - χ p / (p : ℂ))⁻¹ = p / (p - 1 : ℂ)) ∧
      (p % 4 = 3 → (1 - χ p / (p : ℂ))⁻¹ = p / (p + 1 : ℂ))) ∧
    Tendsto (fun N : ℕ => ∑ k ∈ range N, (-1 : ℂ)^k / (2*k+1 : ℂ))
      atTop (𝓝 (χ.LFunction 1)) := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have value (n : ℕ) : χ n = ((ZMod.χ₄ n : ℤ) : ℂ) := rfl
  have neg (n : ℕ) (hn : n % 4 = 3) : χ n = -1 := by
    rw [value, ZMod.χ₄_nat_three_mod_four hn]
    norm_num
  have nontriv : χ ≠ 1 := by
    intro he
    have h := neg 3 rfl
    have u : IsUnit ((3 : ℕ) : ZMod 4) := (ZMod.isUnit_iff_coprime 3 4).mpr (by norm_num)
    rw [he, MulChar.one_apply u] at h
    norm_num at h
  refine ⟨χ, nontriv, ?_, ?_, ?_⟩
  · have h := value 2
    rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left (by norm_num)] at h
    norm_num at h
    simp [h]
  · intro p hp
    have nz : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [one_sub_div nz, inv_div]
    constructor
    · intro h
      rw [value, ZMod.χ₄_nat_one_mod_four h, Int.cast_one]
    · intro h
      rw [neg p h, sub_neg_eq_add]
  · have along : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
      tendsto_id.const_mul_atTop' (by norm_num)
    exact ((Balance.one nontriv).comp along).congr (pair χ value)

end Arche.Lessons.Astra.NtProgressions1.Example
