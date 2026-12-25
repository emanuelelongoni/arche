import Arche.Lessons.First.W8Whole.CubicFields

set_option autoImplicit false

namespace Arche.Developments.HaveWeFoundAll.Claim3

/-!
Certificate for the claim `m3` of `dev.nt.whole.discriminant.have-we-found-all`, stated in "Where -23
comes from".

`disc` is the discriminant of a list, the determinant of the traces of the products, and
`Algebra.norm ℚ` is the norm of a number field over the rationals. That `ℚ(θ)` is the whole field `K`
is written `IntermediateField.adjoin ℚ {θ} = ⊤`.
-/

open Polynomial Arche.Lessons.First.W8Whole
open TraceForm Index CubicFields

/-- The discriminant of the powers of `θ` is the norm of `m'(θ)`, up to the sign. -/
theorem disc_norm {K : Type*} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {n : ℕ} (hn : Module.finrank ℚ K = n) :
    disc (fun j : Fin n => θ ^ (j : ℕ)) =
      (-1) ^ (n * (n - 1) / 2) * Algebra.norm ℚ (aeval θ (derivative (minpoly ℚ θ))) := by
  let pb := PowerBasis.ofAdjoinSimpleEqTop (.of_finite ℚ θ) hθ
  have hg : pb.gen = θ := PowerBasis.ofAdjoinSimpleEqTop_gen _ hθ
  have h := Algebra.discr_powerBasis_eq_norm ℚ pb
  have hd : pb.dim = n := pb.finrank.symm.trans hn
  rw [PowerBasis.coe_basis, hg, hn] at h
  subst hd
  exact h

/-- The claim `m3`. -/
theorem certificate :
    -- for a root `θ` of `X³ - X - 1` in the field `ℚ(θ)`: the three products,
    (∀ (K : Type*) [Field K] [NumberField K] (θ : K), IntermediateField.adjoin ℚ {θ} = ⊤ →
      θ ^ 3 - θ - 1 = 0 →
      (3 * θ ^ 2 - 1) * 1 = -1 + 3 * θ ^ 2 ∧
      (3 * θ ^ 2 - 1) * θ = 3 + 2 * θ ∧
      (3 * θ ^ 2 - 1) * θ ^ 2 = 3 * θ + 2 * θ ^ 2 ∧
      -- the norm and the discriminant
      Algebra.norm ℚ (3 * θ ^ 2 - 1) = 23 ∧
      disc ![1, θ, θ ^ 2] = -23) ∧
    -- the determinant of the matrix of the coordinates
    (!![-1, 3, 0; 0, 2, 3; 3, 0, 2] : Matrix _ _ ℚ).det = 23 ∧
    -- in general, for `K = ℚ(θ)` of degree `n` with the minimal polynomial `m` of `θ`
    (∀ (K : Type*) [Field K] [NumberField K] (θ : K) (n : ℕ),
      IntermediateField.adjoin ℚ {θ} = ⊤ → Module.finrank ℚ K = n →
      disc (fun j : Fin n => θ ^ (j : ℕ)) =
        (-1) ^ (n * (n - 1) / 2) * Algebra.norm ℚ (aeval θ (derivative (minpoly ℚ θ)))) := by
  refine ⟨fun K _ _ θ hθ h => ?_, ?_, fun K _ _ θ n hθ hn => disc_norm hθ hn⟩
  · obtain ⟨irr, -, hd, -⟩ := nothing_missing hθ h
    obtain ⟨hm, hn, -⟩ := generator (n := 3) hθ (by monicity!) irr (by simpa using h)
      (by compute_degree!)
    have e : powers θ = ![1, θ, θ ^ 2] := by
      funext i; fin_cases i <;> simp [powers]
    have hN := disc_norm hθ hn
    have hd' : disc (fun j : Fin 3 => θ ^ (j : ℕ)) = -23 := hd
    have hm' : aeval θ (derivative (minpoly ℚ θ)) = 3 * θ ^ 2 - 1 := by
      rw [hm]; simp [show (2 + 1 : K) = 3 by norm_num]
    rw [hd', hm'] at hN
    refine ⟨by ring, by linear_combination 3 * h, by linear_combination 3 * θ * h, ?_, e ▸ hd⟩
    norm_num at hN
    linarith
  · rw [Matrix.det_fin_three]; simp; norm_num

end Arche.Developments.HaveWeFoundAll.Claim3
