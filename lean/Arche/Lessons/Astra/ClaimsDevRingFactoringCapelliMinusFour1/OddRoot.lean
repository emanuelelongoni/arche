import Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour1.Shared

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour1.OddRoot

open Polynomial IntermediateField Arche.Lessons.Next.N1Factoring.Capelli

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

open Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour1.Shared

/-- For an odd prime root, multiplication has determinant a. Taking determinants
descends arbitrary powers and the exceptional fourth power to the base field. -/
theorem odd_root {a : K} {β : E} {q : ℕ} (hq : q.Prime) (ho : Odd q)
    (ha : ¬ ∃ x : K, a = x ^ q) (hβ : β ^ q = algebraMap K E a) :
    let b := AdjoinSimple.gen K β
    LinearMap.det (LinearMap.mulLeft K b) = a ∧
    (∀ (r : ℕ) (c : K⟮β⟯), b = c ^ r → ∃ d : K, a = d ^ r) ∧
    (∀ c : K⟮β⟯, b = -4 * c ^ 4 → ∃ d : K, a = -4 * d ^ 4) ∧
    ¬ ∃ c : K⟮β⟯, b = c ^ q := by
  obtain ⟨hr, B, hB⟩ := root_basis hq.ne_zero (prime_exponent hq ha) hβ
  let b := AdjoinSimple.gen K β
  let N (c : K⟮β⟯) := LinearMap.det (LinearMap.mulLeft K c)
  obtain ⟨t, ht⟩ := ho
  have det : N b = a := by
    subst q
    unfold N b
    rw [det_root B hB hr, Even.neg_one_pow (by simp), one_mul]
  have powers (c : K⟮β⟯) (r : ℕ) : N (c ^ r) = N c ^ r := by
    simp only [N, ← LinearMap.pow_mulLeft, map_pow]
  have descend (r : ℕ) (c : K⟮β⟯) (e : b = c ^ r) : ∃ d : K, a = d ^ r :=
    ⟨N c, det.symm.trans ((congrArg N e).trans (powers c r))⟩
  refine ⟨det, descend, ?_, fun ⟨c, e⟩ => ha (descend q c e)⟩
  intro c e
  have prod (x y : K⟮β⟯) : N (x * y) = N x * N y := by
    simp only [N, LinearMap.mulLeft_mul, LinearMap.det_comp]
  have scalar (x : K) : N (algebraMap K K⟮β⟯ x) = x ^ q := by
    have u : LinearMap.mulLeft K (algebraMap K K⟮β⟯ x) = x • LinearMap.id := by
      ext z; simp [Algebra.smul_def]
    unfold N
    rw [u, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_eq_card_basis B,
      Fintype.card_fin]
  have four : (-4 : K) ^ q = -4 * (2 ^ t) ^ 4 := by
    have p : ((2 : K) ^ t) ^ 4 = ((-4) ^ 2) ^ t := by
      rw [← pow_mul, mul_comm t, pow_mul]; norm_num
    rw [ht, pow_succ, pow_mul, p, mul_comm]
  refine ⟨2 ^ t * N c, ?_⟩
  have u := scalar (-4)
  rw [map_neg, map_ofNat] at u
  change b = _ at e
  rw [← det, e, prod, powers, u, four]
  ring

end Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour1.OddRoot
