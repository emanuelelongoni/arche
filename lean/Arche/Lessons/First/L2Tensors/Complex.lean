import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-! `ℂ ⊗ ℂ` over `ℂ` and over `ℝ`, with Mathlib's tensor product. -/

namespace Arche.Lessons.First.L2Tensors.Complex
open Module TensorProduct
open _root_.Complex (I)
open scoped ComplexConjugate

noncomputable section

/-- Over `ℂ` the number `i` may cross the sign. -/
lemma overC : finrank ℂ (ℂ ⊗[ℂ] ℂ) = 1 ∧
    (I ⊗ₜ[ℂ] I : ℂ ⊗[ℂ] ℂ) = (I * I) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ∧
    (I ⊗ₜ[ℂ] I : ℂ ⊗[ℂ] ℂ) = -((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by
  have h : (I ⊗ₜ[ℂ] I : ℂ ⊗[ℂ] ℂ) = (I * I) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by
    rw [← smul_tmul_smul]
    simp
  refine ⟨?_, h, by rw [h, Complex.I_mul_I, neg_one_smul]⟩
  let b := Basis.singleton Unit ℂ
  rw [finrank_eq_card_basis (b.tensorProduct b)]
  simp

/-- The basis `1 ⊗ 1, 1 ⊗ i, i ⊗ 1, i ⊗ i` over `ℝ`. -/
def b : Basis (Fin 4) ℝ (ℂ ⊗[ℝ] ℂ) :=
  (Complex.basisOneI.tensorProduct Complex.basisOneI).reindex finProdFinEquiv

lemma b_values : b 0 = 1 ⊗ₜ 1 ∧ b 1 = 1 ⊗ₜ I ∧ b 2 = I ⊗ₜ 1 ∧ b 3 = I ⊗ₜ I := by
  have h (i j : Fin 2) : b (finProdFinEquiv (i, j)) =
      Complex.basisOneI i ⊗ₜ Complex.basisOneI j := by
    simp [b, Basis.tensorProduct_apply]
  refine ⟨(h 0 0).trans ?_, (h 0 1).trans ?_, (h 1 0).trans ?_, (h 1 1).trans ?_⟩ <;> simp

/-- `i ⊗ i` and `1 ⊗ 1` are different vectors of a basis. -/
lemma ne : (I ⊗ₜ[ℝ] I : ℂ ⊗[ℝ] ℂ) ≠ -((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ)) := by
  rw [← b_values.1, ← b_values.2.2.2]
  intro h
  have := congrArg (fun z => b.repr z 3) h
  simp at this

/-- `(x, y) ↦ (xy, x ȳ)`, bilinear over `ℝ`. -/
def pair : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℂ × ℂ :=
  LinearMap.mk₂ ℝ (fun x y => (x * y, x * conj y))
    (fun x x' y => by ext1 <;> simp [add_mul]) (fun c x y => by ext1 <;> simp [mul_assoc])
    (fun x y y' => by ext1 <;> simp [mul_add])
    (fun c x y => by ext1 <;> simp [mul_left_comm])

def μ : ℂ ⊗[ℝ] ℂ →ₗ[ℝ] ℂ × ℂ := lift pair

lemma μ_tmul (x y : ℂ) : μ (x ⊗ₜ y) = (x * y, x * conj y) := by simp [μ, pair]

/-- The images of the four vectors of the basis. -/
def images : Fin 4 → ℂ × ℂ := ![(1, 1), (I, -I), (I, I), (-1, 1)]

lemma μ_basis (i : Fin 4) : μ (b i) = images i := by
  obtain ⟨h0, h1, h2, h3⟩ := b_values
  fin_cases i
  · change μ (b 0) = _; rw [h0, μ_tmul]; simp [images]
  · change μ (b 1) = _; rw [h1, μ_tmul]; simp [images]
  · change μ (b 2) = _; rw [h2, μ_tmul]; simp [images]
  · change μ (b 3) = _; rw [h3, μ_tmul]; simp [images]

lemma images_independent : LinearIndependent ℝ images := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  simp only [Fin.sum_univ_four, images, Prod.ext_iff, Complex.ext_iff] at h
  simp at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  intro i
  fin_cases i <;> simp <;> linarith

lemma dimension : finrank ℝ (ℂ × ℂ) = 4 := by
  rw [finrank_prod, Complex.finrank_real_complex]

/-- Four independent vectors in a space of dimension `4`: `μ` is an isomorphism. -/
lemma bijective : Function.Bijective μ := by
  have dim : finrank ℝ (ℂ ⊗[ℝ] ℂ) = finrank ℝ (ℂ × ℂ) := by
    rw [dimension, finrank_eq_card_basis b, Fintype.card_fin]
  have : FiniteDimensional ℝ (ℂ ⊗[ℝ] ℂ) := b.finiteDimensional_of_finite
  have inj : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    rw [← b.sum_repr t, map_sum] at ht
    simp only [map_smul, μ_basis] at ht
    have z := Fintype.linearIndependent_iff.mp images_independent _ ht
    rw [← b.sum_repr t]
    exact Finset.sum_eq_zero fun i _ => by rw [z i, zero_smul]
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩

/-- Pairs are multiplied entry by entry. -/
lemma μ_rule (x y x' y' : ℂ) : μ ((x * x') ⊗ₜ (y * y')) = μ (x ⊗ₜ y) * μ (x' ⊗ₜ y') := by
  simp only [μ_tmul, map_mul, Prod.mk_mul_mk]
  ext1 <;> ring

/-- The multiplication carried over from `ℂ × ℂ` by `μ`. -/
def times : ℂ ⊗[ℝ] ℂ →ₗ[ℝ] ℂ ⊗[ℝ] ℂ →ₗ[ℝ] ℂ ⊗[ℝ] ℂ :=
  let E := LinearEquiv.ofBijective μ bijective
  LinearMap.mk₂ ℝ (fun s t => E.symm (μ s * μ t))
    (fun s s' t => by rw [map_add, add_mul, map_add])
    (fun c s t => by rw [map_smul, smul_mul_assoc, map_smul])
    (fun s t t' => by rw [map_add, mul_add, map_add])
    (fun c s t => by rw [map_smul, mul_smul_comm, map_smul])

lemma μ_times (s t : ℂ ⊗[ℝ] ℂ) : μ (times s t) = μ s * μ t :=
  (LinearEquiv.ofBijective μ bijective).apply_symm_apply _

lemma times_tmul (x y x' y' : ℂ) : times (x ⊗ₜ y) (x' ⊗ₜ y') = (x * x') ⊗ₜ (y * y') :=
  bijective.1 (by rw [μ_times, μ_rule])

/-- There is only one bilinear multiplication with this rule. -/
lemma times_unique (m : ℂ ⊗[ℝ] ℂ →ₗ[ℝ] ℂ ⊗[ℝ] ℂ →ₗ[ℝ] ℂ ⊗[ℝ] ℂ)
    (h : ∀ x y x' y' : ℂ, m (x ⊗ₜ y) (x' ⊗ₜ y') = (x * x') ⊗ₜ (y * y')) : m = times :=
  TensorProduct.ext' fun x y => TensorProduct.ext' fun x' y' => by rw [h, times_tmul]

/-- Mathlib's multiplication on `ℂ ⊗[ℝ] ℂ` is this one. -/
lemma mul_eq (s t : ℂ ⊗[ℝ] ℂ) : s * t = times s t :=
  DFunLike.congr_fun (DFunLike.congr_fun (times_unique (LinearMap.mul ℝ _) fun x y x' y' => by
    simp) s) t

/-- The ring `ℂ ⊗[ℝ] ℂ` is the ring `ℂ × ℂ`. -/
def ringEquiv : ℂ ⊗[ℝ] ℂ ≃+* ℂ × ℂ :=
  { Equiv.ofBijective μ bijective with
    map_add' := map_add μ
    map_mul' := fun s t => by
      change μ (s * t) = μ s * μ t
      rw [mul_eq, μ_times] }

lemma zero_divisors :
    μ (I ⊗ₜ 1 - 1 ⊗ₜ I) = (0, 2 * I) ∧ μ (I ⊗ₜ 1 + 1 ⊗ₜ I) = (2 * I, 0) ∧
    (I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] I : ℂ ⊗[ℝ] ℂ) ≠ 0 ∧
    (I ⊗ₜ[ℝ] (1 : ℂ) + (1 : ℂ) ⊗ₜ[ℝ] I : ℂ ⊗[ℝ] ℂ) ≠ 0 ∧
    (I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] I : ℂ ⊗[ℝ] ℂ) * (I ⊗ₜ 1 + 1 ⊗ₜ I) = 0 := by
  have h1 : μ (I ⊗ₜ 1 - 1 ⊗ₜ I) = (0, 2 * I) := by
    rw [map_sub, μ_tmul, μ_tmul]; ext1 <;> simp [two_mul]
  have h2 : μ (I ⊗ₜ 1 + 1 ⊗ₜ I) = (2 * I, 0) := by
    rw [map_add, μ_tmul, μ_tmul]; ext1 <;> simp [two_mul]
  refine ⟨h1, h2, fun z => ?_, fun z => ?_, bijective.1 ?_⟩
  · rw [z, map_zero] at h1
    simpa using congrArg Prod.snd h1
  · rw [z, map_zero] at h2
    simpa using congrArg Prod.fst h2
  · rw [mul_eq, μ_times, h1, h2, map_zero]
    simp

/-- lin.bilinear.eg-complex. Every displayed claim. -/
theorem complex :
    -- over the complex numbers
    (finrank ℂ (ℂ ⊗[ℂ] ℂ) = 1 ∧
      (I ⊗ₜ[ℂ] I : ℂ ⊗[ℂ] ℂ) = (I * I) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ∧
      (I ⊗ₜ[ℂ] I : ℂ ⊗[ℂ] ℂ) = -((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) ∧
    -- over the real numbers
    (finrank ℝ (ℂ ⊗[ℝ] ℂ) = 4 ∧
      (∃ b : Basis (Fin 4) ℝ (ℂ ⊗[ℝ] ℂ), ⇑b = ![1 ⊗ₜ 1, 1 ⊗ₜ I, I ⊗ₜ 1, I ⊗ₜ I]) ∧
      (I ⊗ₜ[ℝ] I : ℂ ⊗[ℝ] ℂ) ≠ -((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ))) ∧
    ∃ μ : ℂ ⊗[ℝ] ℂ →ₗ[ℝ] ℂ × ℂ,
      -- what it is
      ((∀ x y, μ (x ⊗ₜ y) = (x * y, x * conj y)) ∧
        (∀ ν : ℂ ⊗[ℝ] ℂ →ₗ[ℝ] ℂ × ℂ, (∀ x y, ν (x ⊗ₜ y) = (x * y, x * conj y)) → ν = μ) ∧
        μ (1 ⊗ₜ 1) = (1, 1) ∧ μ (1 ⊗ₜ I) = (I, -I) ∧ μ (I ⊗ₜ 1) = (I, I) ∧ μ (I ⊗ₜ I) = (-1, 1) ∧
        LinearIndependent ℝ (![(1, 1), (I, -I), (I, I), (-1, 1)] : Fin 4 → ℂ × ℂ) ∧
        finrank ℝ (ℂ × ℂ) = 4 ∧ Function.Bijective μ) ∧
      -- products that are zero
      (∀ x y x' y' : ℂ, μ ((x * x') ⊗ₜ (y * y')) = μ (x ⊗ₜ y) * μ (x' ⊗ₜ y')) ∧
      (∃! m : ℂ ⊗[ℝ] ℂ →ₗ[ℝ] ℂ ⊗[ℝ] ℂ →ₗ[ℝ] ℂ ⊗[ℝ] ℂ,
        ∀ x y x' y' : ℂ, m (x ⊗ₜ y) (x' ⊗ₜ y') = (x * x') ⊗ₜ (y * y')) ∧
      (∀ x y x' y' : ℂ, (x ⊗ₜ[ℝ] y * x' ⊗ₜ[ℝ] y' : ℂ ⊗[ℝ] ℂ) = (x * x') ⊗ₜ (y * y')) ∧
      (∃ r : ℂ ⊗[ℝ] ℂ ≃+* ℂ × ℂ, ∀ t, r t = μ t) ∧
      μ (I ⊗ₜ 1 - 1 ⊗ₜ I) = (0, 2 * I) ∧ μ (I ⊗ₜ 1 + 1 ⊗ₜ I) = (2 * I, 0) ∧
      (I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] I : ℂ ⊗[ℝ] ℂ) ≠ 0 ∧
      (I ⊗ₜ[ℝ] (1 : ℂ) + (1 : ℂ) ⊗ₜ[ℝ] I : ℂ ⊗[ℝ] ℂ) ≠ 0 ∧
      (I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] I : ℂ ⊗[ℝ] ℂ) * (I ⊗ₜ 1 + 1 ⊗ₜ I) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := b_values
  refine ⟨overC, ⟨by rw [finrank_eq_card_basis b, Fintype.card_fin], ⟨b, ?_⟩, ne⟩, μ,
    ⟨μ_tmul, fun ν h => TensorProduct.ext' fun x y => by rw [h, μ_tmul],
      h0 ▸ μ_basis 0, h1 ▸ μ_basis 1, h2 ▸ μ_basis 2, h3 ▸ μ_basis 3,
      images_independent, dimension, bijective⟩, μ_rule,
    ⟨times, times_tmul, times_unique⟩, fun x y x' y' => by rw [mul_eq, times_tmul],
    ⟨ringEquiv, fun _ => rfl⟩, zero_divisors⟩
  funext i
  fin_cases i
  exacts [h0, h1, h2, h3]

end
end Arche.Lessons.First.L2Tensors.Complex
