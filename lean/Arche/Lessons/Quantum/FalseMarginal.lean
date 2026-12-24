import Arche.Lessons.Quantum.Schmidt
import Arche.Lessons.Quantum.Teleportation

/-! ana.quantum.false-marginal.witness. -/

open Matrix
open scoped Kronecker ComplexOrder
open Arche.Lessons.Quantum.Shared Arche.Lessons.Quantum.Schmidt

noncomputable section
namespace Arche.Lessons.Quantum.FalseMarginal

/-- The refuted claim: the parts of a pure state determine it. -/
def Claim : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (Ψ Ψ' : ι × κ → ℂ), IsUnitVec Ψ → IsUnitVec Ψ' →
    ptr2 (ketbra Ψ) = ptr2 (ketbra Ψ') → ptr1 (ketbra Ψ) = ptr1 (ketbra Ψ') → ketbra Ψ = ketbra Ψ'

/-- The basis `e₀, e₁`. -/
def e (i : Fin 2) : Fin 2 → ℂ := Pi.single i 1

/-- `Φ' = (e₀ ⊗ e₀ - e₁ ⊗ e₁) / √2`. -/
def bell' : Fin 2 × Fin 2 → ℂ := rt⁻¹ • (tmul (e 0) (e 0) - tmul (e 1) (e 1))

theorem e_on : Orthonormal e := by
  intro i j
  simp [e, dotProduct, Pi.single_apply, eq_comm]

/-- `e₀, s e₁` with a sign `s`. -/
theorem signed_on (s : ℂ) (hs : star s * s = 1) : Orthonormal ![e 0, s • e 1] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [e, dotProduct] at hs ⊢
  exact hs

/-- The parts of `(e₀ ⊗ e₀ + s e₁ ⊗ e₁) / √2`, a Schmidt decomposition with `s e₁` in the second
factor, are `1/2`. -/
theorem half_parts (s : ℂ) (hs : star s * s = 1) :
    Decomposition (rt⁻¹ • (tmul (e 0) (e 0) + s • tmul (e 1) (e 1))) (fun _ : Fin 2 => (√2)⁻¹) e
      ![e 0, s • e 1] ∧
    ptr2 (ketbra (rt⁻¹ • (tmul (e 0) (e 0) + s • tmul (e 1) (e 1)))) = (1 / 2 : ℂ) • 1 ∧
    ptr1 (ketbra (rt⁻¹ • (tmul (e 0) (e 0) + s • tmul (e 1) (e 1)))) = (1 / 2 : ℂ) • 1 := by
  have two : ((√2 : ℝ)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have d : Decomposition (rt⁻¹ • (tmul (e 0) (e 0) + s • tmul (e 1) (e 1)))
      (fun _ : Fin 2 => (√2)⁻¹) e ![e 0, s • e 1] := by
    refine ⟨antitone_const, fun _ => by positivity, ?_, e_on, signed_on s hs, ?_⟩
    · rw [Fin.sum_univ_two, two]; norm_num
    · ext p
      simp [Fin.sum_univ_two, tmul]
      ring
  have sum (f : Fin 2 → Fin 2 → ℂ) (hf : Orthonormal f) :
      ∑ i, (((√2 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) • ketbra (f i) = (1 / 2 : ℂ) • 1 := by
    rw [two, ← Finset.smul_sum, (basis_measurement hf rfl).sum]
    norm_num
  exact ⟨d, (parts d).1.trans (sum _ e_on), (parts d).2.trans (sum _ (signed_on s hs))⟩

theorem bell_eq : bell = rt⁻¹ • (tmul (e 0) (e 0) + (1 : ℂ) • tmul (e 1) (e 1)) := by
  rw [one_smul]; rfl

theorem bell'_eq : bell' = rt⁻¹ • (tmul (e 0) (e 0) + (-1 : ℂ) • tmul (e 1) (e 1)) := by
  rw [neg_one_smul, ← sub_eq_add_neg]; rfl

/-- `Φ` and `Φ'` are two vectors of the Bell basis. -/
theorem in_basis : Teleportation.B 0 = bell ∧ Teleportation.B 2 = bell' := by
  constructor <;> ext ⟨i, k⟩ <;> rw [Teleportation.B_apply] <;> fin_cases i <;> fin_cases k <;>
    simp [Teleportation.U, bell_apply, bell', tmul, e, Z]

/-- The two states, their four parts, and a measurement that distinguishes them with certainty. -/
theorem two_states :
    IsUnitVec bell ∧ IsUnitVec bell' ∧
    ptr2 (ketbra bell) = (1 / 2 : ℂ) • 1 ∧ ptr1 (ketbra bell) = (1 / 2 : ℂ) • 1 ∧
    ptr2 (ketbra bell') = (1 / 2 : ℂ) • 1 ∧ ptr1 (ketbra bell') = (1 / 2 : ℂ) • 1 ∧
    star bell ⬝ᵥ bell' = 0 ∧ ketbra bell ≠ ketbra bell' ∧
    ∀ (J : Type) [Fintype J] [DecidableEq J] (b : J → Fin 2 × Fin 2 → ℂ) (i k : J), Orthonormal b →
      b i = bell → b k = bell' → ∀ j,
        mean (ketbra bell) (ketbra (b j)) = (if i = j then 1 else 0) ∧
        mean (ketbra bell') (ketbra (b j)) = if k = j then 1 else 0 := by
  have o := Teleportation.B_orthonormal
  have h0 : star bell ⬝ᵥ bell' = 0 := by rw [← in_basis.1, ← in_basis.2, o]; simp
  have hu' : star bell' ⬝ᵥ bell' = 1 := by rw [← in_basis.2, o]; simp
  have p := half_parts 1 (by simp)
  have q := half_parts (-1) (by simp)
  rw [← bell_eq] at p
  rw [← bell'_eq] at q
  refine ⟨bell_unit, hu', p.2.1, p.2.2, q.2.1, q.2.2, h0, fun h => ?_, ?_⟩
  · have := congrArg (· *ᵥ bell') h
    simp only [ketbra_mulVec, h0, hu', zero_smul, one_smul] at this
    rw [← this] at hu'
    simp at hu'
  · intro J _ _ b i k hb hi hk j
    have m (l : J) : mean (ketbra (b l)) (ketbra (b j)) = if l = j then 1 else 0 := by
      rw [mean_ketbra, ketbra_mulVec, dotProduct_smul, hb, hb]
      by_cases h : l = j
      · simp [h]
      · simp [h, Ne.symm h]
    exact ⟨hi ▸ m i, hk ▸ m k⟩

/-! ### What is true -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem ketbra_product {a : ι → ℂ} {b : κ → ℂ} (ha : IsUnitVec a) (hb : IsUnitVec b) :
    ketbra (tmul a b) = ptr2 (ketbra (tmul a b)) ⊗ₖ ptr1 (ketbra (tmul a b)) := by
  have two : ptr2 (ketbra (tmul a b)) = ketbra a := by
    have : ptr2 (ketbra (tmul a b)) = (star b ⬝ᵥ b) • ketbra a := by
      ext i i'
      simp only [ptr2, Matrix.of_apply, ketbra_apply, tmul, Matrix.smul_apply, smul_eq_mul,
        dotProduct, Finset.sum_mul, star_mul', Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hb, one_smul]
  have one : ptr1 (ketbra (tmul a b)) = ketbra b := by rw [ptr1_ketbra_tmul, ha, one_smul]
  rw [one, two]
  ext p q
  simp only [ketbra_apply, tmul, kroneckerMap_apply, star_mul']
  ring

/-- `aa*` has only one eigenvalue different from 0. -/
theorem one_eigenvalue {r : ℕ} {a : ι → ℂ} (ha : IsUnitVec a) {w : Fin r → ι → ℂ}
    (hw : Orthonormal w) {p : Fin r → ℂ} (hp : ∀ i, p i ≠ 0)
    (e : ∑ i, p i • ketbra (w i) = ketbra a) : r = 1 := by
  classical
  have x := nonzero_eigenvalues hw _ hp
  have y := nonzero_eigenvalues (r := 1) (u := fun _ => a) (fun i j => by
    rw [Subsingleton.elim i j]; exact ha.trans (by simp)) (fun _ => 1) fun _ => one_ne_zero
  rw [Fin.sum_univ_one, one_smul, ← e, x] at y
  simpa using congrArg Multiset.card y

/-- If one of the parts is pure, the vector is a product. -/
theorem pure_part {Ψ : ι × κ → ℂ} (h : IsUnitVec Ψ)
    (pure : (∃ a, IsUnitVec a ∧ ptr2 (ketbra Ψ) = ketbra a) ∨
      ∃ b, IsUnitVec b ∧ ptr1 (ketbra Ψ) = ketbra b) :
    ∃ a b, IsUnitVec a ∧ IsUnitVec b ∧ Ψ = tmul a b := by
  classical
  obtain ⟨r, σ, u, v, d⟩ := partA h
  have ne (i : Fin r) : ((σ i ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos (d.pos i) 2).ne'
  have hr : r = 1 := by
    rcases pure with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
    · exact one_eigenvalue ha d.onu ne ((parts d).1.symm.trans e)
    · exact one_eigenvalue hb d.onv ne ((parts d).2.symm.trans e)
  obtain ⟨a, b, e⟩ := (product_iff d).mpr hr
  subst e
  obtain ⟨a', b', ha, hb, e'⟩ := unit_factors h
  exact ⟨a', b', ha, hb, e'⟩

/-- If one of the parts is pure, the parts determine the state. -/
theorem pure_part_determines {Ψ Ψ' : ι × κ → ℂ} (h : IsUnitVec Ψ) (h' : IsUnitVec Ψ')
    (pure : (∃ a, IsUnitVec a ∧ ptr2 (ketbra Ψ) = ketbra a) ∨
      ∃ b, IsUnitVec b ∧ ptr1 (ketbra Ψ) = ketbra b)
    (e₂ : ptr2 (ketbra Ψ) = ptr2 (ketbra Ψ')) (e₁ : ptr1 (ketbra Ψ) = ptr1 (ketbra Ψ')) :
    ketbra Ψ = ketbra Ψ' := by
  obtain ⟨a, b, ha, hb, e⟩ := pure_part h pure
  rw [e₂, e₁] at pure
  obtain ⟨a', b', ha', hb', e'⟩ := pure_part h' pure
  have x := ketbra_product ha hb
  have y := ketbra_product ha' hb'
  rw [← e] at x
  rw [← e'] at y
  rw [x, y, e₂, e₁]

/-- The operators `E ⊗ F` span, so the numbers `tr (ρ (E ⊗ F))` determine `ρ`. -/
theorem products_determine {ρ ρ' : Op (ι × κ)}
    (h : ∀ (E : Op ι) (F : Op κ), mean ρ (E ⊗ₖ F) = mean ρ' (E ⊗ₖ F)) : ρ = ρ' := by
  classical
  ext p q
  have := h (single q.1 p.1 1) (single q.2 p.2 1)
  rw [single_kronecker_single, mean, mean, trace_mul_single, trace_mul_single] at this
  simpa using this

/-- An operator `M` with `tr (M aa*) = 0` for all unit vectors `a` is 0. -/
theorem zero_of_projections {M : Op ι} (h : ∀ a, IsUnitVec a → mean M (ketbra a) = 0) : M = 0 := by
  classical
  have sq (x : ι → ℂ) : star x ⬝ᵥ (M *ᵥ x) = 0 := by
    by_cases hx : x = 0
    · simp [hx]
    have n0 : ‖WithLp.toLp 2 x‖ ≠ 0 := by simpa using hx
    have n : star x ⬝ᵥ x = ((‖WithLp.toLp 2 x‖ : ℝ) : ℂ) ^ 2 := 
      (dot_inner (WithLp.toLp 2 x) (WithLp.toLp 2 x)).trans (inner_self_eq_norm_sq_to_K _)
    have c0 : ((‖WithLp.toLp 2 x‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr n0
    have u : IsUnitVec (((‖WithLp.toLp 2 x‖ : ℝ) : ℂ)⁻¹ • x) := by
      rw [IsUnitVec, dot_smul_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, n]
      field_simp
    have z := h _ u
    rw [mean, trace_mul_comm] at z
    rw [← mean, mean_ketbra, mulVec_smul, dot_smul_smul] at z
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal] at z
    exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (inv_ne_zero c0) (inv_ne_zero c0))
  have z : Matrix.toEuclideanLin M = 0 := by
    rw [← inner_map_self_eq_zero]
    intro x
    rw [← inner_conj_symm, ← dot_inner]
    change (starRingEnd ℂ) (star (x : ι → ℂ) ⬝ᵥ (M *ᵥ (x : ι → ℂ))) = 0
    rw [sq, map_zero]
  exact (map_eq_zero_iff _ (Matrix.toEuclideanLin (𝕜 := ℂ)).injective).mp z

/-- It suffices to know the probabilities for the projections `E = aa*`, `F = bb*` to unit vectors,
which are outcomes of measurements. -/
theorem projections_determine {ρ ρ' : Op (ι × κ)}
    (h : ∀ (a : ι → ℂ) (b : κ → ℂ), IsUnitVec a → IsUnitVec b →
      mean ρ (ketbra a ⊗ₖ ketbra b) = mean ρ' (ketbra a ⊗ₖ ketbra b)) : ρ = ρ' := by
  classical
  have h' (a : ι → ℂ) (b : κ → ℂ) (ha : IsUnitVec a) (hb : IsUnitVec b) :
      ((ρ - ρ') * (ketbra a ⊗ₖ ketbra b)).trace = 0 := by
    rw [sub_mul, trace_sub]
    exact sub_eq_zero.mpr (h a b ha hb)
  have first (E : Op ι) (b : κ → ℂ) (hb : IsUnitVec b) :
      ((ρ - ρ') * (E ⊗ₖ ketbra b)).trace = 0 := by
    have e (E : Op ι) : (ptr2 ((ρ - ρ') * ((1 : Op ι) ⊗ₖ ketbra b)) * E).trace =
        ((ρ - ρ') * (E ⊗ₖ ketbra b)).trace := by
      rw [ptr2_trace, Matrix.mul_assoc, ← mul_kronecker_mul, one_mul, mul_one]
    rw [← e, zero_of_projections fun a ha => (e _).trans (h' a b ha hb), zero_mul, trace_zero]
  have second (E : Op ι) (F : Op κ) : ((ρ - ρ') * (E ⊗ₖ F)).trace = 0 := by
    have e (F : Op κ) : (ptr1 ((ρ - ρ') * (E ⊗ₖ (1 : Op κ))) * F).trace =
        ((ρ - ρ') * (E ⊗ₖ F)).trace := by
      rw [ptr1_trace, Matrix.mul_assoc, ← mul_kronecker_mul, one_mul, mul_one]
    rw [← e, zero_of_projections fun b hb => (e _).trans (first E b hb), zero_mul, trace_zero]
  refine products_determine fun E F => sub_eq_zero.mp ?_
  rw [mean, mean, ← trace_sub, ← sub_mul]
  exact second E F

/-- ana.quantum.false-marginal.witness. The refutation, the two states, and what is true. -/
theorem witness :
    ¬ Claim ∧
    (IsUnitVec bell ∧ IsUnitVec bell' ∧
      ptr2 (ketbra bell) = (1 / 2 : ℂ) • 1 ∧ ptr1 (ketbra bell) = (1 / 2 : ℂ) • 1 ∧
      ptr2 (ketbra bell') = (1 / 2 : ℂ) • 1 ∧ ptr1 (ketbra bell') = (1 / 2 : ℂ) • 1 ∧
      star bell ⬝ᵥ bell' = 0 ∧ ketbra bell ≠ ketbra bell' ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J] (b : J → Fin 2 × Fin 2 → ℂ) (i k : J),
        Orthonormal b → b i = bell → b k = bell' → ∀ j,
          mean (ketbra bell) (ketbra (b j)) = (if i = j then 1 else 0) ∧
          mean (ketbra bell') (ketbra (b j)) = if k = j then 1 else 0) ∧
    (∃ b : Fin 4 → Fin 2 × Fin 2 → ℂ, Orthonormal b ∧ IsMeasurement (fun j => ketbra (b j)) ∧
      b 0 = bell ∧ b 2 = bell') ∧
    (∀ Ψ Ψ' : ι × κ → ℂ, IsUnitVec Ψ → IsUnitVec Ψ' →
      ((∃ a, IsUnitVec a ∧ ptr2 (ketbra Ψ) = ketbra a) ∨
        ∃ b, IsUnitVec b ∧ ptr1 (ketbra Ψ) = ketbra b) →
      (∃ a b, IsUnitVec a ∧ IsUnitVec b ∧ Ψ = tmul a b) ∧
      (ptr2 (ketbra Ψ) = ptr2 (ketbra Ψ') → ptr1 (ketbra Ψ) = ptr1 (ketbra Ψ') →
        ketbra Ψ = ketbra Ψ')) ∧
    ∀ ρ ρ' : Op (ι × κ),
      (∀ (a : ι → ℂ) (b : κ → ℂ), IsUnitVec a → IsUnitVec b →
        mean ρ (ketbra a ⊗ₖ ketbra b) = mean ρ' (ketbra a ⊗ₖ ketbra b)) → ρ = ρ' := by
  have t := two_states
  refine ⟨fun c => ?_, t, ⟨Teleportation.B, Teleportation.B_orthonormal,
    basis_measurement Teleportation.B_orthonormal Teleportation.card4, in_basis⟩, fun Ψ Ψ' h h' p => ⟨pure_part h p, pure_part_determines h h' p⟩,
    fun ρ ρ' => projections_determine⟩
  obtain ⟨u, u', a, b, a', b', -, ne, -⟩ := t
  exact ne (c _ _ bell bell' u u' (a.trans a'.symm) (b.trans b'.symm))

end Arche.Lessons.Quantum.FalseMarginal
