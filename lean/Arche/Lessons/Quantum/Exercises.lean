import Arche.Lessons.Quantum.Bell
import Arche.Lessons.Quantum.Teleportation

/-! x.ana.quantum.ghz.solution and x.ana.quantum.dense.solution. -/

open Matrix
open scoped Kronecker ComplexOrder
open Arche.Lessons.Quantum.Shared

noncomputable section
namespace Arche.Lessons.Quantum.Exercises

/-! ### Three players -/

/-- The four cases `XXX`, `XYY`, `YXY`, `YYX`, with 0 for the letter `X` and 1 for `Y`. -/
def letters : Fin 4 → Fin 3 → Fin 2 := ![![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]

/-- The product of the answers with which the players win. -/
def target : Fin 4 → ℤˣ := ![1, -1, -1, -1]

/-- Step 1, part (a): the product of the four conditions. Here `a i l` is the answer of the player `i` to
the letter `l`. -/
theorem no_plan : ¬ ∃ a : Fin 3 → Fin 2 → ℤˣ, ∀ c, ∏ i, a i (letters c i) = target c := by
  rintro ⟨a, h⟩
  have left : ∏ c, ∏ i, a i (letters c i) =
      ((a 0 0 * a 1 0 * a 2 0) * (a 0 1 * a 1 1 * a 2 1)) ^ 2 := by
    simp only [Fin.prod_univ_four, Fin.prod_univ_three, letters, cons_val]
    generalize a 0 0 = x₁, a 1 0 = x₂, a 2 0 = x₃, a 0 1 = y₁, a 1 1 = y₂, a 2 1 = y₃
    rw [sq]
    ac_rfl
  have right : ∏ c, target c = -1 := by decide
  rw [Finset.prod_congr rfl fun c _ => h c, right, Int.units_sq] at left
  exact absurd left (by decide)

/-- Three qubits. -/
abbrev T3 := Fin 2 × Fin 2 × Fin 2

/-- `(e₀ ⊗ e₀ ⊗ e₀ + e₁ ⊗ e₁ ⊗ e₁) / √2`. -/
def Gam : T3 → ℂ :=
  rt⁻¹ • (tmul (Pi.single 0 1) (tmul (Pi.single 0 1) (Pi.single 0 1)) +
    tmul (Pi.single 1 1) (tmul (Pi.single 1 1) (Pi.single 1 1)))

theorem Gam_unit : IsUnitVec Gam := by
  have h : star rt⁻¹ * rt⁻¹ * (1 + 1) = 1 := by
    rw [Teleportation.half]
    norm_num
  rw [IsUnitVec, Gam, dot_smul_smul, star_add, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [dot_tmul]
  simpa using h

/-- The observable for a letter. -/
def obs : Fin 2 → Op (Fin 2) := ![X, Y]

theorem Y_mulVec : Y *ᵥ Pi.single 0 1 = Complex.I • Pi.single 1 1 ∧
    Y *ᵥ Pi.single 1 1 = (-Complex.I) • Pi.single 0 1 := by
  constructor <;> ext i <;> fin_cases i <;> simp [Y]

theorem obs_two (l : Fin 2) : TwoValued (obs l) := by
  fin_cases l
  · exact Bell.A_two 1
  · refine (twoValued_iff Y).mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Y]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Y]
    · intro h
      have := congrFun (congrFun h 0) 0
      simp [Y] at this
    · intro h
      have := congrFun (congrFun h 0) 0
      simp [Y] at this

/-- The product of the three observables in the case `c`. -/
def prodObs (c : Fin 4) : Op T3 :=
  obs (letters c 0) ⊗ₖ (obs (letters c 1) ⊗ₖ obs (letters c 2))

theorem tmul_smul {ι κ : Type*} (a b : ℂ) (v : ι → ℂ) (w : κ → ℂ) :
    tmul (a • v) (b • w) = (a * b) • tmul v w := by
  ext p
  simp only [tmul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Step 2: the state is an eigenvector of the four product observables. -/
theorem eigenvector (c : Fin 4) : prodObs c *ᵥ Gam = ((target c : ℤ) : ℂ) • Gam := by
  obtain ⟨x0, x1⟩ := Bell.X_mulVec
  obtain ⟨y0, y1⟩ := Y_mulVec
  have x0' : X *ᵥ Pi.single 0 1 = (1 : ℂ) • Pi.single 1 1 := by rw [x0, one_smul]
  have x1' : X *ᵥ Pi.single 1 1 = (1 : ℂ) • Pi.single 0 1 := by rw [x1, one_smul]
  rw [Gam, mulVec_smul, mulVec_add, smul_comm]
  congr 1
  fin_cases c <;>
    simp only [prodObs, letters, obs, target, kronecker_mulVec_tmul, cons_val, Fin.reduceFinMk,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, x0', x1', y0, y1, tmul_smul] <;>
    simp [add_comm]

/-- The outcomes `s`, `t`, `u` of the three measurements, as one measurement on the three qubits. -/
def joint (c : Fin 4) (q : ℤˣ × ℤˣ × ℤˣ) : Op T3 :=
  outcome (obs (letters c 0)) q.1 ⊗ₖ
    (outcome (obs (letters c 1)) q.2.1 ⊗ₖ outcome (obs (letters c 2)) q.2.2)

theorem sum_three {S : Type*} [Fintype S] (f g h : S → Op (Fin 2)) :
    ∑ q : S × S × S, f q.1 ⊗ₖ (g q.2.1 ⊗ₖ h q.2.2) =
      (∑ s, f s) ⊗ₖ ((∑ t, g t) ⊗ₖ ∑ u, h u) := by
  ext p q
  simp only [Fintype.sum_prod_type, Matrix.sum_apply, kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm

theorem joint_measurement (c : Fin 4) : IsMeasurement (joint c) := by
  have m (i : Fin 3) := (outcome_spec (obs_two (letters c i))).1
  refine ⟨fun q => ((m 0).pos _).kronecker (((m 1).pos _).kronecker ((m 2).pos _)), ?_⟩
  simp only [joint]
  rw [sum_three, (m 0).sum, (m 1).sum, (m 2).sum, one_kronecker_one, one_kronecker_one]

/-- The product observable is the measurement of the product of the three outcomes. -/
theorem prodObs_eq (c : Fin 4) :
    prodObs c = ∑ q, (((q.1 * q.2.1 * q.2.2 : ℤˣ) : ℤ) : ℂ) • joint c q := by
  have a (i : Fin 3) := (outcome_spec (obs_two (letters c i))).2.2.2
  rw [prodObs]
  conv_lhs => rw [a 0, a 1, a 2]
  rw [← sum_three]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [joint, smul_kronecker, kronecker_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- Step 2: the mean of the product of the outcomes is `±1`. -/
theorem mean_product_eq (c : Fin 4) :
    ∑ q : ℤˣ × ℤˣ × ℤˣ, (((q.1 * q.2.1 * q.2.2 : ℤˣ) : ℤ) : ℂ) * mean (ketbra Gam) (joint c q) =
      ((target c : ℤ) : ℂ) := by
  have h : mean (ketbra Gam) (prodObs c) = ((target c : ℤ) : ℂ) := by
    rw [mean_ketbra, eigenvector, dotProduct_smul, Gam_unit, smul_eq_mul, mul_one]
  rw [← h, prodObs_eq]
  simp only [mean, Finset.mul_sum, trace_sum, mul_smul_comm, trace_smul, smul_eq_mul]

theorem total (c : Fin 4) : ∑ q, mean (ketbra Gam) (joint c q) = 1 := by
  simp only [mean]
  rw [← trace_sum, ← Finset.mul_sum, (joint_measurement c).sum, mul_one]
  exact (ketbra_state Gam_unit).tr

/-- Step 2: outcomes with the wrong product have the probability 0, since the product takes only the
values `±1` and its mean is one of them. -/
theorem always (c : Fin 4) (q : ℤˣ × ℤˣ × ℤˣ) (hq : q.1 * q.2.1 * q.2.2 ≠ target c) :
    mean (ketbra Gam) (joint c q) = 0 := by
  let w (q : ℤˣ × ℤˣ × ℤˣ) : ℂ := 1 - ((target c * (q.1 * q.2.1 * q.2.2) : ℤˣ) : ℤ)
  have ww (a b : ℤˣ) : (1 : ℂ) - ((a * b : ℤˣ) : ℤ) = if b = a then 0 else 2 := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      norm_num
  have nonneg (q) : 0 ≤ w q * mean (ketbra Gam) (joint c q) := by
    refine mul_nonneg ?_ (mean_nonneg (ketbra_state Gam_unit).pos ((joint_measurement c).pos q))
    simp only [w, ww]
    split_ifs <;> norm_num
  have zero : ∑ q, w q * mean (ketbra Gam) (joint c q) = 0 := by
    have e (q) : w q * mean (ketbra Gam) (joint c q) = mean (ketbra Gam) (joint c q) -
        ((target c : ℤ) : ℂ) * ((((q.1 * q.2.1 * q.2.2 : ℤˣ) : ℤ) : ℂ) *
          mean (ketbra Gam) (joint c q)) := by
      simp only [w]
      push_cast
      ring
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, total, mean_product_eq]
    rcases Int.units_eq_one_or (target c) with h | h <;> rw [h] <;> norm_num
  have := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => nonneg q).mp zero q (Finset.mem_univ q)
  refine (mul_eq_zero.mp this).resolve_left ?_
  simp only [w, ww]
  rw [ite_eq_right hq]
  norm_num

/-- x.ana.quantum.ghz.solution. -/
theorem ghz :
    (¬ ∃ a : Fin 3 → Fin 2 → ℤˣ, ∀ c, ∏ i, a i (letters c i) = target c) ∧
    IsState (ketbra Gam) ∧ (∀ l, TwoValued (obs l)) ∧
    ∀ c, IsMeasurement (joint c) ∧
      (∀ q, q.1 * q.2.1 * q.2.2 ≠ target c → mean (ketbra Gam) (joint c q) = 0) ∧
      ∑ q with q.1 * q.2.1 * q.2.2 = target c, mean (ketbra Gam) (joint c q) = 1 := by
  refine ⟨no_plan, ketbra_state Gam_unit, obs_two, fun c => ⟨joint_measurement c, always c, ?_⟩⟩
  rw [← total c]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ h => always c q fun e => h ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩

/-! ### Dense coding -/

open Teleportation in
/-- Step 1: Alice applies `U_j` to her qubit; the state becomes `B_j B_j*`, and Bob finds `j`. -/
theorem send (j k : Fin 4) :
    mean ((U j ⊗ₖ (1 : Op Q)) * ketbra bell * (U j ⊗ₖ (1 : Op Q))ᴴ) (ketbra (B k)) =
      if j = k then 1 else 0 := by
  have e : (U j ⊗ₖ (1 : Op Q)) * ketbra bell * (U j ⊗ₖ (1 : Op Q))ᴴ = ketbra (B j) :=
    conj_ketbra _ _
  rw [e, mean_ketbra, ketbra_mulVec, dotProduct_smul, B_orthonormal, B_orthonormal, smul_eq_mul]
  by_cases h : j = k
  · simp [h]
  · simp [h]

/-- Step 2: if an outcome with the operator `0 ≤ E ≤ 1` is certain in some state, then `E` has the
eigenvalue 1, so its trace is at least 1. -/
theorem trace_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ E : Op ι} (hρ : IsState ρ)
    (hE : E.PosSemidef) (h1 : (1 - E).PosSemidef) (h : mean ρ E = 1) :
    (∃ i, hE.1.eigenvalues i = 1) ∧ 1 ≤ E.trace := by
  obtain ⟨u, hu, e⟩ := spectral_sum hE.1
  set lam := hE.1.eigenvalues with hlam
  have unit (i : ι) : star (u i) ⬝ᵥ u i = 1 := (hu i i).trans (ite_eq_left rfl)
  -- the eigenvalues are at most 1
  have le (i : ι) : lam i ≤ 1 := by
    have q := h1.dotProduct_mulVec_nonneg (u i)
    have Eu : E *ᵥ u i = (lam i : ℂ) • u i := by
      rw [e, sum_mulVec, Finset.sum_eq_single i]
      · rw [smul_mulVec, ketbra_mulVec, unit, one_smul]
      · intro k _ hk
        rw [smul_mulVec, ketbra_mulVec, hu, ite_eq_right hk, zero_smul, smul_zero]
      · simp
    rw [sub_mulVec, one_mulVec, Eu, dotProduct_sub, dotProduct_smul, unit, smul_eq_mul, mul_one,
      sub_nonneg] at q
    exact_mod_cast q
  -- `tr (ρ E)` is a mean of the eigenvalues with the weights `w`
  let w (i : ι) : ℂ := mean ρ (ketbra (u i))
  have w0 (i : ι) : 0 ≤ w i := mean_nonneg hρ.pos (posSemidef_vecMulVec_self_star _)
  have w1 : ∑ i, w i = 1 := by
    simp only [w, mean]
    rw [← trace_sum, ← Finset.mul_sum, (basis_measurement hu rfl).sum, mul_one, hρ.tr]
  have wE : ∑ i, (lam i : ℂ) * w i = 1 := by
    rw [← h]
    conv_rhs => rw [e]
    simp only [w, mean, Finset.mul_sum, trace_sum, mul_smul_comm, trace_smul, smul_eq_mul]
  -- so not all of them are smaller than 1
  have ex : ∃ i, lam i = 1 := by
    by_contra hn
    push Not at hn
    have lt (i : ι) : (0 : ℂ) < 1 - (lam i : ℂ) := by
      rw [sub_pos]
      exact_mod_cast lt_of_le_of_ne (le i) (hn i)
    have z : ∑ i, (1 - (lam i : ℂ)) * w i = 0 := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib, w1, wE, sub_self]
    have all := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (lt i).le (w0 i)).mp z
    have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i hi =>
      (mul_eq_zero.mp (all i hi)).resolve_left (lt i).ne'
    rw [w1] at this
    exact one_ne_zero this
  refine ⟨ex, ?_⟩
  obtain ⟨i, hi⟩ := ex
  have tr : E.trace = ((∑ i, lam i : ℝ) : ℂ) := by
    conv_lhs => rw [e]
    simp only [trace_sum, trace_smul, trace_ketbra, unit, smul_eq_mul, mul_one]
    push_cast
    rfl
  have : 1 ≤ ∑ i, lam i :=
    hi ▸ Finset.single_le_sum (fun k _ => hE.eigenvalues_nonneg k) (Finset.mem_univ i)
  rw [tr]
  exact_mod_cast this

/-- Step 2: the operators `E_j` for the messages have a sum that is at most 1, which has the trace 2. -/
theorem at_most_two {m : ℕ} {ρ E : Fin m → Op (Fin 2)} (hρ : ∀ j, IsState (ρ j))
    (hE : ∀ j, (E j).PosSemidef) (hs : (1 - ∑ j, E j).PosSemidef) (h : ∀ j, mean (ρ j) (E j) = 1) :
    m ≤ 2 := by
  have le (j : Fin m) : (1 - E j).PosSemidef := by
    have : 1 - E j = (1 - ∑ j, E j) + ∑ k ∈ Finset.univ.erase j, E k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      abel
    rw [this]
    exact hs.add (posSemidef_sum _ fun k _ => hE k)
  have low : ((m : ℕ) : ℂ) ≤ ∑ j, (E j).trace := by
    calc ((m : ℕ) : ℂ) = ∑ _j : Fin m, (1 : ℂ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => (trace_ge (hρ j) (hE j) (le j) (h j)).2
  have up := hs.trace_nonneg
  rw [trace_sub, trace_sum, trace_one, sub_nonneg, Fintype.card_fin] at up
  exact_mod_cast low.trans up

/-- Bob may also read off the message from the outcome by a function `d`. -/
theorem decoding {m : ℕ} {J : Type*} [Fintype J] {ρ : Fin m → Op (Fin 2)} {E : J → Op (Fin 2)}
    (hρ : ∀ j, IsState (ρ j)) (hE : IsMeasurement E) (d : J → Fin m)
    (h : ∀ j, ∑ a with d a = j, mean (ρ j) (E a) = 1) : m ≤ 2 := by
  refine at_most_two (E := fun j => ∑ a with d a = j, E a) hρ
    (fun j => posSemidef_sum _ fun a _ => hE.pos a) ?_ fun j => ?_
  · rw [Finset.sum_fiberwise, hE.sum, sub_self]
    exact PosSemidef.zero
  · rw [← h j]
    simp only [mean, Finset.mul_sum, trace_sum]

open Teleportation in
/-- x.ana.quantum.dense.solution. -/
theorem dense :
    (∃ (A : Fin 4 → Op (Fin 2)) (F : Fin 4 → Op (Fin 2 × Fin 2)),
      (∀ j, (A j)ᴴ * A j = 1) ∧ IsMeasurement F ∧
      ∀ j k, mean ((A j ⊗ₖ (1 : Op (Fin 2))) * ketbra bell * (A j ⊗ₖ (1 : Op (Fin 2)))ᴴ) (F k) =
        if j = k then 1 else 0) ∧
    (∀ (m : ℕ) (ρ E : Fin m → Op (Fin 2)), (∀ j, IsState (ρ j)) → (∀ j, (E j).PosSemidef) →
      (1 - ∑ j, E j).PosSemidef → (∀ j, mean (ρ j) (E j) = 1) → m ≤ 2) ∧
    ∀ (m r : ℕ) (ρ : Fin m → Op (Fin 2)) (E : Fin r → Op (Fin 2)) (d : Fin r → Fin m),
      (∀ j, IsState (ρ j)) → IsMeasurement E →
      (∀ j, ∑ a with d a = j, mean (ρ j) (E a) = 1) → m ≤ 2 :=
  ⟨⟨U, fun k => ketbra (B k), fun j => (U_unitary j).2, basis_measurement B_orthonormal card4, send⟩,
    fun _ _ _ hρ hE hs h => at_most_two hρ hE hs h, fun _ _ _ _ d hρ hE h => decoding hρ hE d h⟩

end Arche.Lessons.Quantum.Exercises
