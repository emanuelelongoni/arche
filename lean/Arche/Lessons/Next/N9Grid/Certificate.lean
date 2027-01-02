import Arche.Lessons.Next.N9Grid.Equivalent

/-! When a linear system over a principal ideal domain has a solution without fractions. The rows of
the matrix `P` that carries out the elimination, divided by the diagonal entries, are the
certificates. -/

open Matrix
open Arche.Lessons.ModulesPid.SmithUnique (Form)
open Arche.Lessons.Next.N9Grid.Equivalent (exists_form)
namespace Arche.Lessons.Next.N9Grid.Certificate
variable {R : Type*} [CommRing R] {m n : ℕ}

/-- The entries `a 0, …, a (r - 1)` are the nonzero ones among the diagonal entries. -/
def NonzeroUpTo (m n : ℕ) (a : ℕ → R) (r : ℕ) : Prop :=
  r ≤ min m n ∧ ∀ i < min m n, a i ≠ 0 ↔ i < r

/-- In a diagonal form the nonzero entries come first. -/
theorem exists_nonzeroUpTo {D : Matrix (Fin m) (Fin n) R} {a : ℕ → R} (h : Form D a) :
    ∃ r, NonzeroUpTo m n a r := by
  classical
  have ex : ∃ r, min m n ≤ r ∨ a r = 0 := ⟨min m n, Or.inl le_rfl⟩
  refine ⟨Nat.find ex, Nat.find_min' ex (Or.inl le_rfl), fun i hi => ⟨fun ne => ?_, fun lt => ?_⟩⟩
  · by_contra! le
    rcases Nat.find_spec ex with big | zero
    · omega
    · exact ne (zero_dvd_iff.mp (zero ▸ h.2 _ i le hi))
  · have := Nat.find_min ex lt
    tauto

/-- One row of a product with a diagonal matrix. -/
theorem diag_mulVec {D : Matrix (Fin m) (Fin n) R} {a : ℕ → R}
    (h : ∀ i j, D i j = if i.val = j.val then a j.val else 0) (y : Fin n → R) (i : Fin m) :
    (D *ᵥ y) i = if hi : i.val < n then a i * y ⟨i, hi⟩ else 0 := by
  simp only [mulVec, dotProduct, h]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
    · simp
    · intro j _ ne
      rw [ite_eq_right (fun e => ne (Fin.ext e.symm)), zero_mul]
    · simp
  · exact Finset.sum_eq_zero fun j _ => by
      rw [ite_eq_right (fun e : i.val = j.val => hi (e ▸ j.isLt)), zero_mul]

/-- The diagonal system `Dy = c`: the equations are `a i * y i = c i` for `i < r`, and `0 = c i` for
the others. -/
theorem diag_system {D : Matrix (Fin m) (Fin n) R} {a : ℕ → R} (h : Form D a) {r : ℕ}
    (hr : NonzeroUpTo m n a r) (c : Fin m → R) :
    (∃ y, D *ᵥ y = c) ↔ (∀ i : Fin m, i.val < r → a i ∣ c i) ∧ ∀ i : Fin m, r ≤ i.val → c i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [diag_mulVec h.1, dite_eq_left (by have := hr.1; omega)]
      exact dvd_mul_right _ _
    · rw [diag_mulVec h.1]
      split_ifs with hn
      · have : a i = 0 := by
          by_contra ne
          exact absurd ((hr.2 i (lt_min i.isLt hn)).mp ne) (by omega)
        rw [this, zero_mul]
      · rfl
  · rintro ⟨low, high⟩
    choose! q hq using low
    refine ⟨fun j => if hj : j.val < r then q ⟨j, by have := hr.1; omega⟩ else 0, ?_⟩
    ext i
    rw [diag_mulVec h.1]
    by_cases hi : i.val < r
    · rw [dite_eq_left (by have := hr.1; omega)]
      simp only [hi, dite_true]
      exact (hq i hi).symm
    · rw [high i (by omega)]
      split_ifs <;> simp

section Change
variable {A : Matrix (Fin m) (Fin n) R} {b : Fin m → R}
  (P : (Matrix (Fin m) (Fin m) R)ˣ) (Q : (Matrix (Fin n) (Fin n) R)ˣ)

/-- With `x = Qy` the system `Ax = b` becomes `Dy = Pb`. -/
theorem change (x : Fin n → R) :
    (P.val * A * Q.val) *ᵥ (Q⁻¹.val *ᵥ x) = P.val *ᵥ (A *ᵥ x) := by
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem solvable_iff : (∃ x, A *ᵥ x = b) ↔ ∃ y, (P.val * A * Q.val) *ᵥ y = P.val *ᵥ b := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, change P Q x⟩
  · rintro ⟨y, hy⟩
    refine ⟨Q.val *ᵥ y, ?_⟩
    have := congrArg (P⁻¹.val *ᵥ ·) hy
    simpa [mulVec_mulVec, ← Matrix.mul_assoc] using this

/-- `p_i A` is the row `i` of `D Q⁻¹`. -/
theorem row {a : ℕ → R} (h : Form (P.val * A * Q.val) a) (i : Fin m) (j : Fin n) :
    (P.val * A) i j = if hi : i.val < n then a i * Q⁻¹.val ⟨i, hi⟩ j else 0 := by
  have e : P.val * A = P.val * A * Q.val * Q⁻¹.val := by
    rw [Matrix.mul_assoc _ Q.val, Units.mul_inv, Matrix.mul_one]
  rw [e]
  exact diag_mulVec h.1 (fun k => Q⁻¹.val k j) i

theorem row_zero {a : ℕ → R} (h : Form (P.val * A * Q.val) a) {r : ℕ}
    (hr : NonzeroUpTo m n a r) (i : Fin m) (hi : r ≤ i.val) (j : Fin n) :
    (P.val * A) i j = 0 := by
  rw [row P Q h]
  split_ifs with hn
  · have : a i = 0 := by
      by_contra ne
      exact absurd ((hr.2 i (lt_min i.isLt hn)).mp ne) (by omega)
    rw [this, zero_mul]
  · rfl
end Change

section Fractions
variable (K : Type*) [Field K] [Algebra R K]

/-- Condition 1: `ub = 0` for every row `u` over `K` with `uA = 0`. -/
def Condition1 (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R) : Prop :=
  ∀ u : Fin m → K, u ᵥ* A.map (algebraMap R K) = 0 → u ⬝ᵥ (algebraMap R K ∘ b) = 0

/-- Condition 2: `ub` lies in `R` for every row `u` over `K` for which all entries of `uA` do. -/
def Condition2 (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R) : Prop :=
  ∀ u : Fin m → K, (∀ j, (u ᵥ* A.map (algebraMap R K)) j ∈ (algebraMap R K).range) →
    u ⬝ᵥ (algebraMap R K ∘ b) ∈ (algebraMap R K).range

variable {K} {A : Matrix (Fin m) (Fin n) R} {b : Fin m → R}

/-- Step 1. A solution gives both conditions, since `ub = (uA)x`. -/
theorem step1 (h : ∃ x, A *ᵥ x = b) : Condition1 K A b ∧ Condition2 K A b := by
  obtain ⟨x, rfl⟩ := h
  have key (u : Fin m → K) : u ⬝ᵥ (algebraMap R K ∘ (A *ᵥ x)) =
      (u ᵥ* A.map (algebraMap R K)) ⬝ᵥ (algebraMap R K ∘ x) := by
    rw [← dotProduct_mulVec]
    congr 1
    ext i
    exact RingHom.map_mulVec (algebraMap R K) A x i
  refine ⟨fun u hu => by rw [key, hu, zero_dotProduct], fun u hu => ?_⟩
  rw [key]
  exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hu j) ⟨x j, rfl⟩

/-- The multiple `s p_i` of a row of `P`, multiplied by `A`. -/
theorem multiple_vecMul (P : Matrix (Fin m) (Fin m) R) (s : K) (i : Fin m) (j : Fin n) :
    ((fun k => s * algebraMap R K (P i k)) ᵥ* A.map (algebraMap R K)) j =
      s * algebraMap R K ((P * A) i j) := by
  simp [vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

/-- The multiple `s p_i` of a row of `P`, multiplied by `b`. -/
theorem multiple_dot (P : Matrix (Fin m) (Fin m) R) (s : K) (i : Fin m) :
    (fun k => s * algebraMap R K (P i k)) ⬝ᵥ (algebraMap R K ∘ b) =
      s * algebraMap R K ((P *ᵥ b) i) := by
  simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

variable [IsFractionRing R K]
  (P : (Matrix (Fin m) (Fin m) R)ˣ) (Q : (Matrix (Fin n) (Fin n) R)ˣ)

/-- Step 2, for `i < r`: the row `u = p_i / a_i` and condition 2 give `a_i ∣ c_i`. -/
theorem step2_low {a : ℕ → R} (h : Form (P.val * A * Q.val) a) {r : ℕ}
    (hr : NonzeroUpTo m n a r) (h2 : Condition2 K A b) (i : Fin m) (hi : i.val < r) :
    a i ∣ (P.val *ᵥ b) i := by
  have hmin : i.val < min m n := lt_of_lt_of_le hi hr.1
  have hn : i.val < n := lt_of_lt_of_le hmin (min_le_right _ _)
  have ne : algebraMap R K (a i) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ((hr.2 i hmin).mpr hi)
  obtain ⟨q, hq⟩ := h2 (fun k => (algebraMap R K (a i))⁻¹ * algebraMap R K (P.val i k)) fun j => by
    refine ⟨Q⁻¹.val ⟨i, hn⟩ j, ?_⟩
    rw [multiple_vecMul, row P Q h, dite_eq_left hn, map_mul, inv_mul_cancel_left₀ ne]
  rw [multiple_dot] at hq
  refine ⟨q, IsFractionRing.injective R K ?_⟩
  rw [map_mul, hq, mul_inv_cancel_left₀ ne]

/-- Step 2, for `i ≥ r`: `p_i A = 0`, so `c_i = p_i b = 0` by condition 1. -/
theorem step2_high {a : ℕ → R} (h : Form (P.val * A * Q.val) a) {r : ℕ}
    (hr : NonzeroUpTo m n a r) (h1 : Condition1 K A b) (i : Fin m) (hi : r ≤ i.val) :
    (P.val *ᵥ b) i = 0 := by
  have := h1 (fun k => 1 * algebraMap R K (P.val i k)) (by
    ext j
    rw [multiple_vecMul, row_zero P Q h hr i hi, map_zero, mul_zero, Pi.zero_apply])
  rw [multiple_dot, one_mul] at this
  exact (map_eq_zero_iff _ (IsFractionRing.injective R K)).mp this

/-- Step 3. If `R` is not a field, condition 2 gives `c_i = 0` for `i ≥ r`: otherwise take
`u = p_i / (q c_i)` with `q` neither zero nor a unit. -/
theorem step3 [IsDomain R] (nf : ¬ IsField R) {a : ℕ → R} (h : Form (P.val * A * Q.val) a) {r : ℕ}
    (hr : NonzeroUpTo m n a r) (h2 : Condition2 K A b) (i : Fin m) (hi : r ≤ i.val) :
    (P.val *ᵥ b) i = 0 := by
  by_contra ne
  obtain ⟨q, q0, qu⟩ := Ring.exists_not_isUnit_of_not_isField nf
  have inj := IsFractionRing.injective R K
  have ne' : algebraMap R K ((P.val *ᵥ b) i) ≠ 0 := (map_ne_zero_iff _ inj).mpr ne
  have q0' : algebraMap R K q ≠ 0 := (map_ne_zero_iff _ inj).mpr q0
  obtain ⟨t, ht⟩ := h2 (fun k => (algebraMap R K q * algebraMap R K ((P.val *ᵥ b) i))⁻¹ *
      algebraMap R K (P.val i k)) fun j => ⟨0, by
    rw [multiple_vecMul, row_zero P Q h hr i hi, map_zero, mul_zero]⟩
  rw [multiple_dot, mul_inv, mul_assoc, inv_mul_cancel₀ ne', mul_one] at ht
  refine qu (IsUnit.of_mul_eq_one t (inj ?_))
  rw [map_mul, ht, mul_inv_cancel₀ q0', map_one]

/-- Step 4. A solution over `K` removes the equations `0 = c_i`, and one modulus settles the
others. -/
theorem step4 {a : ℕ → R} (h : Form (P.val * A * Q.val) a) {r : ℕ} (hr : NonzeroUpTo m n a r)
    (hK : ∃ z : Fin n → K, A.map (algebraMap R K) *ᵥ z = algebraMap R K ∘ b)
    (hx : ∃ x, ∀ i, a (r - 1) ∣ (A *ᵥ x - b) i) : ∃ x, A *ᵥ x = b := by
  rw [solvable_iff P Q, diag_system h hr]
  constructor
  · intro i hi
    obtain ⟨x, hx⟩ := hx
    have hn : i.val < n := by have := hr.1; omega
    have d : a (r - 1) ∣ (P.val *ᵥ (A *ᵥ x - b)) i := by
      rw [mulVec, dotProduct]
      exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (hx k) _
    have d' : a i ∣ (P.val *ᵥ (A *ᵥ x - b)) i :=
      (h.2 i (r - 1) (by omega) (by have := hr.1; omega)).trans d
    rw [mulVec_sub, ← change P Q, Pi.sub_apply, diag_mulVec h.1, dite_eq_left hn] at d'
    exact (dvd_sub_right (dvd_mul_right _ _)).mp d'
  · intro i hi
    obtain ⟨z, hz⟩ := hK
    apply (map_eq_zero_iff _ (IsFractionRing.injective R K)).mp
    have e := multiple_dot (b := b) P.val (1 : K) i
    rw [one_mul, ← hz, dotProduct_mulVec] at e
    rw [← e]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [multiple_vecMul, row_zero P Q h hr i hi, map_zero, mul_zero, zero_mul]

end Fractions

/-- A nonzero matrix has a nonzero diagonal entry. -/
theorem pos_of_ne_zero {A : Matrix (Fin m) (Fin n) R} (hA : A ≠ 0)
    (P : (Matrix (Fin m) (Fin m) R)ˣ) (Q : (Matrix (Fin n) (Fin n) R)ˣ) {a : ℕ → R}
    (h : Form (P.val * A * Q.val) a) {r : ℕ} (hr : NonzeroUpTo m n a r) : 0 < r := by
  by_contra! le
  have z : P.val * A = 0 := by
    ext i j
    exact row_zero P Q h hr i (by omega) j
  apply hA
  simpa [← Matrix.mul_assoc] using congrArg (P⁻¹.val * ·) z

/-- The remark. Over a field condition 2 always holds, and the equation `0 · x = 1` satisfies it
without having a solution. -/
theorem remark (F : Type*) [Field F] :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F), Condition2 F A b) ∧
    ∃ (A : Matrix (Fin 1) (Fin 1) F) (b : Fin 1 → F), Condition2 F A b ∧ ¬ ∃ x, A *ᵥ x = b := by
  have all (m n : ℕ) (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) : Condition2 F A b :=
    fun u _ => ⟨_, rfl⟩
  refine ⟨all, 0, 1, all _ _ _ _, ?_⟩
  rintro ⟨x, hx⟩
  simpa using congrFun hx 0

/-- mod.grid.certificate.proof. Parts (a), (b), (c), for any field of fractions `K` of `R`. In (c)
the diagonal form is an arbitrary one, `r` is the number of its nonzero entries, and `a (r - 1)` is
the last of them. -/
theorem certificate (R K : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R) :
    ((∃ x, A *ᵥ x = b) ↔ Condition1 K A b ∧ Condition2 K A b) ∧
    (¬ IsField R → ((∃ x, A *ᵥ x = b) ↔ Condition2 K A b)) ∧
    (A ≠ 0 → (∃ z : Fin n → K, A.map (algebraMap R K) *ᵥ z = algebraMap R K ∘ b) →
      ∀ (P : (Matrix (Fin m) (Fin m) R)ˣ) (Q : (Matrix (Fin n) (Fin n) R)ˣ) (a : ℕ → R) (r : ℕ),
        Form (P.val * A * Q.val) a → NonzeroUpTo m n a r →
        0 < r ∧ ((∃ x, ∀ i, a (r - 1) ∣ (A *ᵥ x - b) i) → ∃ x, A *ᵥ x = b)) := by
  obtain ⟨P, Q, a, h⟩ := exists_form A
  obtain ⟨r, hr⟩ := exists_nonzeroUpTo h
  refine ⟨⟨step1, fun ⟨h1, h2⟩ => ?_⟩, fun nf => ⟨fun s => (step1 s).2, fun h2 => ?_⟩, ?_⟩
  · rw [solvable_iff P Q, diag_system h hr]
    exact ⟨step2_low P Q h hr h2, step2_high P Q h hr h1⟩
  · rw [solvable_iff P Q, diag_system h hr]
    exact ⟨step2_low P Q h hr h2, step3 P Q nf h hr h2⟩
  · intro hA hK P Q a r h hr
    exact ⟨pos_of_ne_zero hA P Q h hr, step4 P Q h hr hK⟩

end Arche.Lessons.Next.N9Grid.Certificate
