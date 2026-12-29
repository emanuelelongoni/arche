import Mathlib

/-!
Certificates for claims of the reading `dev.mod.grid.solve.a-hidden-half` and its drills.
-/

namespace Arche.Lessons.Claims.PidB2

open Matrix

/-! ## Shared definitions -/

/-- The rectangular diagonal matrix with the entries `a 0, …, a (r-1)` and zeros elsewhere. -/
def diagOf {R : Type*} [Zero R] (m n : ℕ) {r : ℕ} (a : Fin r → R) : Matrix (Fin m) (Fin n) R :=
  fun i j => if h : (i : ℕ) = j ∧ (i : ℕ) < r then a ⟨i, h.2⟩ else 0

lemma diagOf_mulVec {R : Type*} [CommRing R] {m n r : ℕ} (a : Fin r → R) (hn : r ≤ n)
    (y : Fin n → R) (i : Fin m) :
    (diagOf m n a *ᵥ y) i =
      if h : (i : ℕ) < r then a ⟨i, h⟩ * y ⟨i, lt_of_lt_of_le h hn⟩ else 0 := by
  unfold mulVec dotProduct diagOf
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i, lt_of_lt_of_le h hn⟩ : Fin n)]
    · simp [h]
    · intro j _ hj
      dsimp only
      rw [dif_neg, zero_mul]
      rintro ⟨h1, -⟩
      exact hj (Fin.ext h1.symm)
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    dsimp only
    rw [dif_neg (fun h' : (i : ℕ) = j ∧ (i : ℕ) < r => h h'.2), zero_mul]

/-- The matrix of the opening. -/
def A0 : Matrix (Fin 2) (Fin 3) ℤ := !![1, 2, 3; 3, 2, 1]

lemma opening_eqs (x : Fin 3 → ℤ) (p q : ℤ) :
    A0 *ᵥ x = ![p, q] ↔ x 0 + 2 * x 1 + 3 * x 2 = p ∧ 3 * x 0 + 2 * x 1 + x 2 = q := by
  simp [funext_iff, Fin.forall_fin_two, A0, dotProduct, Fin.sum_univ_three, mulVec]

/-! ## The opening -/

/-- m1. -/
theorem opening_system :
    ((0 : ℚ) + 2 * (1 / 2) + 3 * 0 = 1 ∧ 3 * (0 : ℚ) + 2 * (1 / 2) + 0 = 1) ∧
    (∀ p : ℕ, p.Prime → ∃ x y z : ZMod p, x + 2 * y + 3 * z = 1 ∧ 3 * x + 2 * y + z = 1) ∧
    ¬ ∃ x y z : ℤ, x + 2 * y + 3 * z = 1 ∧ 3 * x + 2 * y + z = 1 := by
  refine ⟨by norm_num, fun p hp => ?_, ?_⟩
  · rcases hp.eq_two_or_odd' with rfl | hodd
    · exact ⟨1, 0, 0, by decide, by decide⟩
    · obtain ⟨k, hk⟩ := hodd
      have h : (2 : ZMod p) * ((k + 1 : ℕ) : ZMod p) = 1 := by
        have : 2 * (k + 1) = p + 1 := by omega
        have h2 := congrArg (fun t : ℕ => (t : ZMod p)) this
        simpa using h2
      exact ⟨0, ((k + 1 : ℕ) : ZMod p), 0, by simpa using h, by simpa using h⟩
  · rintro ⟨x, y, z, h1, h2⟩
    omega

/-- m2. -/
theorem opening_reached (p q : ℤ) :
    (∃ x y z : ℤ, x + 2 * y + 3 * z = p ∧ 3 * x + 2 * y + z = q) ↔ 4 ∣ p + q := by
  constructor
  · rintro ⟨x, y, z, h1, h2⟩
    exact ⟨x + y + z, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨2 * k - p, p - k, 0, by omega, by omega⟩

/-! ## One unknown in each equation -/

/-- m3. -/
theorem row_certificate {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℤ) (A D : Matrix (Fin m) (Fin n) ℤ)
    (Q Qi : Matrix (Fin n) (Fin n) ℤ) (b : Fin m → ℤ) (hQ : Q * Qi = 1) (hD : P * A * Q = D)
    (i : Fin m) :
    (∀ (k : Fin n) (a : ℤ), a ≠ 0 → (∀ j, D i j = if j = k then a else 0) →
      ((fun j => (P i j : ℚ) / a) ᵥ* A.map (Int.castRingHom ℚ) = fun j => (Qi k j : ℚ)) ∧
      (¬ a ∣ (P *ᵥ b) i →
        ¬ ∃ t : ℤ, (fun j => (P i j : ℚ) / a) ⬝ᵥ (fun j => (b j : ℚ)) = t)) ∧
    (∀ c : ℤ, c = (P *ᵥ b) i → c ≠ 0 → (∀ j, D i j = 0) →
      ((fun j => (P i j : ℚ) / (2 * c)) ᵥ* A.map (Int.castRingHom ℚ) = 0) ∧
      (fun j => (P i j : ℚ) / (2 * c)) ⬝ᵥ (fun j => (b j : ℚ)) = 1 / 2 ∧
      ¬ ∃ t : ℤ, (fun j => (P i j : ℚ) / (2 * c)) ⬝ᵥ (fun j => (b j : ℚ)) = t) := by
  have hPA : P * A = D * Qi := by
    rw [← hD, Matrix.mul_assoc (P * A), hQ, Matrix.mul_one]
  have hrow : ∀ j, ∑ l, (P i l : ℚ) * (A l j : ℚ) = ∑ l, (D i l : ℚ) * (Qi l j : ℚ) := by
    intro j
    have := congrFun (congrFun hPA i) j
    simp only [Matrix.mul_apply] at this
    exact_mod_cast this
  have hu : ∀ d : ℚ, (fun j => (P i j : ℚ) / d) ᵥ* A.map (Int.castRingHom ℚ)
      = fun j => (∑ l, (D i l : ℚ) * (Qi l j : ℚ)) / d := by
    intro d
    funext j
    change ∑ l, (P i l : ℚ) / d * (A l j : ℚ) = (∑ l, (D i l : ℚ) * (Qi l j : ℚ)) / d
    rw [← hrow j, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => div_mul_eq_mul_div _ _ _
  have hb : ∀ d : ℚ, (fun j => (P i j : ℚ) / d) ⬝ᵥ (fun j => (b j : ℚ))
      = (((P *ᵥ b) i : ℤ) : ℚ) / d := by
    intro d
    simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, Finset.sum_div, div_mul_eq_mul_div]
  constructor
  · intro k a ha hDi
    have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    refine ⟨?_, ?_⟩
    · rw [hu]
      funext j
      simp [hDi, ha]
    · rintro hndvd ⟨t, ht⟩
      rw [hb, div_eq_iff haq] at ht
      apply hndvd
      refine ⟨t, ?_⟩
      rw [mul_comm]
      exact_mod_cast ht
  · intro c hc hc0 hDi
    have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
    have hhalf : (fun j => (P i j : ℚ) / (2 * c)) ⬝ᵥ (fun j => (b j : ℚ)) = 1 / 2 := by
      rw [hb, ← hc]
      field_simp
    refine ⟨?_, hhalf, ?_⟩
    · rw [hu]
      funext j
      simp [hDi]
    · rintro ⟨t, ht⟩
      rw [hhalf] at ht
      have : (2 * t : ℤ) = 1 := by
        have h2 : (2 : ℚ) * t = 1 := by rw [← ht]; norm_num
        exact_mod_cast h2
      omega

/-! ## All moduli together -/

/-- m4. -/
theorem certificate_is_modulus {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (u : Fin m → ℚ) (hA : ∀ j, ∃ t : ℤ, (u ᵥ* A.map (Int.castRingHom ℚ)) j = t)
    (hb : ¬ ∃ t : ℤ, u ⬝ᵥ (fun i => (b i : ℚ)) = t) (N : ℕ) (hN : 1 ≤ N)
    (hu : ∀ i, ∃ t : ℤ, (N : ℚ) * u i = t) :
    ¬ ∃ x : Fin n → ℤ, ∀ i, (N : ℤ) ∣ (A *ᵥ x) i - b i := by
  rintro ⟨x, hx⟩
  apply hb
  choose s hs using hA
  choose v hv using hu
  choose w hw using hx
  refine ⟨∑ j, s j * x j - ∑ i, v i * w i, ?_⟩
  have h1 : u ⬝ᵥ ((A.map (Int.castRingHom ℚ)) *ᵥ fun j => (x j : ℚ))
      = ∑ j, (s j : ℚ) * (x j : ℚ) := by
    rw [dotProduct_mulVec]
    exact Finset.sum_congr rfl fun j _ => by rw [hs j]
  have h2 : ∀ i, ((A.map (Int.castRingHom ℚ)) *ᵥ fun j => (x j : ℚ)) i
      = (b i : ℚ) + (N : ℚ) * (w i : ℚ) := by
    intro i
    have h3 : (A *ᵥ x) i = b i + N * w i := by have := hw i; omega
    have h4 := congrArg (fun t : ℤ => (t : ℚ)) h3
    simpa [mulVec, dotProduct] using h4
  have h5 : u ⬝ᵥ ((A.map (Int.castRingHom ℚ)) *ᵥ fun j => (x j : ℚ))
      = u ⬝ᵥ (fun i => (b i : ℚ)) + ∑ i, (v i : ℚ) * (w i : ℚ) := by
    simp only [dotProduct, h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hv i]; ring
  push_cast
  rw [← h1, h5]; ring

/-! ## One modulus is enough -/

lemma last_entry_solves {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R)
    (P : Matrix (Fin m) (Fin m) R) (Q : Matrix (Fin n) (Fin n) R)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (a : Fin r → R) (hrm : r ≤ m) (hrn : r ≤ n)
    (ha : ∀ k, a k ≠ 0) (hchain : ∀ k l, k ≤ l → a k ∣ a l) (hD : P * A * Q = diagOf m n a)
    (y : Fin n → K)
    (hy : A.map (algebraMap R K) *ᵥ y = fun i => algebraMap R K (b i))
    (hr : 0 < r) (x : Fin n → R) (hx : ∀ i, a ⟨r - 1, by omega⟩ ∣ (A *ᵥ x - b) i) :
    ∃ z : Fin n → R, A *ᵥ z = b := by
  set f := algebraMap R K with hf
  set c := P *ᵥ b with hc
  set x' := Q⁻¹ *ᵥ x with hx'
  have hDx : diagOf m n a *ᵥ x' - c = P *ᵥ (A *ᵥ x - b) := by
    rw [hx', ← hD, hc, mulVec_mulVec, Matrix.mul_assoc (P * A), mul_nonsing_inv Q hQ,
      Matrix.mul_one, mulVec_sub, mulVec_mulVec]
  have hdvd : ∀ i, a ⟨r - 1, by omega⟩ ∣ (diagOf m n a *ᵥ x' - c) i := by
    intro i
    rw [hDx]
    change _ ∣ ∑ j, P i j * (A *ᵥ x - b) j
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hx j) _
  have h1 : ∀ (i : Fin m) (h : (i : ℕ) < r), a ⟨i, h⟩ ∣ c i := by
    intro i h
    have hle : a ⟨i, h⟩ ∣ a ⟨r - 1, by omega⟩ :=
      hchain _ _ (by simp only [Fin.le_def]; omega)
    have h2 := hle.trans (hdvd i)
    rw [Pi.sub_apply, diagOf_mulVec a hrn, dif_pos h] at h2
    exact (dvd_sub_right (dvd_mul_right _ _)).mp h2
  have h0 : ∀ i : Fin m, ¬ (i : ℕ) < r → c i = 0 := by
    intro i h
    have hK : (diagOf m n a).map f *ᵥ ((Q⁻¹).map f *ᵥ y) = fun i => f (c i) := by
      have hQ1 : Q.map f * (Q⁻¹).map f = 1 := by
        rw [← Matrix.map_mul, mul_nonsing_inv Q hQ, Matrix.map_one _ (map_zero f) (map_one f)]
      rw [← hD, Matrix.map_mul, Matrix.map_mul, mulVec_mulVec, Matrix.mul_assoc, hQ1,
        Matrix.mul_one, ← mulVec_mulVec, hy]
      funext k
      rw [hc, RingHom.map_mulVec]
      rfl
    have h3 := congrFun hK i
    have h4 : (diagOf m n a).map f i = 0 := by
      funext j
      simp only [map_apply, diagOf, Pi.zero_apply]
      rw [dif_neg (fun h' => h h'.2), map_zero]
    have h5 : f (c i) = 0 := by
      rw [← h3]
      simp only [mulVec, h4, zero_dotProduct]
    exact (IsFractionRing.to_map_eq_zero_iff).mp h5
  choose q hq using h1
  let z : Fin n → R := fun j => if h : (j : ℕ) < r then q ⟨j, lt_of_lt_of_le h hrm⟩ h else 0
  have hz : diagOf m n a *ᵥ z = c := by
    funext i
    rw [diagOf_mulVec a hrn]
    split_ifs with h
    · have : z ⟨i, lt_of_lt_of_le h hrn⟩ = q i h := by simp [z, h]
      rw [this, ← hq i h]
    · exact (h0 i h).symm
  refine ⟨Q *ᵥ z, ?_⟩
  have h6 : P *ᵥ (A *ᵥ (Q *ᵥ z)) = P *ᵥ b := by
    rw [mulVec_mulVec, mulVec_mulVec, hD, hz]
  have h7 := congrArg (P⁻¹ *ᵥ ·) h6
  simpa only [mulVec_mulVec _ P⁻¹, nonsing_inv_mul P hP, one_mulVec] using h7

/-- m5. -/
theorem one_modulus {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (hA : A ≠ 0) (b : Fin m → R)
    (P : Matrix (Fin m) (Fin m) R) (Q : Matrix (Fin n) (Fin n) R)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (a : Fin r → R) (hrm : r ≤ m) (hrn : r ≤ n)
    (ha : ∀ k, a k ≠ 0) (hchain : ∀ k l, k ≤ l → a k ∣ a l) (hD : P * A * Q = diagOf m n a)
    (hfrac : ∃ y : Fin n → FractionRing R, A.map (algebraMap R (FractionRing R)) *ᵥ y
      = fun i => algebraMap R (FractionRing R) (b i)) :
    ∃ hr : 0 < r, (∃ x : Fin n → R, ∀ i, a ⟨r - 1, by omega⟩ ∣ (A *ᵥ x - b) i) →
      ∃ z : Fin n → R, A *ᵥ z = b := by
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exfalso
      apply hA
      have h0 : P * A * Q = 0 := by
        rw [hD]
        funext i j
        simp only [diagOf, Matrix.zero_apply]
        rw [dif_neg (by omega)]
      have := congrArg (fun M => P⁻¹ * M * Q⁻¹) h0
      simpa only [Matrix.mul_assoc, mul_nonsing_inv Q hQ, Matrix.mul_one, Matrix.mul_zero,
        Matrix.zero_mul, ← Matrix.mul_assoc P⁻¹ P, nonsing_inv_mul P hP, Matrix.one_mul] using this
    · exact h
  refine ⟨hr, fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨y, hy⟩ := hfrac
  exact last_entry_solves A b P Q hP hQ a hrm hrn ha hchain hD y hy hr x hx

/-! ## Neighbours in a circle -/

/-- The numbers forced by starting with `t`. -/
def walk (s : ℕ → ℤ) (t : ℤ) : ℕ → ℤ
  | 0 => t
  | k + 1 => s k - walk s t k

lemma walk_eq (s : ℕ → ℤ) (t : ℤ) (k : ℕ) :
    walk s t k = (-1) ^ k * (t - ∑ i ∈ Finset.range k, (-1) ^ i * s i) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk, ih, Finset.sum_range_succ, pow_succ]
    have h : ((-1 : ℤ) ^ k) * ((-1) ^ k) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(s k)) * h

lemma circle_iff {n : ℕ} [NeZero n] (s x : Fin n → ℤ) :
    (∀ i : Fin n, x i + x (i + 1) = s i) ↔
      (∀ i : Fin n, x i = walk (fun k => s (Fin.ofNat n k)) (x 0) i) ∧
      walk (fun k => s (Fin.ofNat n k)) (x 0) n = x 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  set S := fun k => s (Fin.ofNat n k) with hS
  have hof : ∀ i : Fin n, Fin.ofNat n i.val = i := fun i => by
    ext; simp [Nat.mod_eq_of_lt i.isLt]
  have hsucc : ∀ k : ℕ, Fin.ofNat n k + 1 = Fin.ofNat n (k + 1) := fun k => by
    ext; simp [Fin.val_add, Nat.add_mod]
  constructor
  · intro h
    have key : ∀ k : ℕ, x (Fin.ofNat n k) = walk S (x 0) k := by
      intro k
      induction k with
      | zero =>
        have : Fin.ofNat n 0 = 0 := by ext; simp
        rw [this]; rfl
      | succ k ih =>
        have := h (Fin.ofNat n k)
        rw [hsucc] at this
        rw [walk, ← ih]
        simp only [hS]
        omega
    refine ⟨fun i => by rw [← key, hof], ?_⟩
    rw [← key]
    congr 1
    ext; simp
  · rintro ⟨h1, h2⟩ i
    have h3 : x (i + 1) = walk S (x 0) (i.val + 1) := by
      have hv : (i + 1).val = (i.val + 1) % n := by simp [Fin.val_add, Nat.add_mod]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with h | h
      · rw [h1 (i + 1), hv, Nat.mod_eq_of_lt h]
      · have h' : i.val + 1 = n := h
        have : i + 1 = 0 := by
          apply Fin.ext; rw [hv, h', Nat.mod_self]; rfl
        rw [this, h', h2]
    rw [h3, walk, ← h1 i]
    simp only [hS, hof]
    omega

lemma even_alt_sum (f : ℕ → ℤ) (n : ℕ) :
    Even (∑ i ∈ Finset.range n, (-1) ^ i * f i) ↔ Even (∑ i ∈ Finset.range n, f i) := by
  have : Even (∑ i ∈ Finset.range n, f i - ∑ i ∈ Finset.range n, (-1) ^ i * f i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.even_sum _ fun i _ => ?_
    rcases neg_one_pow_eq_or ℤ i with h | h <;> rw [h]
    · simp
    · exact ⟨f i, by ring⟩
  exact (Int.even_sub.mp this).symm

/-- m6. -/
theorem neighbours (n : ℕ) [NeZero n] (_h3 : 3 ≤ n) (s : Fin n → ℤ) :
    (Odd n → ((∃ x : Fin n → ℤ, ∀ i, x i + x (i + 1) = s i) ↔ Even (∑ i, s i)) ∧
      (∀ x y : Fin n → ℤ, (∀ i, x i + x (i + 1) = s i) → (∀ i, y i + y (i + 1) = s i) → x = y)) ∧
    (Even n → ((∃ x : Fin n → ℤ, ∀ i, x i + x (i + 1) = s i) ↔
        ∑ i : Fin n, (-1) ^ (i : ℕ) * s i = 0) ∧
      (∑ i : Fin n, (-1) ^ (i : ℕ) * s i = 0 →
        ∀ t : ℤ, ∃ x : Fin n → ℤ, x 0 = t ∧ ∀ i, x i + x (i + 1) = s i)) := by
  set S := fun k => s (Fin.ofNat n k) with hS
  have hof : ∀ i : Fin n, S i.val = s i := fun i => by
    simp only [hS]; congr 1; ext; simp [Nat.mod_eq_of_lt i.isLt]
  have hsum : ∑ i, s i = ∑ i ∈ Finset.range n, S i := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => (hof i).symm
  have halt : ∑ i : Fin n, (-1) ^ (i : ℕ) * s i = ∑ i ∈ Finset.range n, (-1) ^ i * S i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (-1) ^ i * S i)]
    exact Finset.sum_congr rfl fun i _ => by rw [hof i]
  have mk : ∀ t, walk S t n = t → ∃ x : Fin n → ℤ, x 0 = t ∧ ∀ i, x i + x (i + 1) = s i := by
    intro t ht
    refine ⟨fun i => walk S t i.val, by simp [walk], ?_⟩
    rw [circle_iff]
    have h0 : walk S t ((0 : Fin n) : ℕ) = t := by simp [walk]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [h0, ← hS]
    · simp only [h0, ← hS, ht]
  refine ⟨fun hodd => ?_, fun heven => ?_⟩
  · have hw : ∀ t, walk S t n = t ↔ 2 * t = ∑ i ∈ Finset.range n, (-1) ^ i * S i := by
      intro t
      rw [walk_eq, hodd.neg_one_pow]
      omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨x, hx⟩
      have h := ((circle_iff s x).mp hx).2
      rw [← hS, hw] at h
      rw [hsum, ← even_alt_sum, ← h]
      exact even_two_mul _
    · intro h
      rw [hsum, ← even_alt_sum] at h
      obtain ⟨t, ht⟩ := h
      obtain ⟨x, -, hx⟩ := mk t ((hw t).mpr (by omega))
      exact ⟨x, hx⟩
    · intro x y hx hy
      have h1 := (circle_iff s x).mp hx
      have h2 := (circle_iff s y).mp hy
      rw [← hS] at h1 h2
      have h0 : x 0 = y 0 := by
        have a := (hw _).mp h1.2
        have b := (hw _).mp h2.2
        omega
      funext i
      rw [h1.1 i, h2.1 i, h0]
  · have hw : ∀ t, walk S t n = t ↔ ∑ i ∈ Finset.range n, (-1) ^ i * S i = 0 := by
      intro t
      rw [walk_eq, heven.neg_one_pow]
      omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨x, hx⟩
      have h := ((circle_iff s x).mp hx).2
      rw [← hS, hw] at h
      rw [halt]; exact h
    · intro h
      rw [halt] at h
      obtain ⟨x, -, hx⟩ := mk 0 ((hw 0).mpr h)
      exact ⟨x, hx⟩
    · intro h t
      rw [halt] at h
      exact mk t ((hw t).mpr h)

/-! ## Counting solutions modulo `N` -/

lemma card_mul_zero (N : ℕ) [NeZero N] (a : ℤ) :
    Nat.card {y : ZMod N // (a : ZMod N) * y = 0} = Int.gcd N a := by
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (G := ZMod N) a.natAbs
  rw [Nat.card_zmod] at h
  have hg : Int.gcd N a = Nat.gcd N a.natAbs := by simp [Int.gcd]
  rw [hg, ← h]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, nsmul_eq_mul]
  rcases Int.natAbs_eq a with e | e
  · conv_lhs => rw [e]
    rw [Int.cast_natCast]
  · conv_lhs => rw [e]
    rw [Int.cast_neg, Int.cast_natCast, neg_mul, neg_eq_zero]

lemma count_modulo_general {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (P : Matrix (Fin m) (Fin m) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (a : Fin r → ℤ) (hrm : r ≤ m) (hrn : r ≤ n)
    (hD : P * A * Q = diagOf m n a) (N : ℕ) (hN : 1 ≤ N) :
    Nat.card {x : Fin n → ZMod N // A.map (Int.castRingHom (ZMod N)) *ᵥ x = 0}
      = N ^ (n - r) * ∏ k, Int.gcd N (a k) := by
  have : NeZero N := ⟨by omega⟩
  set f := Int.castRingHom (ZMod N) with hf
  have hone : ∀ k : ℕ, (1 : Matrix (Fin k) (Fin k) ℤ).map f = 1 := fun k =>
    Matrix.map_one _ (map_zero f) (map_one f)
  have hQQ : Q.map f * (Q⁻¹).map f = 1 := by
    rw [← Matrix.map_mul, mul_nonsing_inv Q hQ, hone]
  have hQQ' : (Q⁻¹).map f * Q.map f = 1 := by
    rw [← Matrix.map_mul, nonsing_inv_mul Q hQ, hone]
  have hPP : (P⁻¹).map f * P.map f = 1 := by
    rw [← Matrix.map_mul, nonsing_inv_mul P hP, hone]
  have hDf : (diagOf m n a).map f = P.map f * A.map f * Q.map f := by
    rw [← hD, Matrix.map_mul, Matrix.map_mul]
  have hiff : ∀ y : Fin n → ZMod N, (diagOf m n a).map f *ᵥ y = 0 ↔
      A.map f *ᵥ (Q.map f *ᵥ y) = 0 := by
    intro y
    rw [hDf, ← mulVec_mulVec, ← mulVec_mulVec]
    refine ⟨fun h => ?_, fun h => by rw [h, mulVec_zero]⟩
    have := congrArg ((P⁻¹).map f *ᵥ ·) h
    simpa only [mulVec_mulVec _ ((P⁻¹).map f), hPP, one_mulVec, mulVec_zero] using this
  let e : (Fin n → ZMod N) ≃ (Fin n → ZMod N) :=
    { toFun := fun y => Q.map f *ᵥ y
      invFun := fun x => (Q⁻¹).map f *ᵥ x
      left_inv := fun y => by simp only [mulVec_mulVec, hQQ', one_mulVec]
      right_inv := fun x => by simp only [mulVec_mulVec, hQQ, one_mulVec] }
  rw [← Nat.card_congr (e.subtypeEquiv (p := fun y => (diagOf m n a).map f *ᵥ y = 0) hiff)]
  let b : Fin n → ZMod N := fun j => if h : (j : ℕ) < r then (a ⟨j, h⟩ : ZMod N) else 0
  have hb : ∀ y : Fin n → ZMod N, (diagOf m n a).map f *ᵥ y = 0 ↔ ∀ j, b j * y j = 0 := by
    intro y
    have hmap : (diagOf m n a).map f = diagOf m n (fun k => (a k : ZMod N)) := by
      funext i j
      simp only [map_apply, diagOf]
      split_ifs <;> simp [hf]
    rw [hmap, funext_iff]
    constructor
    · intro h j
      by_cases hj : (j : ℕ) < r
      · have := h ⟨j, lt_of_lt_of_le hj hrm⟩
        rw [diagOf_mulVec _ hrn, dif_pos hj] at this
        simpa [b, hj] using this
      · simp [b, hj]
    · intro h i
      rw [diagOf_mulVec _ hrn]
      split_ifs with hi
      · simpa [b, hi] using h ⟨i, lt_of_lt_of_le hi hrn⟩
      · rfl
  rw [Nat.card_congr ((Equiv.subtypeEquivRight hb).trans
    (Equiv.subtypePiEquivPi (p := fun j y => b j * y = 0))), Nat.card_pi]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrn
  rw [Fin.prod_univ_add, mul_comm, Nat.add_sub_cancel_left]
  congr 1
  · have : ∀ k : Fin d, Nat.card {y : ZMod N // b (Fin.natAdd r k) * y = 0} = N := by
      intro k
      have h0 : b (Fin.natAdd r k) = 0 := by simp [b]
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun y => by rw [h0, zero_mul])), Nat.card_zmod]
    simp only [← Nat.card_eq_fintype_card, this, Finset.prod_const, Finset.card_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · refine Finset.prod_congr rfl fun k _ => ?_
    have h0 : b (Fin.castAdd d k) = (a k : ZMod N) := by simp [b]
    rw [h0, card_mul_zero]

/-- m7, part (b). -/
theorem count_opening :
    Fintype.card {x : Fin 3 → ZMod 1 // A0.map (Int.castRingHom (ZMod 1)) *ᵥ x = 0} = 1 ∧
    Fintype.card {x : Fin 3 → ZMod 2 // A0.map (Int.castRingHom (ZMod 2)) *ᵥ x = 0} = 4 ∧
    Fintype.card {x : Fin 3 → ZMod 3 // A0.map (Int.castRingHom (ZMod 3)) *ᵥ x = 0} = 3 ∧
    Fintype.card {x : Fin 3 → ZMod 4 // A0.map (Int.castRingHom (ZMod 4)) *ᵥ x = 0} = 16 ∧
    Fintype.card {x : Fin 3 → ZMod 5 // A0.map (Int.castRingHom (ZMod 5)) *ᵥ x = 0} = 5 ∧
    Fintype.card {x : Fin 3 → ZMod 6 // A0.map (Int.castRingHom (ZMod 6)) *ᵥ x = 0} = 12 ∧
    Fintype.card {x : Fin 3 → ZMod 7 // A0.map (Int.castRingHom (ZMod 7)) *ᵥ x = 0} = 7 ∧
    Fintype.card {x : Fin 3 → ZMod 8 // A0.map (Int.castRingHom (ZMod 8)) *ᵥ x = 0} = 32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- m7, part (a). -/
theorem count_modulo {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (P : Matrix (Fin m) (Fin m) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (a : Fin r → ℤ) (hrm : r ≤ m) (hrn : r ≤ n)
    (hD : P * A * Q = diagOf m n a) (N : ℕ) (hN : 1 ≤ N) :
    (Nat.card {x : Fin n → ZMod N // A.map (Int.castRingHom (ZMod N)) *ᵥ x = 0}
      = N ^ (n - r) * ∏ k, Int.gcd N (a k)) ∧
    (Fintype.card {x : Fin 3 → ZMod 1 // A0.map (Int.castRingHom (ZMod 1)) *ᵥ x = 0} = 1 ∧
    Fintype.card {x : Fin 3 → ZMod 2 // A0.map (Int.castRingHom (ZMod 2)) *ᵥ x = 0} = 4 ∧
    Fintype.card {x : Fin 3 → ZMod 3 // A0.map (Int.castRingHom (ZMod 3)) *ᵥ x = 0} = 3 ∧
    Fintype.card {x : Fin 3 → ZMod 4 // A0.map (Int.castRingHom (ZMod 4)) *ᵥ x = 0} = 16 ∧
    Fintype.card {x : Fin 3 → ZMod 5 // A0.map (Int.castRingHom (ZMod 5)) *ᵥ x = 0} = 5 ∧
    Fintype.card {x : Fin 3 → ZMod 6 // A0.map (Int.castRingHom (ZMod 6)) *ᵥ x = 0} = 12 ∧
    Fintype.card {x : Fin 3 → ZMod 7 // A0.map (Int.castRingHom (ZMod 7)) *ᵥ x = 0} = 7 ∧
    Fintype.card {x : Fin 3 → ZMod 8 // A0.map (Int.castRingHom (ZMod 8)) *ᵥ x = 0} = 32) :=
  ⟨count_modulo_general A P Q hP hQ a hrm hrn hD N hN, count_opening⟩

/-! ## The smallest deciding modulus -/

/-- A solution modulo `N` leads to a whole one for every right side with a solution in fractions. -/
def Decides {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (N : ℕ) : Prop :=
  ∀ b : Fin m → ℤ,
    (∃ y : Fin n → ℚ, A.map (Int.castRingHom ℚ) *ᵥ y = fun i => (b i : ℚ)) →
    (∃ x : Fin n → ℤ, ∀ i, (N : ℤ) ∣ (A *ᵥ x) i - b i) → ∃ x : Fin n → ℤ, A *ᵥ x = b

/-- A right side `b` with `c` in place `r` of `P b`, where `c` is not a multiple of `a_r`. -/
lemma bad_column {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (P : Matrix (Fin m) (Fin m) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (a : Fin r → ℤ) (hrm : r ≤ m) (hrn : r ≤ n)
    (hD : P * A * Q = diagOf m n a) (hr : 0 < r) (har : a ⟨r - 1, by omega⟩ ≠ 0) (c : ℤ)
    (hc : ¬ a ⟨r - 1, by omega⟩ ∣ c) (N : ℕ)
    (hmod : ∃ t : ℤ, (N : ℤ) ∣ a ⟨r - 1, by omega⟩ * t - c) :
    ∃ b : Fin m → ℤ,
      (∃ y : Fin n → ℚ, A.map (Int.castRingHom ℚ) *ᵥ y = fun i => (b i : ℚ)) ∧
      (∃ x : Fin n → ℤ, ∀ i, (N : ℤ) ∣ (A *ᵥ x) i - b i) ∧ ¬ ∃ x : Fin n → ℤ, A *ᵥ x = b := by
  have him : r - 1 < m := by omega
  have hin : r - 1 < n := by omega
  set i₀ : Fin m := ⟨r - 1, him⟩ with hi₀
  set j₀ : Fin n := ⟨r - 1, hin⟩ with hj₀
  set α := a ⟨r - 1, by omega⟩ with hα
  set b := P⁻¹ *ᵥ (Pi.single i₀ c) with hb
  have hDsingle : ∀ t : ℤ, diagOf m n a *ᵥ (Pi.single j₀ t) = Pi.single i₀ (α * t) := by
    intro t
    funext i
    rw [diagOf_mulVec a hrn]
    by_cases hi : i = i₀
    · subst hi
      rw [dif_pos (show (i₀ : ℕ) < r by simp [hi₀]; omega), Pi.single_eq_same]
      exact (Pi.single_eq_same (M := fun _ : Fin m => ℤ) i₀ (α * t)).symm
    · rw [Pi.single_eq_of_ne hi]
      split_ifs with h
      · rw [Pi.single_eq_of_ne, mul_zero]
        intro e
        apply hi
        apply Fin.ext
        simpa [hi₀, hj₀] using congrArg Fin.val e
      · rfl
  have hPb : P *ᵥ b = Pi.single i₀ c := by
    rw [hb, mulVec_mulVec, mul_nonsing_inv P hP, one_mulVec]
  have hA : A = P⁻¹ * diagOf m n a * Q⁻¹ := by
    rw [← hD]
    simp only [Matrix.mul_assoc, mul_nonsing_inv Q hQ, Matrix.mul_one]
    rw [← Matrix.mul_assoc, nonsing_inv_mul P hP, Matrix.one_mul]
  have hAQ : ∀ t : ℤ, A *ᵥ (Q *ᵥ Pi.single j₀ t) = P⁻¹ *ᵥ Pi.single i₀ (α * t) := by
    intro t
    rw [← hDsingle, mulVec_mulVec, mulVec_mulVec, hA]
    simp only [Matrix.mul_assoc, nonsing_inv_mul Q hQ, Matrix.mul_one]
  refine ⟨b, ?_, ?_, ?_⟩
  · set f := Int.castRingHom ℚ with hf
    refine ⟨fun j => ((Q *ᵥ Pi.single j₀ c) j : ℚ) / α, ?_⟩
    have hαq : (α : ℚ) ≠ 0 := by exact_mod_cast har
    have h1 : A *ᵥ (Q *ᵥ Pi.single j₀ c) = α • b := by
      rw [hAQ, hb, ← mulVec_smul]
      congr 1
      rw [← Pi.single_smul, smul_eq_mul]
    funext i
    have h2 := congrArg (fun t : ℤ => (t : ℚ)) (congrFun h1 i)
    have h3 : (A.map f *ᵥ fun j => ((Q *ᵥ Pi.single j₀ c) j : ℚ) / α) i
        = (((A *ᵥ (Q *ᵥ Pi.single j₀ c)) i : ℤ) : ℚ) / α := by
      simp only [mulVec, dotProduct, map_apply, hf, eq_intCast, Int.cast_sum, Int.cast_mul,
        Finset.sum_div, mul_div_assoc]
    rw [h3, h2, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    field_simp
  · obtain ⟨t, ht⟩ := hmod
    refine ⟨Q *ᵥ Pi.single j₀ t, fun i => ?_⟩
    have h1 : A *ᵥ (Q *ᵥ Pi.single j₀ t) - b = P⁻¹ *ᵥ Pi.single i₀ (α * t - c) := by
      rw [hAQ, hb, ← mulVec_sub, ← Pi.single_sub]
    rw [← Pi.sub_apply, h1, mulVec_single]
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    exact dvd_mul_of_dvd_right ht _
  · rintro ⟨x, hx⟩
    apply hc
    have h1 : diagOf m n a *ᵥ (Q⁻¹ *ᵥ x) = Pi.single i₀ c := by
      rw [← hPb, ← hx, ← hD, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (P * A),
        mul_nonsing_inv Q hQ, Matrix.mul_one]
    have h2 := congrFun h1 i₀
    rw [diagOf_mulVec a hrn, dif_pos (show (i₀ : ℕ) < r by simp [hi₀]; omega),
      Pi.single_eq_same] at h2
    exact ⟨_, h2.symm⟩

/-- m8. -/
theorem no_smaller_modulus {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (_hA : A ≠ 0)
    (P : Matrix (Fin m) (Fin m) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (a : Fin r → ℤ) (hrm : r ≤ m) (hrn : r ≤ n)
    (hD : P * A * Q = diagOf m n a) (hr : 0 < r) (har : 1 < a ⟨r - 1, by omega⟩)
    (d : ℕ) (hd : (d : ℤ) ∣ a ⟨r - 1, by omega⟩) (hd1 : 1 ≤ d)
    (hdlt : (d : ℤ) < a ⟨r - 1, by omega⟩) :
    ∃ b : Fin m → ℤ,
      (∃ y : Fin n → ℚ, A.map (Int.castRingHom ℚ) *ᵥ y = fun i => (b i : ℚ)) ∧
      (∃ x : Fin n → ℤ, ∀ i, (d : ℤ) ∣ (A *ᵥ x) i - b i) ∧ ¬ ∃ x : Fin n → ℤ, A *ᵥ x = b := by
  refine bad_column A P Q hP hQ a hrm hrn hD hr (by omega) d (fun h => ?_) d ⟨0, by simp⟩
  have := Int.le_of_dvd (by omega) h
  omega

lemma smallest_modulus {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (P : Matrix (Fin m) (Fin m) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (a : Fin r → ℤ) (hrm : r ≤ m) (hrn : r ≤ n)
    (ha : ∀ k, a k ≠ 0) (hchain : ∀ k l, k ≤ l → a k ∣ a l) (hD : P * A * Q = diagOf m n a)
    (hr : 0 < r) :
    IsLeast {N : ℕ | 1 ≤ N ∧ Decides A N} (a ⟨r - 1, by omega⟩).natAbs := by
  set α := a ⟨r - 1, by omega⟩ with hα
  have hα0 : α ≠ 0 := ha _
  refine ⟨⟨Int.natAbs_pos.mpr hα0, fun b hfrac ⟨x, hx⟩ => ?_⟩, ?_⟩
  · obtain ⟨y, hy⟩ := hfrac
    exact last_entry_solves A b P Q hP hQ a hrm hrn ha hchain hD y
      (by rw [algebraMap_int_eq]; exact hy) hr x (fun i => Int.natAbs_dvd.mp (hx i))
  · rintro N ⟨hN, hdec⟩
    by_contra hlt
    push Not at hlt
    have hnd : ¬ α ∣ (Int.gcd α N : ℤ) := by
      intro h
      have h1 : α ∣ (N : ℤ) := h.trans (Int.gcd_dvd_right _ _)
      have h2 := Int.natAbs_dvd_natAbs.mpr h1
      rw [Int.natAbs_natCast] at h2
      have := Nat.le_of_dvd (by omega) h2
      omega
    have hmod : ∃ t : ℤ, (N : ℤ) ∣ α * t - (Int.gcd α N : ℤ) := by
      refine ⟨Int.gcdA α N, -Int.gcdB α N, ?_⟩
      rw [Int.gcd_eq_gcd_ab α N]; ring
    obtain ⟨b, h1, h2, h3⟩ := bad_column A P Q hP hQ a hrm hrn hD hr hα0 _ hnd N hmod
    exact h3 (hdec b h1 h2)

/-! ## Drills: find the certificate -/

/-- The row `u` is a certificate for `A x = b`. -/
def Certificate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (u : Fin m → ℚ) : Prop :=
  (∀ j, ∃ t : ℤ, (u ᵥ* A.map (Int.castRingHom ℚ)) j = t) ∧
    ¬ ∃ t : ℤ, u ⬝ᵥ (fun i => (b i : ℚ)) = t

lemma not_int_of (q : ℚ) (h : q.den ≠ 1) : ¬ ∃ t : ℤ, q = t := by
  rintro ⟨t, rfl⟩
  exact h (Rat.den_intCast t)

/-- dev.mod.grid.solve.a-hidden-half/which-rows-prove-it. -/
theorem which_rows :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![3, 6; 1, 4];
    let b : Fin 2 → ℤ := ![4, 2];
    (Certificate A b ![1/3, 0] ∧ ¬ Certificate A b ![1/2, 1/2] ∧ ¬ Certificate A b ![0, 1/4] ∧
      Certificate A b ![1/6, 1/2]) ∧
    (![1/3, 0] ᵥ* A.map (Int.castRingHom ℚ) = ![1, 2] ∧
      (![1/3, 0] : Fin 2 → ℚ) ⬝ᵥ (fun i => (b i : ℚ)) = 4/3) ∧
    (![1/2, 1/2] ᵥ* A.map (Int.castRingHom ℚ) = ![2, 5] ∧
      (![1/2, 1/2] : Fin 2 → ℚ) ⬝ᵥ (fun i => (b i : ℚ)) = 3) ∧
    (![0, 1/4] ᵥ* A.map (Int.castRingHom ℚ) = ![1/4, 1] ∧
      (![0, 1/4] : Fin 2 → ℚ) ⬝ᵥ (fun i => (b i : ℚ)) = 1/2) ∧
    (![1/6, 1/2] ᵥ* A.map (Int.castRingHom ℚ) = ![1, 3] ∧
      (![1/6, 1/2] : Fin 2 → ℚ) ⬝ᵥ (fun i => (b i : ℚ)) = 5/3) := by
  intro A b
  have key : ∀ u v : ℚ, ![u, v] ᵥ* A.map (Int.castRingHom ℚ) = ![3 * u + v, 6 * u + 4 * v] ∧
      (![u, v] : Fin 2 → ℚ) ⬝ᵥ (fun i => (b i : ℚ)) = 4 * u + 2 * v := by
    intro u v
    constructor
    · funext j
      fin_cases j <;> simp [A, vecMul, dotProduct, Fin.sum_univ_two] <;> ring
    · simp [b, dotProduct, Fin.sum_univ_two]; ring
  have e1 : ![1/3, 0] ᵥ* A.map (Int.castRingHom ℚ) = ![1, 2] ∧
      (![1/3, 0] : Fin 2 → ℚ) ⬝ᵥ (fun i => (b i : ℚ)) = 4/3 := by
    rw [(key _ _).1, (key _ _).2]; norm_num
  have e2 : ![1/2, 1/2] ᵥ* A.map (Int.castRingHom ℚ) = ![2, 5] ∧
      (![1/2, 1/2] : Fin 2 → ℚ) ⬝ᵥ (fun i => (b i : ℚ)) = 3 := by
    rw [(key _ _).1, (key _ _).2]; norm_num
  have e3 : ![0, 1/4] ᵥ* A.map (Int.castRingHom ℚ) = ![1/4, 1] ∧
      (![0, 1/4] : Fin 2 → ℚ) ⬝ᵥ (fun i => (b i : ℚ)) = 1/2 := by
    rw [(key _ _).1, (key _ _).2]; norm_num
  have e4 : ![1/6, 1/2] ᵥ* A.map (Int.castRingHom ℚ) = ![1, 3] ∧
      (![1/6, 1/2] : Fin 2 → ℚ) ⬝ᵥ (fun i => (b i : ℚ)) = 5/3 := by
    rw [(key _ _).1, (key _ _).2]; norm_num
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩⟩, e1, e2, e3, e4⟩
  · rw [e1.1]; intro j; fin_cases j
    exacts [⟨1, by simp⟩, ⟨2, by simp⟩]
  · rw [e1.2]; exact not_int_of _ (by norm_num)
  · rintro ⟨-, h⟩
    exact h ⟨3, by rw [e2.2]; norm_num⟩
  · rintro ⟨h, -⟩
    obtain ⟨t, ht⟩ := h 0
    rw [e3.1] at ht
    exact not_int_of (1/4) (by norm_num) ⟨t, by simpa using ht⟩
  · rw [e4.1]; intro j; fin_cases j
    exacts [⟨1, by simp⟩, ⟨3, by simp⟩]
  · rw [e4.2]; exact not_int_of _ (by norm_num)

/-- dev.mod.grid.solve.a-hidden-half/from-the-elimination. -/
theorem from_elimination :
    (∃ (P : Matrix (Fin 2) (Fin 2) ℤ) (Q : Matrix (Fin 3) (Fin 3) ℤ),
      IsUnit P.det ∧ IsUnit Q.det ∧ P 1 = ![3, -1] ∧ P * A0 * Q = diagOf 2 3 ![1, 4]) ∧
    (![3, -1] ᵥ* A0 = ![3 - 3, 6 - 2, 9 - 1]) ∧ (![3, -1] ᵥ* A0 = ![0, 4, 8]) ∧
    (![3, -1] : Fin 2 → ℤ) ⬝ᵥ ![1, 1] = 2 ∧
    (![3/4, -1/4] ᵥ* A0.map (Int.castRingHom ℚ) = ![0, 1, 2]) ∧
    (![3/4, -1/4] : Fin 2 → ℚ) ⬝ᵥ (fun i => ((![1, 1] : Fin 2 → ℤ) i : ℚ)) = 1/2 ∧
    Certificate A0 ![1, 1] ![3/4, -1/4] := by
  have h1 : ![3/4, -1/4] ᵥ* A0.map (Int.castRingHom ℚ) = ![0, 1, 2] := by
    funext j
    fin_cases j <;> simp [A0, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have h2 : (![3/4, -1/4] : Fin 2 → ℚ) ⬝ᵥ (fun i => ((![1, 1] : Fin 2 → ℤ) i : ℚ)) = 1/2 := by
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  refine ⟨⟨!![1, 0; 3, -1], !![1, -2, 1; 0, 1, -2; 0, 0, 1], ?_, ?_, ?_, ?_⟩,
    by decide, by decide, by decide, h1, h2, ?_, ?_⟩
  · rw [det_fin_two]; simp
  · rw [det_fin_three]; simp
  · rfl
  · decide
  · rw [h1]; intro j; fin_cases j
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩]
  · rw [h2]; exact not_int_of _ (by norm_num)

lemma linear_solvable {ι : Type*} [Fintype ι] (a : ι → ℤ) (c : ℤ) :
    (∃ x : ι → ℤ, ∑ i, a i * x i = c) ↔ Finset.univ.gcd a ∣ c := by
  constructor
  · rintro ⟨x, rfl⟩
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (Finset.gcd_dvd (Finset.mem_univ i)) _
  · rintro ⟨k, rfl⟩
    obtain ⟨f, hf⟩ := Finset.gcd_eq_sum_mul Finset.univ a
    refine ⟨fun i => f i * k, ?_⟩
    rw [hf, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- dev.mod.grid.solve.a-hidden-half/how-many-right-sides. -/
theorem how_many_right_sides :
    (∀ (k : ℕ) (a : Fin k → ℤ) (c : ℤ),
      (∃ x : Fin k → ℤ, ∑ i, a i * x i = c) ↔ Finset.univ.gcd a ∣ c) ∧
    (Finset.univ.gcd (![6, 15] : Fin 2 → ℤ) = 3 ∧ Finset.univ.gcd (![6, 10, 14] : Fin 3 → ℤ) = 2 ∧
      Finset.univ.gcd (![12, 18] : Fin 2 → ℤ) = 6) ∧
    (∃ s : Finset ℤ, (∀ c, c ∈ s ↔ 1 ≤ c ∧ c ≤ 60 ∧ ∃ x y : ℤ, 6 * x + 15 * y = c) ∧
      s.card = 20) ∧
    (∃ s : Finset ℤ, (∀ c, c ∈ s ↔ 1 ≤ c ∧ c ≤ 60 ∧ ∃ x y z : ℤ, 6 * x + 10 * y + 14 * z = c) ∧
      s.card = 30) ∧
    (∃ s : Finset ℤ, (∀ c, c ∈ s ↔ 1 ≤ c ∧ c ≤ 60 ∧ ∃ x y : ℤ, 12 * x + 18 * y = c) ∧
      s.card = 10) := by
  refine ⟨fun k a c => linear_solvable a c, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · refine ⟨(Finset.Icc 1 60).filter (fun c => 3 ∣ c), fun c => ?_, by decide⟩
    have : (∃ x y : ℤ, 6 * x + 15 * y = c) ↔ 3 ∣ c :=
      ⟨fun ⟨x, y, h⟩ => by omega, fun ⟨k, h⟩ => ⟨-2 * k, k, by omega⟩⟩
    rw [Finset.mem_filter, Finset.mem_Icc, this, and_assoc]
  · refine ⟨(Finset.Icc 1 60).filter (fun c => 2 ∣ c), fun c => ?_, by decide⟩
    have : (∃ x y z : ℤ, 6 * x + 10 * y + 14 * z = c) ↔ 2 ∣ c :=
      ⟨fun ⟨x, y, z, h⟩ => by omega, fun ⟨k, h⟩ => ⟨2 * k, -k, 0, by omega⟩⟩
    rw [Finset.mem_filter, Finset.mem_Icc, this, and_assoc]
  · refine ⟨(Finset.Icc 1 60).filter (fun c => 6 ∣ c), fun c => ?_, by decide⟩
    have : (∃ x y : ℤ, 12 * x + 18 * y = c) ↔ 6 ∣ c :=
      ⟨fun ⟨x, y, h⟩ => by omega, fun ⟨k, h⟩ => ⟨-k, k, by omega⟩⟩
    rw [Finset.mem_filter, Finset.mem_Icc, this, and_assoc]

/-! ## Drills: ask the right modulus -/

lemma one_equation (a b : ℤ) (N : ℕ) :
    (∃ x : ZMod N, (a : ZMod N) * x = b) ↔ (Int.gcd a N : ℤ) ∣ b := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
    rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub] at hx
    have h1 : (Int.gcd a N : ℤ) ∣ b - a * y := (Int.gcd_dvd_right _ _).trans hx
    have h2 : (Int.gcd a N : ℤ) ∣ a * y := dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _
    simpa using dvd_add h1 h2
  · rintro ⟨k, hk⟩
    refine ⟨((Int.gcdA a N * k : ℤ) : ZMod N), ?_⟩
    rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨Int.gcdB a N * k, ?_⟩
    rw [hk, Int.gcd_eq_gcd_ab a N]; ring

/-- dev.mod.grid.solve.a-hidden-half/one-equation-modulo. -/
theorem one_equation_modulo :
    (∀ N : ℕ, (∃ x : ZMod N, 12 * x = 18) ↔ (Int.gcd 12 N : ℤ) ∣ 18) ∧
    ((¬ ∃ x : ZMod 4, 12 * x = 18) ∧ (∃ x : ZMod 5, 12 * x = 18) ∧ (∃ x : ZMod 6, 12 * x = 18) ∧
      (¬ ∃ x : ZMod 8, 12 * x = 18) ∧ (∃ x : ZMod 9, 12 * x = 18)) ∧
    (Int.gcd 12 4 = 4 ∧ Int.gcd 12 5 = 1 ∧ Int.gcd 12 6 = 6 ∧ Int.gcd 12 8 = 4 ∧
      Int.gcd 12 9 = 3) := by
  refine ⟨fun N => ?_, ⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩
  simpa using one_equation 12 18 N

/-- dev.mod.grid.solve.a-hidden-half/the-deciding-modulus. -/
theorem deciding_modulus :
    (∀ (m n r : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (P : Matrix (Fin m) (Fin m) ℤ)
      (Q : Matrix (Fin n) (Fin n) ℤ) (a : Fin r → ℤ) (hr : 0 < r), IsUnit P.det → IsUnit Q.det →
      r ≤ m → r ≤ n → (∀ k, a k ≠ 0) → (∀ k l, k ≤ l → a k ∣ a l) → P * A * Q = diagOf m n a →
      IsLeast {N : ℕ | 1 ≤ N ∧ Decides A N} (a ⟨r - 1, by omega⟩).natAbs) ∧
    IsLeast {N : ℕ | 1 ≤ N ∧ Decides (!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℤ) N} 6 ∧
    IsLeast {N : ℕ | 1 ≤ N ∧ Decides A0 N} 4 ∧
    IsLeast {N : ℕ | 1 ≤ N ∧ Decides (!![6, 10] : Matrix (Fin 1) (Fin 2) ℤ) N} 2 ∧
    (∃ P Q : Matrix (Fin 2) (Fin 2) ℤ, IsUnit P.det ∧ IsUnit Q.det ∧
      P * !![2, 0; 0, 3] * Q = diagOf 2 2 ![1, 6]) ∧
    (∃ (P : Matrix (Fin 2) (Fin 2) ℤ) (Q : Matrix (Fin 3) (Fin 3) ℤ), IsUnit P.det ∧
      IsUnit Q.det ∧ P * A0 * Q = diagOf 2 3 ![1, 4]) ∧
    (∃ (P : Matrix (Fin 1) (Fin 1) ℤ) (Q : Matrix (Fin 2) (Fin 2) ℤ), IsUnit P.det ∧
      IsUnit Q.det ∧ P * (!![6, 10] : Matrix (Fin 1) (Fin 2) ℤ) * Q = diagOf 1 2 ![2]) := by
  refine ⟨fun m n r A P Q a hr hP hQ hrm hrn ha hc hD =>
    smallest_modulus A P Q hP hQ a hrm hrn ha hc hD hr, ?_, ?_, ?_,
    ⟨!![-1, 1; -3, 2], !![1, -3; 1, -2], by rw [det_fin_two]; simp, by rw [det_fin_two]; simp,
      by decide⟩,
    ⟨!![1, 0; 3, -1], !![1, -2, 1; 0, 1, -2; 0, 0, 1], by rw [det_fin_two]; simp,
      by rw [det_fin_three]; simp, by decide⟩,
    ⟨1, !![2, -5; -1, 3], by simp, by rw [det_fin_two]; simp, by decide⟩⟩
  · have hc : ∀ k l : Fin 2, k ≤ l → (![1, 6] : Fin 2 → ℤ) k ∣ ![1, 6] l := by decide
    exact smallest_modulus (!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℤ) !![-1, 1; -3, 2]
      !![1, -3; 1, -2] (by rw [det_fin_two]; simp) (by rw [det_fin_two]; simp) ![1, 6]
      le_rfl le_rfl (by decide) hc (by decide) two_pos
  · have hc : ∀ k l : Fin 2, k ≤ l → (![1, 4] : Fin 2 → ℤ) k ∣ ![1, 4] l := by decide
    exact smallest_modulus A0 !![1, 0; 3, -1] !![1, -2, 1; 0, 1, -2; 0, 0, 1]
      (by rw [det_fin_two]; simp) (by rw [det_fin_three]; simp) ![1, 4]
      le_rfl (by omega) (by decide) hc (by decide) two_pos
  · have hc : ∀ k l : Fin 1, k ≤ l → (![2] : Fin 1 → ℤ) k ∣ ![2] l := by decide
    exact smallest_modulus (!![6, 10] : Matrix (Fin 1) (Fin 2) ℤ) 1 !![2, -5; -1, 3]
      (by simp) (by rw [det_fin_two]; simp) ![2]
      le_rfl (by omega) (by decide) hc (by decide) one_pos

/-- `A x ≡ b` has a solution modulo `N`. -/
def SolvableMod {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (N : ℕ) : Prop :=
  ∃ x : Fin n → ℤ, ∀ i, (N : ℤ) ∣ (A *ᵥ x) i - b i

lemma solvable_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (M N : ℕ)
    (h : Nat.Coprime M N) (hM : SolvableMod A b M) (hN : SolvableMod A b N) :
    SolvableMod A b (M * N) := by
  obtain ⟨x, hx⟩ := hM
  obtain ⟨y, hy⟩ := hN
  have hco : IsCoprime (M : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  obtain ⟨s, t, hst⟩ := hco
  refine ⟨(t * N) • x + (s * M) • y, fun i => ?_⟩
  have e : (A *ᵥ ((t * N) • x + (s * M) • y)) i - b i
      = (t * N) * ((A *ᵥ x) i - b i) + (s * M) * ((A *ᵥ y) i - b i) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (b i) * hst
  rw [e, Nat.cast_mul]
  refine dvd_add ?_ ?_
  · obtain ⟨k, hk⟩ := hx i
    exact ⟨t * k, by rw [hk]; ring⟩
  · obtain ⟨k, hk⟩ := hy i
    exact ⟨s * k, by rw [hk]; ring⟩

/-- dev.mod.grid.solve.a-hidden-half/from-two-and-three. -/
theorem from_two_and_three :
    Nat.gcd 2 3 = 1 ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      SolvableMod A b 2 → SolvableMod A b 3 → SolvableMod A b 6) ∧
    6 ∣ 12 ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      SolvableMod A b 12 → SolvableMod A b 6) ∧
    (let A : Matrix (Fin 1) (Fin 1) ℤ := !![12];
     let b : Fin 1 → ℤ := ![6];
     SolvableMod A b 2 ∧ SolvableMod A b 3 ∧ SolvableMod A b 6 ∧
       (∃ y : Fin 1 → ℚ, A.map (Int.castRingHom ℚ) *ᵥ y = fun i => (b i : ℚ)) ∧
       (∃ P Q : Matrix (Fin 1) (Fin 1) ℤ, IsUnit P.det ∧ IsUnit Q.det ∧
          P * A * Q = diagOf 1 1 ![12]) ∧
       ¬ SolvableMod A b 12 ∧ ¬ ∃ x : Fin 1 → ℤ, A *ᵥ x = b) ∧
    (∀ (m n r : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (P : Matrix (Fin m) (Fin m) ℤ)
      (Q : Matrix (Fin n) (Fin n) ℤ) (a : Fin r → ℤ) (hr : 0 < r), IsUnit P.det → IsUnit Q.det →
      r ≤ m → r ≤ n → (∀ k, a k ≠ 0) → (∀ k l, k ≤ l → a k ∣ a l) → P * A * Q = diagOf m n a →
      (∃ y : Fin n → ℚ, A.map (Int.castRingHom ℚ) *ᵥ y = fun i => (b i : ℚ)) →
      SolvableMod A b (a ⟨r - 1, by omega⟩).natAbs → ∃ x : Fin n → ℤ, A *ᵥ x = b) := by
  refine ⟨by decide, fun m n A b h2 h3 => solvable_mul A b 2 3 (by decide) h2 h3, by decide,
    ?_, ?_, ?_⟩
  · rintro m n A b ⟨x, hx⟩
    exact ⟨x, fun i => (show ((6 : ℕ) : ℤ) ∣ ((12 : ℕ) : ℤ) by decide).trans (hx i)⟩
  · intro A b
    have hAx : ∀ (x : Fin 1 → ℤ) (i : Fin 1), (A *ᵥ x) i - b i = 12 * x 0 - 6 := by
      intro x i
      fin_cases i
      simp [A, b, mulVec, dotProduct]
    have h2 : SolvableMod A b 2 := ⟨0, fun i => by rw [hAx]; simp⟩
    have h3 : SolvableMod A b 3 := ⟨0, fun i => by rw [hAx]; simp⟩
    have hno : ¬ SolvableMod A b 12 := by
      rintro ⟨x, hx⟩
      have := hx 0
      rw [hAx] at this
      omega
    refine ⟨h2, h3, solvable_mul A b 2 3 (by decide) h2 h3, ⟨fun _ => 1/2, ?_⟩,
      ⟨1, 1, by simp, by simp, ?_⟩, hno, ?_⟩
    · funext i
      fin_cases i
      simp [A, b, mulVec, dotProduct]
      norm_num
    · decide
    · rintro ⟨x, hx⟩
      exact hno ⟨x, fun i => by rw [hx]; simp⟩
  · intro m n r A b P Q a hr hP hQ hrm hrn ha hc hD hfrac hmod
    exact (smallest_modulus A P Q hP hQ a hrm hrn ha hc hD hr).1.2 b hfrac hmod

end Arche.Lessons.Claims.PidB2
