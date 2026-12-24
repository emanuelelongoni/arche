import Arche.Lessons.CliffordAlgebras.SharedB
import Arche.Lessons.CliffordAlgebras.Modules
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Nat.Factorization.Basic

namespace Arche.Lessons.CliffordAlgebras.Hurwitz

open Defs SharedB CliffordAlgebra Matrix

noncomputable section

/-- Real `n × n` matrices with the square `-1` that anticommute in pairs. -/
def Roots {k n : ℕ} (J : Fin k → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, J i * J i = -1) ∧ ∀ i l, i ≠ l → J i * J l = -(J l * J i)

/-! ### Step 1: from the product to matrices -/

theorem step1 {k n : ℕ} {f : E (k + 1) →ₗ[ℝ] E n →ₗ[ℝ] E n} (hf : Respects f) :
    ∃ J : Fin k → Matrix (Fin n) (Fin n) ℝ, Roots J := by
  let last : E (k + 1) := EuclideanSpace.single (Fin.last k) 1
  obtain ⟨g, hg, one⟩ := normalise hf last (by simp [last])
  let v (i : Fin k) : E (k + 1) := EuclideanSpace.single i.castSucc 1
  let A (i : Fin k) : E n →ₗ[ℝ] E n := g (v i)
  -- the equation with the index `r`: the maps are skew
  have skew (i : Fin k) (y y' : E n) : inner ℝ (A i y) y' = -inner ℝ y (A i y') := by
    have h := polar_both hg (v i) last y y'
    rw [one, one, single_inner (Fin.castSucc_lt_last i).ne] at h
    rw [real_inner_comm y] at h
    linarith
  -- the equations for two indices
  have two (i l : Fin k) (y y' : E n) : inner ℝ (A i y) (A l y') + inner ℝ (A i y') (A l y) =
      2 * inner ℝ (v i) (v l) * inner ℝ y y' := polar_both hg _ _ _ _
  have sq (i : Fin k) (y : E n) : A i (A i y) = -y := by
    refine ext_inner_right ℝ fun y' => ?_
    have h := two i i y y'
    rw [real_inner_comm, show inner ℝ (v i) (v i) = 1 by simp [v],
      real_inner_comm (A i y)] at h
    rw [skew, inner_neg_left]
    linarith [real_inner_comm (A i y) (A i y')]
  have anti (i l : Fin k) (h : i ≠ l) (y : E n) : A i (A l y) = -A l (A i y) := by
    refine ext_inner_right ℝ fun y' => ?_
    have t := two i l y y'
    rw [single_inner (fun e => h (Fin.castSucc_injective _ e))] at t
    rw [skew i, inner_neg_left, skew l (A i y)]
    rw [real_inner_comm (A l y)] at t
    linarith
  refine ⟨fun i => toEuclideanLin.symm (A i), fun i => ?_, fun i l h => ?_⟩
  · apply toEuclideanLin.injective
    refine LinearMap.ext fun y => ?_
    rw [toLpLin_mul_same]
    simp [sq]
  · apply toEuclideanLin.injective
    refine LinearMap.ext fun y => ?_
    rw [toLpLin_mul_same, map_neg, toLpLin_mul_same]
    simp [anti i l h]

/-! ### Step 2: from matrices to the product -/

open scoped Classical in
/-- The average over the signed basis elements gives a positive definite matrix `S`, the form
`⟨y, z⟩'`, that all `J_i` preserve. -/
lemma average {k n : ℕ} {J : Fin k → Matrix (Fin n) (Fin n) ℝ} (hJ : Roots J) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef ∧ ∀ i, (J i)ᵀ * S * J i = S := by
  -- the action of the Clifford algebra
  obtain ⟨φ, hφ⟩ := Universal.exists_lift_basis (stdBasis k) (ortho k) J
    (fun i => by rw [hJ.1, stdBasis_apply]; simp) hJ.2
  let G := (signed_finite k).toFinset
  have mem (x : C k) : x ∈ G ↔ x ∈ signed k := Set.Finite.mem_toFinset _
  refine ⟨∑ g ∈ G, (φ g)ᵀ * φ g, ?_, fun i => ?_⟩
  · rw [← Finset.add_sum_erase G _ ((mem 1).2 (one_signed k)), map_one, transpose_one, one_mul]
    refine PosDef.one.add_posSemidef (posSemidef_sum _ fun g _ => ?_)
    simpa using posSemidef_conjTranspose_mul_self (φ g)
  · -- multiplication by `e_i` from the right permutes the group
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_nbij' (fun g => g * e i) (fun g => -(g * e i)) ?_ ?_ ?_ ?_ ?_
    · intro g hg; exact (mem _).2 (mul_signed ((mem g).1 hg) (e_signed i))
    · intro g hg; exact (mem _).2 (neg_signed (mul_signed ((mem g).1 hg) (e_signed i)))
    · intro g _; simp [mul_assoc, e_sq]
    · intro g _; simp [mul_assoc, e_sq]
    · intro g _
      have : φ (e i) = J i := by rw [← e_eq, hφ]
      rw [map_mul, this, transpose_mul]; simp only [Matrix.mul_assoc]

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- In an orthonormal basis for the new inner product the matrices are orthogonal. -/
lemma orthogonal {k n : ℕ} {J : Fin k → Matrix (Fin n) (Fin n) ℝ} (hJ : Roots J) :
    ∃ J' : Fin k → Matrix (Fin n) (Fin n) ℝ, Roots J' ∧ ∀ i, (J' i)ᵀ = -J' i := by
  obtain ⟨S, pos, inv⟩ := average hJ
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp pos.posSemidef.nonneg
  have hP' : S = Pᵀ * P := by simpa [star_eq_conjTranspose] using hP
  have uP : IsUnit P := by
    have := pos.isUnit
    rw [hP'] at this
    rw [isUnit_iff_isUnit_det] at this ⊢
    rw [det_mul] at this; exact isUnit_of_mul_isUnit_right this
  have dP := (isUnit_iff_isUnit_det P).1 uP
  have l1 : P⁻¹ * P = 1 := nonsing_inv_mul _ dP
  have l2 : P * P⁻¹ = 1 := mul_nonsing_inv _ dP
  have cong (X Y : Matrix (Fin n) (Fin n) ℝ) : (P * X * P⁻¹) * (P * Y * P⁻¹) = P * (X * Y) * P⁻¹ := by
    calc _ = P * X * (P⁻¹ * P) * Y * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [l1]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  have sq (i : Fin k) : (P * J i * P⁻¹) * (P * J i * P⁻¹) = -1 := by
    rw [cong, hJ.1]; simp [l2]
  refine ⟨fun i => P * J i * P⁻¹, ⟨sq, fun i l h => ?_⟩, fun i => ?_⟩
  · simp only [cong, hJ.2 i l h, Matrix.mul_neg, Matrix.neg_mul]
  · -- `J'ᵀ J' = 1`, so `J'ᵀ = J'⁻¹ = -J'`
    have o : (P * J i * P⁻¹)ᵀ * (P * J i * P⁻¹) = 1 := by
      have i1 := inv i
      rw [hP'] at i1
      have t1 : P⁻¹ᵀ * Pᵀ = 1 := by rw [← transpose_mul, l2, transpose_one]
      calc _ = P⁻¹ᵀ * ((J i)ᵀ * (Pᵀ * P) * J i) * P⁻¹ := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = (P⁻¹ᵀ * Pᵀ) * (P * P⁻¹) := by rw [i1]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [t1, l2, Matrix.one_mul]
    calc (P * J i * P⁻¹)ᵀ = (P * J i * P⁻¹)ᵀ * -((P * J i * P⁻¹) * (P * J i * P⁻¹)) := by
          rw [sq, neg_neg, Matrix.mul_one]
      _ = -(((P * J i * P⁻¹)ᵀ * (P * J i * P⁻¹)) * (P * J i * P⁻¹)) := by
          rw [Matrix.mul_neg, ← Matrix.mul_assoc]
      _ = _ := by rw [o, Matrix.one_mul]

theorem step2 {k n : ℕ} {J₀ : Fin k → Matrix (Fin n) (Fin n) ℝ} (hJ₀ : Roots J₀) :
    ∃ f : E (k + 1) →ₗ[ℝ] E n →ₗ[ℝ] E n, Respects f := by
  obtain ⟨J, hJ, skew⟩ := orthogonal hJ₀
  let B (x : E (k + 1)) : Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin k, x i.castSucc • J i
  let A : E (k + 1) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun x => x (Fin.last k) • (1 : Matrix (Fin n) (Fin n) ℝ) + B x
      map_add' := fun x y => by
        simp only [B, PiLp.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun c x => by
        simp only [B, PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_add,
          RingHom.id_apply] }
  have hA (x) : A x = x (Fin.last k) • (1 : Matrix (Fin n) (Fin n) ℝ) + B x := rfl
  have trB (x) : (B x)ᵀ = -B x := by
    simp only [B, transpose_sum, transpose_smul, skew, smul_neg, Finset.sum_neg_distrib]
  have sqB (x) : B x * B x = -(∑ i : Fin k, x i.castSucc * x i.castSucc) • 1 := by
    have h := Universal.sum_sq J (fun _ => (-1 : ℝ)) (fun i => by rw [hJ.1]; simp) hJ.2
      fun i => x i.castSucc
    rw [show B x * B x = _ from h, Algebra.algebraMap_eq_smul_one]
    simp
  have gram (x) : (A x)ᵀ * A x = (‖x‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    calc (A x)ᵀ * A x = (x (Fin.last k) • 1 - B x) * (x (Fin.last k) • 1 + B x) := by
          rw [hA, transpose_add, transpose_smul, transpose_one, trB, sub_eq_add_neg]
      _ = (x (Fin.last k) * x (Fin.last k)) • 1 - B x * B x := by
          simp only [sub_mul, mul_add, smul_mul_smul_comm, Matrix.one_mul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.mul_one]
          abel
      _ = _ := by
          rw [sqB, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
          simp only [Real.norm_eq_abs, sq_abs, ← sq]
          module
  refine ⟨(toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).toLinearMap ∘ₗ A, fun x y => ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  exact norm_of_gram (gram x) y

/-! ### Step 3: counting -/

/-- The exponent of `d_n = 2 ^ δ(n)`. -/
def expo (n : ℕ) : ℕ := 4 * (n / 8) + ![0, 1, 2, 2, 3, 3, 3, 3] ⟨n % 8, Nat.mod_lt _ (by norm_num)⟩

lemma expo_le (k a b : ℕ) (hb : b ≤ 3) : expo k ≤ 4 * a + b ↔ k + 1 ≤ 8 * a + 2 ^ b := by
  obtain ⟨s, hs⟩ : ∃ s, s = k % 8 := ⟨_, rfl⟩
  have h8 : s < 8 := hs ▸ Nat.mod_lt _ (by norm_num)
  have e : expo k = 4 * (k / 8) + ![0, 1, 2, 2, 3, 3, 3, 3] ⟨s, h8⟩ := by simp only [hs]; rfl
  have hk := Nat.div_add_mod k 8
  rw [← hs] at hk
  rw [e]
  interval_cases b <;> interval_cases s <;> simp <;> omega

/-- The number `ρ(n)` of Hurwitz and Radon. -/
def rho (n : ℕ) : ℕ := 8 * (n.factorization 2 / 4) + 2 ^ (n.factorization 2 % 4)

lemma rho_eq (a b c : ℕ) (hb : b ≤ 3) (hc : Odd c) : rho (2 ^ (4 * a + b) * c) = 8 * a + 2 ^ b := by
  have v : (2 ^ (4 * a + b) * c).factorization 2 = 4 * a + b := by
    rw [Nat.factorization_mul (by positivity) hc.pos.ne', add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd
        (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]), add_zero]
  rw [rho, v, show (4 * a + b) / 4 = a by omega, show (4 * a + b) % 4 = b by omega]

lemma decompose (n : ℕ) (hn : 1 ≤ n) : ∃ a b c, b ≤ 3 ∧ Odd c ∧ n = 2 ^ (4 * a + b) * c := by
  obtain ⟨m, c, hc, h⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  exact ⟨m / 4, m % 4, c, by omega, hc, by rw [Nat.div_add_mod]; exact h⟩

lemma rho_pos (n : ℕ) : 1 ≤ rho n := Nat.le_add_left_of_le Nat.one_le_two_pow

lemma rho_odd (n : ℕ) (h : Odd n) : rho n = 1 := by simpa using rho_eq 0 0 n (by norm_num) h

lemma rho_self (n : ℕ) (hn : 1 ≤ n) : n ≤ rho n ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  have v (a b : ℕ) (hb : b ≤ 3) : rho (2 ^ (4 * a + b)) = 8 * a + 2 ^ b := by
    simpa using rho_eq a b 1 hb odd_one
  constructor
  · intro h
    obtain ⟨a, b, c, hb, hc, rfl⟩ := decompose n hn
    rw [rho_eq a b c hb hc] at h
    have c1 := hc.pos
    have a0 : a = 0 := by
      by_contra ha
      have g : 8 * a + 2 ≤ 16 ^ a := by
        have : ∀ t, 8 * (t + 1) + 2 ≤ 16 ^ (t + 1) := by
          intro t; induction t with
          | zero => norm_num
          | succ t ih => rw [pow_succ]; omega
        obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
        exact this t
      rw [pow_add, pow_mul, show 2 ^ 4 = 16 by norm_num] at h
      have h1 : 16 ^ a * 2 ^ b ≤ 16 ^ a * 2 ^ b * c := Nat.le_mul_of_pos_right _ c1
      have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      nlinarith
    subst a0
    have c2 : c = 1 := by
      have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      simp only [Nat.mul_zero, Nat.zero_add] at h
      nlinarith
    subst c2
    interval_cases b <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact (v 0 0 (by norm_num)).ge
    · exact (v 0 1 (by norm_num)).ge
    · exact (v 0 2 (by norm_num)).ge
    · exact (v 0 3 (by norm_num)).ge

/-- `d_n = 2 ^ δ(n)` for the numbers of `ring.clifford.modules`. -/
lemma d_eq {d : ℕ → ℕ} (h0 : d 0 = 1) (h1 : d 1 = 2) (h2 : d 2 = 4) (h3 : d 3 = 4) (h4 : d 4 = 8)
    (h5 : d 5 = 8) (h6 : d 6 = 8) (h7 : d 7 = 8) (rec : ∀ n, d (n + 8) = 16 * d n) (n : ℕ) :
    d n = 2 ^ expo n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 8
    · interval_cases n <;> simp [expo, *]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
      have e : expo (m + 8) = 4 + expo m := by
        simp only [expo, Nat.add_mod_right]; omega
      rw [rec, ih m (by omega), e, pow_add]; norm_num

lemma count (a b c k : ℕ) (hb : b ≤ 3) (hc : Odd c) :
    2 ^ expo k ∣ 2 ^ (4 * a + b) * c ↔ k + 1 ≤ 8 * a + 2 ^ b := by
  rw [← expo_le k a b hb, (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hc)).dvd_mul_right,
    Nat.pow_dvd_pow_iff_le_right (by norm_num)]

/-- Steps 1 to 3 together. -/
theorem exists_iff {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (∃ f : E r →ₗ[ℝ] E n →ₗ[ℝ] E n, Respects f) ↔ r ≤ rho n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨a, b, c, hb, hc, h⟩ := decompose n hn
  have m : (∃ J : Fin k → Matrix (Fin n) (Fin n) ℝ, Roots J) ↔ Modules.d k ∣ n :=
    ((Modules.modules k n hn).out 3 1)
  have e : (∃ f : E (k + 1) →ₗ[ℝ] E n →ₗ[ℝ] E n, Respects f) ↔
      ∃ J : Fin k → Matrix (Fin n) (Fin n) ℝ, Roots J :=
    ⟨fun ⟨_, hf⟩ => step1 hf, fun ⟨_, hJ⟩ => step2 hJ⟩
  rw [e, m, d_eq (d := Modules.d) rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) k, h, rho_eq a b c hb hc]
  exact count a b c k hb hc

/-- ring.clifford.hurwitz.proof. Every `n ≥ 1` is `2 ^ (4a + b) c` with `b ≤ 3` and an odd `c`, and
for `r ≥ 1` there is a bilinear map `f : ℝʳ × ℝⁿ → ℝⁿ` with `|f(x, y)| = |x| |y|` if and only if
`r ≤ 8a + 2ᵇ`. This number is `ρ(n) = rho n`. The remarks of the statement follow: the value for
odd `n`, the six values, and the four `n` with `n ≤ ρ(n)`. -/
theorem hurwitz :
    (∀ n : ℕ, 1 ≤ n → ∃ a b c, b ≤ 3 ∧ Odd c ∧ n = 2 ^ (4 * a + b) * c) ∧
    (∀ a b c r : ℕ, b ≤ 3 → Odd c → 1 ≤ r →
      ((∃ f : E r →ₗ[ℝ] E (2 ^ (4 * a + b) * c) →ₗ[ℝ] E (2 ^ (4 * a + b) * c),
        ∀ x y, ‖f x y‖ = ‖x‖ * ‖y‖) ↔ r ≤ 8 * a + 2 ^ b)) ∧
    (∀ a b c : ℕ, b ≤ 3 → Odd c → rho (2 ^ (4 * a + b) * c) = 8 * a + 2 ^ b) ∧
    (∀ n, Odd n → rho n = 1) ∧
    (rho 1 = 1 ∧ rho 2 = 2 ∧ rho 4 = 4 ∧ rho 8 = 8 ∧ rho 16 = 9 ∧ rho 32 = 10) ∧
    (∀ n, 1 ≤ n → (n ≤ rho n ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)) := by
  refine ⟨decompose, fun a b c r hb hc hr => ?_, rho_eq, rho_odd, ?_, rho_self⟩
  · rw [← rho_eq a b c hb hc]
    exact exists_iff (Nat.mul_pos (by positivity) hc.pos) hr
  · exact ⟨rho_eq 0 0 1 (by norm_num) odd_one, rho_eq 0 1 1 (by norm_num) odd_one,
      rho_eq 0 2 1 (by norm_num) odd_one, rho_eq 0 3 1 (by norm_num) odd_one,
      rho_eq 1 0 1 (by norm_num) odd_one, rho_eq 1 1 1 (by norm_num) odd_one⟩

end
end Arche.Lessons.CliffordAlgebras.Hurwitz
