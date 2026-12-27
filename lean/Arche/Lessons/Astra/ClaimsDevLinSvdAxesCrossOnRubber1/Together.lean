import Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber1.Eigen

namespace Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber1.Together
open Matrix Polynomial
open Arche.Lessons.SingularValues.Gram
open scoped Matrix

private lemma rootsPair {K : Type*} [Field K] (a b : K) :
    ((X - C a) * (X - C b)).roots = {a,b} := by
  rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  rfl

/-- The triangular construction works with real entries viewed either in
the real field or in the complex field. -/
theorem construction (K : Type*) [RCLike K] (s t a b : ℝ)
    (sa : s ≥ a) (ab : a ≥ b) (bt : b ≥ t) (ht : t ≥ 0) (prod : a * b = s * t) :
    0 ≤ s ^ 2 + t ^ 2 - a ^ 2 - b ^ 2 ∧
    (∃ x : ℝ, x ^ 2 = s ^ 2 + t ^ 2 - a ^ 2 - b ^ 2) ∧
    ∀ x : ℝ, x ^ 2 = s ^ 2 + t ^ 2 - a ^ 2 - b ^ 2 →
      let A : Matrix (Fin 2) (Fin 2) K := !![↑a, ↑x; 0, ↑b]
      A.charpoly.roots = {(a : K), (b : K)} ∧
      (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖) = {s,t} := by
  have pos : 0 ≤ s ^ 2 + t ^ 2 - a ^ 2 - b ^ 2 := by
    have le : (a - b) ^ 2 ≤ (s - t) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  refine ⟨pos, ⟨_, Real.sq_sqrt pos⟩, ?_⟩
  intro x hx A
  have c : A.charpoly = (X - C (a : K)) * (X - C (b : K)) := by
    rw [charpoly_fin_two]
    simp [A, trace, Fin.sum_univ_two, det_fin_two]
    ring
  have tr : (Aᴴ * A).trace = ((s ^ 2 : ℝ) : K) + ((t ^ 2 : ℝ) : K) := by
    have e : a * a + (x * x + b * b) = s ^ 2 + t ^ 2 := by linarith
    simp [A, trace, Fin.sum_univ_two, Matrix.mul_apply, RCLike.star_def]
    simpa using congrArg (RCLike.ofReal (K := K)) e
  have dt : (Aᴴ * A).det = ((s ^ 2 : ℝ) : K) * ((t ^ 2 : ℝ) : K) := by
    have e : a * b * (a * b) = s ^ 2 * t ^ 2 := by rw [prod]; ring
    rw [det_mul, det_conjTranspose]
    simpa [A, det_fin_two, RCLike.star_def] using congrArg (RCLike.ofReal (K := K)) e
  have g : (Aᴴ * A).charpoly =
      (X - C ((s ^ 2 : ℝ) : K)) * (X - C ((t ^ 2 : ℝ) : K)) := by
    rw [charpoly_fin_two, tr, dt, map_add, map_mul]
    ring
  have hs : 0 ≤ s := by linarith
  rw [c, g, rootsPair, rootsPair]
  simp [Real.sqrt_sq hs, Real.sqrt_sq ht]

private lemma lower {x y s t : ℝ} (p : x * y = s * t) (h : y ≤ s)
    (hx : 0 ≤ x) (le : t ≤ s) : t ≤ x := by
  by_cases hs : 0 < s
  · apply le_of_mul_le_mul_right _ hs
    rw [mul_comm t, ← p]
    exact mul_le_mul_of_nonneg_left h hx
  · exact le.trans ((not_lt.mp hs).trans hx)

theorem necessity (A : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) (s t : ℝ)
    (eig : A.charpoly.roots = {a,b})
    (sv : (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖) = {s,t})
    (le : t ≤ s) :
    ‖a‖ * ‖b‖ = s * t ∧ (t ≤ ‖a‖ ∧ ‖a‖ ≤ s) ∧ (t ≤ ‖b‖ ∧ ‖b‖ ≤ s) := by
  obtain ⟨prod, det⟩ := products A
  have p : ‖a‖ * ‖b‖ = s * t := by
    rw [sv] at prod
    rw [eig] at det
    simpa using (prod.trans det).symm
  have bd : ∀ u ∈ (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖), u ≤ s := by
    rw [sv]
    simp [le]
  have ha := Eigen.upper A a (by simp [eig]) s bd
  have hb := Eigen.upper A b (by simp [eig]) s bd
  exact ⟨p, ⟨lower p hb (norm_nonneg _) le, ha⟩,
    lower ((mul_comm _ _).trans p) ha (norm_nonneg _) le, hb⟩

/-- Both pairs can be listed with algebraic multiplicities, even when
the matrix is singular or has repeated roots. -/
theorem listing (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (a b : ℂ) (s t : ℝ), A.charpoly.roots = {a,b} ∧
      (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖) = {s,t} ∧ 0 ≤ t ∧ t ≤ s := by
  have card (B : Matrix (Fin 2) (Fin 2) ℂ) : B.charpoly.roots.card = 2 := by
    rw [splits_iff_card_roots.mp (IsAlgClosed.splits B.charpoly), charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  obtain ⟨a,b,e⟩ := Multiset.card_eq_two.mp (card A)
  obtain ⟨p,q,g⟩ := Multiset.card_eq_two.mp (card (Aᴴ * A))
  rw [g]
  change ∃ (a b : ℂ) (s t : ℝ), A.charpoly.roots = {a,b} ∧
    ({Real.sqrt ‖p‖, Real.sqrt ‖q‖} : Multiset ℝ) = {s,t} ∧ 0 ≤ t ∧ t ≤ s
  rcases le_total (Real.sqrt ‖q‖) (Real.sqrt ‖p‖) with h | h
  · exact ⟨a,b,_,_,e,rfl,Real.sqrt_nonneg _,h⟩
  · exact ⟨a,b,_,_,e,Multiset.pair_comm _ _,Real.sqrt_nonneg _,h⟩

/-- Which numbers can occur together? Both directions. -/
theorem certificate :
    (∀ (A : Matrix (Fin 2) (Fin 2) ℂ),
      ∃ (a b : ℂ) (s t : ℝ), A.charpoly.roots = {a,b} ∧
        (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖) = {s,t} ∧ 0 ≤ t ∧ t ≤ s) ∧
    (∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) (s t : ℝ),
      A.charpoly.roots = {a,b} →
      (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖) = {s,t} →
      t ≤ s →
      ‖a‖ * ‖b‖ = s * t ∧ (t ≤ ‖a‖ ∧ ‖a‖ ≤ s) ∧ (t ≤ ‖b‖ ∧ ‖b‖ ≤ s)) ∧
    (∀ (K : Type*) [RCLike K] (s t a b : ℝ),
      s ≥ a → a ≥ b → b ≥ t → t ≥ 0 → a * b = s * t →
      0 ≤ s ^ 2 + t ^ 2 - a ^ 2 - b ^ 2 ∧
      (∃ x : ℝ, x ^ 2 = s ^ 2 + t ^ 2 - a ^ 2 - b ^ 2) ∧
      ∀ x : ℝ, x ^ 2 = s ^ 2 + t ^ 2 - a ^ 2 - b ^ 2 →
        let A : Matrix (Fin 2) (Fin 2) K := !![↑a, ↑x; 0, ↑b]
        A.charpoly.roots = {(a : K), (b : K)} ∧
        (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖) = {s,t}) :=
  ⟨listing, necessity, construction⟩

end Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber1.Together
