import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Onto

open Function Metric Polynomial

/-- An infinite sequence in compact space has arbitrarily close terms. -/
theorem close_pair {E : Type*} [MetricSpace E] [CompactSpace E]
    (x : ℕ → E) {ε : ℝ} (hε : 0 < ε) :
    ∃ i j : ℕ, i < j ∧ dist (x i) (x j) < ε := by
  obtain ⟨_, φ, hφ, h⟩ := CompactSpace.tendsto_subseq x
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h.cauchySeq ε hε
  exact ⟨_, _, hφ (Nat.lt_succ_self N), hN N le_rfl (N+1) (Nat.le_succ N)⟩

theorem compact_onto {E : Type*} [MetricSpace E] [CompactSpace E]
    (f : E → E) (h : Isometry f) : Surjective f := by
  have hd (n : ℕ) (a b : E) : dist (f^[n] a) (f^[n] b) = dist a b := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', h.dist_eq, ih]
  intro y
  change y ∈ Set.range f
  rw [← (isCompact_range h.continuous).isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨i,j,hij,hclose⟩ := close_pair (fun n => f^[n] y) hε
  obtain ⟨k, hk⟩ : ∃ k, j = i + (k+1) := by
    exact ⟨j-i-1, by omega⟩
  change dist (f^[i] y) (f^[j] y) < ε at hclose
  rw [hk, iterate_add_apply, hd, iterate_succ_apply'] at hclose
  exact ⟨_, ⟨f^[k] y, rfl⟩, hclose⟩

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev QPlane := Fin 2 → ℚ
abbrev Hundred := ↥(Set.Icc (1 : ℕ) 100)

theorem common :
    (∀ f : Hundred → Hundred, Injective f → Surjective f) ∧
    (∀ f : QPlane →ₗ[ℚ] QPlane, Injective f → Surjective f) ∧
    (∃ f : ℤ →+ ℤ, (∀ n, f n = 2*n) ∧ Injective f ∧ (1 : ℤ) ∉ Set.range f) ∧
    (¬ ∃ u : ℕ → Hundred, Injective u) ∧
    (∀ v : Fin 3 → QPlane, ¬ LinearIndependent ℚ v) := by
  refine ⟨fun _ h => Finite.surjective_of_injective h,
    fun _ h => LinearMap.surjective_of_injective h, ?_, ?_, ?_⟩
  · let d : ℤ →+ ℤ := { toFun := fun n => 2*n, map_zero' := by simp,
                         map_add' := fun _ _ => mul_add _ _ _ }
    refine ⟨d, fun _ => rfl, ?_, ?_⟩
    · intro x y h
      change 2*x = 2*y at h
      omega
    · rintro ⟨x,h⟩
      change 2*x = 1 at h
      omega
  · rintro ⟨u, hu⟩
    have := Finite.of_injective u hu
    exact _root_.not_finite ℕ
  · intro v hv
    have h := hv.fintype_card_le_finrank
    simp [QPlane] at h

/-- The three shared options, multiplication by X, and all closed planar discs. -/
theorem must_be_onto :
    (∀ f : Hundred → Hundred, Injective f → Surjective f) ∧
    (∀ f : QPlane →ₗ[ℚ] QPlane, Injective f → Surjective f) ∧
    (∃ f : ℤ →+ ℤ, (∀ n, f n = 2*n) ∧ Injective f ∧ (1 : ℤ) ∉ Set.range f) ∧
    (∃ f : ℚ[X] →ₗ[ℚ] ℚ[X], (∀ p, f p = X*p) ∧ Injective f ∧ (1 : ℚ[X]) ∉ Set.range f) ∧
    (∀ (z : Plane) (r : ℝ) (f : closedBall z r → closedBall z r),
      Isometry f → Surjective f) := by
  obtain ⟨a,b,c,_⟩ := common
  refine ⟨a,b,c,⟨LinearMap.mulLeft ℚ X, fun _ => rfl, ?_, ?_⟩,
    fun _ _ => compact_onto⟩
  · exact mul_right_injective₀ X_ne_zero
  · rintro ⟨p, hp⟩
    change X * p = (1 : ℚ[X]) at hp
    have h := congrArg (Polynomial.eval (0 : ℚ)) hp
    simp at h

/-- Prefixing zero on the full space of rational sequences. -/
theorem must_be_onto_plain :
    (∀ f : Hundred → Hundred, Injective f → Surjective f) ∧
    (∀ f : QPlane →ₗ[ℚ] QPlane, Injective f → Surjective f) ∧
    (∃ f : ℤ →+ ℤ, (∀ n, f n = 2*n) ∧ Injective f ∧ (1 : ℤ) ∉ Set.range f) ∧
    (∃ f : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ), (∀ x, f x 0 = 0) ∧
      (∀ x n, f x (n+1) = x n) ∧ Injective f ∧
      (fun n : ℕ => if n = 0 then (1 : ℚ) else 0) ∉ Set.range f) := by
  obtain ⟨a,b,c,_⟩ := common
  let S : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) := {
    toFun := fun x n => Nat.casesOn n 0 x
    map_add' := by intro x y; funext n; cases n <;> simp
    map_smul' := by intro k x; funext n; cases n <;> simp }
  refine ⟨a,b,c,S,fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro x y h
    exact funext fun n => congrFun h (n+1)
  · rintro ⟨x,h⟩
    have z := congrFun h 0
    change (0 : ℚ) = 1 at z
    exact zero_ne_one z

end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Onto
