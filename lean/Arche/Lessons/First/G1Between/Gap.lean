import Arche.Lessons.First.G1Between.Separation

set_option autoImplicit false

/-!
Two closed convex sets without a common point need not lie strictly on the two sides of a line: the
half-plane `y ≤ 0` and the set `x > 0, xy ≥ 1` in the plane.
-/

open Set Filter Topology

namespace Arche.Lessons.First.G1Between.Gap

open Arche.Lessons.First.G1Between.Separation (differences strict_standard affine_plane)

/-- The half-plane `y ≤ 0`. -/
def A : Set (Fin 2 → ℝ) := {p | p 1 ≤ 0}

/-- The points with `x > 0` and `xy ≥ 1`. -/
def B : Set (Fin 2 → ℝ) := {p | 0 < p 0 ∧ 1 ≤ p 0 * p 1}

theorem B_pos {p : Fin 2 → ℝ} (h : p ∈ B) : 0 < p 1 :=
  pos_of_mul_pos_right (zero_lt_one.trans_le h.2) h.1.le

theorem A_closed : IsClosed A := isClosed_le (continuous_apply 1) continuous_const

theorem B_closed : IsClosed B := by
  have : B = {p | 0 ≤ p 0} ∩ {p | 1 ≤ p 0 * p 1} := by
    ext p
    refine ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨lt_of_le_of_ne h.1 fun h0 => ?_, h.2⟩⟩
    have h2 : 1 ≤ p 0 * p 1 := h.2
    rw [← h0, zero_mul] at h2
    linarith
  rw [this]
  exact (isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le continuous_const ((continuous_apply 0).mul (continuous_apply 1)))

theorem A_convex : Convex ℝ A := by
  intro p hp q hq s t hs ht _
  have h1 : p 1 ≤ 0 := hp
  have h2 : q 1 ≤ 0 := hq
  change s * p 1 + t * q 1 ≤ 0
  nlinarith

theorem B_convex : Convex ℝ B := by
  intro p hp q hq s t hs ht hst
  have hp1 := B_pos hp
  have hq1 := B_pos hq
  obtain ⟨hp0, hp⟩ := hp
  obtain ⟨hq0, hq⟩ := hq
  have pos : 0 < s * p 0 + t * q 0 := by
    rcases hs.eq_or_lt with rfl | hs
    · obtain rfl : t = 1 := by linarith
      simpa using hq0
    · exact add_pos_of_pos_of_nonneg (mul_pos hs hp0) (mul_nonneg ht hq0.le)
  have cross : 2 ≤ p 0 * q 1 + q 0 * p 1 := by
    have h1 : 1 ≤ (p 0 * q 1) * (q 0 * p 1) := by
      calc (1 : ℝ) ≤ (p 0 * p 1) * (q 0 * q 1) := one_le_mul_of_one_le_of_one_le hp hq
        _ = _ := by ring
    have h2 : 0 < p 0 * q 1 := mul_pos hp0 hq1
    have h3 : 0 < q 0 * p 1 := mul_pos hq0 hp1
    nlinarith [sq_nonneg (p 0 * q 1 - q 0 * p 1)]
  refine ⟨pos, ?_⟩
  change 1 ≤ (s * p 0 + t * q 0) * (s * p 1 + t * q 1)
  calc (1 : ℝ) = s ^ 2 * 1 + s * t * 2 + t ^ 2 * 1 := by
        linear_combination (-(s + t) - 1) * hst
    _ ≤ s ^ 2 * (p 0 * p 1) + s * t * (p 0 * q 1 + q 0 * p 1) + t ^ 2 * (q 0 * q 1) := by
        gcongr
    _ = _ := by ring

theorem no_common : A ∩ B = ∅ :=
  eq_empty_of_forall_notMem fun _ h => absurd (B_pos h.2) (not_lt.2 h.1)

/-- The points `(x, 0)` of `A` and `(x, 1/x)` of `B`. -/
theorem curve_mem {x : ℝ} (hx : 0 < x) : ![x, 1 / x] ∈ B :=
  ⟨by simpa using hx, by simp [hx.ne']⟩

/-- No function `ax + by + c` is negative on `A` and positive on `B`. -/
theorem no_strict (a b c : ℝ) (hA : ∀ p ∈ A, a * p 0 + b * p 1 + c < 0)
    (hB : ∀ p ∈ B, 0 < a * p 0 + b * p 1 + c) : False := by
  -- on the line `y = 0`
  have h : ∀ x : ℝ, a * x + c < 0 := fun x => by simpa using hA ![x, 0] (by simp [A])
  have hc : c < 0 := by simpa using h 0
  have ha : a = 0 := by
    by_contra ha
    have := h (-c / a)
    rw [mul_div_cancel₀ _ ha] at this
    linarith
  subst ha
  -- on the curve `y = 1/x`
  have h' : ∀ x : ℝ, 0 < x → 0 < b / x + c := fun x hx => by
    simpa [div_eq_mul_inv] using hB _ (curve_mem hx)
  have hx : 0 < |b| / -c + 1 := by
    have := div_nonneg (abs_nonneg b) (neg_pos.2 hc).le
    linarith
  have h1 := h' _ hx
  have h2 : b / (|b| / -c + 1) < -c := by
    rw [div_lt_iff₀ hx, mul_add, mul_div_cancel₀ _ (neg_pos.2 hc).ne']
    linarith [le_abs_self b]
  linarith

/-- There are points of `A` and `B` at any small distance. -/
theorem close {ε : ℝ} (hε : 0 < ε) : ∃ x : ℝ, 0 < x ∧ ![x, 0] ∈ A ∧ ![x, 1 / x] ∈ B ∧
    dist ![x, 0] ![x, 1 / x] < ε := by
  have hx : 0 < 2 / ε := by positivity
  refine ⟨2 / ε, hx, by simp [A], curve_mem hx, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  fin_cases i
  · simpa using hε
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_div_div,
      Real.dist_eq, zero_sub, abs_neg]
    rw [abs_of_pos (by positivity)]
    linarith

/-- The set of the differences `b - a` does not contain `0`, but points as close to `0` as one likes.
So it is not closed. -/
theorem differences_open_at_zero : (0 : Fin 2 → ℝ) ∉ differences A B ∧
    (∀ ε > 0, ∃ m ∈ differences A B, ‖m‖ < ε) ∧ ¬ IsClosed (differences A B) := by
  have h0 : (0 : Fin 2 → ℝ) ∉ differences A B := by
    rintro ⟨a, ha, b, hb, h⟩
    obtain rfl : b = a := sub_eq_zero.1 h.symm
    exact eq_empty_iff_forall_notMem.1 no_common b ⟨ha, hb⟩
  have hs : ∀ ε > 0, ∃ m ∈ differences A B, ‖m‖ < ε := fun ε hε => by
    obtain ⟨x, -, ha, hb, h⟩ := close hε
    exact ⟨_, ⟨_, ha, _, hb, rfl⟩, by rwa [← dist_eq_norm, dist_comm]⟩
  refine ⟨h0, hs, fun hc => h0 ?_⟩
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m, hm, h⟩ := hs ε hε
  exact ⟨m, hm, by simpa using h⟩

/-- What is true: if one of the two sets is bounded, there is a strict separation, by part (b) of
geo.between.separation. If it is `A`, exchange the sets and take `-f`. -/
theorem bounded_case {n : ℕ} {C D : Set (Fin n → ℝ)} (hC : IsClosed C) (hD : IsClosed D)
    (cC : Convex ℝ C) (cD : Convex ℝ D) (nC : C.Nonempty) (nD : D.Nonempty) (d : C ∩ D = ∅)
    (hb : Bornology.IsBounded C ∨ Bornology.IsBounded D) :
    ∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ, (∃ R S, f R ≠ f S) ∧ (∀ R ∈ C, f R < 0) ∧ ∀ R ∈ D, 0 < f R := by
  rcases hb with hb | hb
  · obtain ⟨f, ⟨R, S, hf⟩, h1, h2⟩ := strict_standard cD cC nD nC (by rwa [inter_comm]) hD
      (Metric.isCompact_of_isClosed_isBounded hC hb)
    exact ⟨-f, ⟨R, S, by simpa using hf⟩, fun R hR => by simpa using h2 R hR,
      fun R hR => by simpa using h1 R hR⟩
  · exact strict_standard cC cD nC nD d hC (Metric.isCompact_of_isClosed_isBounded hD hb)

/-- geo.between.false-gap.witness. The claim is false: `A` and `B` are closed, convex, not empty and
have no common point, and no affine function is negative on `A` and positive on `B`. There are points
of `A` and `B` at any small distance, and the set of the differences is not closed. The line `y = 0`
separates `A` and `B`, and it lies in `A`. If one of two such sets in `ℝⁿ` is bounded, some hyperplane
`f = 0` has them strictly on its two sides, and so meets neither. -/
theorem false_gap :
    (¬ ∀ (n : ℕ) (C D : Set (Fin n → ℝ)), IsClosed C → IsClosed D → Convex ℝ C → Convex ℝ D →
      C.Nonempty → D.Nonempty → C ∩ D = ∅ →
      ∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ, (∀ R ∈ C, f R < 0) ∧ ∀ R ∈ D, 0 < f R) ∧
    (IsClosed A ∧ IsClosed B ∧ Convex ℝ A ∧ Convex ℝ B ∧ A.Nonempty ∧ B.Nonempty ∧ A ∩ B = ∅ ∧
      ¬ ∃ f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ, (∀ R ∈ A, f R < 0) ∧ ∀ R ∈ B, 0 < f R) ∧
    ((∀ ε > 0, ∃ x : ℝ, 0 < x ∧ ![x, 0] ∈ A ∧ ![x, 1 / x] ∈ B ∧ dist ![x, 0] ![x, 1 / x] < ε) ∧
      (0 : Fin 2 → ℝ) ∉ differences A B ∧ (∀ ε > 0, ∃ m ∈ differences A B, ‖m‖ < ε) ∧
      ¬ IsClosed (differences A B)) ∧
    ((∀ p ∈ A, p 1 ≤ 0) ∧ (∀ p ∈ B, 0 ≤ p 1) ∧ {p : Fin 2 → ℝ | p 1 = 0} ⊆ A) ∧
    ∀ (n : ℕ) (C D : Set (Fin n → ℝ)), IsClosed C → IsClosed D → Convex ℝ C → Convex ℝ D →
      C.Nonempty → D.Nonempty → C ∩ D = ∅ → (Bornology.IsBounded C ∨ Bornology.IsBounded D) →
      ∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ, (∃ R S, f R ≠ f S) ∧ (∀ R ∈ C, f R < 0) ∧ ∀ R ∈ D, 0 < f R := by
  have nA : A.Nonempty := ⟨0, by simp [A]⟩
  have nB : B.Nonempty := ⟨_, curve_mem one_pos⟩
  have no : ¬ ∃ f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ, (∀ R ∈ A, f R < 0) ∧ ∀ R ∈ B, 0 < f R := by
    rintro ⟨f, hA, hB⟩
    obtain ⟨a, b, c, h⟩ := affine_plane f
    exact no_strict a b c (fun p hp => h p ▸ hA p hp) fun p hp => h p ▸ hB p hp
  exact ⟨fun h => no (h 2 A B A_closed B_closed A_convex B_convex nA nB no_common),
    ⟨A_closed, B_closed, A_convex, B_convex, nA, nB, no_common, no⟩,
    ⟨fun ε => close, differences_open_at_zero⟩,
    ⟨fun p hp => hp, fun p hp => (B_pos hp).le, fun p hp => le_of_eq hp⟩,
    fun n C D h1 h2 h3 h4 h5 h6 h7 h8 => bounded_case h1 h2 h3 h4 h5 h6 h7 h8⟩

end Arche.Lessons.First.G1Between.Gap
