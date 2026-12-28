import Arche.Lessons.ComplexAnalysis.Zeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Trigonometric

set_option autoImplicit false

/-!
Certificate for `ana.plane.false-zeros.witness`.

The different zeros are the values of an injective sequence. The sequence `z₁, z₂, …` is written
`z 0, z 1, …`, so `1 / n` becomes `1 / (n + 1)`.
-/

namespace Arche.Lessons.Next.CxPlane.FalseZeros

open Complex Filter Set
open scoped Topology

/-- `z 0, z 1, …` are different zeros of `f` in `U` that converge to `a`. -/
def Crowd (f : ℂ → ℂ) (U : Set ℂ) (z : ℕ → ℂ) (a : ℂ) : Prop :=
  Function.Injective z ∧ (∀ n, z n ∈ U) ∧ (∀ n, f (z n) = 0) ∧ Tendsto z atTop (𝓝 a)

/-- `ana.plane.false-zeros`, the refuted claim. -/
def Claim : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U → IsConnected U → DifferentiableOn ℂ f U →
    ∀ (z : ℕ → ℂ) (a : ℂ), Crowd f U z a → ∀ w ∈ U, f w = 0

/-- The function of the witness, on the plane without `0`. -/
noncomputable def f (z : ℂ) : ℂ := sin (Real.pi / z)

/-- The domain of the witness. -/
def U : Set ℂ := {0}ᶜ

theorem isOpen_U : IsOpen U := isOpen_compl_singleton

theorem isConnected_U : IsConnected U :=
  isConnected_compl_singleton_of_one_lt_rank (by simp) 0

theorem holomorphic_f : DifferentiableOn ℂ f U := fun _ hz =>
  (((differentiableAt_const (Real.pi : ℂ)).div differentiableAt_id hz).csin).differentiableWithinAt

/-- The zeros `1 / (n + 1)` crowd at `0`. -/
theorem crowd_f : Crowd f U (fun n => 1 / ((n : ℂ) + 1)) 0 := by
  refine ⟨fun m n h => ?_, fun n => ?_, fun n => ?_, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  · simpa using h
  · exact one_div_ne_zero (Nat.cast_add_one_ne_zero n)
  · have e : (Real.pi : ℂ) / (1 / ((n : ℂ) + 1)) = ((n + 1 : ℕ) : ℂ) * Real.pi := by
      push_cast
      rw [div_div_eq_mul_div, div_one, mul_comm]
    rw [f, e, sin_nat_mul_pi]

theorem f_two : f 2 = 1 := by
  rw [f, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_sin,
    Real.sin_pi_div_two, ofReal_one]

/-- What is true: if the zeros crowd at a point of `U`, the function is `0`. An injective sequence
takes the value `a` at most once, so all its later terms are different from `a`. -/
theorem crowding {V : Set ℂ} {g : ℂ → ℂ} (o : IsOpen V) (c : IsConnected V)
    (hg : DifferentiableOn ℂ g V) {z : ℕ → ℂ} {a : ℂ} (h : Crowd g V z a) (ha : a ∈ V) :
    ∀ w ∈ V, g w = 0 := by
  obtain ⟨inj, mem, zero, lim⟩ := h
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, z (n + N) ≠ a := by
    by_cases e : ∃ k, z k = a
    · obtain ⟨k, hk⟩ := e
      refine ⟨k + 1, fun n hn => ?_⟩
      have := inj (hn.trans hk.symm)
      omega
    · exact ⟨0, fun n hn => e ⟨_, hn⟩⟩
  exact ComplexAnalysis.Zeros.identity o c ha hg (differentiableOn_const (0 : ℂ))
    (fun n => z (n + N)) (fun n => mem _) hN (lim.comp (tendsto_add_atTop_nat N))
    (fun n => zero _)

/-- No value at `0` makes the function holomorphic there. -/
theorem no_value (g : ℂ → ℂ) (hg : ∀ z, z ≠ 0 → g z = f z) : ¬DifferentiableAt ℂ g 0 := by
  intro h
  have d : DifferentiableOn ℂ g univ := by
    intro z _
    by_cases hz : z = 0
    · exact (hz ▸ h).differentiableWithinAt
    · refine DifferentiableAt.differentiableWithinAt ?_
      refine ((holomorphic_f z hz).differentiableAt (isOpen_U.mem_nhds hz)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_U.mem_nhds hz] with w hw using hg w hw
  obtain ⟨inj, mem, zero, lim⟩ := crowd_f
  have := crowding isOpen_univ isConnected_univ d
    ⟨inj, fun _ => mem_univ _, fun n => (hg _ (mem n)).trans (zero n), lim⟩ (mem_univ 0) 2
    (mem_univ 2)
  rw [hg 2 two_ne_zero, f_two] at this
  exact one_ne_zero this

/-- `ana.plane.false-zeros.witness`: `sin (π / z)` on the plane without `0` refutes the claim. -/
theorem falseZeros :
    IsOpen U ∧ IsConnected U ∧ DifferentiableOn ℂ f U ∧
    Crowd f U (fun n => 1 / ((n : ℂ) + 1)) 0 ∧ (0 : ℂ) ∉ U ∧ (2 : ℂ) ∈ U ∧ f 2 = 1 ∧
    -- no value at `0` helps
    (∀ g : ℂ → ℂ, (∀ z, z ≠ 0 → g z = f z) → ¬DifferentiableAt ℂ g 0) ∧
    -- what is true
    (∀ (V : Set ℂ) (g : ℂ → ℂ), IsOpen V → IsConnected V → DifferentiableOn ℂ g V →
      ∀ (z : ℕ → ℂ) (a : ℂ), Crowd g V z a → a ∈ V → ∀ w ∈ V, g w = 0) ∧
    -- the claim is false
    ¬Claim := by
  refine ⟨isOpen_U, isConnected_U, holomorphic_f, crowd_f, fun h => h rfl, two_ne_zero, f_two,
    no_value, fun V g o c hg z a h ha => crowding o c hg h ha, fun h => ?_⟩
  have := h U f isOpen_U isConnected_U holomorphic_f _ 0 crowd_f 2 two_ne_zero
  rw [f_two] at this
  exact one_ne_zero this

end Arche.Lessons.Next.CxPlane.FalseZeros
