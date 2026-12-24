import Arche.Lessons.Polytopes.DehnCube
import Arche.Lessons.Polytopes.DehnTetrahedron

/-! The theorem of Dehn: Steps 1 and 2 of the proof, and the comparison in Step 4. Step 3 is in the
file DehnInvariant. -/

open Set Module Real
namespace Arche.Lessons.Polytopes.Dehn
open Shared TwoDescriptions Shared2 DehnAngle DehnInvariant

/-- The numbers `c_n` with `c_0 = c_1 = 1` and `c_{n+1} = 2 c_n - 9 c_{n-1}`. -/
def c : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * c (n + 1) - 9 * c n

/-- Step 1. `cos nθ = c_n / 3^n`. -/
lemma cos_multiple {θ : ℝ} (h : cos θ = 1 / 3) : ∀ n : ℕ, cos (n * θ) = c n / 3 ^ n
  | 0 => by simp [c]
  | 1 => by simp [c, h]
  | n + 2 => by
    have e : cos ((n + 2 : ℕ) * θ) = 2 * cos θ * cos ((n + 1 : ℕ) * θ) - cos (n * θ) := by
      have a := cos_add ((n + 1 : ℕ) * θ) θ
      have b := cos_sub ((n + 1 : ℕ) * θ) θ
      rw [show ((n + 1 : ℕ) : ℝ) * θ + θ = (n + 2 : ℕ) * θ by push_cast; ring] at a
      rw [show ((n + 1 : ℕ) : ℝ) * θ - θ = n * θ by push_cast; ring] at b
      linarith
    rw [e, h, cos_multiple h (n + 1), cos_multiple h n, c]
    push_cast
    field_simp
    ring

/-- Step 1. For `n ≥ 1` the number `c_n` is not divisible by `3`. -/
lemma not_dvd : ∀ n : ℕ, ¬ (3 : ℤ) ∣ c (n + 1)
  | 0 => by norm_num [c]
  | n + 1 => by
    have := not_dvd n
    rw [c]
    omega

/-- Step 1. No multiple of `θ` is a multiple of `π`. -/
lemma no_multiple {θ : ℝ} (h : cos θ = 1 / 3) (n : ℕ) (m : ℤ) : ((n + 1 : ℕ) : ℝ) * θ ≠ m * π := by
  intro e
  have sq : cos ((n + 1 : ℕ) * θ) ^ 2 = 1 := by
    rw [e, cos_sq', sin_int_mul_pi]
    norm_num
  rw [cos_multiple h, div_pow, div_eq_one_iff_eq (by positivity)] at sq
  have sq : c (n + 1) ^ 2 = (3 ^ (n + 1)) ^ 2 := by exact_mod_cast sq
  refine not_dvd n (Int.prime_three.dvd_of_dvd_pow (n := 2) ?_)
  rw [sq, ← pow_mul]
  exact dvd_pow_self 3 (by omega)

/-- Step 1. `θ / π` is irrational. -/
lemma irrational {θ : ℝ} (h : cos θ = 1 / 3) : Irrational (θ / π) := by
  rintro ⟨q, hq⟩
  obtain ⟨n, hn⟩ : ∃ n, q.den = n + 1 := ⟨q.den - 1, by have := q.den_pos; omega⟩
  refine no_multiple h n q.num ?_
  have hd : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Rat.cast_def, hn, div_eq_div_iff hd pi_ne_zero] at hq
  linarith

/-- Step 2. An additive function with rational values that is `0` at `π` and `1` at `θ`. By Step 1
these two numbers are linearly independent over the rational numbers. -/
lemma additive_function {θ : ℝ} (h : cos θ = 1 / 3) : ∃ f : ℝ →ₗ[ℚ] ℚ, f π = 0 ∧ f θ = 1 := by
  have li : LinearIndependent ℚ ![π, θ] := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    rw [Rat.smul_def, Rat.smul_def] at e
    have ht : t = 0 := by
      by_contra n
      have n' : (t : ℝ) ≠ 0 := by exact_mod_cast n
      refine irrational h ⟨-s / t, ?_⟩
      push_cast
      rw [div_eq_div_iff n' pi_ne_zero]
      linarith
    refine ⟨?_, ht⟩
    rw [ht, Rat.cast_zero, zero_mul, add_zero] at e
    exact_mod_cast (mul_eq_zero.mp e).resolve_right pi_ne_zero
  obtain ⟨f, hf⟩ := LinearMap.exists_extend ((Basis.span li).constr ℚ ![(0 : ℚ), 1])
  have val (i : Fin 2) : f (![π, θ] i) = ![(0 : ℚ), 1] i := by
    have := LinearMap.congr_fun hf (Basis.span li i)
    rwa [Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply, Basis.span_apply] at this
  exact ⟨f, val 0, val 1⟩

/-- Two sets are unions of polytopes `P_1, ..., P_k` and `Q_1, ..., Q_k` without common inner points,
such that `P_i` and `Q_i` are congruent for all `i`. A congruence is a bijection of `ℝ³` that keeps
all distances. The polytopes may lie in a plane. -/
def Equidecomposable (X Y : Set Space) : Prop :=
  ∃ (k : ℕ) (P Q : Fin k → Set Space),
    (∀ i, IsPolytope (P i)) ∧ (∀ i, IsPolytope (Q i)) ∧ X = ⋃ i, P i ∧ Y = ⋃ i, Q i ∧
    (∀ i j, i ≠ j → interior (P i) ∩ interior (P j) = ∅) ∧
    (∀ i j, i ≠ j → interior (Q i) ∩ interior (Q j) = ∅) ∧
    ∀ i, ∃ g : Space ≃ᵢ Space, Q i = g '' P i

/-- A cube of any size in any position. -/
def IsCube (X : Set Space) : Prop :=
  ∃ s > 0, ∃ g : Space ≃ᵢ Space, X = g '' {x | ∀ i, 0 ≤ x i ∧ x i ≤ s}

/-- A regular tetrahedron: the hull of four points with equal distances. -/
def IsRegularTetrahedron (Y : Set Space) : Prop :=
  ∃ s > 0, ∃ v : Fin 4 → Space, (∀ i j, i ≠ j → dist (v i) (v j) = s) ∧ Y = convexHull ℝ (range v)

/-- Step 4. Equidecomposable polytopes have the same `D`. -/
lemma same_value {X Y : Set Space} (hX : IsPolytope X) (hY : IsPolytope Y)
    (eq : Equidecomposable X Y) {f : ℝ →ₗ[ℚ] ℚ} (zero : f π = 0) : D f X = D f Y := by
  obtain ⟨k, P, Q, hP, hQ, eX, eY, dP, dQ, con⟩ := eq
  rw [additive hX hP eX dP zero, additive hY hQ eY dQ zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨g, e⟩ := con i
  have := hQ i
  rw [e] at this ⊢
  exact (congruent (hP i) g this zero).symm

lemma image_polytope {X : Set Space} (h : IsPolytope X) (g : Space ≃ᵢ Space) :
    IsPolytope (g '' X) := by
  obtain ⟨S, fin, rfl⟩ := h
  refine ⟨g '' S, fin.image g, ?_⟩
  exact AffineMap.image_convexHull g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap S

/-- geo.polytopes.dehn.proof. A cube and a regular tetrahedron, of any sizes and in any positions,
are never equidecomposable. -/
theorem dehn {X Y : Set Space} (hX : IsCube X) (hY : IsRegularTetrahedron Y) :
    ¬ Equidecomposable X Y := by
  obtain ⟨s, hs, g, rfl⟩ := hX
  obtain ⟨a, ha, v, sides, rfl⟩ := hY
  intro eq
  obtain ⟨f, zero, one⟩ := additive_function (cos_arccos (x := 1 / 3) (by norm_num) (by norm_num))
  have hC := DehnCube.cube_polytope s
  have hC' := image_polytope hC g
  have same := same_value hC' (polytope_range v) eq zero
  have left : D f (g '' DehnCube.cube s) = 0 :=
    (congruent hC g hC' zero).trans (DehnCube.cube_value hs zero)
  change D f (g '' DehnCube.cube s) = _ at same
  rw [left, DehnTetrahedron.tetrahedron_value ha sides one] at same
  linarith

end Arche.Lessons.Polytopes.Dehn
