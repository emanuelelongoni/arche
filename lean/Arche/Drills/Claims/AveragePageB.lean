import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Tactic

/-! Certificates for claims on the page of `geo.affine.average`: `least-squares`, `neighbours`, `words`,
`tetrahedron` and `stays`. -/

set_option autoImplicit false

namespace Arche.Drills.Claims.AveragePageB

open Finset

universe u v w x

section general

variable {K V X ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] [Fintype ι]

/-- The average of the points `P i` with the weights `l i`, as Mathlib defines it. It is used only for
weights with the sum `1`; `avg_eq` says that it is then the average of the page. -/
noncomputable abbrev avg (P : ι → X) (l : ι → K) : X := Finset.univ.affineCombination K P l

/-- The average seen from any point `O`: its shift from `O` is the combination of the shifts. -/
theorem avg_vsub (P : ι → X) (l : ι → K) (h : ∑ i, l i = 1) (O : X) :
    avg P l -ᵥ O = ∑ i, l i • (P i -ᵥ O) := by
  rw [avg, Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one l P h O,
    vadd_vsub, Finset.weightedVSubOfPoint_apply]

/-- For weights with the sum `1`, every origin `O` gives the average by the formula of the page. -/
theorem avg_eq (P : ι → X) (l : ι → K) (h : ∑ i, l i = 1) (O : X) :
    avg P l = (∑ i, l i • (P i -ᵥ O)) +ᵥ O := by
  rw [← avg_vsub P l h O, vsub_vadd]

/-- What a change of the origin does to the combination of the shifts. -/
theorem change_origin (P : ι → X) (l : ι → K) (O O' : X) :
    ∑ i, l i • (P i -ᵥ O) = ∑ i, l i • (P i -ᵥ O') + (∑ i, l i) • (O' -ᵥ O) := by
  rw [Finset.sum_smul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← smul_add, vsub_add_vsub_cancel]

/-- An affine map carries an average to the average of the images. -/
theorem map_avg (f : X →ᵃ[K] X) (P : ι → X) (l : ι → K) (h : ∑ i, l i = 1) :
    f (avg P l) = avg (fun i => f (P i)) l :=
  Finset.univ.map_affineCombination P l h f

/-- The average is the only point at which the weighted shifts to the points cancel. -/
theorem pulls (P : ι → X) (l : ι → K) (h : ∑ i, l i = 1) (S : X) :
    ∑ i, l i • (P i -ᵥ S) = 0 ↔ S = avg P l := by
  rw [← avg_vsub P l h S, vsub_eq_zero_iff_eq, eq_comm]

end general

/-- The midpoint of two points, seen from any point `O`. -/
theorem midpoint_vsub_origin {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]
    (A B O : X) : midpoint ℝ A B -ᵥ O = (1 / 2 : ℝ) • (A -ᵥ O) + (1 / 2 : ℝ) • (B -ᵥ O) := by
  rw [midpoint, AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right B A O,
    invOf_eq_inv]
  module

/-- `geo.affine.average#least-squares`: for real weights with the sum `1`, negative ones included, the
weighted sum of the squared distances to `Q` is the one for the average `S` plus `|Q - S|²`. So it is
least at `Q = S` and at no other point. -/
theorem least_squares {V X ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
    [NormedAddTorsor V X] [Fintype ι] (P : ι → X) (l : ι → ℝ) (h : ∑ i, l i = 1) :
    (∀ Q : X, ∑ i, l i * dist (P i) Q ^ 2 =
      ∑ i, l i * dist (P i) (avg P l) ^ 2 + dist Q (avg P l) ^ 2) ∧
    (∀ Q : X, (∀ Q' : X, ∑ i, l i * dist (P i) Q ^ 2 ≤ ∑ i, l i * dist (P i) Q' ^ 2) ↔
      Q = avg P l) := by
  have key : ∀ Q : X, ∑ i, l i * dist (P i) Q ^ 2 =
      ∑ i, l i * dist (P i) (avg P l) ^ 2 + dist Q (avg P l) ^ 2 := by
    intro Q
    set S := avg P l with hS
    have h0 : ∑ i, l i * inner ℝ (P i -ᵥ S) (S -ᵥ Q) = 0 := by
      have := congrArg (fun v => inner ℝ v (S -ᵥ Q)) ((pulls P l h S).2 hS)
      simpa [sum_inner, real_inner_smul_left] using this
    have h1 : ∀ i, l i * dist (P i) Q ^ 2 = l i * dist (P i) S ^ 2 +
        2 * (l i * inner ℝ (P i -ᵥ S) (S -ᵥ Q)) + l i * dist Q S ^ 2 := by
      intro i
      rw [dist_comm Q S, dist_eq_norm_vsub V (P i) Q, dist_eq_norm_vsub V (P i) S,
        dist_eq_norm_vsub V S Q, ← vsub_add_vsub_cancel (P i) S Q, norm_add_sq_real]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h0, h]
    ring
  refine ⟨key, fun Q => ⟨fun hQ => ?_, ?_⟩⟩
  · have h2 := hQ (avg P l)
    rw [key Q] at h2
    have h3 : dist Q (avg P l) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  · rintro rfl Q'
    rw [key Q']
    linarith [sq_nonneg (dist Q' (avg P l))]

/-- `geo.affine.average#neighbours`: the average is the only point where the pulls cancel; the last
entry of a combination of vectors `(x, y, 1)` is the sum of the numbers; the average speed; the average
over a finite group of affine maps is fixed; equal weights, and the field with two elements. -/
theorem neighbours :
    (∀ (K : Type u) (V : Type v) (X : Type w) [Field K] [AddCommGroup V] [Module K V]
      [AddTorsor V X] (n : ℕ) (P : Fin n → X) (l : Fin n → K), ∑ i, l i = 1 →
        ∀ S : X, ∑ i, l i • (P i -ᵥ S) = 0 ↔ S = avg P l) ∧
    (∀ (K : Type u) [Field K] (n : ℕ) (l x y : Fin n → K),
      (∑ i, l i • ![x i, y i, 1]) 2 = ∑ i, l i) ∧
    (∀ s t₁ t₂ : ℝ, 0 < s → t₁ = s / 2 / 60 → t₂ = s / 2 / 120 →
      s / (t₁ + t₂) = 80 ∧ t₁ / (t₁ + t₂) = 2 / 3 ∧ t₂ / (t₁ + t₂) = 1 / 3 ∧
        (80 : ℝ) = 2 / 3 * 60 + 1 / 3 * 120) ∧
    (∀ (K : Type u) (V : Type v) (X : Type w) (G : Type x) [Field K] [AddCommGroup V] [Module K V]
      [AddTorsor V X] [Group G] [Fintype G] [MulAction G X],
        (∀ g : G, ∃ f : X →ᵃ[K] X, ∀ x, f x = g • x) → (Fintype.card G : K) ≠ 0 →
        ∑ _g : G, (Fintype.card G : K)⁻¹ = 1 ∧
        ∀ (P : X) (h : G), h • avg (fun g : G => g • P) (fun _ => (Fintype.card G : K)⁻¹) =
          avg (fun g : G => g • P) (fun _ => (Fintype.card G : K)⁻¹)) ∧
    (∀ (K : Type u) [Field K] (n : ℕ) (a : K), ∑ _i : Fin n, a = 1 → (n : K) * a = 1) ∧
    (∀ (n : ℕ) (a : ZMod 2), ∑ _i : Fin n, a = 1 → Odd n) ∧
    (∀ n : ℕ, Odd n → ∑ _i : Fin n, (1 : ZMod 2) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K V X _ _ _ _ n P l h S
    exact pulls P l h S
  · intro K _ n l x y
    simp [Finset.sum_apply]
  · rintro s t₁ t₂ hs rfl rfl
    refine ⟨?_, ?_, ?_, by norm_num⟩ <;> field_simp <;> norm_num
  · intro K V X G _ _ _ _ _ _ _ hf hc
    have h1 : ∑ _g : G, (Fintype.card G : K)⁻¹ = 1 := by simp [hc]
    refine ⟨h1, fun P h => ?_⟩
    obtain ⟨f, hf⟩ := hf h
    rw [← hf, map_avg f _ _ h1, avg_eq _ _ h1 P, avg_eq _ _ h1 P]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => by simp [hf, mul_smul]
  · intro K _ n a h
    simpa using h
  · intro n a h
    by_contra hn
    have h0 : (n : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff_even).2 (Nat.not_odd_iff_even.1 hn)
    simp [h0] at h
  · intro n hn
    simpa using (ZMod.natCast_eq_one_iff_odd).2 hn

/-- `geo.affine.average#words`: in an affine space with more than one point, for any given points, the
combination of the shifts is the same vector from every origin exactly when the numbers have the sum
`0`, and the point reached from the origin is the same exactly when they have the sum `1`. -/
theorem words {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] [Nontrivial X]
    {n : ℕ} (P : Fin n → X) (l : Fin n → K) :
    ((∀ O O' : X, ∑ i, l i • (P i -ᵥ O) = ∑ i, l i • (P i -ᵥ O')) ↔ ∑ i, l i = 0) ∧
    ((∀ O O' : X, (∑ i, l i • (P i -ᵥ O)) +ᵥ O = (∑ i, l i • (P i -ᵥ O')) +ᵥ O') ↔
      ∑ i, l i = 1) := by
  obtain ⟨A, B, hAB⟩ := exists_pair_ne X
  have hne : B -ᵥ A ≠ (0 : V) := vsub_ne_zero.2 hAB.symm
  refine ⟨⟨fun h => ?_, fun h O O' => ?_⟩, ⟨fun h => ?_, fun h O O' => ?_⟩⟩
  · have := h A B
    rw [change_origin P l A B, add_eq_left] at this
    exact (smul_eq_zero.1 this).resolve_right hne
  · rw [change_origin P l O O', h, zero_smul, add_zero]
  · have := congrArg (· -ᵥ A) (h A B)
    simp only [change_origin P l A B, vadd_vsub, vadd_vsub_assoc, add_right_inj] at this
    have h2 : (∑ i, l i - 1) • (B -ᵥ A) = 0 := by rw [sub_smul, this, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hne)
  · rw [← avg_eq P l h O, ← avg_eq P l h O']

/-- `geo.affine.average#tetrahedron`: the average of four points with the weights `1/4` lies on the
segment from each of them to the average of the other three, with the weights `1/4` and `3/4`, and it is
the midpoint of the midpoints for each of the three pairings. -/
theorem tetrahedron {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (A B C D S : X)
    (hS : S = avg ![A, B, C, D] fun _ => (1 / 4 : ℝ)) :
    (S = avg ![A, avg ![B, C, D] fun _ => (1 / 3 : ℝ)] ![(1 / 4 : ℝ), 3 / 4] ∧
      S = avg ![B, avg ![A, C, D] fun _ => (1 / 3 : ℝ)] ![(1 / 4 : ℝ), 3 / 4] ∧
      S = avg ![C, avg ![A, B, D] fun _ => (1 / 3 : ℝ)] ![(1 / 4 : ℝ), 3 / 4] ∧
      S = avg ![D, avg ![A, B, C] fun _ => (1 / 3 : ℝ)] ![(1 / 4 : ℝ), 3 / 4]) ∧
    S = midpoint ℝ (midpoint ℝ A B) (midpoint ℝ C D) ∧
    S = midpoint ℝ (midpoint ℝ A C) (midpoint ℝ B D) ∧
    S = midpoint ℝ (midpoint ℝ A D) (midpoint ℝ B C) := by
  have h4 : ∑ _i : Fin 4, (1 / 4 : ℝ) = 1 := by norm_num
  have h3 : ∑ _i : Fin 3, (1 / 3 : ℝ) = 1 := by norm_num
  have h2 : ∑ i, (![1 / 4, 3 / 4] : Fin 2 → ℝ) i = 1 := by
    rw [Fin.sum_univ_two]
    norm_num
  subst hS
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> refine vsub_left_injective A ?_ <;>
    simp only [avg_vsub _ _ h4, avg_vsub _ _ h3, avg_vsub _ _ h2, midpoint_vsub_origin,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val] <;>
    module

/-- `geo.affine.average#stays`: an affine map that is its own inverse fixes the midpoint of any point and
its image, if one can divide by `2`; if its third power is the identity, it fixes the average of the
three images, if one can divide by `3`. Over the field with two elements `(x, y) ↦ (x + 1, y)` is affine
and its own inverse, and fixes no point. -/
theorem stays :
    (∀ (K : Type u) (V : Type v) (X : Type w) [Field K] [AddCommGroup V] [Module K V]
      [AddTorsor V X] (f : X →ᵃ[K] X),
      ((∀ P, f (f P) = P) → (2 : K) ≠ 0 → ∀ P : X,
        ∑ _i : Fin 2, (1 / 2 : K) = 1 ∧
        f (avg ![P, f P] fun _ => (1 / 2 : K)) = avg ![P, f P] fun _ => (1 / 2 : K)) ∧
      ((∀ P, f (f (f P)) = P) → (3 : K) ≠ 0 → ∀ P : X,
        ∑ _i : Fin 3, (1 / 3 : K) = 1 ∧
        f (avg ![P, f P, f (f P)] fun _ => (1 / 3 : K)) =
          avg ![P, f P, f (f P)] fun _ => (1 / 3 : K))) ∧
    ∃ f : (ZMod 2 × ZMod 2) →ᵃ[ZMod 2] (ZMod 2 × ZMod 2),
      (∀ x y, f (x, y) = (x + 1, y)) ∧ (∀ P, f (f P) = P) ∧ ∀ P, f P ≠ P := by
  refine ⟨fun K V X _ _ _ _ f => ⟨fun hf h P => ?_, fun hf h P => ?_⟩, ?_⟩
  · have h1 : ∑ _i : Fin 2, (1 / 2 : K) = 1 := by simp [h]
    refine ⟨h1, ?_⟩
    rw [map_avg f _ _ h1]
    refine vsub_left_injective P ?_
    simp only [avg_vsub _ _ h1, Fin.sum_univ_two, Matrix.cons_val, hf]
    exact add_comm _ _
  · have h1 : ∑ _i : Fin 3, (1 / 3 : K) = 1 := by simp [h]
    refine ⟨h1, ?_⟩
    rw [map_avg f _ _ h1]
    refine vsub_left_injective P ?_
    simp only [avg_vsub _ _ h1, Fin.sum_univ_three, Matrix.cons_val, hf]
    abel
  · have e : ∀ x y : ZMod 2, (AffineMap.id (ZMod 2) (ZMod 2 × ZMod 2) +
        AffineMap.const (ZMod 2) (ZMod 2 × ZMod 2) ((1, 0) : ZMod 2 × ZMod 2)) (x, y) =
          (x + 1, y) := fun x y => by simp
    refine ⟨_, e, ?_, ?_⟩
    · rintro ⟨x, y⟩
      rw [e, e, add_assoc, show (1 + 1 : ZMod 2) = 0 from rfl, add_zero]
    · rintro ⟨x, y⟩ h
      rw [e] at h
      simp at h

end Arche.Drills.Claims.AveragePageB
