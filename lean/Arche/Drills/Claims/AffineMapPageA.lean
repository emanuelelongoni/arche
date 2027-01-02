import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Certificates for claims on the page of `geo.affine.map`. -/

set_option autoImplicit false

open Filter Topology

namespace Arche.Drills.Claims.AffineMapPageA

/-- The map `P ↦ ½A + ½P`, for points that are vectors. -/
noncomputable def pull {V : Type*} [AddCommGroup V] [Module ℝ V] (A P : V) : V :=
  (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • P

/-- `geo.affine.map#three-copies`: apply the maps `P ↦ ½A + ½P` for the points `A` of a list, one
after the other. The result is an affine map, a shift `v` becomes `2⁻ⁿ v`, where `n` is the length
of the list, and distances are multiplied by `2⁻ⁿ`; this is less than a thousandth for `n = 10`. -/
theorem three_copies {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : List V) :
    (∃ F : V →ᵃ[ℝ] V, (∀ P, F P = l.foldl (fun Q A => pull A Q) P) ∧
      (∀ v, F.linear v = ((2 : ℝ) ^ l.length)⁻¹ • v) ∧
      (∀ P v, F (P + v) = F P + ((2 : ℝ) ^ l.length)⁻¹ • v) ∧
      ∀ P Q, ‖F P - F Q‖ = ((2 : ℝ) ^ l.length)⁻¹ * ‖P - Q‖) ∧
    ((2 : ℝ) ^ 10)⁻¹ < 1 / 1000 := by
  refine ⟨?_, by norm_num⟩
  have shift : ∀ (l : List V) (P v : V), l.foldl (fun Q A => pull A Q) (P + v) =
      l.foldl (fun Q A => pull A Q) P + ((2 : ℝ) ^ l.length)⁻¹ • v := by
    intro l
    induction l with
    | nil => intro P v; simp
    | cons A l ih =>
      intro P v
      have h : pull A (P + v) = pull A P + (1 / 2 : ℝ) • v := by unfold pull; module
      rw [List.foldl_cons, List.foldl_cons, h, ih, smul_smul, List.length_cons, pow_succ, mul_inv,
        one_div]
  refine ⟨{ toFun := l.foldl (fun Q A => pull A Q)
            linear := ((2 : ℝ) ^ l.length)⁻¹ • LinearMap.id
            map_vadd' := fun P v => ?_ }, fun _ => rfl, fun _ => rfl, shift l, fun P Q => ?_⟩
  · simp only [vadd_eq_add, add_comm v P, shift]
    simp [add_comm]
  · have h := shift l Q (P - Q)
    rw [add_sub_cancel] at h
    change ‖l.foldl (fun Q A => pull A Q) P - l.foldl (fun Q A => pull A Q) Q‖ = _
    rw [h, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]

section Maps

variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The affine map that sends `C` to `D` and has the linear part `v ↦ r v`. -/
def scale (r : K) (C D : X) : X →ᵃ[K] X where
  toFun P := r • (P -ᵥ C) +ᵥ D
  linear := r • LinearMap.id
  map_vadd' P v := by simp [vadd_vsub_assoc, add_vadd]

/-- If `r ≠ 1`, only the centre `C` stays under `P ↦ C + r (P - C)`. -/
theorem scale_fixed {r : K} (hr : r ≠ 1) (C P : X) : scale r C C P = P ↔ P = C := by
  change r • (P -ᵥ C) +ᵥ C = P ↔ _
  rw [← vsub_left_cancel_iff (p := C), vadd_vsub, ← sub_eq_zero,
    show r • (P -ᵥ C) - (P -ᵥ C) = (r - 1) • (P -ᵥ C) by module, smul_eq_zero, vsub_eq_zero_iff_eq]
  simp [sub_ne_zero.2 hr]

variable (K) in
/-- The map halfway to `A`: the point `½A + ½P`. The lemma `half_vsub` gives this formula with any
origin. -/
def half (A : X) : X →ᵃ[K] X := scale (1 / 2 : K) A A

/-- With any origin `O`, the map `half` is `P ↦ ½A + ½P`. -/
theorem half_vsub (h2 : (2 : K) ≠ 0) (O A P : X) :
    half K A P -ᵥ O = (1 / 2 : K) • (A -ᵥ O) + (1 / 2 : K) • (P -ᵥ O) := by
  change ((1 / 2 : K) • (P -ᵥ A) +ᵥ A) -ᵥ O = _
  rw [vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right P A O]
  match_scalars <;> field_simp
  ring

end Maps

/-- `geo.affine.map#table`: the six rows. A shift by `c ≠ 0`; the map halfway to `A`, written with
any origin `O`; the half turn about `C`, over a field in which `2 ≠ 0`; a mirror followed by a
shift along it; the parallel projection of space to the floor; a constant map. -/
theorem table :
    (∀ {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X],
      (∀ c : V, c ≠ 0 → ∃ f : X →ᵃ[K] X, (∀ P, f P = c +ᵥ P) ∧ f.linear = LinearMap.id ∧
        ∀ P, f P ≠ P) ∧
      ((2 : K) ≠ 0 → ∀ A : X, ∃ f : X →ᵃ[K] X,
        (∀ O P : X, f P = ((1 / 2 : K) • (A -ᵥ O) + (1 / 2 : K) • (P -ᵥ O)) +ᵥ O) ∧
        (∀ v, f.linear v = (1 / 2 : K) • v) ∧ ∀ P, f P = P ↔ P = A) ∧
      (∀ C : X, ∃ f : X →ᵃ[K] X, (∀ P, f P = -(P -ᵥ C) +ᵥ C) ∧ (∀ v, f.linear v = -v) ∧
        ((2 : K) ≠ 0 → ∀ P, f P = P ↔ P = C))) ∧
    (∀ c : ℝ, c ≠ 0 → ∃ f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), (∀ x y, f (x, y) = (x + c, -y)) ∧
      (∀ x y, f.linear (x, y) = (x, -y)) ∧ ∀ P, f P ≠ P) ∧
    (∀ r : Fin 3 → ℝ, r 2 ≠ 0 → ∃ f : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ),
      (∀ P, f P = P - (P 2 / r 2) • r) ∧ (∀ P, f P 2 = 0) ∧ f.linear r = 0 ∧
      ∀ P, f P = P ↔ P 2 = 0) ∧
    (∀ {K V W X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
      [AddCommGroup W] [Module K W] [AddTorsor W Y],
      (∀ A : Y, ∃ f : X →ᵃ[K] Y, (∀ P, f P = A) ∧ f.linear = 0) ∧
      (∀ A : X, ∃ f : X →ᵃ[K] X, (∀ P, f P = A) ∧ f.linear = 0 ∧ ∀ P, f P = P ↔ P = A)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K V X _ _ _ _
    refine ⟨fun c hc => ?_, fun h2 A => ?_, fun C => ?_⟩
    · refine ⟨⟨fun P => c +ᵥ P, LinearMap.id, fun P v => vadd_comm _ _ _⟩, fun _ => rfl, rfl,
        fun P h => hc ?_⟩
      have h' : c +ᵥ P = P := h
      rw [← vadd_vsub c P, h', vsub_self]
    · refine ⟨half K A, fun O P => ?_, fun _ => rfl, scale_fixed (fun h => ?_) A⟩
      · rw [← half_vsub h2, vsub_vadd]
      · field_simp at h
        exact one_ne_zero (by linear_combination -h : (1 : K) = 0)
    · refine ⟨scale (-1) C C, fun P => ?_, fun v => ?_, fun h2 => scale_fixed (fun h => h2 ?_) C⟩
      · change (-1 : K) • (P -ᵥ C) +ᵥ C = _
        rw [neg_one_smul]
      · change (-1 : K) • v = _
        rw [neg_one_smul]
      · linear_combination -h
  · intro c hc
    refine ⟨⟨fun P => (P.1 + c, -P.2), LinearMap.fst ℝ ℝ ℝ |>.prod (-LinearMap.snd ℝ ℝ ℝ),
      fun P v => ?_⟩, fun _ _ => rfl, fun _ _ => rfl, fun P h => hc ?_⟩
    · ext <;> simp <;> ring
    · have h' : P.1 + c = P.1 := congrArg Prod.fst h
      linarith
  · intro r hr
    let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      LinearMap.id - (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight ((r 2)⁻¹ • r)
    have hL : ∀ P, L P = P - (P 2 / r 2) • r := fun P => by
      simp [L, smul_smul, div_eq_mul_inv]
    have h0 : ∀ P, L P 2 = 0 := fun P => by
      rw [hL]
      simp [div_mul_cancel₀ _ hr]
    refine ⟨L.toAffineMap, hL, h0, ?_, fun P => ⟨fun h => ?_, fun h => ?_⟩⟩
    · change L r = 0
      rw [hL, div_self hr, one_smul, sub_self]
    · rw [← h]
      exact h0 P
    · change L P = P
      rw [hL, h, zero_div, zero_smul, sub_zero]
  · intro K V W X Y _ _ _ _ _ _ _
    exact ⟨fun A => ⟨AffineMap.const K X A, fun _ => rfl, rfl⟩,
      fun A => ⟨AffineMap.const K X A, fun _ => rfl, rfl, fun _ => eq_comm⟩⟩

/-- `geo.affine.map#two-in-a-row`: two half turns `P ↦ C - (P - C)` make the shift by `2(D - C)`,
over any field. Halfway to `A` and then halfway to `B` is `P ↦ ¼P + ¼A + ½B` for any origin `O`,
with the linear part `¼`; only `S = ⅓A + ⅔B` stays, each round divides the distance to `S` by `4`,
and the rounds bring every point as near to `S` as one likes. -/
theorem two_in_a_row :
    (∀ {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] (C D P : X),
      -((-(P -ᵥ C) +ᵥ C) -ᵥ D) +ᵥ D = (2 : K) • (D -ᵥ C) +ᵥ P) ∧
    (∀ {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace X] [NormedAddTorsor V X]
      (A B O : X), ∃ F : X →ᵃ[ℝ] X,
      (∀ P, F P = half ℝ B (half ℝ A P)) ∧
      (∀ Q P : X, half ℝ Q P = ((1 / 2 : ℝ) • (Q -ᵥ O) + (1 / 2 : ℝ) • (P -ᵥ O)) +ᵥ O) ∧
      (∀ P, F P = ((1 / 4 : ℝ) • (P -ᵥ O) + (1 / 4 : ℝ) • (A -ᵥ O) + (1 / 2 : ℝ) • (B -ᵥ O)) +ᵥ O) ∧
      (∀ v, F.linear v = (1 / 4 : ℝ) • v) ∧
      ∃ S : X, S = ((1 / 3 : ℝ) • (A -ᵥ O) + (2 / 3 : ℝ) • (B -ᵥ O)) +ᵥ O ∧
        (∀ P, F P = P ↔ P = S) ∧ (∀ P, dist (F P) S = dist P S / 4) ∧
        ∀ P, Tendsto (fun n : ℕ => F^[n] P) atTop (𝓝 S)) := by
  refine ⟨?_, ?_⟩
  · intro K V X _ _ _ _ C D P
    rw [← vsub_left_cancel_iff (p := C), vadd_vsub_assoc, vadd_vsub_assoc, vadd_vsub_assoc,
      ← neg_vsub_eq_vsub_rev D C]
    module
  · intro V X _ _ _ _ A B O
    have hF : ∀ P, half ℝ B (half ℝ A P) =
        ((1 / 4 : ℝ) • (P -ᵥ O) + (1 / 4 : ℝ) • (A -ᵥ O) + (1 / 2 : ℝ) • (B -ᵥ O)) +ᵥ O := by
      intro P
      rw [← vsub_left_cancel_iff (p := O), vadd_vsub, half_vsub two_ne_zero,
        half_vsub two_ne_zero]
      module
    set S : X := ((1 / 3 : ℝ) • (A -ᵥ O) + (2 / 3 : ℝ) • (B -ᵥ O)) +ᵥ O with hS
    have hd : ∀ P, half ℝ B (half ℝ A P) -ᵥ S = (1 / 4 : ℝ) • (P -ᵥ S) := by
      intro P
      rw [hF, ← vsub_sub_vsub_cancel_right _ S O, ← vsub_sub_vsub_cancel_right P S O, vadd_vsub,
        hS, vadd_vsub]
      module
    have hdist : ∀ P, dist (half ℝ B (half ℝ A P)) S = dist P S / 4 := by
      intro P
      rw [dist_eq_norm_vsub V, hd, norm_smul, dist_eq_norm_vsub V P S]
      norm_num
      ring
    refine ⟨(half ℝ B).comp (half ℝ A), fun _ => rfl, fun Q P => ?_, hF, fun v => ?_, S, rfl,
      fun P => ⟨fun h => ?_, ?_⟩, hdist, fun P => ?_⟩
    · rw [← half_vsub two_ne_zero, vsub_vadd]
    · change (1 / 2 : ℝ) • ((1 / 2 : ℝ) • v) = _
      module
    · have h₁ := hdist P
      rw [show half ℝ B (half ℝ A P) = P from h] at h₁
      exact dist_eq_zero.1 (by linarith)
    · rintro rfl
      exact dist_eq_zero.1 ((hdist _).trans (by simp))
    · have hn : ∀ n : ℕ, dist (((half ℝ B).comp (half ℝ A))^[n] P) S
          = (1 / 4 : ℝ) ^ n * dist P S := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          refine (hdist _).trans ?_
          rw [ih]
          ring
      rw [tendsto_iff_dist_tendsto_zero]
      simp only [hn]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).mul_const (dist P S)

/-- `geo.affine.map#midpoints`: a continuous map between real normed spaces, such as `ℝⁿ` and `ℝᵐ`,
that sends the midpoint of any two points to the midpoint of their images is affine. -/
theorem midpoints {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (f : V → W) (hc : Continuous f)
    (h : ∀ P Q : V, f ((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q)
      = (1 / 2 : ℝ) • f P + (1 / 2 : ℝ) • f Q) :
    ∃ F : V →ᵃ[ℝ] W, ∀ P, F P = f P := by
  refine ⟨AffineMap.ofMapMidpoint f (fun P Q => ?_) hc, fun _ => rfl⟩
  simpa [midpoint_eq_smul_add, smul_add] using h P Q

end Arche.Drills.Claims.AffineMapPageA
