import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

set_option autoImplicit false

/-!
Which distances come from lengths, and the words about norms that the other files of this folder use.

A norm on a given vector space is here a function `N : V → ℝ` with the three laws, and a distance on
a given set is a function `d : X → X → ℝ` that satisfies `IsDistance`. So two of them on one set can be compared. No instance of
Mathlib's classes for norms or metrics on `V` or `X` is used. An affine space is `AddTorsor V X`,
and Mathlib writes the point `P + v` of the prose as `v +ᵥ P`.
-/

namespace Arche.Lessons.First.W5Near.NormMetric

open Filter Topology

/-- `N` is a norm on the vector space `V` over `𝕜`: the definition of `ana.near.norm`. -/
structure IsNorm (𝕜 : Type*) {V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (N : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ N v
  eq_zero : ∀ v, N v = 0 → v = 0
  smul : ∀ (t : 𝕜) v, N (t • v) = ‖t‖ * N v
  add_le : ∀ v w, N (v + w) ≤ N v + N w

/-- `d` is a distance on the set `X`. -/
structure IsDistance {X : Type*} (d : X → X → ℝ) : Prop where
  nonneg : ∀ P Q, 0 ≤ d P Q
  eq_zero : ∀ P Q, d P Q = 0 ↔ P = Q
  symm : ∀ P Q, d P Q = d Q P
  triangle : ∀ P Q R, d P R ≤ d P Q + d Q R

section Laws
variable {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V] {N : V → ℝ}

theorem IsNorm.zero (h : IsNorm 𝕜 N) : N 0 = 0 := by
  have := h.smul 0 0
  simpa using this

theorem IsNorm.neg (h : IsNorm 𝕜 N) (v : V) : N (-v) = N v := by
  have := h.smul (-1) v
  simpa using this

theorem IsNorm.sub_comm (h : IsNorm 𝕜 N) (v w : V) : N (v - w) = N (w - v) := by
  rw [← neg_sub, h.neg]

theorem IsNorm.pos (h : IsNorm 𝕜 N) {v : V} (hv : v ≠ 0) : 0 < N v :=
  lt_of_le_of_ne (h.nonneg v) fun h0 => hv (h.eq_zero v h0.symm)

theorem IsNorm.sum_le (h : IsNorm 𝕜 N) {ι : Type*} (s : Finset ι) (f : ι → V) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h.add_le _ _).trans (by linarith)

end Laws

section Affine
variable {𝕜 V X : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddTorsor V X]

/-- The distance does not change under shifts. -/
def ShiftInvariant (V : Type*) {X : Type*} [AddCommGroup V] [AddTorsor V X] (d : X → X → ℝ) : Prop :=
  ∀ (P Q : X) (v : V), d (v +ᵥ P) (v +ᵥ Q) = d P Q

/-- The distance grows in proportion. -/
def Proportional (𝕜 V : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [AddTorsor V X] (d : X → X → ℝ) : Prop :=
  ∀ (P : X) (v : V) (t : 𝕜), d P (t • v +ᵥ P) = ‖t‖ * d P (v +ᵥ P)

/-- Step 1. A norm gives a distance with the two properties. This is part (a). -/
theorem distance_of_norm {N : V → ℝ} (h : IsNorm 𝕜 N) :
    IsDistance (fun P Q : X => N (Q -ᵥ P)) ∧ ShiftInvariant V (fun P Q : X => N (Q -ᵥ P)) ∧
      Proportional 𝕜 V (fun P Q : X => N (Q -ᵥ P)) := by
  refine ⟨⟨fun P Q => h.nonneg _, fun P Q => ⟨fun h0 => ?_, fun e => ?_⟩, fun P Q => ?_,
    fun P Q R => ?_⟩, fun P Q v => ?_, fun P v t => ?_⟩
  · exact (vsub_eq_zero_iff_eq.mp (h.eq_zero _ h0)).symm
  · simp [e, h.zero]
  · rw [← neg_vsub_eq_vsub_rev Q P, h.neg]
  · rw [← vsub_add_vsub_cancel R Q P, add_comm (N (Q -ᵥ P))]
    exact h.add_le _ _
  · change N ((v +ᵥ Q) -ᵥ (v +ᵥ P)) = N (Q -ᵥ P)
    rw [vadd_vsub_vadd_cancel_left]
  · change N ((t • v +ᵥ P) -ᵥ P) = ‖t‖ * N ((v +ᵥ P) -ᵥ P)
    rw [vadd_vsub, vadd_vsub, h.smul]

/-- Step 2. A shift by `v` moves all points equally far. -/
theorem moved_equally {d : X → X → ℝ} (hs : ShiftInvariant V d) (P Q : X) (v : V) :
    d Q (v +ᵥ Q) = d P (v +ᵥ P) := by
  have h := hs P (v +ᵥ P) (Q -ᵥ P)
  rwa [vadd_comm, vsub_vadd] at h

/-- The length of `v`: how far the shift by `v` moves a point. The space has a point. -/
noncomputable def shiftLength (V : Type*) {X : Type*} [AddCommGroup V] [AddTorsor V X]
    (d : X → X → ℝ) (v : V) : ℝ :=
  d (Classical.arbitrary X) (v +ᵥ Classical.arbitrary X)

theorem shiftLength_eq {d : X → X → ℝ} (hs : ShiftInvariant V d) (P : X) (v : V) :
    shiftLength V d v = d P (v +ᵥ P) := moved_equally hs _ _ v

/-- Step 3. This function is a norm. For the triangle inequality go through `P + v`. -/
theorem shiftLength_isNorm {d : X → X → ℝ} (hd : IsDistance d) (hs : ShiftInvariant V d)
    (hp : Proportional 𝕜 V d) : IsNorm 𝕜 (shiftLength V d) := by
  let P : X := Classical.arbitrary X
  refine ⟨fun v => hd.nonneg _ _, fun v h0 => ?_, fun t v => hp _ v t, fun v w => ?_⟩
  · rw [shiftLength_eq hs P, hd.eq_zero] at h0
    exact vadd_right_cancel P (by rw [zero_vadd, ← h0])
  · calc shiftLength V d (v + w) = d P (w +ᵥ (v +ᵥ P)) := by
          rw [shiftLength_eq hs P, vadd_vadd, add_comm]
      _ ≤ d P (v +ᵥ P) + d (v +ᵥ P) (w +ᵥ (v +ᵥ P)) := hd.triangle _ _ _
      _ = shiftLength V d v + shiftLength V d w := by
          rw [shiftLength_eq hs P v, shiftLength_eq hs (v +ᵥ P) w]

/-- Step 4. The norm of Step 3 gives back `d`, and no other norm does. This is part (b). -/
theorem norm_of_distance {d : X → X → ℝ} (hd : IsDistance d) (hs : ShiftInvariant V d)
    (hp : Proportional 𝕜 V d) : ∃! N : V → ℝ, IsNorm 𝕜 N ∧ ∀ P Q : X, d P Q = N (Q -ᵥ P) := by
  refine ⟨shiftLength V d, ⟨shiftLength_isNorm hd hs hp, fun P Q => ?_⟩, fun N' h' => ?_⟩
  · rw [shiftLength_eq hs P, vsub_vadd]
  · funext v
    let P : X := Classical.arbitrary X
    rw [shiftLength_eq hs P, h'.2, vadd_vsub]

/-- Step 4, vector spaces. For a distance that does not change under shifts, the two ways to say
that it grows in proportion agree: after a shift both say `d(0, tw) = |t| d(0, w)`. -/
theorem proportional_iff {d : V → V → ℝ} (hs : ∀ u v w : V, d (v + u) (w + u) = d v w) :
    (∀ (t : 𝕜) (v w : V), d (t • v) (t • w) = ‖t‖ * d v w) ↔
      ∀ (v w : V) (t : 𝕜), d v (v + t • w) = ‖t‖ * d v (v + w) := by
  have key : ∀ v w : V, d v w = d 0 (w - v) := fun v w => by
    have := hs v 0 (w - v)
    rwa [zero_add, sub_add_cancel] at this
  have first : (∀ (t : 𝕜) (v w : V), d (t • v) (t • w) = ‖t‖ * d v w) ↔
      ∀ (t : 𝕜) (w : V), d 0 (t • w) = ‖t‖ * d 0 w := by
    refine ⟨fun h t w => by simpa using h t 0 w, fun h t v w => ?_⟩
    rw [key, key v w, ← smul_sub, h]
  have second : (∀ (v w : V) (t : 𝕜), d v (v + t • w) = ‖t‖ * d v (v + w)) ↔
      ∀ (t : 𝕜) (w : V), d 0 (t • w) = ‖t‖ * d 0 w := by
    refine ⟨fun h t w => by simpa using h 0 w t, fun h v w t => ?_⟩
    rw [key, key v (v + w), add_sub_cancel_left, add_sub_cancel_left, h]
  exact first.trans second.symm

/-- Certifies `ana.near.norm-metric.proof`: parts (a) and (b), and the statement for a distance on
a vector space. -/
theorem normMetric (𝕜 V X : Type*) [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddTorsor V X] :
    (∀ N : V → ℝ, IsNorm 𝕜 N → IsDistance (fun P Q : X => N (Q -ᵥ P)) ∧
      (∀ (P Q : X) (v : V), N ((v +ᵥ Q) -ᵥ (v +ᵥ P)) = N (Q -ᵥ P)) ∧
      ∀ (P : X) (v : V) (t : 𝕜), N ((t • v +ᵥ P) -ᵥ P) = ‖t‖ * N ((v +ᵥ P) -ᵥ P)) ∧
    (∀ d : X → X → ℝ, IsDistance d → (∀ (P Q : X) (v : V), d (v +ᵥ P) (v +ᵥ Q) = d P Q) →
      (∀ (P : X) (v : V) (t : 𝕜), d P (t • v +ᵥ P) = ‖t‖ * d P (v +ᵥ P)) →
      ∃! N : V → ℝ, IsNorm 𝕜 N ∧ ∀ P Q : X, d P Q = N (Q -ᵥ P)) ∧
    ∀ d : V → V → ℝ, IsDistance d →
      ((∃ N : V → ℝ, IsNorm 𝕜 N ∧ ∀ v w, d v w = N (w - v)) ↔
        (∀ u v w : V, d (v + u) (w + u) = d v w) ∧
          ∀ (t : 𝕜) (v w : V), d (t • v) (t • w) = ‖t‖ * d v w) := by
  refine ⟨fun N h => distance_of_norm h, fun d hd hs hp => norm_of_distance hd hs hp,
    fun d hd => ⟨?_, ?_⟩⟩
  · rintro ⟨N, h, hN⟩
    obtain ⟨-, hs, hp⟩ := distance_of_norm (X := V) h
    have hs' : ∀ u v w : V, d (v + u) (w + u) = d v w := fun u v w => by
      have := hs v w u
      simp only [vadd_eq_add, vsub_eq_sub] at this
      rw [hN, hN, add_comm v, add_comm w, this]
    refine ⟨hs', (proportional_iff hs').mpr fun v w t => ?_⟩
    have := hp v w t
    simp only [vadd_eq_add, vsub_eq_sub] at this
    rw [hN, hN, add_comm v, add_comm v, this]
  · rintro ⟨hs, hp⟩
    have hp' := (proportional_iff hs).mp hp
    obtain ⟨N, ⟨h, hN⟩, -⟩ := norm_of_distance (𝕜 := 𝕜) (V := V) hd
      (fun P Q v => by simpa only [vadd_eq_add, add_comm v] using hs v P Q)
      (fun P v t => by simpa only [vadd_eq_add, add_comm _ P] using hp' P v t)
    exact ⟨N, h, hN⟩

end Affine

/-! ### Words for the other files: two norms on one space, sequences, coordinates -/

section Words
variable {V : Type*} [AddCommGroup V]

/-- The two norms are equivalent. -/
def Equivalent (N N' : V → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v, c * N v ≤ N' v ∧ N' v ≤ C * N v

/-- The sequence `x` converges to `v` for the distance `N (x - y)`. -/
def ConvergesTo (N : V → ℝ) (x : ℕ → V) (v : V) : Prop :=
  Tendsto (fun k => N (x k - v)) atTop (𝓝 0)

/-- The sequence `x` is a Cauchy sequence for the distance `N (x - y)`. -/
def IsCauchy (N : V → ℝ) (x : ℕ → V) : Prop :=
  ∀ ε > 0, ∃ M, ∀ j ≥ M, ∀ k ≥ M, N (x j - x k) < ε

/-- `V` is complete for the distance `N (x - y)`. -/
def IsCompleteFor (N : V → ℝ) : Prop := ∀ x, IsCauchy N x → ∃ v, ConvergesTo N x v

/-- If `N' ≤ C N`, a sequence that converges for `N` converges for `N'` to the same limit. -/
theorem ConvergesTo.of_le {N N' : V → ℝ} (h0 : ∀ v, 0 ≤ N' v) {C : ℝ} (h : ∀ v, N' v ≤ C * N v)
    {x : ℕ → V} {v : V} (hx : ConvergesTo N x v) : ConvergesTo N' x v :=
  squeeze_zero (fun _ => h0 _) (fun _ => h _) (by simpa using Tendsto.const_mul C hx)

/-- Equivalent norms have the same convergent sequences, with the same limits. -/
theorem Equivalent.convergesTo_iff {N N' : V → ℝ} (h0 : ∀ v, 0 ≤ N v) (h0' : ∀ v, 0 ≤ N' v)
    (h : Equivalent N N') (x : ℕ → V) (v : V) : ConvergesTo N x v ↔ ConvergesTo N' x v := by
  obtain ⟨c, C, hc, -, h⟩ := h
  refine ⟨.of_le h0' fun w => (h w).2, .of_le (C := c⁻¹) h0 fun w => ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact (h w).1

end Words

section Coordinates
variable {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V] {n : ℕ}

/-- `|v|₁`, the sum of the absolute values of the coordinates for the basis `b`. -/
noncomputable def coordSum (b : Module.Basis (Fin n) 𝕜 V) (v : V) : ℝ := ∑ i, ‖b.repr v i‖

theorem coordSum_isNorm (b : Module.Basis (Fin n) 𝕜 V) : IsNorm 𝕜 (coordSum b) := by
  refine ⟨fun v => Finset.sum_nonneg fun i _ => norm_nonneg _, fun v h => ?_, fun t v => ?_,
    fun v w => ?_⟩
  · rw [coordSum, Finset.sum_eq_zero_iff_of_nonneg fun i _ => norm_nonneg _] at h
    exact b.ext_elem fun i => by simpa using h i (Finset.mem_univ i)
  · simp [coordSum, Finset.mul_sum]
  · rw [coordSum, coordSum, coordSum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => by simpa using norm_add_le _ _

theorem le_coordSum (b : Module.Basis (Fin n) 𝕜 V) (v : V) (i : Fin n) :
    ‖b.repr v i‖ ≤ coordSum b v :=
  Finset.single_le_sum (f := fun i => ‖b.repr v i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

/-- The triangle inequality along a basis. -/
theorem norm_le_coords {N : V → ℝ} (h : IsNorm 𝕜 N) (b : Module.Basis (Fin n) 𝕜 V) (v : V) :
    N v ≤ ∑ i, ‖b.repr v i‖ * N (b i) := by
  conv_lhs => rw [← b.sum_repr v]
  exact (h.sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => h.smul _ _))

/-- The easy inequality, with the largest of the lengths `N (b i)` for `C`. If `n = 0`, then
`V = {0}`, and `C = 1` will do. -/
theorem easy {N : V → ℝ} (h : IsNorm 𝕜 N) (b : Module.Basis (Fin n) 𝕜 V) :
    ∃ C > 0, ∀ v, N v ≤ C * coordSum b v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun v => ?_⟩
    have := norm_le_coords h b v
    simpa [coordSum] using this
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun i => N (b i)
    refine ⟨N (b j), h.pos (b.ne_zero j), fun v => (norm_le_coords h b v).trans ?_⟩
    rw [coordSum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hj i) (norm_nonneg _)

omit [AddCommGroup V] in
/-- Two functions that are both compared with `|·|₁` are compared with each other. -/
theorem equivalent_of_bounds {S N N' : V → ℝ} {c C c' C' : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hc' : 0 < c') (hC' : 0 < C') (h : ∀ v, c * S v ≤ N v ∧ N v ≤ C * S v)
    (h' : ∀ v, c' * S v ≤ N' v ∧ N' v ≤ C' * S v) : Equivalent N N' := by
  refine ⟨c' / C, C' / c, by positivity, by positivity, fun v => ⟨?_, ?_⟩⟩
  · calc c' / C * N v ≤ c' / C * (C * S v) := by gcongr; exact (h v).2
      _ = c' * S v := by field_simp
      _ ≤ N' v := (h' v).1
  · calc N' v ≤ C' * S v := (h' v).2
      _ = C' / c * (c * S v) := by field_simp
      _ ≤ C' / c * N v := by gcongr; exact (h v).1

/-- Convergence for `|·|₁` is convergence of each coordinate. -/
theorem coordSum_convergesTo_iff (b : Module.Basis (Fin n) 𝕜 V) (x : ℕ → V) (v : V) :
    ConvergesTo (coordSum b) x v ↔
      ∀ i, Tendsto (fun k => b.repr (x k) i) atTop (𝓝 (b.repr v i)) := by
  constructor
  · intro h i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun k => by simpa using le_coordSum b (x k - v) i) h
  · intro h
    have : Tendsto (fun k => ∑ i, ‖b.repr (x k) i - b.repr v i‖) atTop (𝓝 (∑ _i : Fin n, 0)) :=
      tendsto_finsetSum _ fun i _ => tendsto_iff_norm_sub_tendsto_zero.mp (h i)
    simpa [ConvergesTo, coordSum] using this

end Coordinates

end Arche.Lessons.First.W5Near.NormMetric
