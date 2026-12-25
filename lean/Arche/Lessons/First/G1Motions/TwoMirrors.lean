import Arche.Lessons.First.G1Motions.Bisector

set_option autoImplicit false

/-!
Two reflections one after the other (`x.geo.motions.two-mirrors.solution`).

Euclidean spaces and reflections are those of `Bisector.lean`. A hyperplane is a flat `P + U` with
`dim U + 1 = dim V`; two flats are parallel if one of the directions contains the other.
-/

namespace Arche.Lessons.First.G1Motions.TwoMirrors

open Module Bisector
open Arche.Lessons.First.G1Affine.Meet (flat mem_flat self_mem_flat flat_eq_of_mem Parallel
  meet_of_sup_eq_top)

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
  [NormedAddTorsor V X]

/-- `n` has the length 1 and is perpendicular to the subspace `U`. -/
def IsUnitNormal (n : V) (U : Submodule ℝ V) : Prop := ‖n‖ = 1 ∧ ∀ u ∈ U, ⟪n, u⟫ = 0

theorem IsUnitNormal.inner_self {n : V} {U : Submodule ℝ V} (h : IsUnitNormal n U) :
    ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.1, one_pow]

theorem IsUnitNormal.ne_zero {n : V} {U : Submodule ℝ V} (h : IsUnitNormal n U) : n ≠ 0 := by
  rintro rfl; simpa using h.1

/-- A hyperplane has a normal vector of length 1. -/
theorem exists_unitNormal [FiniteDimensional ℝ V] {U : Submodule ℝ V}
    (hU : finrank ℝ U + 1 = finrank ℝ V) : ∃ n : V, IsUnitNormal n U := by
  obtain ⟨n, hn, h⟩ := exists_normal hU
  refine ⟨‖n‖⁻¹ • n, norm_smul_inv_norm hn, fun u hu => ?_⟩
  rw [real_inner_smul_left, (h u).1 hu, mul_zero]

section
variable {s t : X → X} {P₀ Q₀ : X} {U W : Submodule ℝ V} {m n : V}

/-- `s(R) = R - 2 (m · (R - P)) m` for `P ∈ G`. -/
theorem formula (hs : IsReflectionIn s (flat P₀ U)) (hm : IsUnitNormal m U) {P : X}
    (hP : P ∈ flat P₀ U) (R : X) : s R = (-(2 * ⟪m, R -ᵥ P⟫)) • m +ᵥ R := by
  rw [(reflect_eq_of_normal hs hm.ne_zero hm.2).2 P hP, reflect, hm.inner_self, div_one]

/-- The direction of the mirror consists of all vectors that are perpendicular to `m`. -/
theorem dir (hs : IsReflectionIn s (flat P₀ U)) (hm : IsUnitNormal m U) (v : V) :
    v ∈ U ↔ ⟪m, v⟫ = 0 := (reflect_eq_of_normal hs hm.ne_zero hm.2).1 v

/-- A vector that is perpendicular to the mirror is a multiple of `m`. -/
theorem multiple (hs : IsReflectionIn s (flat P₀ U)) (hm : IsUnitNormal m U) {x : V}
    (hx : ∀ u ∈ U, ⟪x, u⟫ = 0) : x = ⟪m, x⟫ • m := by
  have h1 : ⟪m, x - ⟪m, x⟫ • m⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, hm.inner_self, mul_one, sub_self]
  have h2 := hx _ ((dir hs hm _).2 h1)
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
  rw [inner_sub_left, h2, real_inner_smul_left, h1, mul_zero, sub_zero]

/-- Step 1, for parallel mirrors: `t(s(R)) = R + 2 (Q - P)`. -/
theorem parallel_mirrors (hs : IsReflectionIn s (flat P₀ W)) (ht : IsReflectionIn t (flat Q₀ W))
    (hn : IsUnitNormal n W) {P Q : X} (hP : P ∈ flat P₀ W) (hQ : Q ∈ flat Q₀ W)
    (hPQ : ∀ w ∈ W, ⟪Q -ᵥ P, w⟫ = 0) (R : X) : t (s R) = (2 : ℝ) • (Q -ᵥ P) +ᵥ R := by
  -- `Q - P = c n`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Q -ᵥ P = c • n := ⟨_, multiple ht hn hPQ⟩
  set r := ⟪n, R -ᵥ P⟫ with hr
  have hsR : s R = (-(2 * r)) • n +ᵥ R := formula hs hn hP R
  have h : ⟪n, s R -ᵥ Q⟫ = -r - c := by
    rw [hsR, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right R Q P, hc, inner_add_right,
      inner_sub_right, inner_smul_right, inner_smul_right, hn.inner_self, ← hr]
    ring
  rw [formula ht hn hQ, h, hsR, vadd_vadd, hc]
  congr 1
  module

/-- The foot of the perpendicular: exactly one point `Q` of `H` has `Q - P` perpendicular to `H`. -/
theorem existsUnique_foot (ht : IsReflectionIn t (flat Q₀ W)) (hn : IsUnitNormal n W) (P : X) :
    ∃! Q, Q ∈ flat Q₀ W ∧ ∀ w ∈ W, ⟪Q -ᵥ P, w⟫ = 0 := by
  refine ⟨⟪n, Q₀ -ᵥ P⟫ • n +ᵥ P, ⟨?_, fun w hw => ?_⟩, ?_⟩
  · rw [mem_flat, dir ht hn, vadd_vsub_assoc, inner_add_right, inner_smul_right, hn.inner_self,
      mul_one, ← inner_add_right, vsub_add_vsub_cancel, vsub_self, inner_zero_right]
  · rw [vadd_vsub, real_inner_smul_left, hn.2 w hw, mul_zero]
  · rintro Q ⟨hQ, hQP⟩
    rw [eq_vadd_iff_vsub_eq, multiple ht hn hQP]
    rw [mem_flat, dir ht hn] at hQ
    rw [← vsub_add_vsub_cancel Q Q₀ P, inner_add_right, hQ, zero_add]

/-- The normal vectors of mirrors that are not parallel are linearly independent. -/
theorem coefficients (hs : IsReflectionIn s (flat P₀ U)) (hm : IsUnitNormal m U)
    (hn : IsUnitNormal n W) (hUW : ¬ Parallel U W) {a b : ℝ} (h : a • m = b • n) :
    a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra ha
    refine hUW (Or.inr fun w hw => (dir hs hm w).2 ?_)
    have h1 : a * ⟪m, w⟫ = 0 := by
      rw [← real_inner_smul_left, h, real_inner_smul_left, hn.2 w hw, mul_zero]
    exact (mul_eq_zero.1 h1).resolve_left ha
  rw [ha, zero_smul] at h
  exact ⟨ha, (smul_eq_zero.1 h.symm).resolve_right hn.ne_zero⟩

/-- Step 2: mirrors that are not parallel. -/
theorem fixed_points (hs : IsReflectionIn s (flat P₀ U)) (ht : IsReflectionIn t (flat Q₀ W))
    (hm : IsUnitNormal m U) (hn : IsUnitNormal n W) (hUW : ¬ Parallel U W) (R : X) :
    t (s R) = R ↔ R ∈ flat P₀ U ∩ flat Q₀ W := by
  have hP := self_mem_flat P₀ U
  have hQ := self_mem_flat Q₀ W
  constructor
  · intro h
    -- `s(R) = t(R)`, since `t ∘ t = id`
    have hst : s R = t R := by
      have htt : t (t (s R)) = s R := by
        rw [(reflect_eq_of_normal ht hn.ne_zero hn.2).2 Q₀ hQ]
        exact reflect_reflect hn.ne_zero _ _
      rw [← htt, h]
    rw [formula hs hm hP, formula ht hn hQ] at hst
    obtain ⟨h1, h2⟩ := coefficients hs hm hn hUW (vadd_right_cancel R hst)
    exact ⟨mem_flat.2 ((dir hs hm _).2 (by linarith)), mem_flat.2 ((dir ht hn _).2 (by linarith))⟩
  · rintro ⟨hR, hR'⟩
    have h1 : s R = R := by rw [formula hs hm hR, vsub_self]; simp
    rw [h1, formula ht hn hR', vsub_self]; simp

/-- Step 3, the composite computed from a common point `O`. -/
theorem from_common_point (hs : IsReflectionIn s (flat P₀ U)) (ht : IsReflectionIn t (flat Q₀ W))
    (hm : IsUnitNormal m U) (hn : IsUnitNormal n W) {O : X} (hO : O ∈ flat P₀ U)
    (hO' : O ∈ flat Q₀ W) (v : V) :
    t (s (v +ᵥ O)) = (v - (2 * ⟪m, v⟫) • m - (2 * ⟪n, v⟫) • n + (4 * ⟪m, v⟫ * ⟪n, m⟫) • n) +ᵥ O := by
  rw [formula ht hn hO', formula hs hm hO, vadd_vsub, vadd_vadd (_ • m), vadd_vsub, vadd_vadd,
    inner_add_right, inner_smul_right]
  congr 1
  module

/-- Step 3: the reflections commute exactly if the normal vectors are perpendicular. -/
theorem commute_iff [FiniteDimensional ℝ V] (hU : finrank ℝ U + 1 = finrank ℝ V)
    (hW : finrank ℝ W + 1 = finrank ℝ V) (hne : flat P₀ U ≠ flat Q₀ W)
    (hs : IsReflectionIn s (flat P₀ U)) (ht : IsReflectionIn t (flat Q₀ W))
    (hm : IsUnitNormal m U) (hn : IsUnitNormal n W) : t ∘ s = s ∘ t ↔ ⟪m, n⟫ = 0 := by
  by_cases hUW : Parallel U W
  · obtain rfl : U = W := hUW.elim (fun h => Submodule.eq_of_le_of_finrank_eq h (by omega))
      fun h => (Submodule.eq_of_le_of_finrank_eq h (by omega)).symm
    have hP := self_mem_flat P₀ U
    constructor
    · -- the translations by `2 (Q - P)` and by `-2 (Q - P)` are different
      intro h
      exfalso
      obtain ⟨Q, ⟨hQ, hQP⟩, -⟩ := existsUnique_foot ht hn P₀
      have hPQ : ∀ w ∈ U, ⟪P₀ -ᵥ Q, w⟫ = 0 := fun w hw => by
        rw [← neg_vsub_eq_vsub_rev, inner_neg_left, hQP w hw, neg_zero]
      have h1 := congrFun h P₀
      rw [Function.comp_apply, Function.comp_apply, parallel_mirrors hs ht hn hP hQ hQP,
        parallel_mirrors ht hs hn hQ hP hPQ] at h1
      have h2 := vadd_right_cancel P₀ h1
      have h3 : (4 : ℝ) • (Q -ᵥ P₀) = 0 := by
        rw [← neg_vsub_eq_vsub_rev Q P₀] at h2
        rw [← sub_eq_zero] at h2
        rw [← h2]; module
      have h4 : Q = P₀ := vsub_eq_zero_iff_eq.1 ((smul_eq_zero.1 h3).resolve_left (by norm_num))
      exact hne (by rw [flat_eq_of_mem hQ, h4])
    · -- `m` is a multiple of `n`, so `m · n` is not 0
      intro h
      have h1 := multiple ht hn hm.2
      rw [real_inner_comm, h, zero_smul] at h1
      exact absurd h1 hm.ne_zero
  · -- a common point `O`
    have hsup : U ⊔ W = ⊤ := by
      have hlt : W < U ⊔ W := right_lt_sup.2 fun h => hUW (Or.inl h)
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt
      have h2 := Submodule.finrank_le (U ⊔ W)
      exact Submodule.eq_top_of_finrank_eq (by omega)
    obtain ⟨O, hO, hO'⟩ := meet_of_sup_eq_top P₀ Q₀ hsup
    have key : t ∘ s = s ∘ t ↔ ∀ v : V, ⟪m, n⟫ • (⟪m, v⟫ • n - ⟪n, v⟫ • m) = 0 := by
      have each : ∀ v : V, t (s (v +ᵥ O)) = s (t (v +ᵥ O)) ↔
          ⟪m, n⟫ • (⟪m, v⟫ • n - ⟪n, v⟫ • m) = 0 := fun v => by
        rw [from_common_point hs ht hm hn hO hO', from_common_point ht hs hn hm hO' hO,
          vadd_right_cancel_iff, ← sub_eq_zero, real_inner_comm m n]
        rw [← smul_eq_zero_iff_right (r := (4 : ℝ)) (m := ⟪m, n⟫ • _) (by norm_num)]
        constructor <;> intro h <;> rw [← h] <;> module
      constructor
      · exact fun h v => (each v).1 (congrFun h _)
      · intro h
        funext R
        have := (each (R -ᵥ O)).2 (h _)
        rwa [vsub_vadd] at this
    rw [key]
    constructor
    · intro h
      refine (smul_eq_zero.1 (h m)).resolve_right fun h1 => ?_
      -- for `v = m` the bracket is `n - (n · m) m`, which is not 0
      have h2 := (coefficients hs hm hn hUW (sub_eq_zero.1 h1).symm).2
      rw [hm.inner_self] at h2
      exact one_ne_zero h2
    · intro h v
      rw [h, zero_smul]

end

/-- **x.geo.motions.two-mirrors.solution.** Let `s` and `t` be the reflections in two different
hyperplanes `G = P₀ + U` and `H = Q₀ + W`. -/
theorem two_mirrors [FiniteDimensional ℝ V] (P₀ Q₀ : X) (U W : Submodule ℝ V)
    (hU : finrank ℝ U + 1 = finrank ℝ V) (hW : finrank ℝ W + 1 = finrank ℝ V)
    (hne : flat P₀ U ≠ flat Q₀ W) {s t : X → X} (hs : IsReflectionIn s (flat P₀ U))
    (ht : IsReflectionIn t (flat Q₀ W)) :
    -- (a) if `G` and `H` are parallel, `t ∘ s` is the translation by `2 (Q - P)`, where `P` is any
    -- point of `G` and `Q` the point of `H` for which `Q - P` is perpendicular to `H`
    (Parallel U W → ∀ P ∈ flat P₀ U,
      (∃! Q, Q ∈ flat Q₀ W ∧ ∀ w ∈ W, ⟪Q -ᵥ P, w⟫ = 0) ∧
      ∀ Q ∈ flat Q₀ W, (∀ w ∈ W, ⟪Q -ᵥ P, w⟫ = 0) →
        ∀ R, (t ∘ s) R = (2 : ℝ) • (Q -ᵥ P) +ᵥ R) ∧
    -- (b) if they are not parallel, `t ∘ s` fixes exactly the points of `G ∩ H`
    (¬ Parallel U W → {R | (t ∘ s) R = R} = flat P₀ U ∩ flat Q₀ W) ∧
    -- (c) `s` and `t` commute exactly if the normal vectors are perpendicular; there are normal
    -- vectors, and it does not matter which ones are taken
    (∃ m n : V, m ≠ 0 ∧ n ≠ 0 ∧ (∀ u ∈ U, ⟪m, u⟫ = 0) ∧ ∀ w ∈ W, ⟪n, w⟫ = 0) ∧
    ∀ m n : V, m ≠ 0 → n ≠ 0 → (∀ u ∈ U, ⟪m, u⟫ = 0) → (∀ w ∈ W, ⟪n, w⟫ = 0) →
      (t ∘ s = s ∘ t ↔ ⟪m, n⟫ = 0) := by
  obtain ⟨m, hm⟩ := exists_unitNormal hU
  obtain ⟨n, hn⟩ := exists_unitNormal hW
  refine ⟨fun hUW P hP => ⟨existsUnique_foot ht hn P, fun Q hQ hQP => ?_⟩,
    fun hUW => Set.ext fun R => fixed_points hs ht hm hn hUW R,
    ⟨m, n, hm.ne_zero, hn.ne_zero, hm.2, hn.2⟩, fun m' n' hm' hn' hmU hnW => ?_⟩
  · obtain rfl : U = W := hUW.elim (fun h => Submodule.eq_of_le_of_finrank_eq h (by omega))
      fun h => (Submodule.eq_of_le_of_finrank_eq h (by omega)).symm
    exact parallel_mirrors hs ht hn hP hQ hQP
  · have unit : ∀ {x : V} {S : Submodule ℝ V}, x ≠ 0 → (∀ u ∈ S, ⟪x, u⟫ = 0) →
        IsUnitNormal (‖x‖⁻¹ • x) S := fun hx h =>
      ⟨norm_smul_inv_norm hx, fun u hu => by rw [real_inner_smul_left, h u hu, mul_zero]⟩
    rw [commute_iff hU hW hne hs ht (unit hm' hmU) (unit hn' hnW), real_inner_smul_left,
      real_inner_smul_right]
    simp [hm', hn']

end Arche.Lessons.First.G1Motions.TwoMirrors
