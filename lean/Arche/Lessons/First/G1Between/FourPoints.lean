import Arche.Lessons.First.G1Between.Sides
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

/-!
Four points of a plane, no three of them on one line. The four points are `P 0, ..., P 3`.
-/

namespace Arche.Lessons.First.G1Between.FourPoints

open Arche.Lessons.First.G1Affine.Frames Sides

section Definitions
variable (K : Type*) {V X : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  [AddTorsor V X]

/-- The three points lie on one line `Q + U`. -/
def OnLine (A B C : X) : Prop :=
  ∃ (Q : X) (U : Submodule K V), Module.finrank K U = 1 ∧
    A ∈ flat Q U ∧ B ∈ flat Q U ∧ C ∈ flat Q U

/-- Statement (i) for the point `P_i`: it lies in the convex hull of the other three. -/
def InHull (P : Fin 4 → X) (i : Fin 4) : Prop := P i ∈ hull K (P '' {i}ᶜ)

/-- Statement (ii) for the division `D` of the four indices: `D = {{i, j}, {k, l}}`, where
`i, j, k, l` are the four indices, and `[P_i, P_j]` and `[P_k, P_l]` have a common point. -/
def Crossing (P : Fin 4 → X) (D : Finset (Finset (Fin 4))) : Prop :=
  ∃ i j k l : Fin 4, [i, j, k, l].Nodup ∧ D = {{i, j}, {k, l}} ∧
    (segment K (P i) (P j) ∩ segment K (P k) (P l)).Nonempty

variable {K}

/-- `c_1 + ... + c_4 = 0` and `c_1 P_1 + ... + c_4 P_4 = 0`, computed from any origin. -/
def IsRel (P : Fin 4 → X) (c : Fin 4 → K) : Prop :=
  ∑ i, c i = 0 ∧ ∀ O : X, ∑ i, c i • (P i -ᵥ O) = (0 : V)

end Definitions

section Indices

theorem mem_of_nodup :
    ∀ i j k l : Fin 4, [i, j, k, l].Nodup → ∀ a, a = i ∨ a = j ∨ a = k ∨ a = l := by
  decide

theorem others : ∀ i : Fin 4, ∃ j k l, [i, j, k, l].Nodup := by decide

/-- A sum over the four indices, written in another order. -/
theorem sum_four {A : Type*} [AddCommMonoid A] {i j k l : Fin 4} (h : [i, j, k, l].Nodup)
    (g : Fin 4 → A) : ∑ a, g a = g i + g j + g k + g l := by
  have hu : (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
    ext a; simpa using mem_of_nodup i j k l h a
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩ := h
  rw [hu, Finset.sum_insert (by simp [h1, h2, h3]), Finset.sum_insert (by simp [h4, h5]),
    Finset.sum_insert (by simpa using h6), Finset.sum_singleton]
  simp only [add_assoc]

end Indices

section Relation
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- If the numbers have the sum 0, the vector may be computed from one origin. -/
theorem isRel_of_origin {P : Fin 4 → X} {c : Fin 4 → K} (h : ∑ i, c i = 0) (O : X)
    (hO : ∑ i, c i • (P i -ᵥ O) = (0 : V)) : IsRel P c := by
  refine ⟨h, fun O' => ?_⟩
  have : ∀ i, c i • (P i -ᵥ O') = c i • (P i -ᵥ O) + c i • (O -ᵥ O') := fun i => by
    rw [← smul_add, vsub_add_vsub_cancel]
  simp only [this, Finset.sum_add_distrib, hO, ← Finset.sum_smul, h, zero_smul, add_zero]

/-- In a plane every vector lies in a subspace of dimension 1. -/
theorem exists_line (hd : HasDim K V 2) (w : V) :
    ∃ U : Submodule K V, Module.finrank K U = 1 ∧ w ∈ U := by
  by_cases hw : w = 0
  · have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by rw [hd.2]; norm_num)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨K ∙ v, finrank_span_singleton hv, hw ▸ Submodule.zero_mem _⟩
  · exact ⟨K ∙ w, finrank_span_singleton hw, Submodule.mem_span_singleton_self w⟩

/-- Three points that satisfy a relation, not all of whose coefficients are 0, lie on one line. -/
theorem three_points (hd : HasDim K V 2) {A B C : X} (h : ¬ OnLine K A B C) {a b c : K}
    (hs : a + b + c = 0) (hv : ∀ O : X, a • (A -ᵥ O) + b • (B -ᵥ O) + c • (C -ᵥ O) = (0 : V)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : b • (B -ᵥ A) + c • (C -ᵥ A) = (0 : V) := by simpa using hv A
  have on : ∀ U : Submodule K V, Module.finrank K U = 1 → B -ᵥ A ∈ U → C -ᵥ A ∈ U → False :=
    fun U hU hB hC => h ⟨A, U, hU, ⟨0, U.zero_mem, (zero_vadd _ _).symm⟩,
      ⟨_, hB, (vsub_vadd _ _).symm⟩, ⟨_, hC, (vsub_vadd _ _).symm⟩⟩
  have hc : c = 0 := by
    by_contra hc
    obtain ⟨U, hU, hB⟩ := exists_line hd (B -ᵥ A : V)
    refine on U hU hB ((U.smul_mem_iff hc).1 ?_)
    rw [eq_neg_of_add_eq_zero_right h1]
    exact U.neg_mem (U.smul_mem _ hB)
  have hb : b = 0 := by
    by_contra hb
    obtain ⟨U, hU, hC⟩ := exists_line hd (C -ᵥ A : V)
    refine on U hU ((U.smul_mem_iff hb).1 ?_) hC
    rw [eq_neg_of_add_eq_zero_left h1]
    exact U.neg_mem (U.smul_mem _ hC)
  exact ⟨by simpa [hb, hc] using hs, hb, hc⟩

/-- Step 1, existence: the four points are not independent, because the plane has the dimension 2. -/
theorem exists_rel (hd : HasDim K V 2) (P : Fin 4 → X) : ∃ c : Fin 4 → K, IsRel P c ∧ c ≠ 0 := by
  have := hd.1
  have hnot : ¬ LinearIndependent K fun i : Fin 3 => (P i.succ -ᵥ P 0 : V) := fun h => by
    have := h.fintype_card_le_finrank
    rw [hd.2, Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnot
  refine ⟨Fin.cons (-∑ i, g i) g, isRel_of_origin (by simp [Fin.sum_univ_succ]) (P 0) ?_,
    fun h => hi (by simpa using congrFun h i.succ)⟩
  rw [Fin.sum_univ_succ]
  simpa using hg

variable {P : Fin 4 → X}

/-- Step 1: if one coefficient is 0, all are. -/
theorem rel_zero (hd : HasDim K V 2)
    (hP : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ¬ OnLine K (P i) (P j) (P k)) {c : Fin 4 → K}
    (hc : IsRel P c) {i : Fin 4} (hi : c i = 0) : c = 0 := by
  obtain ⟨j, k, l, hn⟩ : ∃ j k l, [i, j, k, l].Nodup := others i
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
  obtain ⟨-, ⟨h4, h5⟩, h6, -⟩ := hn'
  obtain ⟨hj, hk, hl⟩ := three_points hd (hP j k l h4 h5 h6) (a := c j) (b := c k) (c := c l)
    (by simpa [sum_four hn, hi] using hc.1)
    (fun O => by simpa [sum_four hn, hi] using hc.2 O)
  funext a
  rcases mem_of_nodup i j k l hn a with rfl | rfl | rfl | rfl <;> assumption

theorem rel_ne_zero (hd : HasDim K V 2)
    (hP : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ¬ OnLine K (P i) (P j) (P k)) {c : Fin 4 → K}
    (hc : IsRel P c) (h0 : c ≠ 0) (i : Fin 4) : c i ≠ 0 := fun h => h0 (rel_zero hd hP hc h)

/-- Step 1, uniqueness: every other relation `d` is a multiple of `c`, because the last number of
`d - (d_4 / c_4) c` is 0. -/
theorem rel_multiple (hd : HasDim K V 2)
    (hP : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ¬ OnLine K (P i) (P j) (P k)) {c d : Fin 4 → K}
    (hc : IsRel P c) (h0 : c ≠ 0) (hr : IsRel P d) : ∃ r : K, ∀ i, d i = r * c i := by
  have h3 := rel_ne_zero hd hP hc h0 3
  refine ⟨d 3 / c 3, fun i => ?_⟩
  have h : IsRel P fun i => d i - d 3 / c 3 * c i := by
    refine ⟨by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc.1, hr.1]; simp, fun O => ?_⟩
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hc.2 O, hr.2 O]
    simp
  exact sub_eq_zero.1 (congrFun (rel_zero hd hP h (i := 3) (by field_simp; simp)) i)

end Relation

section Cases
variable {K V X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddTorsor V X] {P : Fin 4 → X}

/-- Step 2, first case: `P_i` is the average of the others with the weights `-c_j / c_i`. -/
theorem inHull_of_signs {c : Fin 4 → K} (hc : IsRel P c) {i : Fin 4} (hi : 0 < c i)
    (hj : ∀ j, j ≠ i → c j < 0) : InHull K P i := by
  refine (mem_hull_image P _ _).2 ⟨fun j => if j = i then 0 else -c j / c i, fun j => ?_,
    fun j hj => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact le_rfl
    · exact div_nonneg (neg_nonneg.2 (hj j h).le) hi.le
  · have : j = i := by simpa using hj
    simp [this]
  · have he : (fun j => if j = i then 0 else -c j / c i) =
        fun j => (if j = i then 1 else 0) - (c i)⁻¹ * c j := by
      funext j
      split_ifs with h
      · rw [h, inv_mul_cancel₀ hi.ne', sub_self]
      · rw [zero_sub, neg_div, div_eq_inv_mul]
    rw [he]
    refine isCoord_of_origin ?_ (P i) ?_
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc.1]; simp
    · simp only [Arche.Developments.PointsWithoutOrigin.Claim2.average, sub_smul, mul_smul,
        Finset.sum_sub_distrib, ← Finset.smul_sum, hc.2 (P i)]
      simp

/-- Step 2, second case: with `s = c_i + c_j = -c_k - c_l` the point
`(c_i / s) P_i + (c_j / s) P_j = (-c_k / s) P_k + (-c_l / s) P_l` lies on both segments. -/
theorem crossing_of_signs {c : Fin 4 → K} (hc : IsRel P c) {i j k l : Fin 4}
    (hn : [i, j, k, l].Nodup) (hi : 0 < c i) (hj : 0 < c j) (hk : c k < 0) (hl : c l < 0) :
    Crossing K P {{i, j}, {k, l}} := by
  have hs : 0 < c i + c j := add_pos hi hj
  have h1 := hc.1
  rw [sum_four hn] at h1
  refine ⟨i, j, k, l, hn, rfl, AffineMap.lineMap (P i) (P j) (c j / (c i + c j)),
    ⟨_, (div_pos hj hs).le, (div_le_one hs).2 (by linarith), rfl⟩,
    ⟨-c l / (c i + c j), (div_pos (neg_pos.2 hl) hs).le, (div_le_one hs).2 (by linarith), ?_⟩⟩
  -- computed from the origin `P_k`, both points are `P_k + (-c_l / s) (P_l - P_k)`
  have h2 := hc.2 (P k)
  rw [sum_four hn, vsub_self, smul_zero, add_zero] at h2
  have h3 : c i • (P i -ᵥ P k) + c j • (P j -ᵥ P k) = (-c l) • (P l -ᵥ P k : V) := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h2
  have h4 : c i / (c i + c j) = 1 - c j / (c i + c j) := by field_simp; ring
  rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, ← vsub_left_cancel_iff (p := P k),
    vadd_vsub_assoc,
    vadd_vsub, div_eq_inv_mul (-c l), mul_smul, ← h3, smul_add, smul_smul, smul_smul,
    ← div_eq_inv_mul, ← div_eq_inv_mul, h4, ← vsub_sub_vsub_cancel_right (P j) (P i) (P k)]
  module

/-- Step 2: one of the statements is true. After multiplying by `-1` if necessary, one coefficient is
positive and three are negative, or there are two of each. -/
theorem one_holds {c : Fin 4 → K} (hc : IsRel P c) (h0 : ∀ i, c i ≠ 0) :
    (∃ i, InHull K P i) ∨ ∃ D, Crossing K P D := by
  have hneg : IsRel P (-c) := ⟨by simp [hc.1], fun O => by simp [neg_smul, hc.2 O]⟩
  have h1 := hc.1
  rw [Fin.sum_univ_four] at h1
  have pos : ∀ i, 0 < c i → (∀ j, j ≠ i → c j < 0) → ∃ i, InHull K P i := fun i hi hj =>
    ⟨i, inHull_of_signs hc hi hj⟩
  have neg : ∀ i, c i < 0 → (∀ j, j ≠ i → 0 < c j) → ∃ i, InHull K P i := fun i hi hj =>
    ⟨i, inHull_of_signs hneg (neg_pos.2 hi) fun j h => neg_neg_iff_pos.2 (hj j h)⟩
  have two : ∀ i j k l, [i, j, k, l].Nodup → 0 < c i → 0 < c j → c k < 0 → c l < 0 →
      ∃ D, Crossing K P D := fun i j k l hn hi hj hk hl => ⟨_, crossing_of_signs hc hn hi hj hk hl⟩
  rcases (h0 0).lt_or_gt with a | a <;> rcases (h0 1).lt_or_gt with b | b <;>
    rcases (h0 2).lt_or_gt with d | d <;> rcases (h0 3).lt_or_gt with e | e
  · linarith
  · exact .inl (pos 3 e fun j hj => by fin_cases j <;> first | assumption | exact absurd rfl hj)
  · exact .inl (pos 2 d fun j hj => by fin_cases j <;> first | assumption | exact absurd rfl hj)
  · exact .inr (two 2 3 0 1 (by decide) d e a b)
  · exact .inl (pos 1 b fun j hj => by fin_cases j <;> first | assumption | exact absurd rfl hj)
  · exact .inr (two 1 3 0 2 (by decide) b e a d)
  · exact .inr (two 1 2 0 3 (by decide) b d a e)
  · exact .inl (neg 0 a fun j hj => by fin_cases j <;> first | assumption | exact absurd rfl hj)
  · exact .inl (pos 0 a fun j hj => by fin_cases j <;> first | assumption | exact absurd rfl hj)
  · exact .inr (two 0 3 1 2 (by decide) a e b d)
  · exact .inr (two 0 2 1 3 (by decide) a d b e)
  · exact .inl (neg 1 b fun j hj => by fin_cases j <;> first | assumption | exact absurd rfl hj)
  · exact .inr (two 0 1 2 3 (by decide) a b d e)
  · exact .inl (neg 2 d fun j hj => by fin_cases j <;> first | assumption | exact absurd rfl hj)
  · exact .inl (neg 3 e fun j hj => by fin_cases j <;> first | assumption | exact absurd rfl hj)
  · linarith

/-- Step 3, first half: subtract the average from `P_i`. One coefficient is 1 and the others are at
most 0. -/
theorem rel_of_inHull {i : Fin 4} (h : InHull K P i) :
    ∃ d : Fin 4 → K, IsRel P d ∧ d i = 1 ∧ ∀ j, j ≠ i → d j ≤ 0 := by
  obtain ⟨l, hl, hs, hl1, hR⟩ := (mem_hull_image P _ _).1 h
  have hi : l i = 0 := hs i (by simp)
  refine ⟨fun j => (if j = i then 1 else 0) - l j,
    isRel_of_origin (by simp [Finset.sum_sub_distrib, hl1]) (P i) ?_, by simp [hi],
    fun j hj => by simpa [hj] using hl j⟩
  have h2 := congrArg (· -ᵥ P i) (hR (P i))
  simp only [Arche.Developments.PointsWithoutOrigin.Claim2.average, vadd_vsub, vsub_self] at h2
  simp [sub_smul, Finset.sum_sub_distrib, ← h2]

/-- Step 3, second half: subtract the two expressions for the common point. -/
theorem rel_of_crossing {i j k l : Fin 4} (hn : [i, j, k, l].Nodup)
    (h : (segment K (P i) (P j) ∩ segment K (P k) (P l)).Nonempty) :
    ∃ d : Fin 4 → K, IsRel P d ∧ d ≠ 0 ∧ 0 ≤ d i ∧ 0 ≤ d j ∧ d k ≤ 0 ∧ d l ≤ 0 := by
  obtain ⟨R, ⟨t, t0, t1, ht⟩, ⟨u, u0, u1, hu⟩⟩ := h
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩ := hn'
  let d : Fin 4 → K := fun a =>
    if a = i then 1 - t else if a = j then t else if a = k then -(1 - u) else -u
  have di : d i = 1 - t := by simp [d]
  have dj : d j = t := by simp [d, Ne.symm h1]
  have dk : d k = -(1 - u) := by simp [d, Ne.symm h2, Ne.symm h4]
  have dl : d l = -u := by simp [d, Ne.symm h3, Ne.symm h5, Ne.symm h6]
  refine ⟨d, isRel_of_origin (by rw [sum_four hn, di, dj, dk, dl]; ring) R ?_, fun h0 => ?_,
    by rw [di]; linarith, by rw [dj]; exact t0, by rw [dk]; linarith, by rw [dl]; linarith⟩
  · have e1 : (1 - t) • (P i -ᵥ R) + t • (P j -ᵥ R) = (0 : V) := by
      have := (isCoord_lineMap (P i) (P j) (sub_add_cancel 1 t)).2 R
      rw [← ht, eq_comm, Arche.Developments.PointsWithoutOrigin.Claim2.average,
        Arche.Developments.PointsWithoutOrigin.Claim2.shift_eq_self] at this
      simpa [Fin.sum_univ_two] using this
    have e2 : (1 - u) • (P k -ᵥ R) + u • (P l -ᵥ R) = (0 : V) := by
      have := (isCoord_lineMap (P k) (P l) (sub_add_cancel 1 u)).2 R
      rw [← hu, eq_comm, Arche.Developments.PointsWithoutOrigin.Claim2.average,
        Arche.Developments.PointsWithoutOrigin.Claim2.shift_eq_self] at this
      simpa [Fin.sum_univ_two] using this
    rw [sum_four hn, di, dj, dk, dl, e1, zero_add, neg_smul, neg_smul, ← neg_add, e2, neg_zero]
  · have hi : d i = 0 := by simp [h0]
    have hj : d j = 0 := by simp [h0]
    rw [di] at hi
    rw [dj] at hj
    linarith

/-- `c_a` and `c_b` have the same sign. -/
def Same (c : Fin 4 → K) (a b : Fin 4) : Prop := 0 < c a * c b

open Classical in
/-- The sets of indices whose coefficients have the same sign. -/
noncomputable def parts (c : Fin 4 → K) : Finset (Finset (Fin 4)) :=
  Finset.univ.image fun a => Finset.univ.filter fun b => Same c a b

/-- By Step 1 a relation `d` that is not 0 is a multiple of `c`. So no `d_a` is 0, and two of the
`d_a` have the same sign exactly when the two `c_a` have. -/
theorem same_iff (hd : HasDim K V 2)
    (hP : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ¬ OnLine K (P i) (P j) (P k)) {c d : Fin 4 → K}
    (hc : IsRel P c) (h0 : c ≠ 0) (hr : IsRel P d) (hd0 : d ≠ 0) :
    (∀ a, d a ≠ 0) ∧ ∀ a b, Same c a b ↔ 0 < d a * d b := by
  obtain ⟨r, h⟩ := rel_multiple hd hP hc h0 hr
  refine ⟨rel_ne_zero hd hP hr hd0, fun a b => ?_⟩
  have hr0 : r ≠ 0 := fun h' => hd0 (funext fun i => by simp [h, h'])
  rw [h a, h b, show r * c a * (r * c b) = r * r * (c a * c b) by ring]
  exact (mul_pos_iff_of_pos_left (mul_self_pos.2 hr0)).symm

/-- Step 3: if `P_i` lies in the hull of the others, then `c_i` is the one coefficient whose sign is
different from the others. -/
theorem signs_of_inHull (hd : HasDim K V 2)
    (hP : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ¬ OnLine K (P i) (P j) (P k)) {c : Fin 4 → K}
    (hc : IsRel P c) (h0 : c ≠ 0) {i : Fin 4} (h : InHull K P i) :
    (∀ a, a ≠ i → ¬ Same c i a) ∧ ∀ a b, a ≠ i → b ≠ i → Same c a b := by
  obtain ⟨d, hr, hi, hj⟩ := rel_of_inHull h
  obtain ⟨hne, hs⟩ := same_iff hd hP hc h0 hr fun h' => by simp [h'] at hi
  refine ⟨fun a ha => ?_, fun a b ha hb => (hs a b).2 ?_⟩
  · rw [hs, hi, one_mul]
    exact (hj a ha).not_gt
  · exact mul_pos_of_neg_of_neg ((hj a ha).lt_of_ne (hne a)) ((hj b hb).lt_of_ne (hne b))

/-- Step 3: if the segments of the division `D` have a common point, then every sign occurs twice,
and `D` is the division by signs. -/
theorem signs_of_crossing (hd : HasDim K V 2)
    (hP : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ¬ OnLine K (P i) (P j) (P k)) {c : Fin 4 → K}
    (hc : IsRel P c) (h0 : c ≠ 0) {D : Finset (Finset (Fin 4))} (h : Crossing K P D) :
    (∀ a, ∃ b, b ≠ a ∧ Same c a b) ∧ D = parts c := by
  classical
  obtain ⟨i, j, k, l, hn, rfl, h⟩ := h
  obtain ⟨d, hr, hd0, hi, hj, hk, hl⟩ := rel_of_crossing hn h
  obtain ⟨hne, hs⟩ := same_iff hd hP hc h0 hr hd0
  replace hi := hi.lt_of_ne (hne i).symm
  replace hj := hj.lt_of_ne (hne j).symm
  replace hk := hk.lt_of_ne (hne k)
  replace hl := hl.lt_of_ne (hne l)
  have all := mem_of_nodup i j k l hn
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩ := hn'
  have hpos : ∀ a, 0 < d a → (Finset.univ.filter fun b => Same c a b) = {i, j} := by
    intro a ha
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hs, mul_pos_iff_of_pos_left ha]
    rcases all b with rfl | rfl | rfl | rfl
    · simp [hi]
    · simp [hj]
    · simp [hk.not_gt, Ne.symm h2, Ne.symm h4]
    · simp [hl.not_gt, Ne.symm h3, Ne.symm h5]
  have hneg : ∀ a, d a < 0 → (Finset.univ.filter fun b => Same c a b) = {k, l} := by
    intro a ha
    have hm : ∀ b, 0 < d a * d b ↔ d b < 0 := fun b =>
      ⟨fun h => by
        by_contra hb
        exact (mul_nonpos_of_nonpos_of_nonneg ha.le (not_lt.1 hb)).not_gt h,
        mul_pos_of_neg_of_neg ha⟩
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hs, hm]
    rcases all b with rfl | rfl | rfl | rfl
    · simp [hi.not_gt, h2, h3]
    · simp [hj.not_gt, h4, h5]
    · simp [hk]
    · simp [hl]
  constructor
  · intro a
    rcases all a with rfl | rfl | rfl | rfl
    · exact ⟨j, Ne.symm h1, (hs _ _).2 (mul_pos hi hj)⟩
    · exact ⟨i, h1, (hs _ _).2 (mul_pos hj hi)⟩
    · exact ⟨l, Ne.symm h6, (hs _ _).2 (mul_pos_of_neg_of_neg hk hl)⟩
    · exact ⟨k, h6, (hs _ _).2 (mul_pos_of_neg_of_neg hl hk)⟩
  · ext S
    simp only [parts, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨i, hpos i hi⟩
      · exact ⟨k, hneg k hk⟩
    · rintro ⟨a, rfl⟩
      rcases (hne a).lt_or_gt with ha | ha
      · exact .inr (hneg a ha)
      · exact .inl (hpos a ha)

/-- Certifies `x.geo.between.four-points.solution`. The space is a plane, and no three of the four
points lie on one line. -/
theorem four_points (hd : HasDim K V 2) (P : Fin 4 → X)
    (hP : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → ¬ OnLine K (P i) (P j) (P k)) :
    -- exactly one of (i) and (ii) is true
    ((∃ i, InHull K P i) ∨ ∃ D, Crossing K P D) ∧
    ¬ ((∃ i, InHull K P i) ∧ ∃ D, Crossing K P D) ∧
    -- there is at most one such point, and at most one such division
    (∀ i j, InHull K P i → InHull K P j → i = j) ∧
    ∀ D D', Crossing K P D → Crossing K P D' → D = D' := by
  obtain ⟨c, hc, h0⟩ := exists_rel hd P
  refine ⟨one_holds hc (rel_ne_zero hd hP hc h0), ?_, fun i j hi hj => ?_, fun D D' h h' => ?_⟩
  · rintro ⟨⟨i, hi⟩, D, hD⟩
    obtain ⟨b, hb, hs⟩ := (signs_of_crossing hd hP hc h0 hD).1 i
    exact (signs_of_inHull hd hP hc h0 hi).1 b hb hs
  · by_contra hij
    -- a third index `a`: the signs of `c_j` and `c_a` are equal and different
    obtain ⟨a, hai, haj⟩ : ∃ a, a ≠ i ∧ a ≠ j := by
      clear hi hj hij; revert i j; decide
    exact (signs_of_inHull hd hP hc h0 hj).1 a haj
      ((signs_of_inHull hd hP hc h0 hi).2 j a (Ne.symm hij) hai)
  · rw [(signs_of_crossing hd hP hc h0 h).2, (signs_of_crossing hd hP hc h0 h').2]

end Cases

end Arche.Lessons.First.G1Between.FourPoints
