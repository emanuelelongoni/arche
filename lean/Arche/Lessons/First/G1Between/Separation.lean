import Arche.Lessons.Convex.Separation
import Arche.Lessons.First.G1Affine.Frames

set_option autoImplicit false

/-!
A hyperplane between two convex sets without a common point.

`X` is an affine space with the direction `V` of finite dimension `n` over the real numbers. A frame
is a list of `n + 1` independent points, as in `G1Affine.Frames`. The argument is made in
`EuclideanSpace ℝ (Fin n)`, that is, in the coordinates of a frame, and then carried back to `X`.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace Arche.Lessons.First.G1Between.Separation

open Arche.Lessons.First.G1Affine.Frames (Independent HasDim frameBasis frameBasis_apply)

/-! ### The argument in coordinates -/

section Coordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A B : Set E}

/-- The set `M` of all differences `b - a`. -/
def differences (A B : Set E) : Set E := {m | ∃ a ∈ A, ∃ b ∈ B, m = b - a}

/-- Step 1: `M` is convex, not empty and does not contain `0`, and the space has two points. -/
theorem differences_props (cA : Convex ℝ A) (cB : Convex ℝ B) (nA : A.Nonempty) (nB : B.Nonempty)
    (d : Disjoint A B) :
    Convex ℝ (differences A B) ∧ (differences A B).Nonempty ∧ (0 : E) ∉ differences A B ∧
      Nontrivial E := by
  have h0 : (0 : E) ∉ differences A B := by
    rintro ⟨a, ha, b, hb, h⟩
    have : b = a := sub_eq_zero.1 h.symm
    exact Set.disjoint_left.1 d ha (this ▸ hb)
  obtain ⟨a, ha⟩ := nA
  obtain ⟨b, hb⟩ := nB
  refine ⟨?_, ⟨b - a, a, ha, b, hb, rfl⟩, h0, ⟨a, b, ?_⟩⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨a', ha', b', hb', rfl⟩ s t hs ht hst
    exact ⟨s • a + t • a', cA ha ha' hs ht hst, s • b + t • b', cB hb hb' hs ht hst, by module⟩
  · rintro rfl
    exact Set.disjoint_left.1 d ha hb

/-- The set of all lists of `k` weights: numbers at least `0` with the sum `1`. -/
def weights (k : ℕ) : Set (Fin k → ℝ) := {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}

/-- The set of all lists of weights is closed and lies in a cube, so it is compact. -/
theorem weights_compact (k : ℕ) : IsCompact (weights k) := by
  refine (isCompact_univ_pi fun _ : Fin k => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun l hl i _ => ⟨hl.1 i, ?_⟩
  · have : weights k = (⋂ i, {l | 0 ≤ l i}) ∩ {l | ∑ i, l i = 1} := by ext; simp [weights]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · rw [← hl.2]
    exact Finset.single_le_sum (fun j _ => hl.1 j) (Finset.mem_univ i)

/-- The hull of finitely many points, as the image of the set of all lists of weights. -/
theorem hull_compact {k : ℕ} (m : Fin k → E) :
    IsCompact ((fun l : Fin k → ℝ => ∑ i, l i • m i) '' weights k) :=
  (weights_compact k).image (by fun_prop)

/-- Step 2: for finitely many vectors of `M` there is one direction. -/
theorem finite_direction [FiniteDimensional ℝ E] {M : Set E} (cM : Convex ℝ M) (h0 : (0 : E) ∉ M)
    {k : ℕ} (hk : 0 < k) (m : Fin k → E) (hm : ∀ i, m i ∈ M) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ i, 0 ≤ ⟪u, m i⟫ := by
  set C := (fun l : Fin k → ℝ => ∑ i, l i • m i) '' weights k
  have mem : ∀ i, m i ∈ C := fun i =>
    ⟨Pi.single i 1, ⟨fun j => by by_cases h : j = i <;> simp [h], by simp⟩, by simp [Pi.single_apply, ite_smul]⟩
  have cC : Convex ℝ C := by
    rintro _ ⟨l, hl, rfl⟩ _ ⟨l', hl', rfl⟩ s t hs ht hst
    refine ⟨s • l + t • l', ⟨fun i => ?_, ?_⟩, ?_⟩
    · exact add_nonneg (mul_nonneg hs (hl.1 i)) (mul_nonneg ht (hl'.1 i))
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hl.2, hl'.2, hst]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, Finset.smul_sum]
  have sub : C ⊆ M := by
    rintro _ ⟨l, hl, rfl⟩
    exact cM.sum_mem (fun i _ => hl.1 i) hl.2 fun i _ => hm i
  obtain ⟨w, hw, c, h⟩ := Arche.Lessons.Convex.Separation.strictSep (hull_compact m).isClosed
    ⟨m ⟨0, hk⟩, mem _⟩ cC (fun h => h0 (sub h))
  refine ⟨-(‖w‖⁻¹ • w), ?_, fun i => ?_⟩
  · rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  · have hi := h (m i) (mem i)
    rw [inner_zero_right] at hi
    rw [inner_neg_left, real_inner_smul_left, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) (hi.1.trans hi.2).le

/-- Step 3: one direction for all of `M`, since the unit sphere is compact. -/
theorem direction [FiniteDimensional ℝ E] {M : Set E} (cM : Convex ℝ M) (h0 : (0 : E) ∉ M)
    (nM : M.Nonempty) : ∃ u : E, ‖u‖ = 1 ∧ ∀ m ∈ M, 0 ≤ ⟪u, m⟫ := by
  obtain ⟨m₀, h₀⟩ := nM
  have key := (isCompact_sphere (0 : E) 1).inter_iInter_nonempty
    (fun m : M => {u : E | 0 ≤ ⟪u, (m : E)⟫})
    (fun m => isClosed_le continuous_const (by fun_prop)) (fun s => by
      -- the finitely many vectors of `s`, and `m₀`, so that the list is not empty
      let e := s.equivFin.symm
      obtain ⟨u, hu, h⟩ := finite_direction cM h0 (Nat.succ_pos s.card)
        (Fin.cons m₀ fun i => ((e i : M) : E))
        (fun i => Fin.cases h₀ (fun i => (e i : M).2) i)
      refine ⟨u, by simpa using hu, mem_iInter₂.2 fun m hm => ?_⟩
      simpa [e] using h (s.equivFin ⟨m, hm⟩).succ)
  obtain ⟨u, hu, h⟩ := key
  exact ⟨u, by simpa using hu, fun m hm => mem_iInter.1 h ⟨m, hm⟩⟩

/-- Step 4: part (a) in coordinates, with the least upper bound `c` of the numbers `u · a`. -/
theorem weak [FiniteDimensional ℝ E] (cA : Convex ℝ A) (cB : Convex ℝ B) (nA : A.Nonempty)
    (nB : B.Nonempty) (d : Disjoint A B) :
    ∃ u : E, u ≠ 0 ∧ ∃ c : ℝ, (∀ a ∈ A, ⟪u, a⟫ - c ≤ 0) ∧ ∀ b ∈ B, 0 ≤ ⟪u, b⟫ - c := by
  obtain ⟨cM, nM, h0, -⟩ := differences_props cA cB nA nB d
  obtain ⟨u, hu, h⟩ := direction cM h0 nM
  have hab : ∀ a ∈ A, ∀ b ∈ B, ⟪u, a⟫ ≤ ⟪u, b⟫ := fun a ha b hb => by
    have := h _ ⟨a, ha, b, hb, rfl⟩
    rw [inner_sub_right] at this
    linarith
  obtain ⟨b₀, hb₀⟩ := nB
  have bdd : BddAbove ((fun a => ⟪u, a⟫) '' A) := ⟨⟪u, b₀⟫, by
    rintro _ ⟨a, ha, rfl⟩; exact hab a ha b₀ hb₀⟩
  refine ⟨u, by rintro rfl; simp at hu, sSup ((fun a => ⟪u, a⟫) '' A), fun a ha => ?_, fun b hb => ?_⟩
  · exact sub_nonpos.2 (le_csSup bdd ⟨a, ha, rfl⟩)
  · refine sub_nonneg.2 (csSup_le (nA.image _) ?_)
    rintro _ ⟨a, ha, rfl⟩
    exact hab a ha b hb

omit [InnerProductSpace ℝ E] in
/-- Step 5, first half: `M` is closed if `A` is closed and `B` is compact. -/
theorem differences_closed (hA : IsClosed A) (hB : IsCompact B) : IsClosed (differences A B) := by
  refine IsSeqClosed.isClosed fun x m hx hlim => ?_
  choose a ha b hb hab using hx
  obtain ⟨b', hb', φ, hφ, hl⟩ := hB.tendsto_subseq hb
  have la : Tendsto (a ∘ φ) atTop (𝓝 (b' - m)) := by
    have := hl.sub (hlim.comp hφ.tendsto_atTop)
    refine this.congr fun k => ?_
    simp [hab]
  exact ⟨b' - m, hA.mem_of_tendsto la (Eventually.of_forall fun k => ha _), b', hb', by abel⟩

/-- Step 5: part (b) in coordinates, with the greatest lower bound `β` of the numbers `u · b`. -/
theorem strict [FiniteDimensional ℝ E] (cA : Convex ℝ A) (cB : Convex ℝ B) (nA : A.Nonempty)
    (nB : B.Nonempty) (d : Disjoint A B) (hA : IsClosed A) (hB : IsCompact B) :
    ∃ u : E, u ≠ 0 ∧ ∃ c : ℝ, (∀ a ∈ A, ⟪u, a⟫ - c < 0) ∧ ∀ b ∈ B, 0 < ⟪u, b⟫ - c := by
  obtain ⟨cM, nM, h0, -⟩ := differences_props cA cB nA nB d
  obtain ⟨w, hw, c, h⟩ :=
    Arche.Lessons.Convex.Separation.strictSep (differences_closed hA hB) nM cM h0
  have hc : c < 0 := by
    obtain ⟨m, hm⟩ := nM
    simpa using (h m hm).2
  obtain ⟨u, hu⟩ : ∃ u, u = -w := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = -c := ⟨_, rfl⟩
  have hab : ∀ a ∈ A, ∀ b ∈ B, δ < ⟪u, b⟫ - ⟪u, a⟫ := fun a ha b hb => by
    have := (h _ ⟨a, ha, b, hb, rfl⟩).1
    rw [inner_sub_right] at this
    rw [hu, hδ, inner_neg_left, inner_neg_left]
    linarith
  obtain ⟨a₀, ha₀⟩ := nA
  have bdd : BddBelow ((fun b => ⟪u, b⟫) '' B) := ⟨⟪u, a₀⟫, by
    rintro _ ⟨b, hb, rfl⟩
    have := hab a₀ ha₀ b hb
    change ⟪u, a₀⟫ ≤ ⟪u, b⟫
    linarith⟩
  set β := sInf ((fun b => ⟪u, b⟫) '' B)
  refine ⟨u, by rw [hu]; exact neg_ne_zero.2 hw, β - δ / 2, fun a ha => ?_, fun b hb => ?_⟩
  · have : ⟪u, a⟫ + δ ≤ β := by
      refine le_csInf (nB.image _) ?_
      rintro _ ⟨b, hb, rfl⟩
      have := hab a ha b hb
      change ⟪u, a⟫ + δ ≤ ⟪u, b⟫
      linarith
    linarith
  · have : β ≤ ⟪u, b⟫ := csInf_le bdd ⟨b, hb, rfl⟩
    linarith

end Coordinates

/-! ### Frames and affine functions -/

section Frame
variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X] {n : ℕ}

/-- A set of points of an affine space is convex if it contains with `P` and `Q` all points
`(1 - t)P + tQ`, that is, `P + t(Q - P)`, with `0 ≤ t ≤ 1` (geo.between.convex). -/
def IsConvex (C : Set X) : Prop :=
  ∀ P ∈ C, ∀ Q ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t • (Q -ᵥ P : V)) +ᵥ P ∈ C

/-- The point `P_0 + x_1 (P_1 - P_0) + ... + x_n (P_n - P_0)` with the coordinates `x` in the
frame `P`. -/
def point (P : Fin (n + 1) → X) (x : EuclideanSpace ℝ (Fin n)) : X :=
  (∑ i, x i • (P i.succ -ᵥ P 0 : V)) +ᵥ P 0

/-- The set is closed in the coordinates of the frame `P`. -/
def ClosedIn (P : Fin (n + 1) → X) (S : Set X) : Prop := IsClosed (point P ⁻¹' S)

/-- The set is compact in the coordinates of the frame `P`. -/
def CompactIn (P : Fin (n + 1) → X) (S : Set X) : Prop := IsCompact (point P ⁻¹' S)

/-- The affine bijection from the coordinates of a frame to the points. -/
noncomputable def chart {P : Fin (n + 1) → X} (hd : HasDim ℝ V n) (hP : Independent ℝ P) :
    EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] X :=
  ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans (frameBasis hd hP).equivFun.symm).toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ (P 0))

theorem chart_apply {P : Fin (n + 1) → X} (hd : HasDim ℝ V n) (hP : Independent ℝ P)
    (x : EuclideanSpace ℝ (Fin n)) : chart hd hP x = point P x := by
  simp [chart, point, Module.Basis.equivFun_symm_apply, frameBasis_apply]

/-- Every space of dimension `n` has a frame. -/
theorem exists_frame (hd : HasDim ℝ V n) (O : X) : ∃ P : Fin (n + 1) → X, Independent ℝ P := by
  have := hd.1
  refine ⟨Fin.cons O fun i => Module.finBasisOfFinrankEq ℝ V hd.2 i +ᵥ O, ?_⟩
  simpa [Independent] using (Module.finBasisOfFinrankEq ℝ V hd.2).linearIndependent

/-- The coordinates change by an affine map, which is continuous. So all frames give the same closed
and the same compact sets. -/
theorem frame_change {P Q : Fin (n + 1) → X} (hd : HasDim ℝ V n) (hP : Independent ℝ P)
    (hQ : Independent ℝ Q) (S : Set X) :
    (ClosedIn P S → ClosedIn Q S) ∧ (CompactIn P S → CompactIn Q S) := by
  let g := (chart hd hQ).trans (chart hd hP).symm
  have hg : Continuous g := g.toAffineMap.continuous_of_finiteDimensional
  have hg' : Continuous g.symm := g.symm.toAffineMap.continuous_of_finiteDimensional
  have e : point Q ⁻¹' S = g ⁻¹' (point P ⁻¹' S) := by
    ext x
    simp only [mem_preimage, ← chart_apply hd hP, ← chart_apply hd hQ, g, AffineEquiv.trans_apply,
      AffineEquiv.apply_symm_apply]
  have e' : g ⁻¹' (point P ⁻¹' S) = g.symm '' (point P ⁻¹' S) :=
    (g.symm.toEquiv.image_eq_preimage_symm _).symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold ClosedIn; rw [e]; exact h.preimage hg
  · unfold CompactIn; rw [e, e']; exact h.image hg'

theorem convex_preimage {P : Fin (n + 1) → X} (hd : HasDim ℝ V n) (hP : Independent ℝ P)
    {C : Set X} (hC : IsConvex C) : Convex ℝ (point P ⁻¹' C) := by
  intro x hx y hy s t hs ht hst
  have := hC _ hx _ hy t ht (by linarith)
  rw [mem_preimage]
  convert this using 1
  rw [← chart_apply hd hP, ← chart_apply hd hP, ← chart_apply hd hP, ← AffineMap.lineMap_apply]
  rw [← (chart hd hP).apply_lineMap, AffineMap.lineMap_apply_module, ← hst, add_sub_cancel_right]

/-- The function `f(x) = u · x - c`, as an affine function on `X`. It is not constant, as `u ≠ 0`. -/
theorem affine_function {P : Fin (n + 1) → X} (hd : HasDim ℝ V n) (hP : Independent ℝ P)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (c : ℝ) :
    ∃ f : X →ᵃ[ℝ] ℝ, (∃ R S, f R ≠ f S) ∧ ∀ x, f (point P x) = ⟪u, x⟫ - c := by
  let g : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ :=
    (innerₛₗ ℝ u).toAffineMap - AffineMap.const ℝ _ c
  have hf : ∀ x, (g.comp (chart hd hP).symm.toAffineMap) (point P x) = ⟪u, x⟫ - c := fun x => by
    rw [← chart_apply hd hP]
    simp [g]
  refine ⟨_, ⟨point P u, point P 0, ?_⟩, hf⟩
  rw [hf, hf, inner_zero_right]
  intro h
  exact hu (inner_self_eq_zero.1 (sub_left_injective h))

/-- geo.between.separation.proof. Let `A` and `B` be convex, not empty and without a common point in
an affine space of finite dimension `n` over the real numbers. (a) An affine function that is not
constant is `≤ 0` on `A` and `≥ 0` on `B`. (b) If `A` is closed and `B` compact in the coordinates
of a frame, one can have `< 0` on `A` and `> 0` on `B`. Finally, any two frames give the same closed
and the same compact sets. -/
theorem separation (hd : HasDim ℝ V n) {A B : Set X} (cA : IsConvex A) (cB : IsConvex B)
    (nA : A.Nonempty) (nB : B.Nonempty) (d : A ∩ B = ∅) :
    (∃ f : X →ᵃ[ℝ] ℝ, (∃ R S, f R ≠ f S) ∧ (∀ R ∈ A, f R ≤ 0) ∧ ∀ R ∈ B, 0 ≤ f R) ∧
    (∀ P : Fin (n + 1) → X, Independent ℝ P → ClosedIn P A → CompactIn P B →
      ∃ f : X →ᵃ[ℝ] ℝ, (∃ R S, f R ≠ f S) ∧ (∀ R ∈ A, f R < 0) ∧ ∀ R ∈ B, 0 < f R) ∧
    (∀ P Q : Fin (n + 1) → X, Independent ℝ P → Independent ℝ Q → ∀ S : Set X,
      (ClosedIn P S ↔ ClosedIn Q S) ∧ (CompactIn P S ↔ CompactIn Q S)) := by
  have sur : ∀ {P : Fin (n + 1) → X}, Independent ℝ P → Function.Surjective (point P) :=
    fun hP R => ⟨(chart hd hP).symm R, by rw [← chart_apply hd hP, AffineEquiv.apply_symm_apply]⟩
  have dis : ∀ P : Fin (n + 1) → X, Disjoint (point P ⁻¹' A) (point P ⁻¹' B) := fun P =>
    (Set.disjoint_iff_inter_eq_empty.2 d).preimage _
  refine ⟨?_, fun P hP hA hB => ?_, fun P Q hP hQ S => ?_⟩
  · obtain ⟨P, hP⟩ := exists_frame hd nA.some
    obtain ⟨u, hu, c, ha, hb⟩ := weak (convex_preimage hd hP cA) (convex_preimage hd hP cB)
      (nA.preimage (sur hP)) (nB.preimage (sur hP)) (dis P)
    obtain ⟨f, nf, hf⟩ := affine_function hd hP hu c
    refine ⟨f, nf, fun R hR => ?_, fun R hR => ?_⟩ <;> obtain ⟨x, rfl⟩ := sur hP R <;> rw [hf]
    exacts [ha x hR, hb x hR]
  · obtain ⟨u, hu, c, ha, hb⟩ := strict (convex_preimage hd hP cA) (convex_preimage hd hP cB)
      (nA.preimage (sur hP)) (nB.preimage (sur hP)) (dis P) hA hB
    obtain ⟨f, nf, hf⟩ := affine_function hd hP hu c
    refine ⟨f, nf, fun R hR => ?_, fun R hR => ?_⟩ <;> obtain ⟨x, rfl⟩ := sur hP R <;> rw [hf]
    exacts [ha x hR, hb x hR]
  · exact ⟨⟨(frame_change hd hP hQ S).1, (frame_change hd hQ hP S).1⟩,
      ⟨(frame_change hd hP hQ S).2, (frame_change hd hQ hP S).2⟩⟩

end Frame

/-! ### The space `ℝⁿ` with its standard frame -/

/-- The standard frame of `ℝⁿ`: the point `0` and the vectors `e_1, ..., e_n`. -/
def standard (n : ℕ) : Fin (n + 1) → Fin n → ℝ := Fin.cons 0 fun i => Pi.single i 1

theorem standard_independent (n : ℕ) : Independent ℝ (standard n) := by
  have h := (Pi.basisFun ℝ (Fin n)).linearIndependent
  have e : (Pi.basisFun ℝ (Fin n) : Fin n → Fin n → ℝ) = fun i => Pi.single i 1 :=
    funext fun i => Pi.basisFun_apply ℝ (Fin n) i
  rw [e] at h
  simpa [Independent, standard] using h

theorem standard_point {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    point (standard n) x = WithLp.ofLp x := by
  funext j
  simp [point, standard, Pi.single_apply]

/-- Part (b) of geo.between.separation for `X = ℝⁿ`, with the usual closed and compact sets. -/
theorem strict_standard {n : ℕ} {A B : Set (Fin n → ℝ)} (cA : Convex ℝ A) (cB : Convex ℝ B)
    (nA : A.Nonempty) (nB : B.Nonempty) (d : A ∩ B = ∅) (hA : IsClosed A) (hB : IsCompact B) :
    ∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ, (∃ R S, f R ≠ f S) ∧ (∀ R ∈ A, f R < 0) ∧ ∀ R ∈ B, 0 < f R := by
  have conv : ∀ {C : Set (Fin n → ℝ)}, Convex ℝ C → IsConvex C := fun hC P hP Q hQ t h0 h1 => by
    convert hC hP hQ (sub_nonneg.2 h1) h0 (sub_add_cancel 1 t) using 1
    simp only [vsub_eq_sub, vadd_eq_add]
    module
  have pre : ∀ C : Set (Fin n → ℝ),
      point (standard n) ⁻¹' C = (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹' C := fun C => by
    ext x
    rw [mem_preimage, standard_point]
    rfl
  refine (separation (n := n) ⟨inferInstance, by simp⟩ (conv cA) (conv cB) nA nB d).2.1 _
    (standard_independent n) ?_ ?_
  · unfold ClosedIn; rw [pre]; exact hA.preimage (Homeomorph.continuous _)
  · unfold CompactIn; rw [pre]; exact (Homeomorph.isCompact_preimage _).2 hB

/-- An affine function on `ℝ²` has the form `f(x, y) = ax + by + c`. -/
theorem affine_plane (f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) :
    ∃ a b c : ℝ, ∀ p, f p = a * p 0 + b * p 1 + c := by
  refine ⟨f.linear (Pi.single 0 1), f.linear (Pi.single 1 1), f 0, fun p => ?_⟩
  have h := f.map_vadd 0 p
  rw [vadd_eq_add, add_zero, vadd_eq_add] at h
  have e : p = p 0 • Pi.single 0 1 + p 1 • Pi.single 1 1 := by
    funext i; fin_cases i <;> simp
  rw [h]
  conv_lhs => rw [e]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

end Arche.Lessons.First.G1Between.Separation
