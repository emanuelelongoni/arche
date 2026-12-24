import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificates for `geo.affine.thales.proof` and `geo.affine.false-thales.witness`.

An affine space `X` with the direction `V` over the field `K` is Mathlib's `AddTorsor V X`. The point
`P + v` is written `v +ᵥ P` and the vector `Q - P` is written `Q -ᵥ P`. Flats are Mathlib's non-empty
`AffineSubspace`s, and a line is a flat whose direction has dimension 1.
-/

namespace Arche.Lessons.First.G1Affine.Thales

open AffineSubspace

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- `t` is the ratio `w / v` of the vector `w` to the vector `v`: here `v` is not `0` and `w = t v`. -/
def IsRatio (w v : V) (t : K) : Prop := v ≠ 0 ∧ w = t • v

/-- There is at most one ratio, so that `w / v` is a number and equal ratios are equal numbers. -/
theorem IsRatio.unique {w v : V} {s t : K} (hs : IsRatio w v s) (ht : IsRatio w v t) : s = t :=
  smul_left_injective K hs.1 (hs.2.symm.trans ht.2)

/-- A line: a non-empty flat whose direction has dimension 1. -/
def IsLine (l : AffineSubspace K X) : Prop :=
  (l : Set X).Nonempty ∧ Module.finrank K l.direction = 1

/-- Two flats are parallel if the direction of one contains the direction of the other. -/
def Par (F G : AffineSubspace K X) : Prop := F.direction ≤ G.direction ∨ G.direction ≤ F.direction

/-- The direction of a line is spanned by the difference of two different points of it. -/
theorem IsLine.direction_eq {l : AffineSubspace K X} (hl : IsLine l) {A B : X} (hA : A ∈ l)
    (hB : B ∈ l) (hAB : A ≠ B) : l.direction = Submodule.span K {B -ᵥ A} := by
  have hv : (⟨B -ᵥ A, vsub_mem_direction hB hA⟩ : l.direction) ≠ 0 := fun h =>
    hAB (vsub_eq_zero_iff_eq.1 (congrArg Subtype.val h)).symm
  apply le_antisymm
  · intro w hw
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hv).1 hl.2 ⟨w, hw⟩
    exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact vsub_mem_direction hB hA

/-- The ratio of `C - A` to `B - A` exists for points of one line with `A ≠ B`. -/
theorem IsLine.exists_ratio {l : AffineSubspace K X} (hl : IsLine l) {A B C : X} (hA : A ∈ l)
    (hB : B ∈ l) (hC : C ∈ l) (hAB : A ≠ B) : ∃ t : K, IsRatio (C -ᵥ A) (B -ᵥ A) t := by
  have h := vsub_mem_direction hC hA
  rw [hl.direction_eq hA hB hAB, Submodule.mem_span_singleton] at h
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun h0 => hAB (vsub_eq_zero_iff_eq.1 h0).symm, ht.symm⟩

/-- The line through two points has the direction `K (Q - P)`. -/
theorem direction_line (P Q : X) : (line[K, P, Q]).direction = Submodule.span K {Q -ᵥ P} := by
  rw [direction_affineSpan, vectorSpan_pair_rev]

/-- The line through `P` and `Q` consists of the points `P + t (Q - P)`. -/
theorem mem_line {P Q R : X} : R ∈ line[K, P, Q] ↔ ∃ t : K, (R -ᵥ P : V) = t • (Q -ᵥ P) := by
  rw [← vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair K P Q), direction_line,
    Submodule.mem_span_singleton]
  exact exists_congr fun t => eq_comm

/-- The line through two different points is a line. -/
theorem isLine_line {P Q : X} (h : P ≠ Q) : IsLine (line[K, P, Q]) :=
  ⟨⟨P, left_mem_affineSpan_pair K P Q⟩, by
    rw [direction_line, finrank_span_singleton (fun h0 => h (vsub_eq_zero_iff_eq.1 h0).symm)]⟩

/-- Differences of corresponding points are equivalent modulo `W`. -/
theorem sub_mem {W : Submodule K V} {A B A' B' : X} (hA : A' -ᵥ A ∈ W) (hB : B' -ᵥ B ∈ W) :
    (B' -ᵥ A') - (B -ᵥ A) ∈ W := by
  -- `B' - A' = (B - A) + (B' - B) - (A' - A)`
  have e : (B' -ᵥ A' : V) = (B -ᵥ A) + (B' -ᵥ B) - (A' -ᵥ A) := by
    rw [← vsub_add_vsub_cancel B' B A', ← vsub_sub_vsub_cancel_right B A' A]
    abel
  rw [e, show (B -ᵥ A : V) + (B' -ᵥ B) - (A' -ᵥ A) - (B -ᵥ A) = (B' -ᵥ B) - (A' -ᵥ A) by abel]
  exact W.sub_mem hB hA

/-- Step 1 of `geo.affine.thales.proof`: part (a). -/
theorem part_a (W : Submodule K V) (l l' : AffineSubspace K X) (hl : IsLine l) (hl' : IsLine l')
    (hW : ¬ l.direction ≤ W) {A B C A' B' C' : X} (hA : A ∈ l) (hB : B ∈ l) (hC : C ∈ l)
    (hAB : A ≠ B) (hA' : A' ∈ l') (hB' : B' ∈ l') (hC' : C' ∈ l')
    (hAA : A' -ᵥ A ∈ W) (hBB : B' -ᵥ B ∈ W) (hCC : C' -ᵥ C ∈ W) :
    A' ≠ B' ∧ ∃ t : K, IsRatio (C -ᵥ A) (B -ᵥ A) t ∧ IsRatio (C' -ᵥ A') (B' -ᵥ A') t := by
  have h1 : (B' -ᵥ A') - (B -ᵥ A) ∈ W := sub_mem hAA hBB
  have h2 : (B -ᵥ A : V) ∉ W := fun h => hW (by
    rwa [hl.direction_eq hA hB hAB, Submodule.span_singleton_le_iff_mem])
  have h3 : (B' -ᵥ A' : V) ∉ W := fun h => h2 (by simpa using W.sub_mem h h1)
  have h4 : A' ≠ B' := by
    rintro rfl
    exact h3 (by simp)
  obtain ⟨t, ht⟩ := hl.exists_ratio hA hB hC hAB
  obtain ⟨t', ht'⟩ := hl'.exists_ratio hA' hB' hC' h4
  have h5 : (C' -ᵥ A') - (C -ᵥ A) ∈ W := sub_mem hAA hCC
  -- subtract `t` times the first vector
  have h6 : (t' - t) • (B' -ᵥ A' : V) ∈ W := by
    have h := W.sub_mem h5 (W.smul_mem t h1)
    rw [ht.2, ht'.2] at h
    convert h using 1
    module
  have h7 : t' = t := by
    by_contra hne
    exact h3 ((W.smul_mem_iff (sub_ne_zero.2 hne)).1 h6)
  exact ⟨h4, t, ht, h7 ▸ ht'⟩

/-- Two different lines through `O` have independent directions. -/
theorem indep {l l' : AffineSubspace K X} (hl : IsLine l) (hl' : IsLine l') (hne : l ≠ l')
    {O A A' : X} (hO : O ∈ l) (hO' : O ∈ l') (hA : A ∈ l) (hA' : A' ∈ l') (hAO : A ≠ O)
    (hAO' : A' ≠ O) : LinearIndependent K ![(A -ᵥ O : V), A' -ᵥ O] := by
  rw [LinearIndependent.pair_iff' (fun h => hAO (vsub_eq_zero_iff_eq.1 h))]
  intro s hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hs
    exact hAO' (vsub_eq_zero_iff_eq.1 hs.symm)
  refine hne (ext_of_direction_eq ?_ ⟨O, hO, hO'⟩)
  rw [hl.direction_eq hO hA hAO.symm, hl'.direction_eq hO' hA' hAO'.symm, ← hs,
    Submodule.span_singleton_smul_eq hs0.isUnit]

/-- `K u` and `K w` are comparable if and only if `w` is a multiple of `u`, for `u, w ≠ 0`. -/
theorem span_comparable {u w : V} (hw : w ≠ 0) :
    (Submodule.span K {u} ≤ Submodule.span K {w} ∨ Submodule.span K {w} ≤ Submodule.span K {u}) ∧
      u ≠ 0 ↔ (∃ r : K, w = r • u) := by
  constructor
  · rintro ⟨h | h, hu⟩
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton] at h
      obtain ⟨s, hs⟩ := h
      have hs0 : s ≠ 0 := by
        rintro rfl
        exact hu (by rw [← hs, zero_smul])
      exact ⟨s⁻¹, by rw [← hs, inv_smul_smul₀ hs0]⟩
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton] at h
      obtain ⟨r, hr⟩ := h
      exact ⟨r, hr.symm⟩
  · rintro ⟨r, rfl⟩
    refine ⟨Or.inr ?_, fun h => hw (by rw [h, smul_zero])⟩
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_span_singleton.2 ⟨r, rfl⟩

/-- Step 2 of `geo.affine.thales.proof`: part (b). -/
theorem part_b (l l' : AffineSubspace K X) (hl : IsLine l) (hl' : IsLine l') (hne : l ≠ l')
    {O A B A' B' : X} (hO : O ∈ l) (hO' : O ∈ l') (hA : A ∈ l) (hB : B ∈ l) (hA' : A' ∈ l')
    (hB' : B' ∈ l') (hAO : A ≠ O) (hBO : B ≠ O) (hAO' : A' ≠ O) (_hBO' : B' ≠ O) :
    A ≠ A' ∧ B ≠ B' ∧ ∃ t t' : K, IsRatio (B -ᵥ O) (A -ᵥ O) t ∧ IsRatio (B' -ᵥ O) (A' -ᵥ O) t' ∧
      (Par (line[K, A, A']) (line[K, B, B']) ↔ t = t') ∧
      (t = t' → B' -ᵥ B = t • (A' -ᵥ A : V)) := by
  have hi := LinearIndependent.pair_iff.1 (indep hl hl' hne hO hO' hA hA' hAO hAO')
  obtain ⟨t, ht⟩ := hl.exists_ratio hO hA hB hAO.symm
  obtain ⟨t', ht'⟩ := hl'.exists_ratio hO' hA' hB' hAO'.symm
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hBO (vsub_eq_zero_iff_eq.1 (by rw [ht.2, zero_smul]))
  -- the directions of `AA'` and `BB'` are spanned by `a' - a` and `t' a' - t a`
  have e1 : (A' -ᵥ A : V) = (A' -ᵥ O) - (A -ᵥ O) := (vsub_sub_vsub_cancel_right _ _ _).symm
  have e2 : (B' -ᵥ B : V) = t' • (A' -ᵥ O) - t • (A -ᵥ O) := by
    rw [← ht.2, ← ht'.2, vsub_sub_vsub_cancel_right]
  have n1 : (A' -ᵥ A : V) ≠ 0 := by
    intro h
    exact one_ne_zero (hi (-1) 1 (by rw [← h, e1]; module)).2
  have n2 : (B' -ᵥ B : V) ≠ 0 := by
    intro h
    exact ht0 (neg_eq_zero.1 (hi (-t) t' (by rw [← h, e2]; module)).1)
  refine ⟨fun h => n1 (by rw [h, vsub_self]), fun h => n2 (by rw [h, vsub_self]), t, t', ht, ht',
    ?_, ?_⟩
  · -- the lines are parallel iff `t' a' - t a = r (a' - a)` for some `r`
    have hp : Par (line[K, A, A']) (line[K, B, B']) ↔ ∃ r : K, (B' -ᵥ B : V) = r • (A' -ᵥ A) := by
      rw [← span_comparable n2, Par, direction_line, direction_line]
      exact (and_iff_left n1).symm
    rw [hp, e1, e2]
    constructor
    · rintro ⟨r, hr⟩
      -- by independence `t' = r` and `t = r`
      obtain ⟨h1, h2⟩ := hi (r - t) (t' - r) (by
        rw [← sub_eq_zero] at hr
        rw [← hr]
        module)
      rw [← sub_eq_zero.1 h1, sub_eq_zero.1 h2]
    · rintro rfl
      exact ⟨t, by rw [smul_sub]⟩
  · rintro rfl
    rw [e1, e2, smul_sub]

variable (K V X) in
/-- Certificate for `geo.affine.thales.proof`: both parts of the theorem of Thales. The ratios are the
unique numbers of `IsRatio.unique`. -/
theorem thales :
    -- (a)
    (∀ (W : Submodule K V) (l l' : AffineSubspace K X), IsLine l → IsLine l' →
      ¬ l.direction ≤ W → ∀ A B C A' B' C' : X, A ∈ l → B ∈ l → C ∈ l → A ≠ B →
      A' ∈ l' → B' ∈ l' → C' ∈ l' → A' -ᵥ A ∈ W → B' -ᵥ B ∈ W → C' -ᵥ C ∈ W →
      A' ≠ B' ∧ ∃ t : K, IsRatio (C -ᵥ A) (B -ᵥ A) t ∧ IsRatio (C' -ᵥ A') (B' -ᵥ A') t) ∧
    -- (b)
    (∀ l l' : AffineSubspace K X, IsLine l → IsLine l' → l ≠ l' → ∀ O A B A' B' : X,
      O ∈ l → O ∈ l' → A ∈ l → B ∈ l → A' ∈ l' → B' ∈ l' → A ≠ O → B ≠ O → A' ≠ O → B' ≠ O →
      A ≠ A' ∧ B ≠ B' ∧
        ∃ t t' : K, IsRatio (B -ᵥ O) (A -ᵥ O) t ∧ IsRatio (B' -ᵥ O) (A' -ᵥ O) t' ∧
        (Par (line[K, A, A']) (line[K, B, B']) ↔ t = t') ∧
        (t = t' → B' -ᵥ B = t • (A' -ᵥ A : V))) :=
  ⟨fun W l l' hl hl' hW _ _ _ _ _ _ hA hB hC hAB hA' hB' hC' h1 h2 h3 =>
    part_a W l l' hl hl' hW hA hB hC hAB hA' hB' hC' h1 h2 h3,
   fun l l' hl hl' hne _ _ _ _ _ hO hO' hA hB hA' hB' h1 h2 h3 h4 =>
    part_b l l' hl hl' hne hO hO' hA hB hA' hB' h1 h2 h3 h4⟩

/-! ### The refuted converse -/

/-- With the common ratio `t` we have `C' - C = (1 - t) (A' - A) + t (B' - B)`. -/
theorem third_shift {A B C A' B' C' : X} {t : K} (h : (C -ᵥ A : V) = t • (B -ᵥ A))
    (h' : (C' -ᵥ A' : V) = t • (B' -ᵥ A')) :
    (C' -ᵥ C : V) = (1 - t) • (A' -ᵥ A) + t • (B' -ᵥ B) := by
  have e1 : (C' -ᵥ C : V) = (C' -ᵥ A') + (A' -ᵥ A) - (C -ᵥ A) := by
    rw [vsub_add_vsub_cancel, vsub_sub_vsub_cancel_right]
  have e2 : (B' -ᵥ B : V) = (B' -ᵥ A') + (A' -ᵥ A) - (B -ᵥ A) := by
    rw [vsub_add_vsub_cancel, vsub_sub_vsub_cancel_right]
  rw [e1, e2, h, h']
  module

/-- Two lines are parallel if and only if they have the same direction. -/
theorem par_iff {P P' Q Q' : X} (hP : P ≠ P') (hQ : Q ≠ Q') :
    Par (line[K, P, P']) (line[K, Q, Q']) ↔ ∃ r : K, r ≠ 0 ∧ (Q' -ᵥ Q : V) = r • (P' -ᵥ P) := by
  have n1 : (P' -ᵥ P : V) ≠ 0 := fun h => hP (vsub_eq_zero_iff_eq.1 h).symm
  have n2 : (Q' -ᵥ Q : V) ≠ 0 := fun h => hQ (vsub_eq_zero_iff_eq.1 h).symm
  rw [Par, direction_line, direction_line, ← and_iff_left (a := _ ∨ _) n1, span_comparable n2]
  refine exists_congr fun r => ⟨fun h => ⟨?_, h⟩, And.right⟩
  rintro rfl
  exact n2 (by rw [h, zero_smul])

/-- The section "What is true": if the ratios agree and two of the three lines are parallel, the third
is parallel to them. The points `A, B, C` are different, and `A ≠ A'`, `B ≠ B'`, `C ≠ C'`. -/
theorem third_parallel {A B C A' B' C' : X} {t : K} (hAC : A ≠ C) (hBC : B ≠ C)
    (hA : A ≠ A') (hB : B ≠ B') (hC : C ≠ C')
    (h : IsRatio (C -ᵥ A : V) (B -ᵥ A) t) (h' : IsRatio (C' -ᵥ A' : V) (B' -ᵥ A') t)
    (hp : Par (line[K, A, A']) (line[K, B, B']) ∨ Par (line[K, A, A']) (line[K, C, C']) ∨
      Par (line[K, B, B']) (line[K, C, C'])) :
    Par (line[K, A, A']) (line[K, B, B']) ∧ Par (line[K, A, A']) (line[K, C, C']) ∧
      Par (line[K, B, B']) (line[K, C, C']) := by
  have e := third_shift h.2 h'.2
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hAC (vsub_eq_zero_iff_eq.1 (by rw [h.2, zero_smul])).symm
  have ht1 : 1 - t ≠ 0 := by
    intro h1
    have h2 := h.2
    rw [← sub_eq_zero.1 h1, one_smul] at h2
    exact hBC (vsub_left_injective A h2).symm
  have nC : (C' -ᵥ C : V) ≠ 0 := fun h => hC (vsub_eq_zero_iff_eq.1 h).symm
  -- all three follow from the first
  suffices hs : ∃ r : K, r ≠ 0 ∧ (B' -ᵥ B : V) = r • (A' -ᵥ A) by
    obtain ⟨r, hr, hB1⟩ := hs
    have hC1 : (C' -ᵥ C : V) = (1 - t + t * r) • (A' -ᵥ A) := by rw [e, hB1]; module
    have hc : 1 - t + t * r ≠ 0 := fun h0 => nC (by rw [hC1, h0, zero_smul])
    refine ⟨(par_iff hA hB).2 ⟨r, hr, hB1⟩, (par_iff hA hC).2 ⟨_, hc, hC1⟩,
      (par_iff hB hC).2 ⟨(1 - t + t * r) * r⁻¹, mul_ne_zero hc (inv_ne_zero hr), ?_⟩⟩
    rw [hB1, smul_smul, inv_mul_cancel_right₀ hr, hC1]
  have nB : (B' -ᵥ B : V) ≠ 0 := fun h => hB (vsub_eq_zero_iff_eq.1 h).symm
  rcases hp with hp | hp | hp
  · exact (par_iff hA hB).1 hp
  · obtain ⟨r, -, h1⟩ := (par_iff hA hC).1 hp
    have h2 : (B' -ᵥ B : V) = (t⁻¹ * (r - (1 - t))) • (A' -ᵥ A) := by
      rw [mul_smul, eq_inv_smul_iff₀ ht0, sub_smul, ← h1, e]
      abel
    exact ⟨_, fun h0 => nB (by rw [h2, h0, zero_smul]), h2⟩
  · obtain ⟨r, -, h1⟩ := (par_iff hB hC).1 hp
    have h2 : (A' -ᵥ A : V) = ((1 - t)⁻¹ * (r - t)) • (B' -ᵥ B) := by
      rw [mul_smul, eq_inv_smul_iff₀ ht1, sub_smul r t, ← h1, e]
      abel
    have h3 : (1 - t)⁻¹ * (r - t) ≠ 0 := fun h0 =>
      hA (vsub_eq_zero_iff_eq.1 (by rw [h2, h0, zero_smul])).symm
    exact ⟨_, inv_ne_zero h3, by rw [h2, inv_smul_smul₀ h3]⟩

end

/-- The refuted claim, in the plane `ℝ × ℝ`: equal ratios make the three lines parallel. -/
def Claim : Prop :=
  ∀ (l l' : AffineSubspace ℝ (ℝ × ℝ)), IsLine l → IsLine l' → l ≠ l' →
    ∀ A B C A' B' C' : ℝ × ℝ, A ∈ l → B ∈ l → C ∈ l → A ≠ B → A ≠ C → B ≠ C →
    A' ∈ l' → B' ∈ l' → C' ∈ l' → A' ≠ B' → A' ≠ C' → B' ≠ C' → A ∉ l' → B ∉ l' → C ∉ l' →
    (∃ t : ℝ, IsRatio (C -ᵥ A) (B -ᵥ A) t ∧ IsRatio (C' -ᵥ A') (B' -ᵥ A') t) →
    Par (line[ℝ, A, A']) (line[ℝ, B, B']) ∧ Par (line[ℝ, A, A']) (line[ℝ, C, C']) ∧
      Par (line[ℝ, B, B']) (line[ℝ, C, C'])

/-- The two rulers: both ratios are `2`, and no two of the three lines are parallel. -/
theorem rulers :
    IsRatio (((2, 0) : ℝ × ℝ) -ᵥ ((0, 0) : ℝ × ℝ)) (((1, 0) : ℝ × ℝ) -ᵥ ((0, 0) : ℝ × ℝ)) (2 : ℝ) ∧
    IsRatio (((4, 1) : ℝ × ℝ) -ᵥ ((0, 1) : ℝ × ℝ)) (((2, 1) : ℝ × ℝ) -ᵥ ((0, 1) : ℝ × ℝ)) (2 : ℝ) ∧
    ¬ Par (line[ℝ, ((0, 0) : ℝ × ℝ), (0, 1)]) (line[ℝ, ((1, 0) : ℝ × ℝ), (2, 1)]) ∧
    ¬ Par (line[ℝ, ((0, 0) : ℝ × ℝ), (0, 1)]) (line[ℝ, ((2, 0) : ℝ × ℝ), (4, 1)]) ∧
    ¬ Par (line[ℝ, ((1, 0) : ℝ × ℝ), (2, 1)]) (line[ℝ, ((2, 0) : ℝ × ℝ), (4, 1)]) := by
  refine ⟨⟨by simp, by simp⟩, ⟨by simp, by norm_num⟩, ?_, ?_, ?_⟩
  -- the three directions are those of `(0, 1)`, `(1, 1)` and `(2, 1)`
  all_goals
    rw [par_iff (by simp) (by simp)]
    rintro ⟨r, -, h⟩
    simp only [vsub_eq_sub, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    linarith

/-- Certificate for `geo.affine.false-thales.witness`: the claim is false. -/
theorem false_thales : ¬ Claim := by
  intro h
  have hy : ∀ P ∈ line[ℝ, ((0, 1) : ℝ × ℝ), (2, 1)], P.2 = 1 := by
    intro P hP
    obtain ⟨r, hr⟩ := mem_line.1 hP
    simpa [sub_eq_zero] using congrArg Prod.snd hr
  have m1 : ((2, 0) : ℝ × ℝ) ∈ line[ℝ, ((0, 0) : ℝ × ℝ), (1, 0)] :=
    mem_line.2 ⟨2, by simp⟩
  have m2 : ((4, 1) : ℝ × ℝ) ∈ line[ℝ, ((0, 1) : ℝ × ℝ), (2, 1)] :=
    mem_line.2 ⟨2, by norm_num⟩
  have n0 : ∀ x : ℝ, ((x, 0) : ℝ × ℝ) ∉ line[ℝ, ((0, 1) : ℝ × ℝ), (2, 1)] := fun x hx => by
    simpa using hy _ hx
  have m0 := left_mem_affineSpan_pair ℝ ((0, 0) : ℝ × ℝ) (1, 0)
  exact rulers.2.2.1 (h (line[ℝ, ((0, 0) : ℝ × ℝ), (1, 0)]) (line[ℝ, ((0, 1) : ℝ × ℝ), (2, 1)])
    (isLine_line (by simp)) (isLine_line (by simp)) (fun e => n0 0 (e ▸ m0))
    (0, 0) (1, 0) (2, 0) (0, 1) (2, 1) (4, 1) m0 (right_mem_affineSpan_pair ℝ _ _) m1
    (by simp) (by simp) (by simp) (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _)
    m2 (by simp) (by simp) (by simp) (n0 0) (n0 1) (n0 2) ⟨2, rulers.1, rulers.2.1⟩).1

end Arche.Lessons.First.G1Affine.Thales
