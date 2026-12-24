import Mathlib.Analysis.SpecificLimits.Basic
import Arche.Lessons.First.G1Infinity.CrossRatio

set_option autoImplicit false

/-!
Certificate for `x.geo.infinity.sleepers.solution`.

The rail is the affine line `ℝ`, and the sleeper `k` stands at the place `s + k d` with a step
`d ≠ 0`. The line in the picture is the affine line `ℝ`, measured in millimetres from the picture of
the first sleeper. Both lines are completed by their points at infinity to `ℙ ℝ (ℝ × ℝ)`, and the
photograph is a projective map between the completed lines, as in the prose.
-/

namespace Arche.Lessons.First.G1Infinity.Sleepers

open scoped LinearAlgebra.Projectivization OnePoint
open Module Filter Arche.Lessons.First.G1Affine.Thales Arche.Lessons.First.G1Infinity.CrossRatio

/-- The point `K (1, x)` of the completed line for the number `x`. -/
noncomputable abbrev pt (x : ℝ) : ℙ ℝ (ℝ × ℝ) := hat (K := ℝ) (0 : ℝ) x

/-- The point at infinity `K (0, 1)` of the line `ℝ`. -/
noncomputable def inf : ℙ ℝ (ℝ × ℝ) :=
  Projectivization.mk ℝ ((0 : ℝ), (1 : ℝ)) fun h => one_ne_zero (congrArg Prod.snd h)

theorem isPt_inf : IsPt inf ((0 : ℝ), (1 : ℝ)) := ⟨_, rfl⟩

/-- The whole of `ℝ` is a line. -/
theorem isLine_top : IsLine (⊤ : AffineSubspace ℝ ℝ) :=
  ⟨⟨0, trivial⟩, by rw [AffineSubspace.direction_top, finrank_top, finrank_self]⟩

theorem isInfinityOf_inf : IsInfinityOf inf (⊤ : AffineSubspace ℝ ℝ) :=
  ⟨1, by rw [AffineSubspace.direction_top]; trivial, isPt_inf⟩

theorem finrank_plane : finrank ℝ (⊤ : Submodule ℝ (ℝ × ℝ)) = 2 := by
  rw [finrank_top, finrank_prod, finrank_self]

theorem inf_ne (x : ℝ) : inf ≠ pt x := infinity_ne_hat isPt_inf 0 x

theorem pt_ne {x y : ℝ} (h : x ≠ y) : pt x ≠ pt y := (hat_injective (0 : ℝ)).ne h

/-- A point of the completed line is at infinity or belongs to a number. -/
theorem inf_or_pt (P : ℙ ℝ (ℝ × ℝ)) : P = inf ∨ ∃ x, P = pt x := by
  obtain ⟨⟨r, y⟩, hP⟩ := IsPt.exists P
  by_cases hr : r = 0
  · subst hr
    left
    refine IsPt.eq (w := ((0 : ℝ), (1 : ℝ))) (IsPt.of_smul (c := y) ?_) isPt_inf
    simpa using hP
  · right
    refine ⟨r⁻¹ * y, (hP.smul (inv_ne_zero hr)).eq ?_⟩
    convert isPt_hat (K := ℝ) (0 : ℝ) (r⁻¹ * y) using 1
    simp [hr]

/-- Part (b) of the statement on cross ratios for numbers. -/
theorem cr_inf {b c d : ℝ} (hbc : b ≠ c) :
    cr inf (pt b) (pt c) (pt d) = (((d - b) / (c - b) : ℝ) : OnePoint ℝ) := by
  obtain ⟨t, ht, e⟩ := cr_infinity (0 : ℝ) isLine_top isInfinityOf_inf (B := b) (C := c) (D := d)
    trivial trivial trivial hbc
  rw [e]
  have h := ht.2
  simp only [vsub_eq_sub, smul_eq_mul] at h
  rw [h, mul_div_cancel_right₀ _ (sub_ne_zero.2 hbc.symm)]

/-- Part (c) of the statement on cross ratios for numbers. -/
theorem cr_pt {a b c d : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hda : d ≠ a) :
    cr (pt a) (pt b) (pt c) (pt d) =
      (((d - b) / (c - b) * ((c - a) / (d - a)) : ℝ) : OnePoint ℝ) := by
  obtain ⟨s, t, hs, ht, e⟩ := cr_affine (0 : ℝ) isLine_top (A := a) (B := b) (C := c) (D := d)
    trivial trivial trivial trivial hab hac hbc hda
  rw [e]
  have h := hs.2
  have h' := ht.2
  simp only [vsub_eq_sub, smul_eq_mul] at h h'
  rw [h, h', mul_div_cancel_right₀ _ (sub_ne_zero.2 hbc.symm),
    mul_div_cancel_right₀ _ (sub_ne_zero.2 hda)]

section Photograph
variable {T : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)} {s d : ℝ}

/-- The point at infinity and the sleepers `0`, `1`, `k` have the cross ratio `k`, and the photograph
keeps it. -/
theorem cr_picture (hd : d ≠ 0) (h0 : pmap T (pt s) = pt 0) (h1 : pmap T (pt (s + d)) = pt 10)
    (k : ℝ) : cr (pmap T inf) (pt 0) (pt 10) (pmap T (pt (s + k * d))) = (k : OnePoint ℝ) := by
  have hne : s ≠ s + d := fun h => hd (by linarith)
  rw [← h0, ← h1, cr_pmap T finrank_plane le_top le_top le_top le_top (inf_ne _) (inf_ne _)
    (pt_ne hne), cr_inf hne]
  congr 1
  field_simp
  ring

/-- Step 1: the picture of the point at infinity of the rail is at `30`. -/
theorem horizon (hd : d ≠ 0) (h0 : pmap T (pt s) = pt 0) (h1 : pmap T (pt (s + d)) = pt 10)
    (h2 : pmap T (pt (s + 2 * d)) = pt 15) : pmap T inf = pt 30 := by
  have e := cr_picture hd h0 h1 2
  rw [h2] at e
  rcases inf_or_pt (pmap T inf) with h | ⟨h, hh⟩
  · -- if `h` were at infinity, the ratios would be kept
    rw [h, cr_inf (by norm_num)] at e
    have := OnePoint.coe_injective e
    norm_num at this
  · rw [hh] at e ⊢
    -- `h` is not the picture of a sleeper
    have ne : ∀ {x y : ℝ}, pmap T (pt x) = pt y → h ≠ y := by
      rintro x y hx rfl
      exact inf_ne x (pmap_injective T (hh.trans hx.symm))
    have n0 := ne h0
    have n1 := ne h1
    have n2 := ne h2
    rw [cr_pt n0 n1 (by norm_num) n2.symm] at e
    have e1 := OnePoint.coe_injective e
    have n3 : (15 : ℝ) - h ≠ 0 := sub_ne_zero.2 n2.symm
    -- `15 (10 - h) = 20 (15 - h)`
    have e2 : 15 * (10 - h) = 20 * (15 - h) := by
      field_simp at e1
      linarith
    rw [show h = 30 by linarith]

/-- Step 2: the sleeper `k` is seen at `30 k / (k + 2)`. -/
theorem place (hd : d ≠ 0) (h0 : pmap T (pt s) = pt 0) (h1 : pmap T (pt (s + d)) = pt 10)
    (h2 : pmap T (pt (s + 2 * d)) = pt 15) {k : ℝ} (hk : k + 2 ≠ 0) :
    pmap T (pt (s + k * d)) = pt (30 * k / (k + 2)) := by
  have hh := horizon hd h0 h1 h2
  have e := cr_picture hd h0 h1 k
  rw [hh] at e
  have hx : 30 * k / (k + 2) ≠ 30 := by
    rw [Ne, div_eq_iff hk]
    intro h
    linarith
  -- the point at `30 k / (k + 2)` has the same cross ratio
  have e' : cr (pt 30) (pt 0) (pt 10) (pt (30 * k / (k + 2))) = (k : OnePoint ℝ) := by
    rw [cr_pt (by norm_num) (by norm_num) (by norm_num) hx]
    congr 1
    have h60 : 30 * k / (k + 2) - 30 = -60 / (k + 2) := by field_simp; ring
    rw [h60]
    field_simp
    ring
  have n1 : pt 30 ≠ pt 0 := pt_ne (by norm_num)
  have n2 : pt 30 ≠ pt 10 := pt_ne (by norm_num)
  have n3 : pt 0 ≠ pt 10 := pt_ne (by norm_num)
  refine HasCrossRatio.point_unique n1 (x := (k : OnePoint ℝ)) (C := pt 10) ?_ ?_
  · rw [← e]
    exact cr_spec finrank_plane le_top le_top le_top le_top n1 n2 n3
  · rw [← e']
    exact cr_spec finrank_plane le_top le_top le_top le_top n1 n2 n3

end Photograph

/-- Certifies `x.geo.infinity.sleepers.solution`. The sleepers `0, 1, 2, …` stand at `s + k d`, and the
photograph `ℙ(T)` shows the first three at `0`, `10` and `15`. Then (a) the fourth is seen at `18`, and
(b) the point at infinity of the rail is seen at `30`; the sleeper `k` is seen at `30 k / (k + 2)`, and
these numbers grow with `k` and approach `30`. -/
theorem sleepers (T : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) {s d : ℝ} (hd : d ≠ 0)
    (h0 : pmap T (pt s) = pt 0) (h1 : pmap T (pt (s + d)) = pt 10)
    (h2 : pmap T (pt (s + 2 * d)) = pt 15) :
    pmap T (pt (s + 3 * d)) = pt 18 ∧
    pmap T inf = pt 30 ∧
    (∀ k : ℕ, pmap T (pt (s + k * d)) = pt (30 * k / (k + 2))) ∧
    StrictMono (fun k : ℕ => 30 * (k : ℝ) / (k + 2)) ∧
    Tendsto (fun k : ℕ => 30 * (k : ℝ) / (k + 2)) atTop (nhds 30) := by
  have pos : ∀ k : ℕ, (0 : ℝ) < k + 2 := fun k => by positivity
  refine ⟨?_, horizon hd h0 h1 h2, fun k => place hd h0 h1 h2 (pos k).ne', ?_, ?_⟩
  · rw [place hd h0 h1 h2 (k := 3) (by norm_num)]
    norm_num
  · intro k m hkm
    have : (k : ℝ) < m := by exact_mod_cast hkm
    change 30 * (k : ℝ) / (k + 2) < 30 * (m : ℝ) / (m + 2)
    rw [div_lt_div_iff₀ (pos k) (pos m)]
    nlinarith
  · -- `30 k / (k + 2) = 30 - 60 / (k + 2)`
    have e : (fun k : ℕ => 30 * (k : ℝ) / (k + 2)) = fun k : ℕ => 30 - 60 / ((k : ℝ) + 2) := by
      funext k
      have := (pos k).ne'
      field_simp
      ring
    rw [e]
    have h : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub (h.const_div_atTop 60)

/-- The assumptions can hold: a photograph with these three pictures exists. -/
theorem exists_photograph : ∃ T : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ),
    pmap T (pt 0) = pt 0 ∧ pmap T (pt (0 + 1)) = pt 10 ∧ pmap T (pt (0 + 2 * 1)) = pt 15 := by
  -- `(r, x) ↦ (2 r + x, 30 x)`
  let T : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (2 * p.1 + p.2, 30 * p.2)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp <;> ring
      invFun := fun p => ((p.1 - p.2 / 30) / 2, p.2 / 30)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp <;> ring }
  have key : ∀ x y : ℝ, 2 + x ≠ 0 → 30 * x = (2 + x) * y → pmap T (pt x) = pt y := by
    intro x y hx e
    refine ((isPt_hat (K := ℝ) (0 : ℝ) x).pmap T).eq ?_
    convert (isPt_hat (K := ℝ) (0 : ℝ) y).smul hx using 1
    ext
    · simp [T]
    · simpa [T] using e
  exact ⟨T, key _ _ (by norm_num) (by norm_num), key _ _ (by norm_num) (by norm_num),
    key _ _ (by norm_num) (by norm_num)⟩

end Arche.Lessons.First.G1Infinity.Sleepers
