import Mathlib.Basic.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Arche.Lessons.First.G1Infinity.CrossRatio

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.geo.infinity.cross-ratio.the-car`, the section "With a ruler
and nothing else".

An affine space `X` over `K` with the direction `V` is Mathlib's `AddTorsor V X`, and `line[K, P, Q]`
is the line through two different points. As in the certificate of `geo.infinity.cross-ratio-kept`,
the completion of `X` is `ℙ K (K × V)`, the point `P` of `X` becomes `hat O P`, the line through two
different points `P`, `Q` of a projective space is `P.submodule ⊔ Q.submodule`, and `pmap T` is the
projective map of a linear bijection `T`. `Invertible (2 : K)` says that `2` is not `0` in `K`.
-/

namespace Arche.Developments.TheCar.Claim5

open scoped LinearAlgebra.Projectivization OnePoint Affine
open Module Arche.Lessons.First.G1Affine.Thales Arche.Lessons.First.G1Infinity.CrossRatio

section Lines
variable {K W W' : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

/-- A projective map keeps lines: `P` is on the line `QR` exactly if its image is on the line through
the images of `Q` and `R`. -/
theorem pmap_line (T : W ≃ₗ[K] W') (P Q R : ℙ K W) :
    (pmap T P).submodule ≤ (pmap T Q).submodule ⊔ (pmap T R).submodule ↔
      P.submodule ≤ Q.submodule ⊔ R.submodule := by
  obtain ⟨p, hp⟩ := IsPt.exists P
  obtain ⟨q, hq⟩ := IsPt.exists Q
  obtain ⟨r, hr⟩ := IsPt.exists R
  rw [(hp.pmap T).le_sup_iff (hq.pmap T) (hr.pmap T), hp.le_sup_iff hq hr]
  simp only [← map_smul, ← map_add, T.injective.eq_iff]

/-- Two different lines have at most one common point. -/
theorem common_unique {A B C D P Q : ℙ K W} (hAB : A ≠ B) (hCD : C ≠ D)
    (h : A.submodule ⊔ B.submodule ≠ C.submodule ⊔ D.submodule)
    (hP : P.submodule ≤ A.submodule ⊔ B.submodule) (hP' : P.submodule ≤ C.submodule ⊔ D.submodule)
    (hQ : Q.submodule ≤ A.submodule ⊔ B.submodule) (hQ' : Q.submodule ≤ C.submodule ⊔ D.submodule) :
    P = Q := by
  by_contra hPQ
  exact h ((eq_sup (finrank_sup hAB) hP hQ hPQ).trans (eq_sup (finrank_sup hCD) hP' hQ' hPQ).symm)

end Lines

section Affine
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- A point is on an affine line exactly if it is on the completed line. -/
theorem hat_line (O P Q R : X) :
    (hat (K := K) O P).submodule ≤ (hat O Q).submodule ⊔ (hat O R).submodule ↔
      P ∈ line[K, Q, R] := by
  rw [(isPt_hat O P).le_sup_iff (isPt_hat O Q) (isPt_hat O R), mem_line]
  constructor
  · rintro ⟨s, t, e⟩
    have e1 : s + t = 1 := by simpa using congrArg Prod.fst e
    have e2 : s • (Q -ᵥ O) + t • (R -ᵥ O) = P -ᵥ O := by simpa using congrArg Prod.snd e
    obtain rfl : s = 1 - t := by linear_combination e1
    refine ⟨t, ?_⟩
    rw [← vsub_sub_vsub_cancel_right P Q O, ← vsub_sub_vsub_cancel_right R Q O, ← e2]
    module
  · rintro ⟨t, e⟩
    refine ⟨1 - t, t, ?_⟩
    rw [← vsub_sub_vsub_cancel_right P Q O, ← vsub_sub_vsub_cancel_right R Q O] at e
    ext
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd]
      linear_combination (norm := module) -e

/-! ### Coordinates -/

/-- The point with the coordinates `a`, `b` for the origin `R` and the vectors `v`, `w`. -/
def pt (R : X) (v w : V) (a b : K) : X := (a • v + b • w) +ᵥ R

theorem pt_vsub (R : X) (v w : V) (a b c d : K) :
    pt R v w a b -ᵥ pt R v w c d = (a - c) • v + (b - d) • w := by
  rw [pt, pt, vadd_vsub_vadd_cancel_right]; module

variable {R : X} {v w : V} (hi : ∀ s t : K, s • v + t • w = 0 → s = 0 ∧ t = 0)
include hi

theorem pt_inj {a b c d : K} : pt R v w a b = pt R v w c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    rw [← vsub_eq_zero_iff_eq (G := V), pt_vsub] at h
    exact ⟨sub_eq_zero.1 (hi _ _ h).1, sub_eq_zero.1 (hi _ _ h).2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem pt_mem_line {a b c d e f : K} :
    pt R v w a b ∈ line[K, pt R v w c d, pt R v w e f] ↔
      ∃ t : K, a - c = t * (e - c) ∧ b - d = t * (f - d) := by
  rw [mem_line]
  refine exists_congr fun t => ?_
  rw [pt_vsub, pt_vsub]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := hi (a - c - t * (e - c)) (b - d - t * (f - d))
      (by linear_combination (norm := module) h)
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; module

theorem pt_midpoint [Invertible (2 : K)] {a b c d e f : K} :
    pt R v w a b = midpoint K (pt R v w c d) (pt R v w e f) ↔
      2 * a = c + e ∧ 2 * b = d + f := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have h : midpoint K (pt R v w c d) (pt R v w e f) = pt R v w (⅟2 * (c + e)) (⅟2 * (d + f)) := by
    rw [← vsub_left_injective (pt R v w c d) |>.eq_iff]
    rw [midpoint_vsub_left, pt_vsub, pt_vsub, invOf_eq_inv]
    match_scalars <;> field_simp <;> ring
  rw [h, pt_inj hi, invOf_eq_inv]
  constructor
  · rintro ⟨rfl, rfl⟩; constructor <;> field_simp
  · rintro ⟨h3, h4⟩; rw [← h3, ← h4]; constructor <;> field_simp

omit hi

/-- The construction in coordinates. `R` and `S` have the coordinates `(0, 0)` and `(1, 0)`, the
line `g` consists of the points `(p, 1)`, and every point has coordinates. -/
theorem exists_coordinates (hV : finrank K V = 2) {R S : X} (hRS : R ≠ S)
    {g : AffineSubspace K X} (hg : IsLine g) (hpar : g ∥ line[K, R, S]) (hne : g ≠ line[K, R, S]) :
    ∃ v w : V, (∀ s t : K, s • v + t • w = 0 → s = 0 ∧ t = 0) ∧ R = pt R v w (0 : K) 0 ∧
      S = pt R v w (1 : K) 0 ∧ (∀ P : X, ∃ a b : K, P = pt R v w a b) ∧
      ∀ a b : K, pt R v w a b ∈ g ↔ b = 1 := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨G, hG⟩ := hg.1
  have hv : S -ᵥ R ≠ (0 : V) := fun h => hRS (vsub_eq_zero_iff_eq.1 h).symm
  have hdir : g.direction = Submodule.span K {(S -ᵥ R : V)} := by
    rw [hpar.direction_eq, direction_line]
  have hR : R ∉ g := by
    intro h
    refine hne (AffineSubspace.ext_of_direction_eq hpar.direction_eq ⟨R, h, ?_⟩)
    exact left_mem_affineSpan_pair K R S
  have hi : ∀ s t : K, s • (S -ᵥ R : V) + t • (G -ᵥ R) = 0 → s = 0 ∧ t = 0 := by
    intro s t h
    have ht : t = 0 := by
      by_contra ht
      refine hR ((AffineSubspace.vsub_right_mem_direction_iff_mem hG R).1 ?_)
      rw [hdir, Submodule.mem_span_singleton]
      refine ⟨t⁻¹ * s, ?_⟩
      have e : t⁻¹ • (s • (S -ᵥ R : V) + t • (G -ᵥ R)) = 0 := by rw [h, smul_zero]
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul] at e
      exact (eq_neg_of_add_eq_zero_left e).trans (neg_vsub_eq_vsub_rev G R)
    subst ht
    rw [zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.1 h).resolve_right hv, rfl⟩
  refine ⟨S -ᵥ R, G -ᵥ R, hi, by simp [pt], by simp [pt], fun P => ?_, fun a b => ?_⟩
  · have hli : LinearIndependent K ![(S -ᵥ R : V), G -ᵥ R] := LinearIndependent.pair_iff.2 hi
    have hs := hli.span_eq_top_of_card_eq_finrank' (by simp [hV])
    have hP : P -ᵥ R ∈ Submodule.span K (Set.range ![(S -ᵥ R : V), G -ᵥ R]) := hs ▸ trivial
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Submodule.mem_span_pair] at hP
    obtain ⟨a, b, e⟩ := hP
    exact ⟨a, b, by rw [pt, e, vsub_vadd]⟩
  · rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hG, hdir, Submodule.mem_span_singleton,
      show pt R (S -ᵥ R) (G -ᵥ R) a b -ᵥ G = a • (S -ᵥ R : V) + (b - 1) • (G -ᵥ R) by
        rw [pt, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev G R]; module]
    constructor
    · rintro ⟨c, e⟩
      have := (hi (a - c) (b - 1) (by linear_combination (norm := module) -e)).2
      exact sub_eq_zero.1 this
    · rintro rfl
      exact ⟨a, by module⟩

/-- A field with `2 ≠ 0` has an element different from `0`, `1`, `-1` exactly if it has more than
three elements. -/
theorem exists_fourth [Invertible (2 : K)] :
    (∃ t : K, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ↔ 3 < ENat.card K := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have h11 : (1 : K) ≠ -1 := fun h => h2 (by linear_combination h)
  have hc : ({0, 1, -1} : Set K).encard = 3 := by
    rw [Set.encard_eq_three]
    exact ⟨0, 1, -1, zero_ne_one, (neg_ne_zero.2 one_ne_zero).symm, h11, rfl⟩
  rw [← Set.encard_univ, ← hc]
  constructor
  · rintro ⟨t, h0, h1, h3⟩
    refine (Set.toFinite _).encard_lt_encard (Set.ssubset_univ_iff.2 fun h => ?_)
    have : t ∈ ({0, 1, -1} : Set K) := h ▸ trivial
    simp [h0, h1, h3] at this
  · intro h
    by_contra hn
    push Not at hn
    refine h.not_ge (Set.encard_le_encard fun t _ => ?_)
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    simp [hn t h0 h1]

end Affine

/-- Halving a segment `RS` with a ruler and a line `g` parallel to it, in an affine plane. The three
kinds of points `X` that do not work are: the points of `RS`, the points of `g`, and the points
halfway between the two lines, that is, the midpoints of a point of `RS` and a point of `g`. -/
theorem halving {K V E : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
    [AddTorsor V E] (hV : finrank K V = 2) {R S : E} (hRS : R ≠ S) {g : AffineSubspace K E}
    (hg : IsLine g) (hpar : g ∥ line[K, R, S]) (hne : g ≠ line[K, R, S]) :
    (∀ X : E, X ∉ line[K, R, S] → X ∉ g →
      (∃! R' : E, R' ∈ line[K, X, R] ∧ R' ∈ g) ∧ (∃! S' : E, S' ∈ line[K, X, S] ∧ S' ∈ g) ∧
      ∀ R' S' : E, R' ∈ line[K, X, R] → R' ∈ g → S' ∈ line[K, X, S] → S' ∈ g →
        R ≠ S' ∧ S ≠ R' ∧
        ((∃ Y : E, Y ∈ line[K, R, S'] ∧ Y ∈ line[K, S, R']) ↔
          ¬ ∃ P ∈ line[K, R, S], ∃ Q ∈ g, X = midpoint K P Q) ∧
        ∀ Y : E, Y ∈ line[K, R, S'] → Y ∈ line[K, S, R'] →
          (∀ Y' : E, Y' ∈ line[K, R, S'] → Y' ∈ line[K, S, R'] → Y' = Y) ∧ X ≠ Y ∧
          ∀ M : E, (M ∈ line[K, X, Y] ∧ M ∈ line[K, R, S]) ↔ M = midpoint K R S) ∧
    ((∃ X : E, X ∉ line[K, R, S] ∧ X ∉ g ∧
      ¬ ∃ P ∈ line[K, R, S], ∃ Q ∈ g, X = midpoint K P Q) ↔ 3 < ENat.card K) := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  obtain ⟨v, w, hi, eR, eS, hpt, hgm⟩ := exists_coordinates hV hRS hg hpar hne
  -- the points of the line `RS`
  have hl : ∀ a b : K, pt R v w a b ∈ line[K, R, S] ↔ b = 0 := by
    intro a b
    have : pt R v w a b ∈ line[K, pt R v w (0 : K) 0, pt R v w (1 : K) 0] ↔ b = 0 := by
      rw [pt_mem_line hi]
      constructor
      · rintro ⟨t, -, h⟩; linear_combination h
      · rintro rfl; exact ⟨a, by ring, by ring⟩
    rwa [← eR, ← eS] at this
  -- the points halfway
  have hhalf : ∀ x y : K, (∃ P ∈ line[K, R, S], ∃ Q ∈ g, pt R v w x y = midpoint K P Q) ↔
      2 * y = 1 := by
    intro x y
    constructor
    · rintro ⟨P, hP, Q, hQ, h⟩
      obtain ⟨p, p', rfl⟩ := hpt P
      obtain ⟨q, q', rfl⟩ := hpt Q
      rw [hl] at hP
      rw [hgm] at hQ
      rw [pt_midpoint hi, hP, hQ] at h
      linear_combination h.2
    · intro h
      exact ⟨pt R v w x 0, (hl _ _).2 rfl, pt R v w x 1, (hgm _ _).2 rfl,
        (pt_midpoint hi).2 ⟨by ring, by rw [h]; ring⟩⟩
  constructor
  · intro X hX1 hX2
    obtain ⟨x, y, rfl⟩ := hpt X
    rw [hl] at hX1
    rw [hgm] at hX2
    -- the common point with `g` of the line through `X` and a point `(c, 0)`
    have hcut : ∀ c a b : K, (pt R v w a b ∈ line[K, pt R v w x y, pt R v w c 0] ∧
        pt R v w a b ∈ g) ↔ a = c + (x - c) / y ∧ b = 1 := by
      intro c a b
      rw [pt_mem_line hi, hgm]
      constructor
      · rintro ⟨⟨t, h1, h3⟩, rfl⟩
        refine ⟨?_, rfl⟩
        field_simp
        linear_combination y * h1 + (c - x) * h3
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨1 - 1 / y, by field_simp; ring, by field_simp; ring⟩, rfl⟩
    have hcut' : ∀ (c : K) (P : E), (P ∈ line[K, pt R v w x y, pt R v w c 0] ∧ P ∈ g) ↔
        P = pt R v w (c + (x - c) / y) 1 := by
      intro c P
      obtain ⟨a, b, rfl⟩ := hpt P
      rw [hcut, pt_inj hi]
    have hcR := hcut' 0
    have hcS := hcut' 1
    rw [← eR] at hcR
    rw [← eS] at hcS
    refine ⟨⟨_, (hcR _).2 rfl, fun P hP => (hcR P).1 hP⟩, ⟨_, (hcS _).2 rfl,
      fun P hP => (hcS P).1 hP⟩, fun R' S' hR1 hR2 hS1 hS2 => ?_⟩
    obtain rfl := (hcR R').1 ⟨hR1, hR2⟩
    obtain rfl := (hcS S').1 ⟨hS1, hS2⟩
    -- the common points `Y`
    have hY : ∀ a b : K, (pt R v w a b ∈ line[K, R, pt R v w (1 + (x - 1) / y) 1] ∧
        pt R v w a b ∈ line[K, S, pt R v w (0 + (x - 0) / y) 1]) ↔
        b * (2 * y - 1) = y ∧ a * (2 * y - 1) = y + x - 1 := by
      intro a b
      have e1 := pt_mem_line (R := R) hi (a := a) (b := b) (c := 0) (d := 0)
        (e := 1 + (x - 1) / y) (f := 1)
      have e2 := pt_mem_line (R := R) hi (a := a) (b := b) (c := 1) (d := 0)
        (e := 0 + (x - 0) / y) (f := 1)
      rw [← eR] at e1
      rw [← eS] at e2
      rw [e1, e2]
      constructor
      · rintro ⟨⟨s, h1, h3⟩, ⟨t, h4, h5⟩⟩
        obtain rfl : s = b := by linear_combination -h3
        obtain rfl : t = s := by linear_combination h3 - h5
        field_simp at h1 h4
        have hb : t * (2 * y - 1) = y := by linear_combination h4 - h1
        refine ⟨hb, mul_left_cancel₀ hX1 ?_⟩
        linear_combination (2 * y - 1) * h1 + (y + x - 1) * hb
      · rintro ⟨hb, ha⟩
        have h0 : 2 * y - 1 ≠ 0 := by
          intro h
          rw [h, mul_zero] at hb
          exact hX1 hb.symm
        refine ⟨⟨b, ?_, by ring⟩, ⟨b, ?_, by ring⟩⟩
        · field_simp
          refine mul_right_cancel₀ h0 ?_
          linear_combination y * ha - (y + x - 1) * hb
        · field_simp
          refine mul_right_cancel₀ h0 ?_
          linear_combination y * ha - (x - y) * hb
    refine ⟨fun h => ?_, fun h => ?_, ?_, fun Y hY1 hY2 => ?_⟩
    · have h' := eR.symm.trans h
      exact zero_ne_one ((pt_inj hi).1 h').2
    · have h' := eS.symm.trans h
      exact zero_ne_one ((pt_inj hi).1 h').2
    · rw [hhalf]
      constructor
      · rintro ⟨Y, hY'⟩ h
        obtain ⟨a, b, rfl⟩ := hpt Y
        have := ((hY a b).1 hY').1
        rw [h, sub_self, mul_zero] at this
        exact hX1 this.symm
      · intro h
        have h0 : 2 * y - 1 ≠ 0 := sub_ne_zero.2 h
        exact ⟨pt R v w ((y + x - 1) / (2 * y - 1)) (y / (2 * y - 1)), (hY _ _).2
          ⟨div_mul_cancel₀ _ h0, div_mul_cancel₀ _ h0⟩⟩
    · obtain ⟨a, b, rfl⟩ := hpt Y
      obtain ⟨hb, ha⟩ := (hY a b).1 ⟨hY1, hY2⟩
      have h0 : 2 * y - 1 ≠ 0 := by
        intro h
        rw [h, mul_zero] at hb
        exact hX1 hb.symm
      have hby : b - y ≠ 0 := by
        intro h
        have h3 : y * (2 * (y - 1)) = 0 := by linear_combination hb - (2 * y - 1) * h
        exact mul_ne_zero hX1 (mul_ne_zero h2 (sub_ne_zero.2 hX2)) h3
      refine ⟨fun Y' h1 h3 => ?_, fun h => ?_, fun M => ?_⟩
      · obtain ⟨a', b', rfl⟩ := hpt Y'
        obtain ⟨hb', ha'⟩ := (hY a' b').1 ⟨h1, h3⟩
        exact (pt_inj hi).2 ⟨mul_right_cancel₀ h0 (ha'.trans ha.symm),
          mul_right_cancel₀ h0 (hb'.trans hb.symm)⟩
      · exact hby (sub_eq_zero.2 ((pt_inj hi).1 h).2.symm)
      · obtain ⟨m, n, rfl⟩ := hpt M
        have hm : pt R v w m n = midpoint K R S ↔ 2 * m = 0 + 1 ∧ 2 * n = 0 + 0 := by
          have := pt_midpoint (R := R) hi (a := m) (b := n) (c := 0) (d := 0) (e := 1) (f := 0)
          rwa [← eR, ← eS] at this
        -- the point `(1/2, 0)` is on the line `XY`
        have hkey : 2 * (x * b - a * y) = b - y := by
          refine mul_right_cancel₀ h0 ?_
          linear_combination (2 * x - 1) * hb - 2 * y * ha
        rw [hl, hm, pt_mem_line hi]
        constructor
        · rintro ⟨⟨t, h1, h3⟩, rfl⟩
          refine ⟨mul_right_cancel₀ hby ?_, by ring⟩
          linear_combination 2 * (b - y) * h1 - 2 * (a - x) * h3 + hkey
        · rintro ⟨h1, h3⟩
          have hn : n = 0 := (mul_eq_zero.1 (h3.trans (add_zero 0))).resolve_left h2
          refine ⟨⟨-y / (b - y), ?_, ?_⟩, hn⟩
          · field_simp
            refine mul_left_cancel₀ h2 ?_
            linear_combination (b - y) * h1 - hkey
          · rw [hn]; field_simp; ring
  · rw [← exists_fourth]
    constructor
    · rintro ⟨X, h1, h3, h4⟩
      obtain ⟨x, y, rfl⟩ := hpt X
      rw [hl] at h1
      rw [hgm] at h3
      rw [hhalf] at h4
      refine ⟨2 * y - 1, sub_ne_zero.2 h4, fun h => h3 ?_, fun h => h1 ?_⟩
      · exact mul_left_cancel₀ h2 (by linear_combination h)
      · exact mul_left_cancel₀ h2 (by linear_combination h)
    · rintro ⟨t, h0, h1, h3⟩
      have e : 2 * ((t + 1) / 2) = t + 1 := mul_div_cancel₀ _ h2
      refine ⟨pt R v w 0 ((t + 1) / 2), ?_, ?_, ?_⟩
      · rw [hl]; intro h; rw [h] at e; exact h3 (by linear_combination -e)
      · rw [hgm]; intro h; rw [h] at e; exact h1 (by linear_combination -e)
      · rw [hhalf, e]; intro h; exact h0 (by linear_combination h)

/-- The diagonals of a parallelogram. The corners are `A`, `B`, `C`, `D` in this order. -/
theorem diagonals {K V E : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
    [AddTorsor V E] {A B C D : E} (h : (B -ᵥ A : V) = C -ᵥ D)
    (hi : LinearIndependent K ![(B -ᵥ A : V), D -ᵥ A]) :
    A ≠ C ∧ B ≠ D ∧
    (∀ M : E, (M ∈ line[K, A, C] ∧ M ∈ line[K, B, D]) ↔ M = midpoint K A C) ∧
    midpoint K A C = midpoint K B D ∧
    midpoint K A C = midpoint K (midpoint K A B) (midpoint K C D) ∧
    midpoint K A C = midpoint K (midpoint K B C) (midpoint K D A) := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  rw [LinearIndependent.pair_iff] at hi
  obtain ⟨v, hv⟩ : ∃ v : V, B -ᵥ A = v := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : V, D -ᵥ A = w := ⟨_, rfl⟩
  rw [hv, hw] at hi
  have eA : A = pt A v w (0 : K) 0 := by simp [pt]
  have eB : B = pt A v w (1 : K) 0 := by simp [pt, ← hv]
  have eD : D = pt A v w (0 : K) 1 := by simp [pt, ← hw]
  have eC : C = pt A v w (1 : K) 1 := by
    rw [pt, one_smul, one_smul, ← hv, h, ← hw, vsub_add_vsub_cancel, vsub_vadd]
  have hm : ∀ a b c d : K, midpoint K (pt A v w a b) (pt A v w c d) =
      pt A v w ((a + c) / 2) ((b + d) / 2) := fun a b c d =>
    ((pt_midpoint hi).2 ⟨mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2⟩).symm
  have hsp : ∀ M : E, M ∈ line[K, A, C] → ∃ a b : K, M = pt A v w a b := by
    intro M hM
    obtain ⟨t, ht⟩ := mem_line.1 hM
    have hCA : (C -ᵥ A : V) = v + w := by rw [← hv, ← hw, h, vsub_add_vsub_cancel]
    refine ⟨t, t, ?_⟩
    rw [pt, ← smul_add, ← hCA, ← ht, vsub_vadd]
  refine ⟨?_, ?_, fun M => ?_, ?_, ?_, ?_⟩
  · rw [eC]; intro h'; exact zero_ne_one ((pt_inj hi).1 (eA.symm.trans h')).1
  · rw [eB, eD]; intro h'; exact one_ne_zero ((pt_inj hi).1 h').1
  · have hAC : ∀ a b : K, pt A v w a b ∈ line[K, A, C] ↔ a = b := by
      intro a b
      have := pt_mem_line (R := A) hi (a := a) (b := b) (c := 0) (d := 0) (e := 1) (f := 1)
      rw [← eA, ← eC] at this
      rw [this]
      constructor
      · rintro ⟨t, h1, h3⟩; linear_combination h1 - h3
      · rintro rfl; exact ⟨a, by ring, by ring⟩
    have hBD : ∀ a b : K, pt A v w a b ∈ line[K, B, D] ↔ a + b = 1 := by
      intro a b
      have := pt_mem_line (R := A) hi (a := a) (b := b) (c := 1) (d := 0) (e := 0) (f := 1)
      rw [← eB, ← eD] at this
      rw [this]
      constructor
      · rintro ⟨t, h1, h3⟩; linear_combination h1 + h3
      · intro h1; exact ⟨b, by linear_combination h1, by ring⟩
    have hmid : ∀ a b : K, pt A v w a b = midpoint K A C ↔ 2 * a = 0 + 1 ∧ 2 * b = 0 + 1 := by
      intro a b
      have := pt_midpoint (R := A) hi (a := a) (b := b) (c := 0) (d := 0) (e := 1) (f := 1)
      rwa [← eA, ← eC] at this
    constructor
    · rintro ⟨h1, h3⟩
      obtain ⟨a, b, rfl⟩ := hsp M h1
      rw [hAC] at h1
      rw [hBD] at h3
      exact (hmid a b).2 ⟨by linear_combination h1 + h3, by linear_combination h3 - h1⟩
    · intro h1
      have h3 : M ∈ line[K, A, C] := h1 ▸ AffineMap.lineMap_mem_affineSpan_pair _ A C
      obtain ⟨a, b, rfl⟩ := hsp M h3
      obtain ⟨h4, h5⟩ := (hmid a b).1 h1
      exact ⟨h3, (hBD a b).2 (mul_left_cancel₀ h2 (by linear_combination h4 + h5))⟩
  all_goals
    have hAC := hm 0 0 1 1
    have hBD := hm 1 0 0 1
    have hAB := hm 0 0 1 0
    have hCD := hm 1 1 0 1
    have hBC := hm 1 0 1 1
    have hDA := hm 0 1 0 0
    simp only [← eA, ← eB, ← eC, ← eD] at hAC hBD hAB hCD hBC hDA
  · rw [hAC, hBD, pt_inj hi]; constructor <;> ring
  · rw [hAC, hAB, hCD, hm, pt_inj hi]; constructor <;> field_simp <;> ring
  · rw [hAC, hBC, hDA, hm, pt_inj hi]; constructor <;> field_simp <;> ring

/-- The claim `m5`. -/
theorem certificate {K : Type*} [Field K] [Invertible (2 : K)] :
    -- a projective map keeps lines
    (∀ {W W' : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
      (T : W ≃ₗ[K] W') (P Q R : ℙ K W),
      (pmap T P).submodule ≤ (pmap T Q).submodule ⊔ (pmap T R).submodule ↔
        P.submodule ≤ Q.submodule ⊔ R.submodule) ∧
    (∀ {V E : Type*} [AddCommGroup V] [Module K V] [AddTorsor V E],
      -- the parallelogram with the corners `A, B, C, D`: the diagonals `AC` and `BD` have exactly one
      -- common point, the midpoint of each of them, and it is the midpoint of the midpoints of two
      -- opposite sides, for both pairs of such sides
      (∀ A B C D : E, (B -ᵥ A : V) = C -ᵥ D → LinearIndependent K ![(B -ᵥ A : V), D -ᵥ A] →
        A ≠ C ∧ B ≠ D ∧
        (∀ M : E, (M ∈ line[K, A, C] ∧ M ∈ line[K, B, D]) ↔ M = midpoint K A C) ∧
        midpoint K A C = midpoint K B D ∧
        midpoint K A C = midpoint K (midpoint K A B) (midpoint K C D) ∧
        midpoint K A C = midpoint K (midpoint K B C) (midpoint K D A) ∧
        -- in every picture the lines through the pictures of opposite corners have exactly one
        -- common point, the picture of this midpoint
        ∀ {W' : Type*} [AddCommGroup W'] [Module K W'] (O : E) (T : (K × V) ≃ₗ[K] W'),
          pmap T (hat O A) ≠ pmap T (hat O C) ∧ pmap T (hat O B) ≠ pmap T (hat O D) ∧
          ∀ Z : ℙ K W',
            (Z.submodule ≤ (pmap T (hat O A)).submodule ⊔ (pmap T (hat O C)).submodule ∧
              Z.submodule ≤ (pmap T (hat O B)).submodule ⊔ (pmap T (hat O D)).submodule) ↔
            Z = pmap T (hat O (midpoint K (midpoint K A B) (midpoint K C D)))) ∧
      -- for the point at infinity `I` of a line the cross ratio is `-1` exactly for the midpoint
      (∀ (O : E) (l : AffineSubspace K E), IsLine l → ∀ I : ℙ K (K × V), IsInfinityOf I l →
        ∀ B C D : E, B ∈ l → C ∈ l → D ∈ l → B ≠ C →
          (cr I (hat O B) (hat O C) (hat O D) = ((-1 : K) : OnePoint K) ↔ B = midpoint K C D)) ∧
      -- halving the segment `RS` in a plane with a line `g` parallel to it
      (finrank K V = 2 → ∀ R S : E, R ≠ S → ∀ g : AffineSubspace K E, IsLine g →
        g ∥ line[K, R, S] → g ≠ line[K, R, S] →
        -- `X` is on neither line: then `R'` and `S'` exist and are unique
        (∀ X : E, X ∉ line[K, R, S] → X ∉ g →
          (∃! R' : E, R' ∈ line[K, X, R] ∧ R' ∈ g) ∧ (∃! S' : E, S' ∈ line[K, X, S] ∧ S' ∈ g) ∧
          ∀ R' S' : E, R' ∈ line[K, X, R] → R' ∈ g → S' ∈ line[K, X, S] → S' ∈ g →
            R ≠ S' ∧ S ≠ R' ∧
            -- `Y` exists exactly if `X` is not halfway between the two lines
            ((∃ Y : E, Y ∈ line[K, R, S'] ∧ Y ∈ line[K, S, R']) ↔
              ¬ ∃ P ∈ line[K, R, S], ∃ Q ∈ g, X = midpoint K P Q) ∧
            -- then `Y` is unique, `X ≠ Y`, and `XY` meets `RS` exactly in the midpoint
            ∀ Y : E, Y ∈ line[K, R, S'] → Y ∈ line[K, S, R'] →
              (∀ Y' : E, Y' ∈ line[K, R, S'] → Y' ∈ line[K, S, R'] → Y' = Y) ∧ X ≠ Y ∧
              ∀ M : E, (M ∈ line[K, X, Y] ∧ M ∈ line[K, R, S]) ↔ M = midpoint K R S) ∧
        -- a point `X` that is not excluded exists exactly if `K` has more than three elements
        ((∃ X : E, X ∉ line[K, R, S] ∧ X ∉ g ∧
          ¬ ∃ P ∈ line[K, R, S], ∃ Q ∈ g, X = midpoint K P Q) ↔ 3 < ENat.card K))) ∧
    -- the real numbers are more than three
    3 < ENat.card ℝ := by
  refine ⟨fun T P Q R => pmap_line T P Q R, ?_, by
    rw [ENat.card_eq_top_of_infinite]; exact ENat.natCast_lt_top 3⟩
  intro V E _ _ _
  refine ⟨fun A B C D h hi => ?_, fun O l hl I hI B C D hB hC hD hBC => ?_,
    fun hV R S hRS g hg hpar hne => halving hV hRS hg hpar hne⟩
  · obtain ⟨hAC, hBD, hM, e1, e2, e3⟩ := diagonals h hi
    refine ⟨hAC, hBD, hM, e1, e2, e3, fun {W'} _ _ O T => ?_⟩
    refine ⟨(pmap_injective T).ne ((hat_injective O).ne hAC),
      (pmap_injective T).ne ((hat_injective O).ne hBD), fun Z => ?_⟩
    rw [← e2]
    have hon : (hat (K := K) O (midpoint K A C)).submodule ≤
        (hat O A).submodule ⊔ (hat O C).submodule ∧ (hat (K := K) O (midpoint K A C)).submodule ≤
        (hat O B).submodule ⊔ (hat O D).submodule := by
      rw [hat_line, hat_line]; exact (hM _).2 rfl
    have hne : (hat (K := K) O A).submodule ⊔ (hat O C).submodule ≠
        (hat O B).submodule ⊔ (hat O D).submodule := by
      intro e
      -- otherwise `A` would be on both diagonals, and so would `C`
      have hA := (hM A).1 ⟨(hat_line O A A C).1 le_sup_left,
        (hat_line O A B D).1 (e ▸ le_sup_left)⟩
      have hC := (hM C).1 ⟨(hat_line O C A C).1 le_sup_right,
        (hat_line O C B D).1 (e ▸ le_sup_right)⟩
      exact hAC (hA.trans hC.symm)
    constructor
    · rintro ⟨h1, h3⟩
      -- every point of the image is the image of a point
      obtain ⟨z, hz⟩ := IsPt.exists Z
      have hz0 : T.symm z ≠ 0 := fun h => hz.1 (by simpa using h)
      have hz' : Z = pmap T (Projectivization.mk K (T.symm z) hz0) := by
        have : IsPt (Projectivization.mk K (T.symm z) hz0) (T.symm z) := ⟨hz0, rfl⟩
        exact hz.eq (by simpa using this.pmap T)
      rw [hz', pmap_line] at h1 h3
      rw [hz', common_unique ((hat_injective O).ne hAC) ((hat_injective O).ne hBD) hne h1 h3
        hon.1 hon.2]
    · rintro rfl
      rw [pmap_line, pmap_line]
      exact hon
  · obtain ⟨t, ht, e⟩ := cr_infinity O hl hI hB hC hD hBC
    have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
    rw [e, OnePoint.coe_eq_coe, eq_comm (a := B), midpoint_eq_iff', Equiv.pointReflection_apply]
    constructor
    · rintro rfl
      rw [eq_comm, eq_vadd_iff_vsub_eq, ht.2, neg_one_smul, neg_vsub_eq_vsub_rev]
    · intro h
      have h3 : (D -ᵥ B : V) = (-1 : K) • (C -ᵥ B) := by
        rw [← h, vadd_vsub, neg_one_smul, neg_vsub_eq_vsub_rev]
      exact ht.unique ⟨ht.1, h3⟩

end Arche.Developments.TheCar.Claim5
