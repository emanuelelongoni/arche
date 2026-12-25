import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Algebra.BigOperators.Finprod
import Arche.Lessons.Next.N10Shapes.Coins

/-! Certificates for `geo.shapes.centre-symmetry.proof`, `geo.shapes.false-stretch.witness` and
`geo.shapes.fixed-weights.proof`. The plane is `ℂ`. -/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.Centres
open Complex ComplexConjugate
open Arche.Lessons.Triangles.Centres
  (Triangle det triangle_iff IsCircumcircle line Equilateral det_combo det_mean det_sum det_rot)
open Coins (ip IsOrthocentre IsNinePoint euler exists_circumcircle norm_sq ninePoint_unique)

/-! ### Definitions (geo.shapes.centre) -/

/-- A similarity: it multiplies all distances by one number `k > 0`. -/
def IsSimilarity (f : ℂ → ℂ) : Prop := ∃ k > 0, ∀ p q, dist (f p) (f q) = k * dist p q

/-- A triangle without names: the set of three points that are not on one line. -/
def IsTriangle (T : Set ℂ) : Prop := ∃ a b c, Triangle a b c ∧ T = {a, b, c}

/-- A centre is a rule on triangles that respects all similarities. The values of `Z` on sets that
are not triangles play no role. -/
def IsCentre (Z : Set ℂ → ℂ) : Prop :=
  ∀ T, IsTriangle T → ∀ f, IsSimilarity f → Z (f '' T) = f (Z T)

/-- An affine centre respects all bijective affine maps. -/
def IsAffineCentre (Z : Set ℂ → ℂ) : Prop :=
  ∀ T, IsTriangle T → ∀ f : ℂ ≃ᵃ[ℝ] ℂ, Z (f '' T) = f (Z T)

/-- The centroid, as a function of the set of the corners. -/
def centroid (T : Set ℂ) : ℂ := (∑ᶠ z ∈ T, z) / 3

/-! ### Affine maps and averages -/

lemma centroid_eq {a b c : ℂ} (h : Triangle a b c) : centroid {a, b, c} = (a + b + c) / 3 := by
  have h1 : a ∉ ({b, c} : Set ℂ) := by
    rintro (e | e); exacts [h.ne e, h.rot.rot.ne e.symm]
  rw [centroid, finsum_mem_insert _ h1 (Set.toFinite _), finsum_mem_pair h.rot.ne]; ring

/-- Affine maps respect averages (geo.affine.map-averages), for three points. -/
lemma map_avg (f : ℂ ≃ᵃ[ℝ] ℂ) (a b c : ℂ) {u v w : ℝ} (h : u + v + w = 1) :
    f (u * a + v * b + w * c) = u * f a + v * f b + w * f c := by
  have k : ∀ z, f z = f.linear z + f 0 := by
    intro z; have := f.map_vadd 0 z; simpa using this
  have l : ∀ (r : ℝ) (z : ℂ), f.linear (r * z) = r * f.linear z := by
    intro r z; have := f.linear.map_smul r z; simpa using this
  have hc : (u : ℂ) + v + w = 1 := by exact_mod_cast h
  rw [k, k a, k b, k c, map_add, map_add, l, l, l]
  linear_combination (-(f 0)) * hc

lemma map_centroid (f : ℂ ≃ᵃ[ℝ] ℂ) (a b c : ℂ) :
    f ((a + b + c) / 3) = (f a + f b + f c) / 3 := by
  have := map_avg f a b c (u := 1 / 3) (v := 1 / 3) (w := 1 / 3) (by norm_num)
  push_cast at this
  rw [show (a + b + c) / 3 = 1 / 3 * a + 1 / 3 * b + 1 / 3 * c by ring, this]; ring

/-- Every point has weights with respect to a triangle (geo.affine.coordinates). -/
lemma weights {a b c : ℂ} (h : Triangle a b c) (p : ℂ) :
    ∃ u v w : ℝ, u + v + w = 1 ∧ p = u * a + v * b + w * c := by
  have hS := triangle_iff.1 h
  have hS' : (det a b c : ℂ) ≠ 0 := by exact_mod_cast hS
  refine ⟨det b c p / det a b c, det c a p / det a b c, det a b p / det a b c, ?_, ?_⟩
  · rw [← add_div, ← add_div, det_sum, div_self hS]
  · push_cast; field_simp; linear_combination det_combo a b c p

/-- The weights are unique (geo.affine.coordinates). -/
lemma weights_unique {a b c : ℂ} (h : Triangle a b c) {u v w u' v' w' : ℝ} (s : u + v + w = 1)
    (s' : u' + v' + w' = 1) (e : (u * a + v * b + w * c : ℂ) = u' * a + v' * b + w' * c) :
    u = u' ∧ v = v' ∧ w = w' := by
  have hS := triangle_iff.1 h
  have k1 := det_mean a b c s
  rw [e, det_mean a b c s'] at k1
  have k2 := det_mean b c a (x := v) (y := w) (z := u) (by linarith)
  rw [show (v * b + w * c + u * a : ℂ) = v' * b + w' * c + u' * a by linear_combination e,
    det_mean b c a (by linarith), det_rot a b c] at k2
  have e1 := mul_right_cancel₀ hS k1
  have e2 := mul_right_cancel₀ hS k2
  exact ⟨e1.symm, e2.symm, by linarith⟩

lemma linearIndependent_sides {a b c : ℂ} (h : Triangle a b c) :
    LinearIndependent ℝ ![b - a, c - a] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have hS := triangle_iff.1 h
  have e1 := congrArg re e
  have e2 := congrArg im e
  simp at e1 e2
  constructor
  · apply (mul_eq_zero.1 (?_ : s * det a b c = 0)).resolve_right hS
    simp only [det, sub_re, sub_im]; linear_combination (c.im - a.im) * e1 - (c.re - a.re) * e2
  · apply (mul_eq_zero.1 (?_ : t * det a b c = 0)).resolve_right hS
    simp only [det, sub_re, sub_im]; linear_combination (b.re - a.re) * e2 - (b.im - a.im) * e1

/-- There is an affine bijection between any two triangles, corner by corner
(geo.affine.determined). -/
lemma exists_affine {a b c a' b' c' : ℂ} (h : Triangle a b c) (h' : Triangle a' b' c') :
    ∃ f : ℂ ≃ᵃ[ℝ] ℂ, f a = a' ∧ f b = b' ∧ f c = c' := by
  let B := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_sides h) (by simp)
  let B' := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_sides h') (by simp)
  let L : ℂ ≃ₗ[ℝ] ℂ := B.equiv B' (Equiv.refl _)
  have L1 : L (b - a) = b' - a' := by
    have := B.equiv_apply 0 B' (Equiv.refl _)
    simpa [B, B'] using this
  have L2 : L (c - a) = c' - a' := by
    have := B.equiv_apply 1 B' (Equiv.refl _)
    simpa [B, B'] using this
  refine ⟨(AffineEquiv.vaddConst ℝ a).symm.trans (L.toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ a')), ?_, ?_, ?_⟩
  · simp
  · simp [L1]
  · simp [L2]

/-- An affine map that fixes the three corners is the identity (geo.affine.determined). -/
lemma affine_id {a b c : ℂ} (h : Triangle a b c) (f : ℂ ≃ᵃ[ℝ] ℂ) (ha : f a = a) (hb : f b = b)
    (hc : f c = c) (z : ℂ) : f z = z := by
  obtain ⟨u, v, w, s, rfl⟩ := weights h z
  rw [map_avg f a b c s, ha, hb, hc]

/-! ### Similarities -/

/-- A similarity is affine and bijective. -/
lemma similarity_affine {f : ℂ → ℂ} (h : IsSimilarity f) : ∃ g : ℂ ≃ᵃ[ℝ] ℂ, ∀ z, g z = f z := by
  obtain ⟨k, hk, h⟩ := h
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have iso : Isometry fun z => f z / k := by
    refine Isometry.of_dist_eq fun p q => ?_
    rw [dist_eq, ← sub_div, norm_div, ← dist_eq, h, norm_real, Real.norm_eq_abs, abs_of_pos hk]
    field_simp
  let g := iso.affineIsometryOfStrictConvexSpace.toAffineIsometryEquiv rfl
  refine ⟨g.toAffineEquiv.trans (LinearEquiv.smulOfNeZero ℝ ℂ k hk.ne').toAffineEquiv, fun z => ?_⟩
  have : g z = f z / k := rfl
  simp [this]; field_simp

lemma coe_eq {f : ℂ → ℂ} {g : ℂ ≃ᵃ[ℝ] ℂ} (h : ∀ z, g z = f z) :
    ⇑g = f := funext h

lemma IsSimilarity.comp {f g : ℂ → ℂ} (hf : IsSimilarity f) (hg : IsSimilarity g) :
    IsSimilarity (f ∘ g) := by
  obtain ⟨k, hk, hf⟩ := hf
  obtain ⟨l, hl, hg⟩ := hg
  exact ⟨k * l, by positivity, fun p q => by simp only [Function.comp]; rw [hf, hg]; ring⟩

lemma IsSimilarity.inverse {f : ℂ → ℂ} (hf : IsSimilarity f) :
    ∃ g, IsSimilarity g ∧ (∀ z, g (f z) = z) ∧ ∀ z, f (g z) = z := by
  obtain ⟨e, he⟩ := similarity_affine hf
  obtain ⟨k, hk, hf⟩ := hf
  have r : ∀ z, f (e.symm z) = z := fun z => by rw [← he]; simp
  refine ⟨e.symm, ⟨k⁻¹, by positivity, fun p q => ?_⟩, fun z => by rw [← he]; simp, r⟩
  have := hf (e.symm p) (e.symm q)
  rw [r, r] at this
  rw [this]; field_simp

lemma isSimilarity_id : IsSimilarity id := ⟨1, one_pos, fun _ _ => by simp⟩

/-- Every affine centre is a centre. -/
lemma IsAffineCentre.isCentre {Z : Set ℂ → ℂ} (h : IsAffineCentre Z) : IsCentre Z := by
  intro T hT f hf
  obtain ⟨g, hg⟩ := similarity_affine hf
  have := h T hT g
  rwa [coe_eq hg] at this

lemma image_three (f : ℂ → ℂ) (a b c : ℂ) : f '' {a, b, c} = {f a, f b, f c} := by
  simp [Set.image_insert_eq]

lemma affine_triangle (f : ℂ ≃ᵃ[ℝ] ℂ) {a b c : ℂ} (h : Triangle a b c) :
    Triangle (f a) (f b) (f c) := by
  have k := f.affineIndependent_iff.2 (affineIndependent_iff_not_collinear_set.2 h)
  refine affineIndependent_iff_not_collinear_set.1 ?_
  convert k using 1
  ext i; fin_cases i <;> rfl

lemma affine_isTriangle (f : ℂ ≃ᵃ[ℝ] ℂ) {T : Set ℂ} (h : IsTriangle T) : IsTriangle (f '' T) := by
  obtain ⟨a, b, c, h, rfl⟩ := h
  exact ⟨_, _, _, affine_triangle f h, image_three f a b c⟩

/-! ### What symmetry says about centres -/

/-- Step 1. A symmetry of the triangle fixes the value of a centre. -/
lemma fixed {Z : Set ℂ → ℂ} (hZ : IsCentre Z) {T : Set ℂ} (hT : IsTriangle T) {f : ℂ → ℂ}
    (hf : IsSimilarity f) (h : f '' T = T) : f (Z T) = Z T := by
  have := hZ T hT f hf; rw [h] at this; exact this.symm

lemma fixed_affine {Z : Set ℂ → ℂ} (hZ : IsAffineCentre Z) {T : Set ℂ} (hT : IsTriangle T)
    (f : ℂ ≃ᵃ[ℝ] ℂ) (h : f '' T = T) : f (Z T) = Z T := by
  have := hZ T hT f; rw [h] at this; exact this.symm

/-- The turn by 120 degrees around the centroid permutes the corners of an equilateral triangle:
`ω` is a third root of unity, `ω ≠ 1`. -/
lemma turn {a b c : ℂ} (h : Triangle a b c) (e : Equilateral a b c) :
    ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 ∧ ‖ω‖ = 1 ∧ ∀ g, g = (a + b + c) / 3 →
      g + ω * (a - g) = b ∧ g + ω * (b - g) = c ∧ g + ω * (c - g) = a := by
  have hu : b - a ≠ 0 := sub_ne_zero.2 h.ne.symm
  have hu' : 0 < ‖b - a‖ := norm_pos_iff.2 hu
  obtain ⟨e1, e2⟩ := e
  have n1 : ‖c - a‖ = ‖b - a‖ := by
    rw [← dist_eq, ← dist_eq, ← e2, ← e1, dist_comm]
  have n2 : ‖c - b‖ = ‖b - a‖ := by
    rw [← dist_eq, ← dist_eq, dist_comm c b, ← e1, dist_comm]
  set w := (c - a) / (b - a) with hw
  have hc : c = a + w * (b - a) := by rw [hw]; field_simp; ring
  have w1 : ‖w‖ = 1 := by rw [hw, norm_div, n1, div_self hu'.ne']
  have w2 : ‖w - 1‖ = 1 := by
    rw [hw, show (c - a) / (b - a) - 1 = (c - b) / (b - a) by field_simp; ring, norm_div, n2,
      div_self hu'.ne']
  rw [Coins.norm_eq_iff zero_le_one] at w1 w2
  simp [ip] at w1 w2
  have hre : w.re = 1 / 2 := by linarith
  have hw0 : w ^ 2 - w + 1 = 0 := by
    apply Complex.ext
    · simp [pow_two]; rw [hre] at w1 ⊢; linarith
    · simp [pow_two]; rw [hre]; ring
  refine ⟨w - 1, by linear_combination hw0, ?_, ?_⟩
  · rw [Coins.norm_eq_iff zero_le_one]; simp [ip]; linarith
  · rintro g rfl
    rw [hc]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-(b - a) / 3) * hw0
    · linear_combination (-(b - a) / 3) * hw0
    · linear_combination (2 * (b - a) / 3) * hw0

lemma turn_similarity {ω : ℂ} (h : ‖ω‖ = 1) (g : ℂ) : IsSimilarity fun z => g + ω * (z - g) :=
  ⟨1, one_pos, fun p q => by
    rw [dist_eq, dist_eq, show g + ω * (p - g) - (g + ω * (q - g)) = ω * (p - q) by ring, norm_mul,
      h]⟩

/-- Step 2, equilateral triangles. -/
lemma equilateral {Z : Set ℂ → ℂ} (hZ : IsCentre Z) {a b c : ℂ} (h : Triangle a b c)
    (e : Equilateral a b c) : Z {a, b, c} = (a + b + c) / 3 := by
  obtain ⟨ω, hω, n, k⟩ := turn h e
  obtain ⟨k1, k2, k3⟩ := k _ rfl
  set g := (a + b + c) / 3
  have im : (fun z => g + ω * (z - g)) '' {a, b, c} = {a, b, c} := by
    rw [image_three]; simp only [k1, k2, k3]
    ext z; simp; tauto
  have fx := fixed hZ ⟨a, b, c, h, rfl⟩ (turn_similarity n g) im
  -- the turn has only one fixed point
  have h1 : ω - 1 ≠ 0 := by
    intro h1
    rw [sub_eq_zero.1 h1] at hω; norm_num at hω
  have : (ω - 1) * (Z {a, b, c} - g) = 0 := by linear_combination fx
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h1)

/-- Step 2, isosceles triangles. The reflection is `z ↦ a + (d / conj d) * conj (z - a)`, where `d` is
the direction of the axis. -/
lemma isosceles {Z : Set ℂ → ℂ} (hZ : IsCentre Z) {a b c : ℂ} (h : Triangle a b c)
    (e : dist a b = dist a c) : Z {a, b, c} ∈ line a ((b + c) / 2) := by
  set d := (b + c) / 2 - a with hd
  have hd0 : d ≠ 0 := by
    intro h0
    apply triangle_iff.1 h
    have : a = (b + c) / 2 := by linear_combination -h0
    rw [this]; simp [det]; ring
  have hc0 : conj d ≠ 0 := by simpa using hd0
  have hn : (b - a) * conj (b - a) = (c - a) * conj (c - a) := by
    rw [mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq, ← dist_eq, ← dist_eq,
      dist_comm b a, dist_comm c a, e]
  have dd : conj d = (conj (b - a) + conj (c - a)) / 2 := by
    rw [hd]; simp only [map_sub, map_div₀, map_add, Complex.conj_ofNat]; ring
  have dd' : d = ((b - a) + (c - a)) / 2 := by rw [hd]; ring
  let f : ℂ → ℂ := fun z => a + d / conj d * conj (z - a)
  have fa : f a = a := by simp [f]
  have fb : f b = c := by
    have : d * conj (b - a) = (c - a) * conj d := by rw [dd, dd']; linear_combination hn / 2
    simp only [f]; rw [div_mul_eq_mul_div, this]; field_simp; ring
  have fc : f c = b := by
    have : d * conj (c - a) = (b - a) * conj d := by rw [dd, dd']; linear_combination -hn / 2
    simp only [f]; rw [div_mul_eq_mul_div, this]; field_simp; ring
  have fs : IsSimilarity f := by
    refine ⟨1, one_pos, fun p q => ?_⟩
    have : f p - f q = d / conj d * conj (p - q) := by simp [f]; ring
    rw [dist_eq, this, norm_mul, norm_div, norm_conj, norm_conj, div_self (norm_ne_zero_iff.2 hd0),
      dist_eq]
  have im : f '' {a, b, c} = {a, b, c} := by
    rw [image_three, fa, fb, fc, Set.pair_comm]
  have fx := fixed hZ ⟨a, b, c, h, rfl⟩ fs im
  -- the fixed points of the reflection are the points of the axis
  set z := Z {a, b, c}
  have h1 : d * conj (z - a) = (z - a) * conj d := by
    have : d / conj d * conj (z - a) = z - a := by linear_combination fx
    rw [div_mul_eq_mul_div, div_eq_iff hc0] at this
    exact this
  have real : conj ((z - a) / d) = (z - a) / d := by
    rw [map_div₀, div_eq_div_iff hc0 hd0]; linear_combination h1
  obtain ⟨t, ht⟩ := conj_eq_iff_real.1 real
  exact ⟨t, by rw [← hd, ← ht]; field_simp; ring⟩

/-- Step 3. A similarity that carries a triangle with three different sides to itself is the
identity. -/
lemma rigid {a b c : ℂ} (h : Triangle a b c) (h1 : dist a b ≠ dist b c) (h2 : dist b c ≠ dist c a)
    (h3 : dist c a ≠ dist a b) {f : ℂ → ℂ} (hf : IsSimilarity f)
    (im : f '' {a, b, c} = {a, b, c}) : ∀ z, f z = z := by
  obtain ⟨g, hg⟩ := similarity_affine hf
  obtain ⟨k, hk, hf⟩ := hf
  have inj : Function.Injective f := by
    rw [← coe_eq hg]; exact g.injective
  have per : 0 < dist a b + dist b c + dist c a := by
    have := dist_pos.2 h.ne; positivity
  have ma : f a = a ∨ f a = b ∨ f a = c := by
    have : f a ∈ ({a, b, c} : Set ℂ) := im ▸ ⟨a, by simp, rfl⟩
    simpa using this
  have mb : f b = a ∨ f b = b ∨ f b = c := by
    have : f b ∈ ({a, b, c} : Set ℂ) := im ▸ ⟨b, by simp, rfl⟩
    simpa using this
  have mc : f c = a ∨ f c = b ∨ f c = c := by
    have : f c ∈ ({a, b, c} : Set ℂ) := im ▸ ⟨c, by simp, rfl⟩
    simpa using this
  have nab : f a ≠ f b := fun e => h.ne (inj e)
  have nbc : f b ≠ f c := fun e => h.rot.ne (inj e)
  have nca : f c ≠ f a := fun e => h.rot.rot.ne (inj e)
  have dab := hf a b
  have dbc := hf b c
  have dca := hf c a
  -- `f` multiplies the perimeter by `k` and keeps it
  have hk1 : k = 1 := by
    have : dist (f a) (f b) + dist (f b) (f c) + dist (f c) (f a) =
        dist a b + dist b c + dist c a := by
      rcases ma with e | e | e <;> rcases mb with e' | e' | e' <;> rcases mc with e'' | e'' | e'' <;>
        simp only [e, e', e'', ne_eq, not_true_eq_false] at nab nbc nca ⊢ <;>
        linarith [dist_comm a b, dist_comm b c, dist_comm c a]
    rw [dab, dbc, dca] at this
    exact mul_right_cancel₀ per.ne' (by linarith)
  rw [hk1, one_mul] at dab dbc dca
  -- each side goes to itself, so each corner does
  have corners : f a = a ∧ f b = b ∧ f c = c := by
    rcases ma with e | e | e <;> rcases mb with e' | e' | e' <;> rcases mc with e'' | e'' | e'' <;>
      simp only [e, e', e'', ne_eq, not_true_eq_false] at nab nbc nca dab dbc dca ⊢ <;>
      first
        | exact ⟨trivial, trivial, trivial⟩
        | (exfalso
           first
            | exact h1 (by linarith [dist_comm a b, dist_comm b c, dist_comm c a])
            | exact h2 (by linarith [dist_comm a b, dist_comm b c, dist_comm c a])
            | exact h3 (by linarith [dist_comm a b, dist_comm b c, dist_comm c a]))
  intro z
  rw [← hg]
  exact affine_id h g (by rw [hg, corners.1]) (by rw [hg, corners.2.1]) (by rw [hg, corners.2.2]) z

/-- The centroid is an affine centre, because affine maps respect averages. -/
lemma centroid_affineCentre : IsAffineCentre centroid := by
  rintro T ⟨a, b, c, h, rfl⟩ f
  rw [image_three, centroid_eq (affine_triangle f h), centroid_eq h, map_centroid]

open Classical in
/-- Step 3, the rule: `Z(f(T)) = f(p)` for the similarities `f`, and the centroid for the triangles
that are not similar to `T`. -/
def prescribed (T : Set ℂ) (p : ℂ) (S : Set ℂ) : ℂ :=
  if h : ∃ f, IsSimilarity f ∧ S = f '' T then h.choose p else centroid S

/-- The rule is well defined. -/
lemma prescribed_eq {T : Set ℂ} (p : ℂ)
    (hT : ∀ f, IsSimilarity f → f '' T = T → ∀ z, f z = z) {f : ℂ → ℂ} (hf : IsSimilarity f) :
    prescribed T p (f '' T) = f p := by
  have ex : ∃ f', IsSimilarity f' ∧ f '' T = f' '' T := ⟨f, hf, rfl⟩
  rw [prescribed, dite_eq_left ex]
  obtain ⟨h1, h2⟩ := ex.choose_spec
  set f' := ex.choose
  obtain ⟨g, hg, gf, fg⟩ := hf.inverse
  have := hT (g ∘ f') (hg.comp h1) (by
    rw [Set.image_comp, ← h2, ← Set.image_comp]
    simp [gf]) p
  rw [← fg (f' p)]; exact congrArg f this

lemma prescribed_centre {T : Set ℂ} (p : ℂ)
    (hT : ∀ f, IsSimilarity f → f '' T = T → ∀ z, f z = z) : IsCentre (prescribed T p) := by
  intro S hS h hh
  by_cases k : ∃ f, IsSimilarity f ∧ S = f '' T
  · obtain ⟨f, hf, rfl⟩ := k
    rw [prescribed_eq p hT hf, ← Set.image_comp, prescribed_eq p hT (hh.comp hf)]; rfl
  · have k' : ¬ ∃ f, IsSimilarity f ∧ h '' S = f '' T := by
      rintro ⟨f, hf, e⟩
      obtain ⟨g, hg, gh, -⟩ := hh.inverse
      refine k ⟨g ∘ f, hg.comp hf, ?_⟩
      rw [Set.image_comp, ← e, ← Set.image_comp]
      simp [gh]
    rw [prescribed, dite_eq_right k', prescribed, dite_eq_right k]
    exact centroid_affineCentre.isCentre S hS h hh

/-- Step 4. All weights of the value of an affine centre are equal. -/
lemma affine_only {Z : Set ℂ → ℂ} (hZ : IsAffineCentre Z) {a b c : ℂ} (h : Triangle a b c) :
    Z {a, b, c} = (a + b + c) / 3 := by
  obtain ⟨u, v, w, s, e⟩ := weights h (Z {a, b, c})
  have uv : u = v := by
    -- the affine bijection that exchanges `a` and `b` and fixes `c`
    obtain ⟨f, fa, fb, fc⟩ := exists_affine h
      (show Triangle b a c by
        have := h; unfold Triangle at *; rwa [Set.insert_comm])
    have fx := fixed_affine hZ ⟨a, b, c, h, rfl⟩ f (by
      rw [image_three, fa, fb, fc, Set.insert_comm])
    rw [e, map_avg f a b c s, fa, fb, fc] at fx
    exact (weights_unique h (u := v) (v := u) (w := w) (by linarith) s
      (by linear_combination fx)).1.symm
  have vw : v = w := by
    obtain ⟨f, fa, fb, fc⟩ := exists_affine h
      (show Triangle a c b by have := h; unfold Triangle at *; rwa [Set.pair_comm])
    have fx := fixed_affine hZ ⟨a, b, c, h, rfl⟩ f (by
      rw [image_three, fa, fb, fc, Set.pair_comm])
    rw [e, map_avg f a b c s, fa, fb, fc] at fx
    exact (weights_unique h (u := u) (v := w) (w := v) (by linarith) s
      (by linear_combination fx)).2.1.symm
  have hu : u = 1 / 3 := by linarith
  have hv : v = 1 / 3 := by linarith
  have hw : w = 1 / 3 := by linarith
  rw [e, hu, hv, hw]; push_cast; ring

/-- **geo.shapes.centre-symmetry.proof**. -/
theorem centre_symmetry :
    -- (a)
    (∀ Z, IsCentre Z → ∀ a b c : ℂ, Triangle a b c →
      (Equilateral a b c → Z {a, b, c} = centroid {a, b, c}) ∧
      (dist a b = dist a c → Z {a, b, c} ∈ line a ((b + c) / 2))) ∧
    -- (b)
    (∀ a b c : ℂ, Triangle a b c → dist a b ≠ dist b c → dist b c ≠ dist c a →
      dist c a ≠ dist a b → ∀ p, ∃ Z, IsCentre Z ∧ Z {a, b, c} = p) ∧
    -- (c)
    IsAffineCentre centroid ∧
      (∀ Z, IsAffineCentre Z → ∀ T, IsTriangle T → Z T = centroid T) ∧
    -- the centroid is the average of the corners
    ∀ a b c : ℂ, Triangle a b c → centroid {a, b, c} = (a + b + c) / 3 := by
  refine ⟨fun Z hZ a b c h => ⟨fun e => ?_, isosceles hZ h⟩, fun a b c h h1 h2 h3 p => ?_,
    centroid_affineCentre, ?_, fun a b c h => centroid_eq h⟩
  · rw [equilateral hZ h e, centroid_eq h]
  · have hT := fun f hf => rigid h h1 h2 h3 (f := f) hf
    refine ⟨prescribed {a, b, c} p, prescribed_centre p hT, ?_⟩
    have := prescribed_eq p hT isSimilarity_id
    simpa using this
  · rintro Z hZ T ⟨a, b, c, h, rfl⟩
    rw [affine_only hZ h, centroid_eq h]

/-! ### The centre of a circle that is stretched -/

/-- Three arrows of the length `R` with the sum `0`: two of them have the product `-R²/2`. -/
lemma third {x y z : ℂ} {R : ℝ} (hx : ip x x = R ^ 2) (hy : ip y y = R ^ 2) (hz : ip z z = R ^ 2)
    (h : x + y + z = 0) : ip x y = -R ^ 2 / 2 := by
  obtain rfl : z = -(x + y) := by linear_combination h
  simp [ip] at *; linarith

/-- In an equilateral triangle the centroid is the circumcentre: the turn keeps the distance. -/
lemma equilateral_circle {a b c : ℂ} (h : Triangle a b c) (e : Equilateral a b c) :
    IsCircumcircle a b c ((a + b + c) / 3) (dist a ((a + b + c) / 3)) := by
  obtain ⟨ω, -, n, k⟩ := turn h e
  obtain ⟨k1, k2, -⟩ := k _ rfl
  set g := (a + b + c) / 3
  have kb : dist b g = dist a g := by
    conv_lhs => rw [← k1]
    rw [dist_eq, add_sub_cancel_left, norm_mul, n, one_mul, dist_eq]
  have kc : dist c g = dist b g := by
    conv_lhs => rw [← k2]
    rw [dist_eq, add_sub_cancel_left, norm_mul, n, one_mul, dist_eq]
  exact ⟨rfl, kb, kc.trans kb⟩

/-- The circumcentre is determined by the triangle. -/
lemma circumcentre_unique {a b c o o' : ℂ} {R R' : ℝ} (h : Triangle a b c)
    (h1 : IsCircumcircle a b c o R) (h2 : IsCircumcircle a b c o' R') : o = o' := by
  by_contra hn
  rcases Coins.two_circles hn h.ne h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 with e | e
  · exact h.rot.rot.ne e
  · exact h.rot.ne e.symm

/-- The positive quadratic form of the ellipse through the corners `0`, `4`, `3i`. -/
def Q (z : ℂ) : ℝ := (z.re / 4) ^ 2 + z.re / 4 * (z.im / 3) + (z.im / 3) ^ 2

/-- **geo.shapes.false-stretch.witness**. The triangle is `0`, `4`, `3i`. -/
theorem false_stretch :
    -- the triangle, its centroid and its circumcentre
    Triangle 0 4 (3 * I) ∧ centroid {0, 4, 3 * I} = 4 / 3 + I ∧
    IsCircumcircle 0 4 (3 * I) (2 + 3 / 2 * I) (5 / 2) ∧ (4 / 3 + I : ℂ) ≠ 2 + 3 / 2 * I ∧
    -- so the claim is false
    ¬ (∀ (a b c o : ℂ) (R : ℝ), Triangle a b c → IsCircumcircle a b c o R →
      centroid {a, b, c} = o) ∧
    -- the mistake: let `a b c` be any equilateral triangle, and `z` its centre
    ∀ a b c : ℂ, Triangle a b c → Equilateral a b c → ∀ z, z = centroid {a, b, c} →
      (∃ R, IsCircumcircle a b c z R) ∧
      (∃ f : ℂ ≃ᵃ[ℝ] ℂ, f a = 0 ∧ f b = 4 ∧ f c = 3 * I) ∧
      ∀ f : ℂ ≃ᵃ[ℝ] ℂ, f a = 0 → f b = 4 → f c = 3 * I →
        -- the centroid goes to the centroid
        f z = 4 / 3 + I ∧
        -- the circle through the corners goes to an ellipse with the centre `f z`
        (∀ w, w ≠ 0 → 0 < Q w) ∧
        (∀ R, IsCircumcircle a b c z R → f '' Metric.sphere z R = {w | Q (w - f z) = 1 / 3}) ∧
        -- and `f z` is not the circumcentre
        dist (f z) 0 ^ 2 = 25 / 9 ∧ dist (f z) 4 ^ 2 = 73 / 9 ∧ dist (f z) (3 * I) ^ 2 = 52 / 9 ∧
        ¬ ∃ R, IsCircumcircle 0 4 (3 * I) (f z) R := by
  have T : Triangle 0 4 (3 * I) := by rw [triangle_iff]; simp [det]
  have G : centroid {0, 4, 3 * I} = 4 / 3 + I := by rw [centroid_eq T]; ring
  have C : IsCircumcircle 0 4 (3 * I) (2 + 3 / 2 * I) (5 / 2) := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [Coins.dist_eq_iff (by norm_num)] <;> simp [ip] <;> norm_num
  have N : (4 / 3 + I : ℂ) ≠ 2 + 3 / 2 * I := by
    intro e; have := congrArg im e; norm_num at this
  refine ⟨T, G, C, N, fun h => N (G ▸ h _ _ _ _ _ T C), ?_⟩
  rintro a b c h e z rfl
  rw [centroid_eq h]
  refine ⟨⟨_, equilateral_circle h e⟩, exists_affine h T, fun f fa fb fc => ?_⟩
  have fz : f ((a + b + c) / 3) = 4 / 3 + I := by rw [map_centroid, fa, fb, fc]; ring
  have d1 : dist (4 / 3 + I : ℂ) 0 ^ 2 = 25 / 9 := by
    rw [dist_eq, norm_sq]; simp [ip]; norm_num
  have d2 : dist (4 / 3 + I : ℂ) 4 ^ 2 = 73 / 9 := by
    rw [dist_eq, norm_sq]; simp [ip]; norm_num
  have d3 : dist (4 / 3 + I : ℂ) (3 * I) ^ 2 = 52 / 9 := by
    rw [dist_eq, norm_sq]; simp [ip]; norm_num
  rw [fz]
  refine ⟨rfl, ?_, ?_, d1, d2, d3, ?_⟩
  · intro w hw
    have k : Q w = (w.re / 4 + w.im / 3 / 2) ^ 2 + 3 / 4 * (w.im / 3) ^ 2 := by unfold Q; ring
    rw [k]
    by_contra hn
    have s1 := sq_nonneg (w.re / 4 + w.im / 3 / 2)
    have s2 := sq_nonneg (w.im / 3)
    have i0 : w.im / 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have r0 : w.re / 4 + w.im / 3 / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    exact hw (Complex.ext (by simp; linarith) (by simp; linarith))
  · intro R hR
    -- a point with the weights `u, v, w` goes to `4 v + 3 w i`
    have key : ∀ p, p ∈ Metric.sphere ((a + b + c) / 3) R ↔ Q (f p - (4 / 3 + I)) = 1 / 3 := by
      intro p
      obtain ⟨u, v, w, s, rfl⟩ := weights h p
      have hR0 : 0 ≤ R := by rw [← hR.1]; exact dist_nonneg
      have hRpos : R ^ 2 ≠ 0 := by
        intro h0
        have r0 : R = 0 := pow_eq_zero_iff two_ne_zero |>.1 h0
        exact h.ne ((dist_eq_zero.1 (hR.1.trans r0)).trans
          (dist_eq_zero.1 (hR.2.1.trans r0)).symm)
      have x1 := (Coins.dist_eq_iff hR0).1 hR.1
      have x2 := (Coins.dist_eq_iff hR0).1 hR.2.1
      have x3 := (Coins.dist_eq_iff hR0).1 hR.2.2
      set g := (a + b + c) / 3 with hg
      have p1 := third x1 x2 x3 (by rw [hg]; ring)
      have p2 := third x2 x3 x1 (by rw [hg]; ring)
      have p3 := third x3 x1 x2 (by rw [hg]; ring)
      have sc : (u : ℂ) + v + w = 1 := by exact_mod_cast s
      have ex : (u * a + v * b + w * c : ℂ) - g = u * (a - g) + v * (b - g) + w * (c - g) := by
        linear_combination g * sc
      have val : ip (u * (a - g) + v * (b - g) + w * (c - g))
          (u * (a - g) + v * (b - g) + w * (c - g)) =
          R ^ 2 * (u ^ 2 + v ^ 2 + w ^ 2 - u * v - v * w - w * u) := by
        have expand : ∀ x y z : ℂ, ip (u * x + v * y + w * z) (u * x + v * y + w * z) =
            u ^ 2 * ip x x + v ^ 2 * ip y y + w ^ 2 * ip z z + 2 * u * v * ip x y +
              2 * v * w * ip y z + 2 * w * u * ip z x := by
          intro x y z; simp [ip]; ring
        rw [expand, x1, x2, x3, p1, p2, p3]; ring
      have fp : f (u * a + v * b + w * c) - (4 / 3 + I) =
          ((4 * v - 4 / 3 : ℝ) : ℂ) + ((3 * w - 1 : ℝ) : ℂ) * I := by
        rw [map_avg f a b c s, fa, fb, fc]; push_cast; ring
      rw [Metric.mem_sphere, Coins.dist_eq_iff hR0, ex, val, fp]
      obtain rfl : u = 1 - v - w := by linarith
      have q : Q (((4 * v - 4 / 3 : ℝ) : ℂ) + ((3 * w - 1 : ℝ) : ℂ) * I) =
          ((1 - v - w) ^ 2 + v ^ 2 + w ^ 2 - (1 - v - w) * v - v * w - w * (1 - v - w)) / 3 := by
        simp [Q]; ring
      rw [q]
      constructor
      · intro k
        have := mul_left_cancel₀ hRpos (k.trans (mul_one _).symm)
        rw [this]
      · intro k
        rw [show (1 - v - w) ^ 2 + v ^ 2 + w ^ 2 - (1 - v - w) * v - v * w - w * (1 - v - w) = 1
          by linarith, mul_one]
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩; exact (key p).1 hp
    · intro hy
      exact ⟨f.symm y, (key _).2 (by simpa using hy), by simp⟩
  · rintro ⟨R, r1, r2, -⟩
    rw [dist_comm, r1] at d1
    rw [dist_comm, r2] at d2
    linarith

/-! ### Fixed weights lead to the Euler line -/

open Classical in
/-- The circumcentre as a function of the set of the corners. -/
def circumcentre (T : Set ℂ) : ℂ :=
  if h : ∃ o, ∃ R : ℝ, ∀ x ∈ T, dist x o = R then h.choose else 0

lemma circumcentre_eq {a b c o : ℂ} {R : ℝ} (h : Triangle a b c) (hO : IsCircumcircle a b c o R) :
    circumcentre {a, b, c} = o := by
  have ex : ∃ o, ∃ R : ℝ, ∀ x ∈ ({a, b, c} : Set ℂ), dist x o = R := by
    refine ⟨o, R, ?_⟩
    rintro x (rfl | rfl | rfl); exacts [hO.1, hO.2.1, hO.2.2]
  rw [circumcentre, dite_eq_left ex]
  obtain ⟨R', k⟩ := ex.choose_spec
  exact circumcentre_unique h ⟨k _ (by simp), k _ (by simp), k _ (by simp)⟩ hO

/-- The rule `Z_t`: from the circumcentre `O` go `t` times the arrow to each corner. The formula
treats the corners alike. -/
def rule (t : ℝ) (T : Set ℂ) : ℂ := circumcentre T + ∑ᶠ x ∈ T, t * (x - circumcentre T)

lemma rule_eq (t : ℝ) {a b c o : ℂ} {R : ℝ} (h : Triangle a b c) (hO : IsCircumcircle a b c o R) :
    rule t {a, b, c} = o + t * (a - o) + t * (b - o) + t * (c - o) := by
  have h1 : a ∉ ({b, c} : Set ℂ) := by
    rintro (e | e); exacts [h.ne e, h.rot.rot.ne e.symm]
  rw [rule, circumcentre_eq h hO, finsum_mem_insert _ h1 (Set.toFinite _), finsum_mem_pair h.rot.ne]
  ring

/-- Step 2. Each `Z_t` is a centre. -/
lemma rule_centre (t : ℝ) : IsCentre (rule t) := by
  rintro T ⟨a, b, c, h, rfl⟩ f hf
  obtain ⟨g, hg⟩ := similarity_affine hf
  obtain ⟨o, R, -, hO⟩ := exists_circumcircle h
  have hT : Triangle (f a) (f b) (f c) := by
    simp only [← hg]; exact affine_triangle g h
  -- a similarity carries the circumcentre to the circumcentre
  have hO' : ∃ R', IsCircumcircle (f a) (f b) (f c) (f o) R' := by
    obtain ⟨k, -, hf⟩ := hf
    exact ⟨k * R, by rw [hf, hO.1], by rw [hf, hO.2.1], by rw [hf, hO.2.2]⟩
  obtain ⟨R', hO'⟩ := hO'
  rw [image_three, rule_eq t hT hO', rule_eq t h hO]
  -- the weights `1 - 3t, t, t, t` have the sum `1`
  have k : ∀ z, f z = g.linear z + f 0 := by
    intro z; rw [← hg, ← hg]; have := g.map_vadd 0 z; simpa using this
  have l : ∀ (r : ℝ) (z : ℂ), g.linear (r * z) = r * g.linear z := by
    intro r z; have := g.linear.map_smul r z; simpa using this
  rw [k (o + _ + _ + _), k a, k b, k c, k o, map_add, map_add, map_add, l, l, l, map_sub, map_sub,
    map_sub]
  ring

/-- Step 3. If `O = H`, the triangle is equilateral. -/
lemma equilateral_of_eq {a b c o : ℂ} {R : ℝ} (hO : IsCircumcircle a b c o R)
    (hh : a + b + c - 2 * o = o) : Equilateral a b c := by
  have hR0 : 0 ≤ R := by rw [← hO.1]; exact dist_nonneg
  have x1 := (Coins.dist_eq_iff hR0).1 hO.1
  have x2 := (Coins.dist_eq_iff hR0).1 hO.2.1
  have x3 := (Coins.dist_eq_iff hR0).1 hO.2.2
  have p1 := third x1 x2 x3 (by linear_combination hh)
  have p2 := third x2 x3 x1 (by linear_combination hh)
  have p3 := third x3 x1 x2 (by linear_combination hh)
  -- all sides have the square `3 R²`
  have side : ∀ {x y : ℂ}, ip (x - o) (x - o) = R ^ 2 → ip (y - o) (y - o) = R ^ 2 →
      ip (x - o) (y - o) = -R ^ 2 / 2 → dist x y ^ 2 = 3 * R ^ 2 := by
    intro x y h1 h2 h3
    have : ip (x - y) (x - y) = ip (x - o) (x - o) + ip (y - o) (y - o) -
        2 * ip (x - o) (y - o) := by simp [ip]; ring
    rw [dist_eq, norm_sq, this, h1, h2, h3]; ring
  have s1 := side x1 x2 p1
  have s2 := side x2 x3 p2
  have s3 := side x3 x1 p3
  exact ⟨(pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (s1.trans s2.symm),
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (s2.trans s3.symm)⟩

/-- **geo.shapes.fixed-weights.proof**. -/
theorem fixed_weights :
    -- each `Z_t` is a centre
    (∀ t, IsCentre (rule t)) ∧
    ∀ (a b c o h : ℂ) (R : ℝ), Triangle a b c → IsCircumcircle a b c o R →
      IsOrthocentre a b c h →
      -- (a) `P i` is the corner with the number `i`, and `σ` gives the corners other names
      (∀ α β γ : ℝ, ∀ P : Fin 3 → ℂ, P = ![a, b, c] →
        (∀ σ : Equiv.Perm (Fin 3), o + α * (P (σ 0) - o) + β * (P (σ 1) - o) + γ * (P (σ 2) - o) =
          o + α * (P 0 - o) + β * (P 1 - o) + γ * (P 2 - o)) → α = β ∧ β = γ) ∧
      -- (b)
      (∀ t : ℝ, rule t {a, b, c} = o + t * (a - o) + t * (b - o) + t * (c - o)) ∧
      rule 0 {a, b, c} = o ∧ rule (1 / 3) {a, b, c} = centroid {a, b, c} ∧
      (∃ n r, IsNinePoint a b c n r) ∧
      (∀ n r, IsNinePoint a b c n r → rule (1 / 2) {a, b, c} = n) ∧
      rule 1 {a, b, c} = h ∧
      -- (c)
      (¬ Equilateral a b c → o ≠ h ∧
        Set.BijOn (fun t : ℝ => rule t {a, b, c}) Set.univ (line o h)) ∧
      (Equilateral a b c → ∀ t t', rule t {a, b, c} = rule t' {a, b, c}) := by
  refine ⟨rule_centre, fun a b c o h R hT hO hH => ?_⟩
  have E := rule_eq (h := hT) (hO := hO)
  obtain ⟨orth, nine⟩ := euler hT hO
  have hh := (orth h).1 hH
  have E' : ∀ t : ℝ, rule t {a, b, c} = o + t * (h - o) := by
    intro t; rw [E, hh]; ring
  refine ⟨?_, E, ?_, ?_, ⟨_, _, nine⟩, ?_, ?_, ?_, ?_⟩
  · -- Step 1: exchange two names
    rintro α β γ P rfl H
    have H1 := H (Equiv.swap 0 1)
    have H2 := H (Equiv.swap 1 2)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by decide)
      (by decide)] at H1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by decide)
      (by decide)] at H2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at H1 H2
    constructor
    · have : ((α : ℂ) - β) * (b - a) = 0 := by linear_combination H1
      have := (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hT.ne.symm)
      exact_mod_cast sub_eq_zero.1 this
    · have : ((β : ℂ) - γ) * (c - b) = 0 := by linear_combination H2
      have := (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hT.rot.ne.symm)
      exact_mod_cast sub_eq_zero.1 this
  · rw [E]; simp
  · rw [E, centroid_eq hT]; push_cast; ring
  · intro n r hn
    rw [(ninePoint_unique hT hn nine).1, E]; push_cast; ring
  · rw [E, hh]; push_cast; ring
  · intro he
    have ne : o ≠ h := fun e => he (equilateral_of_eq hO (by rw [← hh, ← e]))
    refine ⟨ne, fun t _ => ⟨t, E' t⟩, fun t _ t' _ e => ?_, ?_⟩
    · simp only [E'] at e
      have : ((t : ℂ) - t') * (h - o) = 0 := by linear_combination e
      have := (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 ne.symm)
      exact_mod_cast sub_eq_zero.1 this
    · rintro z ⟨t, rfl⟩
      exact ⟨t, trivial, E' t⟩
  · -- in an equilateral triangle all centres coincide
    intro he t t'
    rw [equilateral (rule_centre t) hT he, equilateral (rule_centre t') hT he]

end Arche.Lessons.Next.N10Shapes.Centres
