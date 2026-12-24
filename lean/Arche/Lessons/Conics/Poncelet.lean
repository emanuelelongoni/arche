import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic
import Arche.Lessons.Conics.TangentMap

/-!
# Poncelet's closed polygons, by an invariant measure

The ellipses `S` and `D` are given by arbitrary positive definite quadratic polynomials in `ℝ × ℝ`.
-/

namespace Arche.Lessons.Conics.Poncelet
open Real
open TangentMap

/-- `T` sends each point `P` of `S` to another point `T P` of `S` such that the line from `P` to
`T P` touches `D` and has `D` on its left. -/
def IsTangentMap (S E : Ellipse) (T : S.curve → S.curve) : Prop :=
  ∀ P, T P ≠ P ∧ Touches E.D P (T P) ∧ OnLeft E.D P (T P)

/-! ### Step 1: the affine map -/

/-- An affine bijection of the plane with a triangular matrix and the determinant `p v > 0`. -/
structure Aff where
  (p r v m n : ℝ)
  hp : 0 < p
  hv : 0 < v

namespace Aff
variable (F : Aff)

def map (Y : ℝ × ℝ) : ℝ × ℝ := (F.p * Y.1 + F.r * Y.2 + F.m, F.v * Y.2 + F.n)

lemma bijective : Function.Bijective F.map := by
  have hp := F.hp.ne'
  have hv := F.hv.ne'
  constructor
  · intro X Y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [map] at h1 h2
    have h3 : X.2 = Y.2 := mul_left_cancel₀ hv (by linarith)
    rw [h3] at h1
    exact Prod.ext (mul_left_cancel₀ hp (by linarith)) h3
  · intro X
    refine ⟨((X.1 - F.m - F.r * ((X.2 - F.n) / F.v)) / F.p, (X.2 - F.n) / F.v), ?_⟩
    ext <;> simp only [map] <;> field_simp <;> ring

/-- The preimage of an ellipse is an ellipse. -/
noncomputable def pull (E : Ellipse) : Ellipse where
  a := E.a * F.p ^ 2
  b := E.a * F.p * F.r + E.b * F.p * F.v
  c := E.a * F.r ^ 2 + 2 * E.b * F.r * F.v + E.c * F.v ^ 2
  m := (E.m - F.m - F.r * ((E.n - F.n) / F.v)) / F.p
  n := (E.n - F.n) / F.v
  pos x y h := by
    have := E.pos (F.p * x + F.r * y) (F.v * y) (by
      intro h'
      have h1 := congrArg Prod.fst h'
      have h2 := congrArg Prod.snd h'
      simp only [mul_eq_zero, F.hv.ne', false_or] at h1 h2
      rw [h2, mul_zero, add_zero, mul_eq_zero, or_iff_right F.hp.ne'] at h1
      exact h (by rw [h1, h2]))
    linarith

lemma q_pull (E : Ellipse) (Y : ℝ × ℝ) : (F.pull E).q Y = E.q (F.map Y) := by
  have hp := F.hp.ne'
  have hv := F.hv.ne'
  have h2 : F.v * Y.2 + F.n - E.n = F.v * (Y.2 - (E.n - F.n) / F.v) := by field_simp; ring
  have h1 : F.p * Y.1 + F.r * Y.2 + F.m - E.m
      = F.p * (Y.1 - (E.m - F.m - F.r * ((E.n - F.n) / F.v)) / F.p)
        + F.r * (Y.2 - (E.n - F.n) / F.v) := by field_simp; ring
  simp only [Ellipse.q, map, pull]
  rw [h1, h2]; ring

lemma mem_D (E : Ellipse) (Y : ℝ × ℝ) : Y ∈ (F.pull E).D ↔ F.map Y ∈ E.D := by
  simp only [Ellipse.D, Set.mem_ofPred_eq, q_pull]

lemma mem_line_iff (X Y Z : ℝ × ℝ) : F.map X ∈ (line[ℝ, F.map Y, F.map Z] : Set (ℝ × ℝ)) ↔
    X ∈ (line[ℝ, Y, Z] : Set (ℝ × ℝ)) := by
  rw [mem_line, mem_line]
  refine exists_congr fun r => ?_
  rw [← F.bijective.injective.eq_iff (a := X)]
  refine Eq.congr_right ?_
  ext <;> simp only [map] <;> ring

/-- Tangents go to tangents. -/
lemma touches_iff (E : Ellipse) (Y Z : ℝ × ℝ) :
    Touches (F.pull E).D Y Z ↔ Touches E.D (F.map Y) (F.map Z) := by
  have key (X : ℝ × ℝ) : X ∈ (line[ℝ, Y, Z] : Set (ℝ × ℝ)) ∩ (F.pull E).D ↔
      F.map X ∈ (line[ℝ, F.map Y, F.map Z] : Set (ℝ × ℝ)) ∩ E.D := by
    rw [Set.mem_inter_iff, Set.mem_inter_iff, mem_line_iff, mem_D]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨F.map M, Set.ext fun X => ?_⟩
    obtain ⟨X, rfl⟩ := F.bijective.surjective X
    rw [← key, hM, Set.mem_singleton_iff, Set.mem_singleton_iff, F.bijective.injective.eq_iff]
  · rintro ⟨M, hM⟩
    obtain ⟨M, rfl⟩ := F.bijective.surjective M
    refine ⟨M, Set.ext fun X => ?_⟩
    rw [key, hM, Set.mem_singleton_iff, Set.mem_singleton_iff, F.bijective.injective.eq_iff]

/-- The left side goes to the left side, because the determinant is positive. -/
lemma onLeft_iff (E : Ellipse) (Y Z : ℝ × ℝ) :
    OnLeft (F.pull E).D Y Z ↔ OnLeft E.D (F.map Y) (F.map Z) := by
  have hpv : 0 < F.p * F.v := mul_pos F.hp F.hv
  have key (X : ℝ × ℝ) : cross (F.map Z - F.map Y) (F.map X - F.map Y)
      = F.p * F.v * cross (Z - Y) (X - Y) := by
    simp only [cross, map, Prod.fst_sub, Prod.snd_sub]; ring
  unfold OnLeft
  constructor
  · intro h X hX
    obtain ⟨X, rfl⟩ := F.bijective.surjective X
    rw [key]
    exact mul_nonneg hpv.le (h X ((F.mem_D E X).2 hX))
  · intro h X hX
    have := h _ ((F.mem_D E X).1 hX)
    rwa [key, mul_nonneg_iff_of_pos_left hpv] at this

end Aff

/-- Some affine bijection with positive determinant sends the unit circle to `S`. -/
lemma exists_aff (S : Ellipse) : ∃ F : Aff, ∀ Y, S.q (F.map Y) = Y.1 ^ 2 + Y.2 ^ 2 - 1 := by
  have ha := S.a_pos
  have hd := S.det_pos
  have h1 := sq_sqrt ha.le
  have h2 := sq_sqrt (div_pos ha hd).le
  refine ⟨⟨(√S.a)⁻¹, -S.b * √(S.a / (S.a * S.c - S.b ^ 2)) / S.a,
    √(S.a / (S.a * S.c - S.b ^ 2)), S.m, S.n, by positivity, by positivity⟩, fun Y => ?_⟩
  have h3 : (√S.a)⁻¹ ^ 2 = S.a⁻¹ := by rw [inv_pow, h1]
  simp only [Ellipse.q, Aff.map, add_sub_cancel_right]
  generalize √(S.a / (S.a * S.c - S.b ^ 2)) = v at *
  generalize (√S.a)⁻¹ = p at *
  have : S.a * (p * Y.1 + -S.b * v / S.a * Y.2) ^ 2
      + 2 * S.b * (p * Y.1 + -S.b * v / S.a * Y.2) * (v * Y.2) + S.c * (v * Y.2) ^ 2 - 1
      = S.a * p ^ 2 * Y.1 ^ 2 + (S.a * S.c - S.b ^ 2) / S.a * v ^ 2 * Y.2 ^ 2 - 1 := by
    field_simp; ring
  rw [this, h3, h2]
  field_simp

/-! ### Step 2: the coordinate `τ` -/

section
variable {E : Ellipse} (hD : E.D ⊆ {X | X.1 ^ 2 + X.2 ^ 2 < 1})
include hD

/-- Step 2. In the coordinate `τ = G / L` the map `Φ` adds a constant `ρ`. -/
lemma step_two : ∃ (τ : ℝ → ℝ) (ρ : ℝ), StrictMono τ ∧ Function.Bijective τ ∧
    (∀ θ, τ (θ + 2 * π) = τ θ + 1) ∧ ∀ θ, τ (Φ E θ) = τ θ + ρ := by
  obtain ⟨γ, hγ⟩ := (tangentMap hD).2.2.2.2.2
  have hG := hasDerivAt_G hD
  have monoG : StrictMono (G E) :=
    strictMono_of_deriv_pos fun θ => by rw [(hG θ).deriv]; exact g_pos hD θ
  have G0 : G E 0 = 0 := by simp [G]
  set L := G E (2 * π) with hL
  have Lpos : 0 < L := by rw [← G0]; exact monoG two_pi_pos
  have perG (θ : ℝ) : G E (θ + 2 * π) = G E θ + L := by
    have hd (θ : ℝ) : HasDerivAt (fun θ => G E (θ + 2 * π) - G E θ) 0 θ := by
      have h := ((hG (θ + 2 * π)).comp_add_const θ (2 * π)).sub (hG θ)
      have hg : g E (θ + 2 * π) = g E θ := by simp [g, e]
      rwa [hg, sub_self] at h
    have := is_const_of_deriv_eq_zero (fun θ => (hd θ).differentiableAt) (fun θ => (hd θ).deriv) θ 0
    simp only [zero_add, G0, sub_zero] at this
    linarith
  have mono : StrictMono (fun θ => G E θ / L) := fun x y h => div_lt_div_of_pos_right (monoG h) Lpos
  have per (θ : ℝ) : G E (θ + 2 * π) / L = G E θ / L + 1 := by
    rw [perG, add_div, div_self Lpos.ne']
  have pern (n : ℕ) : ∀ θ, G E (θ + n * (2 * π)) / L = G E θ / L + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro θ
      rw [show θ + ((n + 1 : ℕ) : ℝ) * (2 * π) = θ + n * (2 * π) + 2 * π by push_cast; ring,
        per, ih]
      push_cast; ring
  have cont : Continuous (fun θ => G E θ / L) :=
    (continuous_iff_continuousAt.2 fun θ => (hG θ).continuousAt).div_const L
  refine ⟨fun θ => G E θ / L, γ / L, mono, ⟨mono.injective, fun y => ?_⟩, per,
    fun θ => by simp only [hγ, add_div]⟩
  obtain ⟨n, hn⟩ := exists_nat_ge |y|
  have hy := abs_le.1 hn
  refine mem_range_of_exists_le_of_exists_ge cont ⟨-(n * (2 * π)), ?_⟩ ⟨n * (2 * π), ?_⟩
  · have := pern n (-(n * (2 * π)))
    rw [neg_add_cancel, G0, zero_div] at this
    linarith
  · have := pern n 0
    rw [zero_add, G0, zero_div] at this
    linarith

end

lemma e_eq_iff {x y : ℝ} : e x = e y ↔ ∃ k : ℤ, x = y + 2 * π * k := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (congrArg Prod.fst h) (congrArg Prod.snd h))
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    rw [show y + 2 * π * k = y + k * (2 * π) by ring]
    simp only [e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma add_int {τ : ℝ → ℝ} (h : ∀ θ, τ (θ + 2 * π) = τ θ + 1) (k : ℤ) (θ : ℝ) :
    τ (θ + 2 * π * k) = τ θ + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show θ + 2 * π * ((n + 1 : ℤ) : ℝ) = θ + 2 * π * (n : ℤ) + 2 * π by push_cast; ring, h, ih]
    push_cast; ring
  | pred n ih =>
    have := h (θ + 2 * π * ((-n - 1 : ℤ) : ℝ))
    rw [show θ + 2 * π * ((-n - 1 : ℤ) : ℝ) + 2 * π = θ + 2 * π * ((-n : ℤ) : ℝ) by push_cast; ring,
      ih] at this
    push_cast at this ⊢; linarith

/-- Step 3. The closing condition does not contain `θ`. -/
lemma step_three {τ f : ℝ → ℝ} {ρ : ℝ} (inj : Function.Injective τ)
    (per : ∀ θ, τ (θ + 2 * π) = τ θ + 1) (rot : ∀ θ, τ (f θ) = τ θ + ρ) (n : ℕ) (θ : ℝ) :
    e (f^[n] θ) = e θ ↔ ∃ k : ℤ, n * ρ = k := by
  have it : τ (f^[n] θ) = τ θ + n * ρ := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', rot, ih]; push_cast; ring
  rw [e_eq_iff]
  refine exists_congr fun k => ?_
  rw [← inj.eq_iff, it, add_int per]
  exact add_right_inj _

/-! ### The map `T` for the two given ellipses -/

section
variable {S E : Ellipse} {F : Aff} (hF : ∀ Y, S.q (F.map Y) = Y.1 ^ 2 + Y.2 ^ 2 - 1)
  (h : E.D ⊆ S.inside)
include hF

lemma mem_curve (Y : ℝ × ℝ) : F.map Y ∈ S.curve ↔ Y.1 ^ 2 + Y.2 ^ 2 = 1 := by
  rw [Ellipse.curve, Set.mem_ofPred_eq, hF, sub_eq_zero]

/-- `S` is the image of the unit circle. -/
lemma exists_param {P : ℝ × ℝ} (hP : P ∈ S.curve) : ∃ θ, P = F.map (e θ) := by
  obtain ⟨Y, rfl⟩ := F.bijective.surjective P
  obtain ⟨θ, rfl⟩ := exists_angle ((mem_curve hF Y).1 hP)
  exact ⟨θ, rfl⟩

include h

lemma pull_sub : (F.pull E).D ⊆ {X | X.1 ^ 2 + X.2 ^ 2 < 1} := by
  intro Y hY
  have h1 : S.q (F.map Y) < 0 := h ((F.mem_D E Y).1 hY)
  rw [hF] at h1
  exact sub_neg.1 h1

/-- Step 1. The tangent from `F (e θ)` with `D` on its left ends in `F (e (Φ θ))`, where `Φ` is the
map for the unit circle and the ellipse `F⁻¹(D)`. -/
lemma step_one (θ : ℝ) (Q : ℝ × ℝ) : (Q ∈ S.curve ∧ Q ≠ F.map (e θ) ∧
    Touches E.D (F.map (e θ)) Q ∧ OnLeft E.D (F.map (e θ)) Q) ↔
    Q = F.map (e (Φ (F.pull E) θ)) := by
  obtain ⟨Y, rfl⟩ := F.bijective.surjective Q
  rw [mem_curve hF, F.bijective.injective.ne_iff, F.bijective.injective.eq_iff,
    ← F.touches_iff, ← F.onLeft_iff]
  exact second_point (pull_sub hF h) θ Y

end

/-- The map `T` of the statement is well defined. -/
theorem existsUnique_next {S E : Ellipse} (h : E.D ⊆ S.inside) {P : ℝ × ℝ} (hP : P ∈ S.curve) :
    ∃! Q, Q ∈ S.curve ∧ Q ≠ P ∧ Touches E.D P Q ∧ OnLeft E.D P Q := by
  obtain ⟨F, hF⟩ := exists_aff S
  obtain ⟨θ, rfl⟩ := exists_param hF hP
  exact ⟨_, (step_one hF h θ _).2 rfl, fun Q hQ => (step_one hF h θ Q).1 hQ⟩

/-- geo.conics.poncelet.proof-by-an-invariant-measure: the tangent map `T` exists and is unique, and
if `T^n` fixes one point of `S`, it fixes all points of `S`. -/
theorem poncelet {S E : Ellipse} (h : E.D ⊆ S.inside) :
    (∃! T, IsTangentMap S E T) ∧
    ∀ T, IsTangentMap S E T → ∀ n : ℕ, 1 ≤ n → ∀ P₀, T^[n] P₀ = P₀ → ∀ P, T^[n] P = P := by
  constructor
  · choose T hT hT' using fun P : S.curve => existsUnique_next h P.2
    refine ⟨fun P => ⟨T P, (hT P).1⟩,
      fun P => ⟨fun h' => (hT P).2.1 (congrArg Subtype.val h'), (hT P).2.2⟩, fun T' hT'' => ?_⟩
    funext P
    exact Subtype.ext (hT' P _ ⟨(T' P).2, fun h' => (hT'' P).1 (Subtype.ext h'), (hT'' P).2⟩)
  · intro T hT n _ P₀ h₀ P
    obtain ⟨F, hF⟩ := exists_aff S
    obtain ⟨τ, ρ, -, bij, per, rot⟩ := step_two (pull_sub hF h)
    have next (P : S.curve) (θ : ℝ) (hP : (P : ℝ × ℝ) = F.map (e θ)) :
        (T P : ℝ × ℝ) = F.map (e (Φ (F.pull E) θ)) := by
      refine (step_one hF h θ _).1 ⟨(T P).2, ?_, ?_⟩
      · rw [← hP]; exact fun h' => (hT P).1 (Subtype.ext h')
      · rw [← hP]; exact (hT P).2
    have iter (n : ℕ) (P : S.curve) (θ : ℝ) (hP : (P : ℝ × ℝ) = F.map (e θ)) :
        (T^[n] P : ℝ × ℝ) = F.map (e ((Φ (F.pull E))^[n] θ)) := by
      induction n generalizing P θ with
      | zero => exact hP
      | succ n ih => exact ih (T P) _ (next P θ hP)
    have closes (P : S.curve) : T^[n] P = P ↔ ∃ k : ℤ, n * ρ = k := by
      obtain ⟨θ, hθ⟩ := exists_param hF P.2
      rw [← step_three bij.injective per rot n θ, ← Subtype.coe_inj, iter n P θ hθ, hθ,
        F.bijective.injective.eq_iff]
    exact (closes P).2 ((closes P₀).1 h₀)

/-! ### The two tangents -/

/-- A line that touches `D` has `D` on one of its two sides. -/
lemma side (E : Ellipse) {P Q : ℝ × ℝ} (ne : Q ≠ P) (ht : Touches E.D P Q) :
    OnLeft E.D P Q ∨ OnLeft E.D Q P := by
  obtain ⟨M, hM⟩ := ht
  have hM0 : M ∈ (line[ℝ, P, Q] : Set (ℝ × ℝ)) ∩ E.D := hM.symm ▸ Set.mem_singleton M
  have hMD : E.q M ≤ 0 := hM0.2
  obtain ⟨r, hr⟩ := mem_line.1 hM0.1
  set x := Q.1 - P.1 with hx
  set y := Q.2 - P.2 with hy
  have hxy : (x, y) ≠ (0, 0) := fun h' => ne (Prod.ext (sub_eq_zero.1 (congrArg Prod.fst h'))
    (sub_eq_zero.1 (congrArg Prod.snd h')))
  have hk := E.pos x y hxy
  set k := E.a * x ^ 2 + 2 * E.b * x * y + E.c * y ^ 2
  -- the gradient of `q` at `M`
  set u := E.a * (M.1 - E.m) + E.b * (M.2 - E.n) with hu
  set v := E.b * (M.1 - E.m) + E.c * (M.2 - E.n) with hv
  have expand (s t : ℝ) : E.q (M.1 + s, M.2 + t)
      = E.q M + 2 * (u * s + v * t) + (E.a * s ^ 2 + 2 * E.b * s * t + E.c * t ^ 2) := by
    simp only [Ellipse.q, hu, hv]; ring
  have only (t : ℝ) (h' : E.q (M.1 + t * x, M.2 + t * y) ≤ 0) : t = 0 := by
    have h1 : (M.1 + t * x, M.2 + t * y) ∈ (line[ℝ, P, Q] : Set (ℝ × ℝ)) ∩ E.D :=
      ⟨mem_line.2 ⟨r + t, by rw [hr]; ext <;> simp only <;> ring⟩, h'⟩
    rw [hM, Set.mem_singleton_iff] at h1
    by_contra ht
    have a1 := congrArg Prod.fst h1
    have a2 := congrArg Prod.snd h1
    simp only [add_eq_left, mul_eq_zero, ht, false_or] at a1 a2
    exact hxy (by rw [a1, a2])
  -- so the gradient is orthogonal to the line
  have orth : u * x + v * y = 0 := by
    have := only (-(2 * (u * x + v * y)) / k) (by
      rw [expand]
      have : 2 * (u * (-(2 * (u * x + v * y)) / k * x) + v * (-(2 * (u * x + v * y)) / k * y))
        + (E.a * (-(2 * (u * x + v * y)) / k * x) ^ 2
          + 2 * E.b * (-(2 * (u * x + v * y)) / k * x) * (-(2 * (u * x + v * y)) / k * y)
          + E.c * (-(2 * (u * x + v * y)) / k * y) ^ 2) = 0 := by
        have : (E.a * (-(2 * (u * x + v * y)) / k * x) ^ 2
          + 2 * E.b * (-(2 * (u * x + v * y)) / k * x) * (-(2 * (u * x + v * y)) / k * y)
          + E.c * (-(2 * (u * x + v * y)) / k * y) ^ 2)
          = (-(2 * (u * x + v * y)) / k) ^ 2 * k := by ring
        rw [this]; field_simp; ring
      linarith)
    rw [div_eq_zero_iff, or_iff_left hk.ne'] at this
    linarith
  have hM1 : E.q M = 0 := by
    by_contra hne
    have hneg : 0 < -E.q M / k := div_pos (neg_pos.2 (lt_of_le_of_ne hMD hne)) hk
    refine (sqrt_pos.2 hneg).ne' (only _ ?_)
    rw [expand]
    have h1 := sq_sqrt hneg.le
    generalize √(-E.q M / k) = t at *
    have h2 : t ^ 2 * k = -E.q M := by rw [h1]; field_simp
    have : E.q M + 2 * (u * (t * x) + v * (t * y))
      + (E.a * (t * x) ^ 2 + 2 * E.b * (t * x) * (t * y) + E.c * (t * y) ^ 2)
      = E.q M + 2 * t * (u * x + v * y) + t ^ 2 * k := by ring
    rw [this, orth, h2]; simp
  have hn : 0 < x ^ 2 + y ^ 2 := by
    by_contra! h'
    exact hxy (Prod.ext (by simp only; nlinarith [sq_nonneg x, sq_nonneg y])
      (by simp only; nlinarith [sq_nonneg x, sq_nonneg y]))
  -- `D` lies in the half plane against the gradient
  have half {X : ℝ × ℝ} (hX : X ∈ E.D) : (v * x - u * y) * cross (Q - P) (X - P) ≤ 0 := by
    have h1 : E.q X ≤ 0 := hX
    have h2 := expand (X.1 - M.1) (X.2 - M.2)
    rw [add_sub_cancel, add_sub_cancel, Prod.mk.eta, hM1] at h2
    have h3 : 0 ≤ E.a * (X.1 - M.1) ^ 2 + 2 * E.b * (X.1 - M.1) * (X.2 - M.2)
        + E.c * (X.2 - M.2) ^ 2 := by
      by_cases h0 : (X.1 - M.1, X.2 - M.2) = (0, 0)
      · have a1 := congrArg Prod.fst h0
        have a2 := congrArg Prod.snd h0
        simp only at a1 a2
        simp [a1, a2]
      · exact (E.pos _ _ h0).le
    have h4 : u * (X.1 - M.1) + v * (X.2 - M.2) ≤ 0 := by linarith
    have h5 : (v * x - u * y) * cross (Q - P) (X - P)
        = (x ^ 2 + y ^ 2) * (u * (X.1 - M.1) + v * (X.2 - M.2))
          - (u * x + v * y) * (x * (X.1 - M.1) + y * (X.2 - M.2)) := by
      have hc : cross (Q - P) (X - P) = x * (X.2 - M.2) - y * (X.1 - M.1) := by
        rw [hr]; simp only [cross, Prod.fst_sub, Prod.snd_sub, ← hx, ← hy]; ring
      rw [hc]; ring
    rw [h5, orth]
    nlinarith
  have swap (X : ℝ × ℝ) : cross (P - Q) (X - Q) = -cross (Q - P) (X - P) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  rcases lt_trichotomy (v * x - u * y) 0 with hs | hs | hs
  · exact Or.inl fun X hX => by nlinarith [half hX]
  · -- then the gradient is zero, and `q M = -1`
    exfalso
    have hu0 : u = 0 := by
      have : (x ^ 2 + y ^ 2) * u = 0 := by linear_combination x * orth - y * hs
      exact (mul_eq_zero.1 this).resolve_left hn.ne'
    have hv0 : v = 0 := by
      have : (x ^ 2 + y ^ 2) * v = 0 := by linear_combination y * orth + x * hs
      exact (mul_eq_zero.1 this).resolve_left hn.ne'
    have : E.q M = (M.1 - E.m) * u + (M.2 - E.n) * v - 1 := by simp only [Ellipse.q, hu, hv]; ring
    rw [hM1, hu0, hv0] at this
    norm_num at this
  · exact Or.inr fun X hX => by rw [swap]; nlinarith [half hX]

/-- `D` is not contained in a line. -/
lemma not_both (E : Ellipse) {P Q : ℝ × ℝ} (h1 : OnLeft E.D P Q) (h2 : OnLeft E.D Q P) : Q = P := by
  have zero {X : ℝ × ℝ} (hX : X ∈ E.D) : cross (Q - P) (X - P) = 0 := by
    have a1 := h1 X hX
    have a2 := h2 X hX
    have : cross (P - Q) (X - Q) = -cross (Q - P) (X - P) := by
      simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this] at a2; linarith
  have ha := E.a_pos
  have hc : 0 < E.c := by simpa using E.pos 0 1 (by simp)
  have z0 := zero (X := (E.m, E.n)) (by simp [Ellipse.D, Ellipse.q])
  have z1 := zero (X := (E.m + (√E.a)⁻¹, E.n)) (by simp [Ellipse.D, Ellipse.q, ha.le, ha.ne'])
  have z2 := zero (X := (E.m, E.n + (√E.c)⁻¹)) (by simp [Ellipse.D, Ellipse.q, hc.le, hc.ne'])
  simp only [cross, Prod.fst_sub, Prod.snd_sub] at z0 z1 z2
  have s1 : 0 < (√E.a)⁻¹ := by positivity
  have s2 : 0 < (√E.c)⁻¹ := by positivity
  have e2 : (Q.2 - P.2) * (√E.a)⁻¹ = 0 := by linarith
  have e1 : (Q.1 - P.1) * (√E.c)⁻¹ = 0 := by linarith
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right s2.ne'))
    (sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_right s1.ne'))

/-- The sentence of the statement before the definition of `T`: through each point `P` of `S` there
are exactly two tangents of `D`. One has `D` on its left and ends in `Q`, the other one has `D` on
its right and ends in `Q'`. -/
theorem two_tangents {S E : Ellipse} (h : E.D ⊆ S.inside) {P : ℝ × ℝ} (hP : P ∈ S.curve) :
    ∃ Q Q', Q ≠ Q' ∧ OnLeft E.D P Q ∧ OnLeft E.D Q' P ∧
      ∀ X, (X ∈ S.curve ∧ X ≠ P ∧ Touches E.D P X) ↔ (X = Q ∨ X = Q') := by
  obtain ⟨Q, hQ, uQ⟩ := existsUnique_next h hP
  obtain ⟨F, hF⟩ := exists_aff S
  obtain ⟨τ, ρ, -, bij, per, rot⟩ := step_two (pull_sub hF h)
  obtain ⟨θ, rfl⟩ := exists_param hF hP
  have comm (X Y : ℝ × ℝ) : Touches E.D X Y ↔ Touches E.D Y X := by
    unfold Touches; rw [Set.pair_comm]
  -- the second tangent starts in the point that `T` sends to `P`
  obtain ⟨θ', hθ'⟩ := bij.surjective (τ θ - ρ)
  have hΦ : Φ (F.pull E) θ' = θ := bij.injective (by rw [rot, hθ']; ring)
  have hQ' := (step_one hF h θ' _).2 rfl
  rw [hΦ] at hQ'
  have uQ' (X : ℝ × ℝ) (hX : X ∈ S.curve) (ne : X ≠ F.map (e θ)) (ht : Touches E.D X (F.map (e θ)))
      (hl : OnLeft E.D X (F.map (e θ))) : X = F.map (e θ') := by
    obtain ⟨η, rfl⟩ := exists_param hF hX
    have h1 := (step_one hF h η _).1 ⟨hP, ne.symm, ht, hl⟩
    rw [F.bijective.injective.eq_iff, e_eq_iff] at h1
    obtain ⟨k, hk⟩ := h1
    rw [F.bijective.injective.eq_iff, e_eq_iff]
    refine ⟨-k, bij.injective ?_⟩
    have h2 := congrArg τ hk
    rw [add_int per, rot] at h2
    rw [add_int per, hθ', h2]; push_cast; ring
  refine ⟨Q, F.map (e θ'), ?_, hQ.2.2.2, hQ'.2.2.2, fun X => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact hQ.2.1 (not_both E hQ.2.2.2 hQ'.2.2.2)
  · rintro ⟨hX, ne, ht⟩
    rcases side E ne ht with hl | hl
    · exact Or.inl (uQ X ⟨hX, ne, ht, hl⟩)
    · exact Or.inr (uQ' X hX ne ((comm _ _).1 ht) hl)
  · rintro (rfl | rfl)
    · exact ⟨hQ.1, hQ.2.1, hQ.2.2.1⟩
    · refine ⟨(mem_curve hF _).2 (by simp [e]), hQ'.2.1.symm, (comm _ _).1 hQ'.2.2.1⟩

end Arche.Lessons.Conics.Poncelet
