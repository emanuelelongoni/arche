import Arche.Lessons.ClassicalVarieties.CubicForms
import Arche.Lessons.ClassicalVarieties.Frames

/-!
# A cuspidal plane section

Step 2 of geo.classical-varieties.cubic-line.proof. A change of the coordinates is a change of
the basis, and the coefficients of the form are the values of `T` on the basis.
-/

namespace Arche.Lessons.ClassicalVarieties.CubicNormalForm

open Module Submodule CubicForms Frames

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K}

/-- In the coordinates of the basis `x, y, z, t` the form is `x²z - y³ + t g`, and `z²` has the
coefficient 1 in `g`. -/
structure Normal (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (x y z t : V) : Prop where
  li : LinearIndependent K ![x, y, z, t]
  xxx : T x x x = 0
  xxy : T x x y = 0
  xyy : T x y y = 0
  yyy : T y y y = -1
  xxz : 3 * T x x z = 1
  xyz : T x y z = 0
  yyz : T y y z = 0
  xzz : T x z z = 0
  yzz : T y z z = 0
  zzz : T z z z = 0
  zzt : 3 * T z z t = 1

theorem shift2 (H : Sym T) (x y u : V) (s : K) :
    T (x + s • y) (x + s • y) u = T x x u + 2 * s * T x y u + s ^ 2 * T y y u := by
  rw [show x + s • y = (1 : K) • x + s • y by rw [one_smul], H.square2]; ring

theorem shift3 (H : Sym T) (x y : V) (s : K) :
    T (x + s • y) (x + s • y) (x + s • y) =
      T x x x + 3 * s * T x x y + 3 * s ^ 2 * T x y y + s ^ 3 * T y y y := by
  rw [show x + s • y = (1 : K) • x + s • y by rw [one_smul], H.cube2]; ring

theorem shift1 (x y u v : V) (s : K) : T (x + s • y) u v = T x u v + s * T y u v := by simp

variable [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K V] in
/-- The line of two vectors of the plane `t = 0`. -/
theorem line_of (H : Sym T) {v p : V} (li : LinearIndependent K ![v, p]) (h1 : T v v v = 0)
    (h2 : T v v p = 0) (h3 : T v p p = 0) (h4 : T p p p = 0) :
    ∃ L : Submodule K V, finrank K L = 2 ∧ ∀ x ∈ L, T x x x = 0 := by
  refine ⟨span K {v, p}, finrank2 li, fun x hx => ?_⟩
  obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hx
  rw [H.cube2, h1, h2, h3, h4]; ring

/-- Step 2: there is a line, or there are coordinates with the normal form. -/
theorem normal_form (hV : finrank K V = 4) (H : Sym T)
    (sm : ∀ x, (∀ v, T x x v = 0) → x = 0) {p w : V} (p0 : p ≠ 0) (hp : T p p p = 0)
    (w0 : w ≠ 0) (hw : ∀ v, T p w v = 0) :
    (∃ L : Submodule K V, finrank K L = 2 ∧ ∀ x ∈ L, T x x x = 0) ∨
      ∃ x y z t, Normal T x y z t := by
  -- the kernel vector `w` is a second vector of the tangent plane
  have li2 : LinearIndependent K ![w, p] := by
    rw [LinearIndependent.pair_iff]
    intro a b e
    have a0 : a = 0 := by
      by_contra n
      have hb : b ≠ 0 := by
        rintro rfl
        rw [zero_smul, add_zero] at e
        exact (smul_ne_zero n w0) e
      apply p0
      refine sm p fun v => ?_
      have h1 := hw v
      have h2 : a * T p w v + b * T p p v = 0 := by
        have := congrArg (fun u => T p u v) e
        simpa using this
      rw [h1, mul_zero, zero_add] at h2
      exact (mul_eq_zero.mp h2).resolve_left hb
    rw [a0, zero_smul, zero_add] at e
    exact ⟨a0, (smul_eq_zero.mp e).resolve_right p0⟩
  obtain ⟨t, ht⟩ : ∃ t, T p p t ≠ 0 := by
    by_contra hc
    push Not at hc
    exact p0 (sm p hc)
  have n : T p p ≠ 0 := fun e => ht (by rw [e]; rfl)
  have hk : finrank K (LinearMap.ker (T p p)) = 3 := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero n
    omega
  have ppw : T p p w = 0 := by rw [H.b, hw]
  obtain ⟨x, xk, xs⟩ : ∃ x ∈ LinearMap.ker (T p p), x ∉ span K {w, p} := by
    by_contra hc
    push Not at hc
    have := finrank_mono (show LinearMap.ker (T p p) ≤ span K {w, p} from hc)
    rw [hk, finrank2 li2] at this
    omega
  have ppx : T p p x = 0 := xk
  have li3' : LinearIndependent K ![x, w, p] := li3 li2 xs
  have li4' : LinearIndependent K ![t, x, w, p] := by
    apply li4 li3'
    intro h
    obtain ⟨a, b, c, rfl⟩ := mem_span_triple.mp h
    apply ht
    simp [ppx, ppw, hp]
  have key := Fintype.linearIndependent_iff.mp li4'
  have xpp : T x p p = 0 := by rw [H.c, ppx]
  have wpp : T w p p = 0 := by rw [H.c, ppw]
  have xwp : T x w p = 0 := by rw [H.d, H.b, hw]
  have wwp : T w w p = 0 := by rw [H.d, hw]
  by_cases a0 : T x x p = 0
  · -- `q = 0`: a linear factor of `c` gives a line
    left
    obtain ⟨r, s, hrs, e⟩ := cubic_zero (T x x x) (3 * T x x w) (3 * T x w w) (T w w w)
    have li : LinearIndependent K ![r • x + s • w, p] := by
      rw [LinearIndependent.pair_iff]
      intro a b e
      have := key ![0, a * r, a * s, b] (by
        simp [Fin.sum_univ_succ]; linear_combination (norm := module) e)
      have h1 := this 1
      have h2 := this 2
      have h3 := this 3
      simp at h1 h2 h3
      exact ⟨by tauto, h3⟩
    refine line_of H li ?_ ?_ ?_ hp
    · rw [H.cube2]; linear_combination e
    · rw [H.square2, a0, xwp, wwp]; ring
    · simp [xpp, wpp]
  by_cases c0 : T w w w = 0
  · exact .inl (line_of H li2 c0 wwp wpp hp)
  right
  -- scale `x` and `w`
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ((3 * T x x p)⁻¹) (show 0 < 2 by norm_num)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (-(T w w w)⁻¹) (show 0 < 3 by norm_num)
  have σ0 : σ ≠ 0 := by
    rintro rfl
    have : (3 * T x x p)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero three_ne_zero a0)
    exact this (by rw [← hσ]; ring)
  have μ0 : μ ≠ 0 := by
    rintro rfl
    have : -(T w w w)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero c0)
    exact this (by rw [← hμ]; ring)
  let y₀ := μ • w
  let x₀ := σ • x
  have yyy : T y₀ y₀ y₀ = -1 := by
    have : T y₀ y₀ y₀ = μ ^ 3 * T w w w := by simp [y₀]; ring
    rw [this, hμ]; field_simp
  have xxp : 3 * T x₀ x₀ p = 1 := by
    have : T x₀ x₀ p = σ ^ 2 * T x x p := by simp [x₀]; ring
    rw [this, hσ]; field_simp
  have xyp : T x₀ y₀ p = 0 := by simp [x₀, y₀, xwp]
  have yyp : T y₀ y₀ p = 0 := by simp [y₀, wwp]
  have ypp : T y₀ p p = 0 := by simp [y₀, wpp]
  have xpp' : T x₀ p p = 0 := by simp [x₀, xpp]
  have pyy : T p y₀ y₀ = 0 := by rw [H.c, yyp]
  -- remove the term `x y²` by a change of `y`
  let s := T x₀ y₀ y₀
  let x₁ := x₀ + s • y₀
  have a1 : 3 * T x₁ x₁ p = 1 := by
    rw [shift2 H, xyp, yyp]; linear_combination xxp
  have a2 : T x₁ y₀ p = 0 := by rw [shift1, xyp, yyp]; ring
  have a3 : T x₁ p p = 0 := by rw [shift1, xpp', ypp]; ring
  have a4 : T x₁ y₀ y₀ = 0 := by rw [shift1, yyy]; ring
  -- remove the terms `x³` and `x² y` by a change of `z`
  let u := -T x₁ x₁ x₁
  let x₂ := x₁ + u • p
  have b1 : 3 * T x₂ x₂ p = 1 := by
    rw [shift2 H, a3, hp]; linear_combination a1
  have b2 : T x₂ y₀ p = 0 := by rw [shift1, a2, H.a, ypp]; ring
  have b3 : T x₂ p p = 0 := by rw [shift1, a3, hp]; ring
  have b4 : T x₂ y₀ y₀ = 0 := by rw [shift1, a4, pyy]; ring
  have b5 : T x₂ x₂ x₂ = 0 := by
    rw [shift3 H, a3, hp]; linear_combination u * a1
  let r := -3 * T x₂ x₂ y₀
  let y₂ := y₀ + r • p
  have c1 : T x₂ y₂ p = 0 := by
    rw [H.a, shift1, H.a, b2, H.a, b3]; ring
  have c2 : T y₂ y₂ p = 0 := by rw [shift2 H, yyp, ypp, hp]; ring
  have c3 : T y₂ p p = 0 := by rw [shift1, ypp, hp]; ring
  have c4 : T y₂ y₂ y₂ = -1 := by rw [shift3 H, yyy, yyp, ypp, hp]; ring
  have c5 : T x₂ x₂ y₂ = 0 := by
    have : T x₂ x₂ y₂ = T x₂ x₂ y₀ + r * T x₂ x₂ p := by simp [y₂]
    rw [this]; linear_combination T x₂ x₂ y₀ * (-b1)
  have c6 : T x₂ y₂ y₂ = 0 := by
    rw [H.c, shift2 H, ← H.c x₂ y₀ y₀, ← H.c x₂ y₀ p, ← H.c x₂ p p, b4, b2, b3]; ring
  -- scale `t`
  let τ := (3 * T p p t)⁻¹
  have τ0 : τ ≠ 0 := inv_ne_zero (mul_ne_zero three_ne_zero ht)
  refine ⟨x₂, y₂, p, τ • t, ?_, b5, c5, c6, c4, b1, c1, c2, b3, c3, hp, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have := key ![g 3 * τ, g 0 * σ, g 0 * s * μ + g 1 * μ, g 0 * u + g 1 * r + g 2] (by
      simp [Fin.sum_univ_succ, x₂, x₁, x₀, y₂, y₀] at hg ⊢
      linear_combination (norm := module) hg)
    have h0 := this 0
    have h1 := this 1
    have h2 := this 2
    have h3 := this 3
    simp [τ0, σ0] at h0 h1 h2 h3
    rw [h1] at h2 h3
    simp [μ0] at h2 h3
    rw [h2] at h3
    simp at h3
    intro i; fin_cases i <;> assumption
  · simp only [map_smul, smul_eq_mul, τ]; field_simp

end Arche.Lessons.ClassicalVarieties.CubicNormalForm
