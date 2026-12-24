import Arche.Lessons.ClassicalVarieties.HessianPoint
import Arche.Lessons.ClassicalVarieties.CubicNormalForm
import Arche.Lessons.ClassicalVarieties.CubicResultant

/-!
# Every smooth cubic surface contains a line

geo.classical-varieties.cubic-line.proof. Steps 1 and 2 are in `HessianPoint` and
`CubicNormalForm`, Steps 4 and 5 in `CubicResultant`. This file has Step 3 and the theorem.
-/

namespace Arche.Lessons.ClassicalVarieties.CubicLine

open MvPolynomial (eval)
open Module Submodule Shared CubicForms Frames CubicNormalForm CubicResultant

variable {K : Type*} [Field K]

section Abstract

variable {V : Type*} [AddCommGroup V] [Module K V] {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K}

/-- The coefficients of `g` in the normal form `x²z - y³ + t g`. -/
def quad (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (x y z t : V) : Quad K where
  xx := 3 * T x x t
  xy := 6 * T x y t
  xz := 6 * T x z t
  yy := 3 * T y y t
  yz := 6 * T y z t
  xt := 3 * T x t t
  yt := 3 * T y t t
  zt := 3 * T z t t
  tt := T t t t

/-- The form in the coordinates of the normal form. -/
theorem normal_eq (H : Sym T) {x y z t : V} (N : Normal T x y z t) (a b c d : K) :
    T (a • x + b • y + c • z + d • t) (a • x + b • y + c • z + d • t)
      (a • x + b • y + c • z + d • t) =
      a ^ 2 * c - b ^ 3 + d * (c ^ 2 + (quad T x y z t).xx * a ^ 2 + (quad T x y z t).xy * a * b
        + (quad T x y z t).xz * a * c + (quad T x y z t).yy * b ^ 2 + (quad T x y z t).yz * b * c
        + (quad T x y z t).xt * a * d + (quad T x y z t).yt * b * d + (quad T x y z t).zt * c * d
        + (quad T x y z t).tt * d ^ 2) := by
  rw [H.cube, N.xxx, N.xxy, N.xyy, N.yyy, N.xyz, N.yyz, N.xzz, N.yzz, N.zzz]
  simp only [quad]
  linear_combination a ^ 2 * c * N.xxz + c ^ 2 * d * N.zzt

/-- Step 3: a common zero of `B_α` and `C_α` gives a line through `(1, α, α³, 0)`. -/
theorem line_of_zero (H : Sym T) {x y z t : V} (N : Normal T x y z t) {a : K} {r s : K}
    (n : r ≠ 0 ∨ s ≠ 0)
    (hB : b₀ a * r ^ 2 + b₁ (quad T x y z t) a * r * s + b₂ (quad T x y z t) a * s ^ 2 = 0)
    (hC : -1 * r ^ 3 + c₁ (quad T x y z t) a * r ^ 2 * s + c₂ (quad T x y z t) a * r * s ^ 2
      + c₃ (quad T x y z t) a * s ^ 3 = 0) :
    ∃ L : Submodule K V, finrank K L = 2 ∧ ∀ v ∈ L, T v v v = 0 := by
  -- the first bracket is 0 for this value of the coordinate `z`
  let c := 3 * a ^ 2 * r - val (quad T x y z t) a * s
  let p : V := (1 : K) • x + a • y + a ^ 3 • z + (0 : K) • t
  let v : V := (0 : K) • x + r • y + c • z + s • t
  have li : LinearIndependent K ![p, v] := by
    rw [LinearIndependent.pair_iff]
    intro l m e
    have := Fintype.linearIndependent_iff.mp N.li ![l, l * a + m * r, l * a ^ 3 + m * c, m * s] (by
      simp [Fin.sum_univ_succ]
      simp only [p, v] at e
      linear_combination (norm := module) e)
    have h0 := this 0
    have h1 := this 1
    have h3 := this 3
    simp at h0 h1 h3
    rw [h0] at h1
    simp at h1
    exact ⟨h0, by tauto⟩
  refine ⟨span K {p, v}, finrank2 li, fun w hw => ?_⟩
  obtain ⟨l, m, rfl⟩ := mem_span_pair.mp hw
  have e : l • p + m • v =
      l • x + (l * a + m * r) • y + (l * a ^ 3 + m * c) • z + (m * s) • t := by
    simp only [p, v]; module
  rw [e, normal_eq H N]
  -- the two other brackets are `B_α` and `C_α`
  have h1 : l * m ^ 2 * (b₀ a * r ^ 2 + b₁ (quad T x y z t) a * r * s
      + b₂ (quad T x y z t) a * s ^ 2) + m ^ 3 * (-1 * r ^ 3 + c₁ (quad T x y z t) a * r ^ 2 * s
      + c₂ (quad T x y z t) a * r * s ^ 2 + c₃ (quad T x y z t) a * s ^ 3) = 0 := by
    rw [hB, hC]; ring
  rw [← h1]
  simp only [c, b₀, b₁, b₂, c₁, c₂, c₃, val]
  ring

end Abstract

variable [CharZero K] [IsAlgClosed K]

/-- geo.classical-varieties.cubic-line.proof. Every smooth form of degree 3 in four variables is
0 on a line. -/
theorem cubic_line (F : MvPolynomial (Fin 4) K) (hF : F.IsHomogeneous 3) (sm : Smooth F) :
    ∃ L : Submodule K (Fin 4 → K), IsLine L ∧ ZeroOn F L := by
  simp only [IsLine, zeroOn_iff hF]
  have hV : finrank K (Fin 4 → K) = 4 := by simp
  have H := polar_sym F
  obtain ⟨p, p0, hp, w, w0, hw⟩ := HessianPoint.exists_point hF
  rcases normal_form hV H ((smooth_iff hF).mp sm) p0 hp w0 hw with h | ⟨x, y, z, t, N⟩
  · exact h
  obtain ⟨a, ha⟩ := exists_zero (quad (polar F) x y z t)
  obtain ⟨r, s, n, hB, hC⟩ := CubicResultant.common_zero ha
  exact line_of_zero H N n hB hC

end Arche.Lessons.ClassicalVarieties.CubicLine
