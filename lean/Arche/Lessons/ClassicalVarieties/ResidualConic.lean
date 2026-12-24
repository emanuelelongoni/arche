import Arche.Lessons.ClassicalVarieties.PlaneSections
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The rest of a plane section through a line

Steps 1 and 2 of geo.classical-varieties.twenty-seven.proof. The line `ℓ` has the basis `x, y`,
and `w` is a vector outside `ℓ`. In the plane of `x, y, w` the cubic is
`c (A a² + B a b + C b² + D a c + E b c + G c²)`.
-/

namespace Arche.Lessons.ClassicalVarieties.ResidualConic

open Module Submodule Shared CubicForms Frames PlaneSections

variable {K : Type*} [Field K]

/-- The form `Δ` in the six coefficients. -/
def delta {R : Type*} [CommRing R] (A B C D E G : R) : R :=
  4 * A * C * G + B * D * E - A * E ^ 2 - C * D ^ 2 - B ^ 2 * G

/-- The derivative of `Δ` in the direction of the last six arguments. -/
def deltaD {R : Type*} [CommRing R] (A B C D E G A' B' C' D' E' G' : R) : R :=
  4 * (A' * C * G + A * C' * G + A * C * G') + (B' * D * E + B * D' * E + B * D * E')
    - (A' * E ^ 2 + 2 * A * E * E') - (C' * D ^ 2 + 2 * C * D * D')
    - (2 * B * B' * G + B ^ 2 * G')

/-- A singular conic has a vertex `(a, b, c)`. Either `c ≠ 0`, or `c = 0` and one of the other
two coordinates is not 0. -/
theorem vertex [CharZero K] {A B C D E G : K} (h : delta A B C D E G = 0) :
    (∃ a b, D = -(2 * A * a + B * b) ∧ E = -(B * a + 2 * C * b) ∧
      G = A * a ^ 2 + B * a * b + C * b ^ 2) ∨
    (∃ b, B = -2 * C * b ∧ A = C * b ^ 2 ∧ D = -E * b) ∨
    (∃ a, B = -2 * A * a ∧ C = A * a ^ 2 ∧ E = -D * a) := by
  have hd : (!![2 * A, B, D; B, 2 * C, E; D, E, 2 * G] : Matrix (Fin 3) (Fin 3) K).det = 0 := by
    rw [Matrix.det_fin_three]
    simp only [delta] at h
    simp
    linear_combination 2 * h
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2
  by_cases c0 : v 2 = 0
  · right
    by_cases a0 : v 0 = 0
    · right
      have b0 : v 1 ≠ 0 := by
        intro b0
        apply v0; ext i; fin_cases i <;> assumption
      simp only [a0, c0, mul_zero, zero_add, add_zero, mul_eq_zero, b0, or_false] at h0 h1 h2
      refine ⟨0, ?_, ?_, ?_⟩
      · simp [h0]
      · simpa using h1
      · simp [h2]
    · left
      refine ⟨v 1 / v 0, ?_, ?_, ?_⟩
      · field_simp; linear_combination h1 - E * c0
      · field_simp
        linear_combination (v 0) / 2 * h0 - v 1 / 2 * h1 + (v 1 / 2 * E - v 0 / 2 * D) * c0
      · field_simp; linear_combination h2 - 2 * G * c0
  · left
    have e0 : D = -(2 * A * (v 0 / v 2) + B * (v 1 / v 2)) := by
      field_simp; linear_combination h0
    have e1 : E = -(B * (v 0 / v 2) + 2 * C * (v 1 / v 2)) := by
      field_simp; linear_combination h1
    refine ⟨v 0 / v 2, v 1 / v 2, e0, e1, ?_⟩
    have e2 : 2 * G = -(D * (v 0 / v 2) + E * (v 1 / v 2)) := by
      field_simp; linear_combination h2
    linear_combination e2 / 2 - (v 0 / v 2) / 2 * e0 - (v 1 / v 2) / 2 * e1

/-- A quadratic form in two variables is a product of two linear forms. -/
theorem binary [IsAlgClosed K] (A B C : K) :
    ∃ p q r s : K, ∀ X Y : K,
      A * X ^ 2 + B * X * Y + C * Y ^ 2 = (p * X + q * Y) * (r * X + s * Y) := by
  by_cases h : A = 0
  · exact ⟨0, 1, B, C, fun X Y => by rw [h]; ring⟩
  · obtain ⟨a, b, hab, e⟩ := quad_zero A B C
    have b0 : b ≠ 0 := by
      rintro rfl
      simp [h] at e
      simp [e] at hab
    refine ⟨1, -(a / b), A, B + A * (a / b), fun X Y => ?_⟩
    have : C = -(A * (a / b) ^ 2 + B * (a / b)) := by
      field_simp; linear_combination e
    rw [this]; ring

/-- A quadratic form in two variables with discriminant 0 is a multiple of a square. -/
theorem square [CharZero K] {A B C : K} (h : 4 * A * C - B ^ 2 = 0) :
    ∃ p q m : K, (p ≠ 0 ∨ q ≠ 0) ∧
      ∀ X Y : K, A * X ^ 2 + B * X * Y + C * Y ^ 2 = (p * X + q * Y) ^ 2 * m := by
  by_cases h0 : A = 0
  · have : B = 0 := by
      rw [h0] at h; simpa using h
    exact ⟨0, 1, C, .inr one_ne_zero, fun X Y => by rw [h0, this]; ring⟩
  · refine ⟨1, B / (2 * A), A, .inl one_ne_zero, fun X Y => ?_⟩
    have : C = B ^ 2 / (4 * A) := by field_simp; linear_combination h
    rw [this]; field_simp; ring

/-- If `Δ = 0`, the conic is a product of two linear forms. -/
theorem conic_product [CharZero K] [IsAlgClosed K] {A B C D E G : K}
    (h : delta A B C D E G = 0) : ∃ p₁ p₂ p₃ q₁ q₂ q₃ : K, ∀ a b c : K,
      A * a ^ 2 + B * a * b + C * b ^ 2 + D * a * c + E * b * c + G * c ^ 2 =
        (p₁ * a + p₂ * b + p₃ * c) * (q₁ * a + q₂ * b + q₃ * c) := by
  rcases vertex h with ⟨a₀, b₀, rfl, rfl, rfl⟩ | ⟨b₀, rfl, rfl, rfl⟩ | ⟨a₀, rfl, rfl, rfl⟩
  · obtain ⟨p, q, r, s, e⟩ := binary A B C
    refine ⟨p, q, -(p * a₀ + q * b₀), r, s, -(r * a₀ + s * b₀), fun a b c => ?_⟩
    linear_combination e (a - c * a₀) (b - c * b₀)
  · obtain ⟨p, q, r, s, e⟩ := binary C E G
    refine ⟨-(p * b₀), p, q, -(r * b₀), r, s, fun a b c => ?_⟩
    linear_combination e (b - a * b₀) c
  · obtain ⟨p, q, r, s, e⟩ := binary A D G
    refine ⟨p, -(p * a₀), q, r, -(r * a₀), s, fun a b c => ?_⟩
    linear_combination e (a - b * a₀) c

/-- If the conic is a product of two linear forms, `Δ = 0`. -/
theorem delta_of_product [CharZero K] {A B C D E G m p₁ p₂ p₃ q₁ q₂ q₃ : K}
    (h : ∀ a b c : K, c * (A * a ^ 2 + B * a * b + C * b ^ 2 + D * a * c + E * b * c + G * c ^ 2) =
        (m * c) * (p₁ * a + p₂ * b + p₃ * c) * (q₁ * a + q₂ * b + q₃ * c)) :
    delta A B C D E G = 0 := by
  have h1 := h 0 0 1
  have h2 := h 1 0 1
  have h3 := h (-1) 0 1
  have h4 := h 0 1 1
  have h5 := h 0 (-1) 1
  have h6 := h 1 1 1
  have eG : G = m * p₃ * q₃ := by linear_combination h1
  have eA : A = m * p₁ * q₁ := by linear_combination (h2 + h3) / 2 - h1
  have eC : C = m * p₂ * q₂ := by linear_combination (h4 + h5) / 2 - h1
  have eD : D = m * (p₁ * q₃ + p₃ * q₁) := by linear_combination (h2 - h3) / 2
  have eE : E = m * (p₂ * q₃ + p₃ * q₂) := by linear_combination (h4 - h5) / 2
  have eB : B = m * (p₁ * q₂ + p₂ * q₁) := by linear_combination h6 - eA - eC - eD - eE - eG
  rw [eA, eB, eC, eD, eE, eG, delta]; ring

variable {V : Type*} [AddCommGroup V] [Module K V] {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K}

/-- Coordinates in the plane of three vectors. -/
theorem coords {x y z : V} (li : LinearIndependent K ![x, y, z]) :
    ∃ X Y Z : span K {x, y, z} →ₗ[K] K, ∀ v : span K {x, y, z},
      ((v : V) = X v • x + Y v • y + Z v • z) ∧
      ∀ a b c : K, (v : V) = a • x + b • y + c • z → X v = a ∧ Y v = b ∧ Z v = c := by
  let b := Basis.span li
  have e : span K (Set.range ![x, y, z]) = span K {x, y, z} := by rw [range3]
  let f := LinearEquiv.ofEq _ _ e
  have uniq : ∀ a b c a' b' c' : K, a • x + b • y + c • z = a' • x + b' • y + c' • z →
      a = a' ∧ b = b' ∧ c = c' := by
    intro a b c a' b' c' h
    have := Fintype.linearIndependent_iff.mp li ![a - a', b - b', c - c'] (by
      simp [Fin.sum_univ_succ]
      linear_combination (norm := module) h)
    have h0 := this 0
    have h1 := this 1
    have h2 := this 2
    simp at h0 h1 h2
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  refine ⟨b.coord 0 ∘ₗ f.symm.toLinearMap, b.coord 1 ∘ₗ f.symm.toLinearMap,
    b.coord 2 ∘ₗ f.symm.toLinearMap, fun v => ?_⟩
  have h1 : (v : V) = (b.coord 0 ∘ₗ f.symm.toLinearMap) v • x +
      (b.coord 1 ∘ₗ f.symm.toLinearMap) v • y + (b.coord 2 ∘ₗ f.symm.toLinearMap) v • z := by
    have := congrArg Subtype.val (b.sum_repr (f.symm v))
    have h2 : ((f.symm v : span K (Set.range ![x, y, z])) : V) = v := rfl
    rw [h2] at this
    rw [← this]
    simp [Fin.sum_univ_succ, b, Basis.span_apply, add_assoc]
  exact ⟨h1, fun a b c h => uniq _ _ _ _ _ _ (h1.symm.trans h)⟩

variable [CharZero K]

/-- The value of `Δ` at `w`, for the line with the basis `x, y`. -/
def disc (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (x y w : V) : K :=
  delta (3 * T x x w) (6 * T x y w) (3 * T y y w) (3 * T x w w) (3 * T y w w) (T w w w)

/-- The derivative of `Δ` at `w` in the direction `u`. -/
def discD (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (x y w u : V) : K :=
  deltaD (3 * T x x w) (6 * T x y w) (3 * T y y w) (3 * T x w w) (3 * T y w w) (T w w w)
    (3 * T x x u) (6 * T x y u) (3 * T y y u) (6 * T x w u) (6 * T y w u) (3 * T w w u)

omit [CharZero K] in
/-- The cubic in the plane of `x, y, w`. -/
theorem section_eq (H : Sym T) {x y : V}
    (z : T x x x = 0 ∧ T x x y = 0 ∧ T x y y = 0 ∧ T y y y = 0) (w : V) (a b c : K) :
    T (a • x + b • y + c • w) (a • x + b • y + c • w) (a • x + b • y + c • w) =
      c * (3 * T x x w * a ^ 2 + 6 * T x y w * a * b + 3 * T y y w * b ^ 2 + 3 * T x w w * a * c
        + 3 * T y w w * b * c + T w w w * c ^ 2) := by
  rw [H.cube3, z.1, z.2.1, z.2.2.1, z.2.2.2]; ring

variable [IsAlgClosed K] [FiniteDimensional K V]

/-- Part (b) of the plane sections in coordinates. -/
theorem no_square_coords (hV : finrank K V = 4) (H : Sym T)
    (sm : ∀ x, (∀ v, T x x v = 0) → x = 0) {x y z : V} (li : LinearIndependent K ![x, y, z])
    {p₁ p₂ p₃ m₁ m₂ m₃ : K} (hp : p₁ ≠ 0 ∨ p₂ ≠ 0 ∨ p₃ ≠ 0)
    (h : ∀ a b c : K, T (a • x + b • y + c • z) (a • x + b • y + c • z) (a • x + b • y + c • z) =
      (p₁ * a + p₂ * b + p₃ * c) ^ 2 * (m₁ * a + m₂ * b + m₃ * c)) : False := by
  obtain ⟨X, Y, Z, co⟩ := coords li
  refine no_square hV H sm (finrank3 li) (l := p₁ • X + p₂ • Y + p₃ • Z)
    (m := m₁ • X + m₂ • Y + m₃ • Z) (fun e => ?_) (fun v => ?_)
  · have hx := (co ⟨x, subset_span (by simp)⟩).2 1 0 0 (by simp)
    have hy := (co ⟨y, subset_span (by simp)⟩).2 0 1 0 (by simp)
    have hz := (co ⟨z, subset_span (by simp)⟩).2 0 0 1 (by simp)
    have ex := LinearMap.congr_fun e ⟨x, subset_span (by simp)⟩
    have ey := LinearMap.congr_fun e ⟨y, subset_span (by simp)⟩
    have ez := LinearMap.congr_fun e ⟨z, subset_span (by simp)⟩
    simp [hx] at ex
    simp [hy] at ey
    simp [hz] at ez
    tauto
  · have := h (X v) (Y v) (Z v)
    rw [← (co v).1] at this
    rw [this]; simp

omit [FiniteDimensional K V] in
/-- Step 1, first half: if `Δ(w) = 0`, the plane section is a product of three linear forms, the
first of which defines `ℓ`. -/
theorem product_of_disc (H : Sym T) {x y w : V} (li : LinearIndependent K ![x, y, w])
    (z : T x x x = 0 ∧ T x x y = 0 ∧ T x y y = 0 ∧ T y y y = 0) (h : disc T x y w = 0) :
    ∃ l₁ l₂ l₃ : span K {x, y, w} →ₗ[K] K, zeros l₁ = span K {x, y} ∧
      ∀ v : span K {x, y, w}, T v v v = l₁ v * l₂ v * l₃ v := by
  obtain ⟨p₁, p₂, p₃, q₁, q₂, q₃, e⟩ := conic_product h
  obtain ⟨X, Y, Z, co⟩ := coords li
  refine ⟨Z, p₁ • X + p₂ • Y + p₃ • Z, q₁ • X + q₂ • Y + q₃ • Z, ?_, fun v => ?_⟩
  · ext v
    rw [mem_zeros, mem_span_pair]
    constructor
    · rintro ⟨hv, e⟩
      have := (co ⟨v, hv⟩).1
      rw [e, zero_smul, add_zero] at this
      exact ⟨_, _, this.symm⟩
    · rintro ⟨a, b, rfl⟩
      refine ⟨add_mem (smul_mem _ _ (subset_span (by simp)))
        (smul_mem _ _ (subset_span (by simp))), ?_⟩
      exact ((co _).2 a b 0 (by simp)).2.2
  · have h1 := section_eq H z w (X v) (Y v) (Z v)
    rw [← (co v).1, e] at h1
    rw [h1]; simp; ring

omit [IsAlgClosed K] in
/-- Step 1, second half: if the plane of `x, y, w` contains a further line, `Δ(w) = 0`. -/
theorem disc_of_line (H : Sym T) {x y w : V} (li : LinearIndependent K ![x, y, w])
    (li2 : LinearIndependent K ![x, y])
    (z : T x x x = 0 ∧ T x x y = 0 ∧ T x y y = 0 ∧ T y y y = 0) {M : Submodule K V}
    (hM : finrank K M = 2) (zM : ∀ v ∈ M, T v v v = 0) (ne : span K {x, y} ≠ M)
    (hle : M ≤ span K {x, y, w}) : disc T x y w = 0 := by
  have zL : ∀ v ∈ span K {x, y}, T v v v = 0 := by
    intro v hv
    obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hv
    rw [H.cube2, z.1, z.2.1, z.2.2.1, z.2.2.2]; ring
  obtain ⟨l₁, l₂, l₃, h1, -, h⟩ := split H (finrank3 li) (finrank2 li2) hM zL zM ne
    (span_mono (by intro v; simp; tauto)) hle
  let ex : span K {x, y, w} := ⟨x, subset_span (by simp)⟩
  let ey : span K {x, y, w} := ⟨y, subset_span (by simp)⟩
  let ew : span K {x, y, w} := ⟨w, subset_span (by simp)⟩
  have hx : l₁ ex = 0 := by
    have : x ∈ zeros l₁ := h1 ▸ subset_span (by simp)
    exact ((mem_zeros _ _).mp this).2
  have hy : l₁ ey = 0 := by
    have : y ∈ zeros l₁ := h1 ▸ subset_span (by simp)
    exact ((mem_zeros _ _).mp this).2
  refine delta_of_product (m := l₁ ew) (p₁ := l₂ ex) (p₂ := l₂ ey) (p₃ := l₂ ew)
    (q₁ := l₃ ex) (q₂ := l₃ ey) (q₃ := l₃ ew) fun a b c => ?_
  have h2 := h (a • ex + b • ey + c • ew)
  have h3 : ((a • ex + b • ey + c • ew : span K {x, y, w}) : V) = a • x + b • y + c • w := rfl
  rw [h3, section_eq H z] at h2
  rw [h2]
  simp only [map_add, map_smul, smul_eq_mul, hx, hy]
  ring

/-- Step 2: a zero of `Δ` is simple. The two main cases are the position of the common point `P`
of the two further lines: outside `ℓ`, or on `ℓ`. In both cases `Δ'` is the product of a
discriminant, which is not 0 because the section has no double line, and `3 T(P,P,u)`, which is
not 0 because the surface is smooth. -/
theorem simple (hV : finrank K V = 4) (H : Sym T)
    (sm : ∀ x, (∀ v, T x x v = 0) → x = 0) {x y w u : V}
    (li : LinearIndependent K ![x, y, w]) (li4 : LinearIndependent K ![x, y, w, u])
    (z : T x x x = 0 ∧ T x x y = 0 ∧ T x y y = 0 ∧ T y y y = 0) (h : disc T x y w = 0) :
    discD T x y w u ≠ 0 := by
  have nz : ∀ a b c : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → a • x + b • y + c • w ≠ 0 := by
    intro a b c n e
    have := Fintype.linearIndependent_iff.mp li ![a, b, c] (by
      simp [Fin.sum_univ_succ]; linear_combination (norm := module) e)
    have h0 := this 0
    have h1 := this 1
    have h2 := this 2
    simp at h0 h1 h2
    tauto
  -- the derivative of the cubic at `P` across the plane is not 0
  have key : ∀ a b c : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      T (a • x + b • y + c • w) (a • x + b • y + c • w) x = 0 →
      T (a • x + b • y + c • w) (a • x + b • y + c • w) y = 0 →
      T (a • x + b • y + c • w) (a • x + b • y + c • w) w = 0 →
      T (a • x + b • y + c • w) (a • x + b • y + c • w) u ≠ 0 := by
    intro a b c n h1 h2 h3 h4
    refine nz a b c n (sm _ fun v => ?_)
    obtain ⟨r, s, t, q, rfl⟩ := coords4 hV li4 v
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2, h3, h4]
    simp
  obtain ⟨z1, z2, z3, z4⟩ := z
  have se := section_eq H ⟨z1, z2, z3, z4⟩ w
  have s1 : T x y x = 0 := by rw [H.b, z2]
  have s2 : T y y x = 0 := by rw [← H.c, z3]
  have s3 : T x w x = T x x w := H.b _ _ _
  have s4 : T y w x = T x y w := (H.d _ _ _)
  have s5 : T w w x = T x w w := (H.d _ _ _)
  have s6 : T x w y = T x y w := H.b _ _ _
  have s7 : T y w y = T y y w := H.b _ _ _
  have s8 : T w w y = T y w w := (H.d _ _ _)
  unfold disc at h
  unfold discD
  rcases vertex h with ⟨a, b, e1, e2, e3⟩ | ⟨b, e1, e2, e3⟩ | ⟨a, e1, e2, e3⟩
  · -- `P` is not on `ℓ`
    have k := key a b 1 (by simp) (by
        rw [H.square3, z1, s1, s2, s3, s4, s5]; linear_combination e1 / 3) (by
        rw [H.square3, z2, z3, z4, s6, s7, s8]; linear_combination e2 / 3) (by
        rw [H.square3]; linear_combination e3 + a / 3 * e1 * 2 + b / 3 * e2 * 2)
    have nd : 4 * (3 * T x x w) * (3 * T y y w) - (6 * T x y w) ^ 2 ≠ 0 := by
      intro e
      obtain ⟨p, q, m, n, e⟩ := square e
      refine no_square_coords hV H sm li (p₁ := p) (p₂ := q) (p₃ := -(p * a + q * b))
        (m₁ := 0) (m₂ := 0) (m₃ := m) (by tauto) fun r s t => ?_
      rw [se, e1, e2, e3]
      linear_combination t * e (r - t * a) (s - t * b)
    have : deltaD (3 * T x x w) (6 * T x y w) (3 * T y y w) (3 * T x w w) (3 * T y w w) (T w w w)
        (3 * T x x u) (6 * T x y u) (3 * T y y u) (6 * T x w u) (6 * T y w u) (3 * T w w u) =
        (4 * (3 * T x x w) * (3 * T y y w) - (6 * T x y w) ^ 2) *
          (3 * T (a • x + b • y + (1 : K) • w) (a • x + b • y + (1 : K) • w) u) := by
      rw [H.square3, e1, e2, e3, deltaD]; ring
    rw [this]
    exact mul_ne_zero nd (mul_ne_zero three_ne_zero k)
  · -- `P` is on `ℓ`, and its first coordinate is not 0
    have k := key 1 b 0 (by simp) (by
        rw [H.square3, z1, s1, s2]; ring) (by
        rw [H.square3, z2, z3, z4]; ring) (by
        rw [H.square3]; linear_combination e2 / 3 + b / 3 * e1)
    have nd : 4 * (3 * T y y w) * (T w w w) - (3 * T y w w) ^ 2 ≠ 0 := by
      intro e
      obtain ⟨p, q, m, n, e⟩ := square e
      refine no_square_coords hV H sm li (p₁ := -(p * b)) (p₂ := p) (p₃ := q)
        (m₁ := 0) (m₂ := 0) (m₃ := m) (by tauto) fun r s t => ?_
      rw [se, e1, e2, e3]
      linear_combination t * e (s - r * b) t
    have : deltaD (3 * T x x w) (6 * T x y w) (3 * T y y w) (3 * T x w w) (3 * T y w w) (T w w w)
        (3 * T x x u) (6 * T x y u) (3 * T y y u) (6 * T x w u) (6 * T y w u) (3 * T w w u) =
        (4 * (3 * T y y w) * (T w w w) - (3 * T y w w) ^ 2) *
          (3 * T ((1 : K) • x + b • y + (0 : K) • w) ((1 : K) • x + b • y + (0 : K) • w) u) := by
      rw [H.square3, e1, e2, e3, deltaD]; ring
    rw [this]
    exact mul_ne_zero nd (mul_ne_zero three_ne_zero k)
  · -- `P` is on `ℓ`, and its second coordinate is not 0
    have k := key a 1 0 (by simp) (by
        rw [H.square3, z1, s1, s2]; ring) (by
        rw [H.square3, z2, z3, z4]; ring) (by
        rw [H.square3]; linear_combination e2 / 3 + a / 3 * e1)
    have nd : 4 * (3 * T x x w) * (T w w w) - (3 * T x w w) ^ 2 ≠ 0 := by
      intro e
      obtain ⟨p, q, m, n, e⟩ := square e
      refine no_square_coords hV H sm li (p₁ := p) (p₂ := -(p * a)) (p₃ := q)
        (m₁ := 0) (m₂ := 0) (m₃ := m) (by tauto) fun r s t => ?_
      rw [se, e1, e2, e3]
      linear_combination t * e (r - s * a) t
    have : deltaD (3 * T x x w) (6 * T x y w) (3 * T y y w) (3 * T x w w) (3 * T y w w) (T w w w)
        (3 * T x x u) (6 * T x y u) (3 * T y y u) (6 * T x w u) (6 * T y w u) (3 * T w w u) =
        (4 * (3 * T x x w) * (T w w w) - (3 * T x w w) ^ 2) *
          (3 * T (a • x + (1 : K) • y + (0 : K) • w) (a • x + (1 : K) • y + (0 : K) • w) u) := by
      rw [H.square3, e1, e2, e3, deltaD]; ring
    rw [this]
    exact mul_ne_zero nd (mul_ne_zero three_ne_zero k)

end Arche.Lessons.ClassicalVarieties.ResidualConic
