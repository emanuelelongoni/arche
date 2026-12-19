import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

set_option autoImplicit false

/-!
Points of a conic multiplied by parallel lines. Lines are sets of points, two lines are parallel if
one is a translate of the other, and the tangent to a curve at a point is the set of all end points
of velocity vectors of curves that run inside the given curve. No equation is built into these
definitions, so a circle in `ℂ` and every affine image of a standard conic use the same ones.
-/

namespace Arche.Lessons.Zoo.ChordProduct

open Filter Topology ComplexConjugate

section Lines

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The line through `A` with direction vector `v`. -/
def lineAt (A v : V) : Set V := {P | ∃ t : ℝ, P = A + t • v}

/-- The tangent to `Γ` at `A`: the points `A + γ'(0)` for the curves `γ` with `γ(0) = A` that stay
in `Γ` near the time `0`. -/
def tangentAt (Γ : Set V) (A : V) : Set V :=
  {P | ∃ γ : ℝ → V, (∀ᶠ t in 𝓝 0, γ t ∈ Γ) ∧ γ 0 = A ∧ HasDerivAt γ (P - A) 0}

open Classical in
/-- grp.zoo.chord-product: the line `ℓ(A, B)`, a chord for `A ≠ B` and a tangent for `A = B`. -/
noncomputable def ell (Γ : Set V) (A B : V) : Set V :=
  if A = B then tangentAt Γ A else (line[ℝ, A, B] : Set V)

/-- Two lines are parallel if one is a translate of the other. Equal lines are parallel. -/
def Par (L M : Set V) : Prop := ∃ x : V, M = (fun P => x + P) '' L

/-- grp.zoo.chord-product: `P` is a point of `Γ` with `ℓ(O, P) ∥ ℓ(A, B)`. -/
def IsChordProduct (Γ : Set V) (O A B P : V) : Prop := P ∈ Γ ∧ Par (ell Γ O P) (ell Γ A B)

theorem ell_chord (Γ : Set V) {A B : V} (h : A ≠ B) : ell Γ A B = lineAt A (A - B) := by
  unfold ell
  rw [ite_eq_right h]
  ext P
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨-r, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  · rintro ⟨t, rfl⟩
    refine ⟨-t, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module

theorem ell_tangent (Γ : Set V) (A : V) : ell Γ A A = tangentAt Γ A := ite_eq_left rfl

/-- Two lines are parallel exactly when their direction vectors are proportional. -/
theorem par_iff {A B v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    Par (lineAt A v) (lineAt B w) ↔ ∃ c : ℝ, v = c • w := by
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ : B ∈ (fun P => x + P) '' lineAt A v :=
      h ▸ ⟨0, by rw [zero_smul, add_zero]⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ : B + w ∈ (fun P => x + P) '' lineAt A v :=
      h ▸ ⟨1, by rw [one_smul]⟩
    have e : w = (t - s) • v := by
      have : w = (x + (A + t • v)) - (x + (A + s • v)) := by
        rw [show x + (A + t • v) = B + w from ht, show x + (A + s • v) = B from hs]
        abel
      rw [this]
      module
    have ne : t - s ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at e
      exact hw e
    exact ⟨(t - s)⁻¹, by rw [e, smul_smul, inv_mul_cancel₀ ne, one_smul]⟩
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := by
      rintro rfl
      exact hv (zero_smul _ _)
    refine ⟨B - A, ?_⟩
    ext P
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨_, ⟨t * c⁻¹, rfl⟩, ?_⟩
      show B - A + (A + (t * c⁻¹) • c • w) = B + t • w
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      abel
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨t * c, ?_⟩
      show B - A + (A + t • c • w) = B + (t * c) • w
      rw [smul_smul]
      abel

/-! ### Affine bijections -/

theorem affine_diff (F : V ≃ᵃ[ℝ] W) (P Q : V) : F P - F Q = F.linear (P - Q) := by
  have := F.toAffineMap.linear_apply_vsub P Q
  simpa using this.symm

theorem affine_add (F : V ≃ᵃ[ℝ] W) (x P : V) : F (x + P) = F.linear x + F P := by
  have h := affine_diff F (x + P) P
  rw [add_sub_cancel_right] at h
  rw [← h, sub_add_cancel]

theorem image_lineAt (F : V ≃ᵃ[ℝ] W) (A v : V) :
    F '' lineAt A v = lineAt (F A) (F.linear v) := by
  have value (t : ℝ) : F (A + t • v) = F A + t • F.linear v := by
    rw [add_comm, affine_add, map_smul, add_comm]
  ext P
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, value t⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, value t⟩

theorem image_par (F : V ≃ᵃ[ℝ] W) {L M : Set V} (h : Par L M) : Par (F '' L) (F '' M) := by
  obtain ⟨x, rfl⟩ := h
  refine ⟨F.linear x, ?_⟩
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr fun P _ => affine_add F x P

theorem symm_image (F : V ≃ᵃ[ℝ] W) (L : Set V) : F.symm '' (F '' L) = L := by
  rw [Set.image_image]
  simp

/-- An affine bijection sends two lines to parallel lines exactly when they are parallel. -/
theorem image_par_iff (F : V ≃ᵃ[ℝ] W) (L M : Set V) : Par (F '' L) (F '' M) ↔ Par L M := by
  refine ⟨fun h => ?_, image_par F⟩
  have := image_par F.symm h
  rwa [symm_image, symm_image] at this

/-- The chain rule carries the velocity of `γ` to the velocity of `F ∘ γ`. -/
theorem tangent_chain [FiniteDimensional ℝ V] (F : V ≃ᵃ[ℝ] W) (Γ : Set V) (A : V) :
    F '' tangentAt Γ A ⊆ tangentAt (F '' Γ) (F A) := by
  rintro _ ⟨P, ⟨γ, inside, start, velocity⟩, rfl⟩
  refine ⟨fun t => F (γ t), inside.mono fun t ht => Set.mem_image_of_mem F ht, congrArg F start, ?_⟩
  let L : V →L[ℝ] W := LinearMap.toContinuousLinearMap (F.linear : V →ₗ[ℝ] W)
  have chain : HasDerivAt (fun t => L (γ t) + F 0) (L (P - A)) 0 :=
    (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) velocity).add_const (F 0)
  rw [affine_diff]
  refine chain.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show F (γ t) = F.linear (γ t) + F 0
  rw [← affine_add, add_zero]

theorem image_tangent [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (F : V ≃ᵃ[ℝ] W)
    (Γ : Set V) (A : V) : F '' tangentAt Γ A = tangentAt (F '' Γ) (F A) := by
  refine (tangent_chain F Γ A).antisymm fun P hP => ?_
  have back := tangent_chain F.symm (F '' Γ) (F A) (Set.mem_image_of_mem _ hP)
  rw [symm_image, F.symm_apply_apply] at back
  exact ⟨_, back, F.apply_symm_apply P⟩

/-- `F(ℓ(A, B)) = ℓ(F(A), F(B))`, for equal and for different points. -/
theorem image_ell [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (F : V ≃ᵃ[ℝ] W)
    (Γ : Set V) (A B : V) : F '' ell Γ A B = ell (F '' Γ) (F A) (F B) := by
  by_cases h : A = B
  · rw [← h, ell_tangent, ell_tangent, image_tangent]
  · rw [ell_chord Γ h, ell_chord _ (F.injective.ne h), image_lineAt, affine_diff]

/-- grp.zoo.conic-chord-group.proof · standard: an affine bijection carries chord products to chord
products, in both directions. -/
theorem image_chordProduct [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (F : V ≃ᵃ[ℝ] W)
    (Γ : Set V) (O A B P : V) :
    IsChordProduct (F '' Γ) (F O) (F A) (F B) (F P) ↔ IsChordProduct Γ O A B P := by
  unfold IsChordProduct
  rw [← image_ell, ← image_ell, image_par_iff, F.injective.mem_set_image]

/-! ### From one equation to the group -/

/-- `φ` names the points of `Γ` by the elements of `G`, names `O` by `1`, and the parallel condition
for names `a`, `b`, `x` is the equation `x = ab`. -/
structure Naming (Γ : Set V) (O : V) (G : Type*) [CommGroup G] (φ : G → V) : Prop where
  injective : Function.Injective φ
  range : Set.range φ = Γ
  one : φ 1 = O
  parallel : ∀ a b x, Par (ell Γ O (φ x)) (ell Γ (φ a) (φ b)) ↔ x = a * b

/-- The chord product is defined for all pairs, it is the operation of an abelian group on `Γ` with
identity `O`, and `φ` is an isomorphism from `G` onto that group. -/
def IsChordGroup (Γ : Set V) (O : V) (G : Type*) [CommGroup G] (φ : G → V) : Prop :=
  (∀ A ∈ Γ, ∀ B ∈ Γ, ∃! P, IsChordProduct Γ O A B P) ∧
  ∃ (_ : CommGroup Γ) (e : G ≃* Γ), (∀ g, (e g : V) = φ g) ∧
    (∀ A B : Γ, IsChordProduct Γ O A B (A * B : Γ)) ∧ ((1 : Γ) : V) = O

/-- The structure is carried along the bijection `φ` (grp.foundations.transport-of-structure). -/
theorem Naming.group {Γ : Set V} {O : V} {G : Type*} [CommGroup G] {φ : G → V}
    (h : Naming Γ O G φ) : IsChordGroup Γ O G φ := by
  have inside (g : G) : φ g ∈ Γ := h.range ▸ Set.mem_range_self g
  have product (a b : G) : IsChordProduct Γ O (φ a) (φ b) (φ (a * b)) :=
    ⟨inside _, (h.parallel a b _).mpr rfl⟩
  constructor
  · intro A hA B hB
    rw [← h.range] at hA hB
    obtain ⟨a, rfl⟩ := hA
    obtain ⟨b, rfl⟩ := hB
    refine ⟨φ (a * b), product a b, ?_⟩
    rintro P ⟨hP, par⟩
    rw [← h.range] at hP
    obtain ⟨x, rfl⟩ := hP
    rw [(h.parallel a b x).mp par]
  · let e : G ≃ Γ := Equiv.ofBijective (fun g => ⟨φ g, inside g⟩)
      ⟨fun a b hab => h.injective (congrArg Subtype.val hab), fun P => by
        obtain ⟨g, hg⟩ : P.1 ∈ Set.range φ := h.range ▸ P.2
        exact ⟨g, Subtype.ext hg⟩⟩
    let _ : CommGroup Γ := e.symm.commGroup
    let f : G ≃* Γ := (e.symm.mulEquiv).symm
    have value (g : G) : (f g : V) = φ g := rfl
    refine ⟨inferInstance, f, value, fun A B => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := f.surjective A
      obtain ⟨b, rfl⟩ := f.surjective B
      rw [← map_mul, value, value, value]
      exact product a b
    · rw [← map_one f, value, h.one]

theorem Naming.image [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (F : V ≃ᵃ[ℝ] W)
    {Γ : Set V} {O : V} {G : Type*} [CommGroup G] {φ : G → V} (h : Naming Γ O G φ) :
    Naming (F '' Γ) (F O) G (fun g => F (φ g)) where
  injective := F.injective.comp h.injective
  range := by rw [← h.range, ← Set.range_comp]; rfl
  one := by rw [h.one]
  parallel a b x := by
    rw [← image_ell, ← image_ell, image_par_iff]
    exact h.parallel a b x

end Lines

/-! ### The circle -/

/-- `θ(z) = z / z̄` -/
noncomputable def θ (z : ℂ) : ℂ := z / conj z

theorem θ_mul (z w : ℂ) : θ (z * w) = θ z * θ w := by
  unfold θ
  rw [map_mul, mul_div_mul_comm]

/-- grp.zoo.circle-chord-group.proof · direction -/
theorem direction {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : θ z = θ w ↔ ∃ c : ℝ, z = c • w := by
  have hz' : conj z ≠ 0 := (map_ne_zero _).mpr hz
  have hw' : conj w ≠ 0 := (map_ne_zero _).mpr hw
  constructor
  · intro h
    have cross : z * conj w = w * conj z := (div_eq_div_iff hz' hw').mp h
    have real : conj (z * conj w) = z * conj w := by
      rw [map_mul, Complex.conj_conj, cross, mul_comm]
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp real
    have norm : w * conj w = (Complex.normSq w : ℂ) := Complex.mul_conj w
    have N : (Complex.normSq w : ℂ) ≠ 0 := by exact_mod_cast Complex.normSq_pos.mpr hw |>.ne'
    refine ⟨r / Complex.normSq w, ?_⟩
    have split : z = z * conj w / (w * conj w) * w := by field_simp
    rw [split, hr, norm, Complex.real_smul, Complex.ofReal_div]
  · rintro ⟨c, rfl⟩
    have hc : (c : ℂ) ≠ 0 := by
      rintro h
      exact hz (by rw [Complex.real_smul, h, zero_mul])
    rw [Complex.real_smul, θ_mul, θ, Complex.conj_ofReal, div_self hc, one_mul]

theorem conj_circle (u : Circle) : conj (u : ℂ) = (u : ℂ)⁻¹ :=
  (Complex.inv_eq_conj (Circle.norm_coe u)).symm

/-- grp.zoo.circle-chord-group.proof · unit: the chord and the tangent give the same formula. -/
theorem unit (u v : Circle) :
    (u ≠ v → θ ((u : ℂ) - v) = -(u * v)) ∧ θ (Complex.I * u) = -(u * u) := by
  have hu : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  have hv : (v : ℂ) ≠ 0 := Circle.coe_ne_zero v
  constructor
  · intro ne
    have d : (v : ℂ) - u ≠ 0 := sub_ne_zero.mpr fun h => ne (Circle.ext h.symm)
    unfold θ
    rw [map_sub, conj_circle, conj_circle]
    have below : (u : ℂ)⁻¹ - (v : ℂ)⁻¹ = (v - u) / (u * v) := by field_simp
    rw [below]
    field_simp
    ring
  · unfold θ
    rw [map_mul, Complex.conj_I, conj_circle]
    have hI := Complex.I_ne_zero
    field_simp

/-- The tangent to a circle is perpendicular to the radius: its direction at `A` is `i(A - m)`. -/
theorem circle_tangent {m : ℂ} {r : ℝ} (hr : 0 < r) {A : ℂ} (hA : A ∈ Metric.sphere m r) :
    tangentAt (Metric.sphere m r) A = lineAt A (Complex.I * (A - m)) := by
  have hd : A - m ≠ 0 := by
    intro h
    rw [mem_sphere_iff_norm, h, norm_zero] at hA
    exact hr.ne hA
  ext P
  constructor
  · rintro ⟨γ, inside, start, velocity⟩
    have square : HasDerivAt (fun t => ‖γ t - m‖ ^ 2) (2 * inner ℝ (γ 0 - m) (P - A)) 0 :=
      (velocity.sub_const m).norm_sq
    have constant : (fun t => ‖γ t - m‖ ^ 2) =ᶠ[𝓝 0] fun _ => r ^ 2 :=
      inside.mono fun t ht => by
        show ‖γ t - m‖ ^ 2 = r ^ 2
        rw [mem_sphere_iff_norm.mp ht]
    have zero := square.unique ((hasDerivAt_const (0 : ℝ) (r ^ 2)).congr_of_eventuallyEq constant)
    rw [start] at zero
    have perp : (A - m).re * (P - A).re + (A - m).im * (P - A).im = 0 := by
      rw [Complex.inner] at zero
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at zero
      linarith
    have pos : 0 < (A - m).re ^ 2 + (A - m).im ^ 2 := by
      have := Complex.normSq_pos.mpr hd
      rw [Complex.normSq_apply] at this
      nlinarith
    refine ⟨((A - m).re * (P - A).im - (A - m).im * (P - A).re) /
      ((A - m).re ^ 2 + (A - m).im ^ 2), ?_⟩
    rw [← sub_eq_iff_eq_add']
    generalize A - m = d at *
    generalize P - A = v at *
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_im]
      field_simp
      linear_combination d.re * perp
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_im]
      field_simp
      linear_combination d.im * perp
  · rintro ⟨t, rfl⟩
    -- a curve on the circle with the wanted velocity
    let x : ℝ → ℂ := fun s => ((s * (t / 2) : ℝ) : ℂ) * Complex.I
    have below (s : ℝ) : 1 - x s ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [x] at this
    have dx : HasDerivAt x (((t / 2 : ℝ) : ℂ) * Complex.I) 0 := by
      have h : HasDerivAt (fun s : ℝ => s * (t / 2)) (t / 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (t / 2)
      exact h.ofReal_comp.mul_const Complex.I
    refine ⟨fun s => m + (A - m) * ((1 + x s) / (1 - x s)), Eventually.of_forall fun s => ?_, ?_, ?_⟩
    · have same : ‖1 + x s‖ = ‖1 - x s‖ := by
        rw [← Complex.norm_conj (1 + x s)]
        congr 1
        simp only [x, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, norm_div, same,
        div_self (norm_ne_zero_iff.mpr (below s)), mul_one]
      exact mem_sphere_iff_norm.mp hA
    · simp [x]
    · have quotient := (dx.const_add 1).div (dx.const_sub 1) (below 0)
      have whole := (quotient.const_mul (A - m)).const_add m
      convert whole using 1
      simp only [x, Complex.real_smul]
      push_cast
      ring

/-- The parametrisation `φ(u) = m + (o - m)u`. -/
noncomputable def φ (m o : ℂ) (u : Circle) : ℂ := m + (o - m) * u

theorem φ_mem {m o : ℂ} {r : ℝ} (ho : o ∈ Metric.sphere m r) (u : Circle) :
    φ m o u ∈ Metric.sphere m r := by
  rw [mem_sphere_iff_norm, φ, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one]
  exact mem_sphere_iff_norm.mp ho

theorem φ_injective {m o : ℂ} (h : o ≠ m) : Function.Injective (φ m o) := fun _ _ e =>
  Circle.ext (mul_left_cancel₀ (sub_ne_zero.mpr h) (add_left_cancel e))

theorem φ_range {m o : ℂ} {r : ℝ} (hr : 0 < r) (ho : o ∈ Metric.sphere m r) (h : o ≠ m) :
    Set.range (φ m o) = Metric.sphere m r := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (φ_mem ho)) fun P hP => ?_
  have size : ‖(P - m) / (o - m)‖ = 1 := by
    rw [norm_div, mem_sphere_iff_norm.mp hP, mem_sphere_iff_norm.mp ho, div_self hr.ne']
  refine ⟨⟨(P - m) / (o - m), mem_sphere_zero_iff_norm.mpr size⟩, ?_⟩
  show m + (o - m) * ((P - m) / (o - m)) = P
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr h), add_sub_cancel]

/-- grp.zoo.circle-chord-group.proof · move: the line of `φ(u)` and `φ(v)` has `θ = -θ(k)uv`,
whether it is a chord or a tangent. -/
theorem move {m o : ℂ} {r : ℝ} (hr : 0 < r) (ho : o ∈ Metric.sphere m r) (h : o ≠ m)
    (u v : Circle) : ∃ z : ℂ, z ≠ 0 ∧
      ell (Metric.sphere m r) (φ m o u) (φ m o v) = lineAt (φ m o u) z ∧
      θ z = -θ (o - m) * (u * v) := by
  have hk : o - m ≠ 0 := sub_ne_zero.mpr h
  by_cases e : u = v
  · subst e
    refine ⟨(o - m) * (Complex.I * u),
      mul_ne_zero hk (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero u)), ?_, ?_⟩
    · rw [ell_tangent, circle_tangent hr (φ_mem ho u)]
      congr 1
      unfold φ
      ring
    · rw [θ_mul, (unit u u).2]
      ring
  · refine ⟨(o - m) * (u - v),
      mul_ne_zero hk (sub_ne_zero.mpr fun h' => e (Circle.ext h')), ?_, ?_⟩
    · rw [ell_chord _ ((φ_injective h).ne e)]
      congr 1
      unfold φ
      ring
    · rw [θ_mul, (unit u v).1 e]
      ring

/-- grp.zoo.circle-chord-group.proof · unique: the parallel condition is the equation `x = uv`. -/
theorem circle_naming {m o : ℂ} {r : ℝ} (hr : 0 < r) (ho : o ∈ Metric.sphere m r) :
    Naming (Metric.sphere m r) o Circle (φ m o) := by
  have h : o ≠ m := by
    rintro rfl
    rw [mem_sphere_iff_norm, sub_self, norm_zero] at ho
    exact hr.ne ho
  have one : φ m o 1 = o := by
    rw [φ, Circle.coe_one, mul_one, add_sub_cancel]
  refine ⟨φ_injective h, φ_range hr ho h, one, fun u v x => ?_⟩
  obtain ⟨z, hz, lz, tz⟩ := move hr ho h 1 x
  obtain ⟨w, hw, lw, tw⟩ := move hr ho h u v
  rw [one] at lz
  have hk : θ (o - m) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr h) ((map_ne_zero _).mpr (sub_ne_zero.mpr h))
  rw [lz, lw, par_iff hz hw, ← direction hz hw, tz, tw, Circle.coe_one, one_mul,
    mul_right_inj' (neg_ne_zero.mpr hk), ← Circle.coe_mul]
  exact ⟨fun e => Circle.ext e, fun e => by rw [e]⟩

/-- grp.zoo.circle-chord-group.proof: for a circle with any centre `m` and radius `r > 0` and any
point `o` on it, the chord product is everywhere defined by exactly one point, `φ` is a bijection
with `φ(uv) = φ(u) * φ(v)`, and it is an isomorphism from the unit complex numbers onto the abelian
group of the chord product, with identity `o`. -/
theorem circle_chord_group {m o : ℂ} {r : ℝ} (hr : 0 < r) (ho : o ∈ Metric.sphere m r) :
    Set.BijOn (φ m o) Set.univ (Metric.sphere m r) ∧
    (∀ u v, IsChordProduct (Metric.sphere m r) o (φ m o u) (φ m o v) (φ m o (u * v))) ∧
    IsChordGroup (Metric.sphere m r) o Circle (φ m o) := by
  have n := circle_naming hr ho
  refine ⟨⟨fun u _ => φ_mem ho u, n.injective.injOn, ?_⟩,
    fun u v => ⟨φ_mem ho _, (n.parallel u v _).mpr rfl⟩, n.group⟩
  rw [Set.SurjOn, Set.image_univ, n.range]

/-- grp.zoo.circle-chord-group.proof, the degenerate case: the product is `o` itself, so that the
line drawn through `o` is the tangent there, exactly when `uv = 1`. -/
theorem product_is_o {m o : ℂ} {r : ℝ} (hr : 0 < r) (ho : o ∈ Metric.sphere m r) (u v : Circle) :
    IsChordProduct (Metric.sphere m r) o (φ m o u) (φ m o v) o ↔ u * v = 1 := by
  have n := circle_naming hr ho
  have h := n.parallel u v 1
  rw [n.one] at h
  exact ⟨fun p => (h.mp p.2).symm, fun e => ⟨ho, h.mpr e.symm⟩⟩

/-- grp.zoo.circle-chord-group: for the unit circle and `o = 1` the map `φ` is the identity. -/
theorem unit_circle (u : Circle) : φ 0 1 u = u := by simp [φ]

/-! ### The three standard curves and their affine images -/

/-- The three kinds of conic in grp.zoo.chord-product. -/
inductive Kind
  | ellipse
  | parabola
  | hyperbola

/-- The standard equations. -/
def std : Kind → Set (ℝ × ℝ)
  | .ellipse => {P | P.1 ^ 2 + P.2 ^ 2 = 1}
  | .parabola => {P | P.2 = P.1 ^ 2}
  | .hyperbola => {P | P.1 * P.2 = 1}

/-- A conic of the kind `k`: in suitable affine coordinates it has the standard equation. The affine
bijection sends a pair of coordinates to its point. -/
def IsConic (k : Kind) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ F : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), Γ = F '' std k

theorem same_slope {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : -1 / x = -1 / y ↔ x = y := by
  rw [div_eq_div_iff hx hy]
  constructor <;> intro h <;> linarith

/-- Lines with slopes `σ` and `τ` are parallel exactly when `σ = τ`. -/
theorem slopes (A B : ℝ × ℝ) (σ τ : ℝ) :
    Par (lineAt A (1, σ)) (lineAt B (1, τ)) ↔ σ = τ := by
  rw [par_iff (fun h => one_ne_zero (congrArg Prod.fst h))
    (fun h => one_ne_zero (congrArg Prod.fst h))]
  constructor
  · rintro ⟨c, h⟩
    have h1 : 1 = c * 1 := congrArg Prod.fst h
    have h2 : σ = c * τ := congrArg Prod.snd h
    rw [mul_one] at h1
    rw [h2, ← h1, one_mul]
  · rintro rfl
    exact ⟨1, (one_smul _ _).symm⟩

/-- A line depends on its direction only up to a nonzero factor. -/
theorem lineAt_smul (A v : ℝ × ℝ) {c : ℝ} (hc : c ≠ 0) : lineAt A (c • v) = lineAt A v := by
  ext P
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t * c, by rw [smul_smul]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t * c⁻¹, by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩

/-- The point `X(s) = (s, s²)`. -/
def X (s : ℝ) : ℝ × ℝ := (s, s ^ 2)

/-- The point `Y(s) = (s, 1/s)`. -/
noncomputable def Y (s : ℝ) : ℝ × ℝ := (s, 1 / s)

theorem coordinates {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (h : HasDerivAt γ v 0) :
    HasDerivAt (fun t => (γ t).1) v.1 0 ∧ HasDerivAt (fun t => (γ t).2) v.2 0 :=
  ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h⟩

theorem walk (s c : ℝ) : HasDerivAt (fun t : ℝ => s + t * c) c 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add s

/-- The tangent to `y = x²` at `X(s)` has slope `2s`. -/
theorem parabola_tangent (s : ℝ) : tangentAt (std .parabola) (X s) = lineAt (X s) (1, 2 * s) := by
  ext P
  constructor
  · rintro ⟨γ, inside, start, velocity⟩
    obtain ⟨dx, dy⟩ := coordinates velocity
    have curve : (fun t => (γ t).2) =ᶠ[𝓝 0] fun t => (γ t).1 ^ 2 := inside
    have slope := dy.unique ((dx.pow 2).congr_of_eventuallyEq curve)
    rw [start] at slope
    refine ⟨(P - X s).1, ?_⟩
    rw [← sub_eq_iff_eq_add']
    refine Prod.ext (by simp) ?_
    rw [slope]
    simp [X]
    ring
  · rintro ⟨c, rfl⟩
    refine ⟨fun t => (s + t * c, (s + t * c) ^ 2), Eventually.of_forall fun t => rfl, ?_, ?_⟩
    · simp [X]
    · convert (walk s c).prodMk ((walk s c).pow 2) using 1
      rw [add_sub_cancel_left]
      refine Prod.ext (by simp) ?_
      simp
      ring

/-- grp.zoo.conic-chord-group.proof · parabola: the line of `X(s)` and `X(t)` has slope `s + t`,
for a chord and for a tangent. -/
theorem parabola_slope (s t : ℝ) :
    ell (std .parabola) (X s) (X t) = lineAt (X s) (1, s + t) := by
  by_cases h : s = t
  · rw [← h, ell_tangent, parabola_tangent, two_mul]
  · have d : s - t ≠ 0 := sub_ne_zero.mpr h
    have slope : (s ^ 2 - t ^ 2) / (s - t) = s + t := by field_simp; ring
    rw [ell_chord _ fun e => h (congrArg Prod.fst e), ← slope,
      ← lineAt_smul _ (1, (s ^ 2 - t ^ 2) / (s - t)) d]
    congr 1
    refine Prod.ext (by simp [X]) ?_
    simp only [X, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    field_simp

/-- The tangent to `xy = 1` at `Y(s)` has slope `-1/s²`. -/
theorem hyperbola_tangent {s : ℝ} (hs : s ≠ 0) :
    tangentAt (std .hyperbola) (Y s) = lineAt (Y s) (1, -1 / s ^ 2) := by
  ext P
  constructor
  · rintro ⟨γ, inside, start, velocity⟩
    obtain ⟨dx, dy⟩ := coordinates velocity
    have curve : (fun t => (γ t).1 * (γ t).2) =ᶠ[𝓝 0] fun _ => 1 := inside
    have zero := (dx.mul dy).unique
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq curve)
    rw [start] at zero
    refine ⟨(P - Y s).1, ?_⟩
    rw [← sub_eq_iff_eq_add']
    generalize P - Y s = v at *
    refine Prod.ext (by simp) ?_
    simp only [Y] at zero
    simp only [Prod.smul_snd, smul_eq_mul]
    field_simp at zero ⊢
    linear_combination zero
  · rintro ⟨c, rfl⟩
    have near : ∀ᶠ t : ℝ in 𝓝 0, s + t * c ≠ 0 :=
      (walk s c).continuousAt.eventually_ne (by simpa using hs)
    refine ⟨fun t => (s + t * c, (s + t * c)⁻¹), near.mono fun t ht => mul_inv_cancel₀ ht, ?_, ?_⟩
    · simp [Y]
    · convert (walk s c).prodMk ((walk s c).inv (by simpa using hs)) using 1
      rw [add_sub_cancel_left]
      refine Prod.ext (by simp) ?_
      simp
      ring

/-- grp.zoo.conic-chord-group.proof · hyperbola: the line of `Y(s)` and `Y(t)` has slope
`-1/(st)`, for a chord and for a tangent. -/
theorem hyperbola_slope {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    ell (std .hyperbola) (Y s) (Y t) = lineAt (Y s) (1, -1 / (s * t)) := by
  by_cases h : s = t
  · rw [← h, ell_tangent, hyperbola_tangent hs, sq]
  · have d : s - t ≠ 0 := sub_ne_zero.mpr h
    have slope : (1 / s - 1 / t) / (s - t) = -1 / (s * t) := by field_simp; ring
    rw [ell_chord _ fun e => h (congrArg Prod.fst e), ← slope,
      ← lineAt_smul _ (1, (1 / s - 1 / t) / (s - t)) d]
    congr 1
    refine Prod.ext (by simp [Y]) ?_
    simp only [Y, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    field_simp

/-- grp.zoo.conic-chord-group.proof · ellipse: the unit circle in `ℂ`, read in real coordinates. -/
theorem ellipse_naming {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    Naming (std .ellipse) (a, b) Circle
      (fun u => (((⟨a, b⟩ : ℂ) * u).re, ((⟨a, b⟩ : ℂ) * u).im)) := by
  let E : ℂ ≃ᵃ[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toLinearEquiv.toAffineEquiv
  have value (z : ℂ) : E z = (z.re, z.im) := rfl
  have onCircle (z : ℂ) : z ∈ Metric.sphere (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg z) zero_le_one two_ne_zero,
      one_pow, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have curve : E '' Metric.sphere (0 : ℂ) 1 = std .ellipse := by
    ext P
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (onCircle z).mp hz
    · intro hP
      exact ⟨⟨P.1, P.2⟩, (onCircle _).mpr hP, rfl⟩
  have n := (circle_naming one_pos ((onCircle ⟨a, b⟩).mpr h)).image E
  rw [curve] at n
  have map : (fun u : Circle => E (φ 0 ⟨a, b⟩ u)) =
      fun u : Circle => (((⟨a, b⟩ : ℂ) * u).re, ((⟨a, b⟩ : ℂ) * u).im) := by
    funext u
    rw [value, φ, sub_zero, zero_add]
  rw [map] at n
  exact n

theorem parabola_naming (a : ℝ) :
    Naming (std .parabola) (a, a ^ 2) (Multiplicative ℝ)
      (fun t => (a + t.toAdd, (a + t.toAdd) ^ 2)) := by
  refine ⟨fun s t h => ?_, ?_, by simp, fun s t p => ?_⟩
  · exact Multiplicative.toAdd.injective (add_left_cancel (congrArg Prod.fst h))
  · refine Set.Subset.antisymm (Set.range_subset_iff.mpr fun t => rfl) fun P hP => ?_
    refine ⟨Multiplicative.ofAdd (P.1 - a), ?_⟩
    refine Prod.ext (by simp) ?_
    simpa using (show P.2 = P.1 ^ 2 from hP).symm
  · show Par (ell _ (X a) (X (a + p.toAdd))) (ell _ (X (a + s.toAdd)) (X (a + t.toAdd))) ↔ _
    rw [parabola_slope, parabola_slope, slopes]
    constructor
    · intro h
      refine Multiplicative.toAdd.injective ?_
      rw [toAdd_mul]
      linarith
    · rintro rfl
      rw [toAdd_mul]
      ring

theorem hyperbola_naming {a : ℝ} (ha : a ≠ 0) :
    Naming (std .hyperbola) (a, 1 / a) ℝˣ (fun t => (a * t, 1 / (a * t))) := by
  refine ⟨fun s t h => ?_, ?_, by simp, fun s t p => ?_⟩
  · exact Units.ext (mul_left_cancel₀ ha (congrArg Prod.fst h))
  · refine Set.Subset.antisymm (Set.range_subset_iff.mpr fun t =>
      mul_one_div_cancel (mul_ne_zero ha t.ne_zero)) fun P hP => ?_
    have hP' : P.1 * P.2 = 1 := hP
    have h1 : P.1 ≠ 0 := left_ne_zero_of_mul_eq_one hP'
    refine ⟨Units.mk0 (P.1 / a) (div_ne_zero h1 ha), ?_⟩
    have back : a * (P.1 / a) = P.1 := mul_div_cancel₀ _ ha
    refine Prod.ext back ?_
    show 1 / (a * (P.1 / a)) = P.2
    rw [back, one_div, inv_eq_of_mul_eq_one_right hP']
  · show Par (ell _ (Y a) (Y (a * p))) (ell _ (Y (a * s)) (Y (a * t))) ↔ _
    have hs := mul_ne_zero ha s.ne_zero
    have ht := mul_ne_zero ha t.ne_zero
    have hp := mul_ne_zero ha p.ne_zero
    rw [hyperbola_slope ha hp, hyperbola_slope hs ht, slopes,
      same_slope (mul_ne_zero ha hp) (mul_ne_zero hs ht)]
    constructor
    · intro h
      refine Units.ext (mul_left_cancel₀ (mul_ne_zero ha ha) ?_)
      rw [Units.val_mul]
      linarith
    · rintro rfl
      rw [Units.val_mul]
      ring

/-- grp.zoo.conic-chord-group.proof: the three rows of the table, in arbitrary affine coordinates
`F`. Each `IsChordGroup` says that the product is defined by exactly one point, that it is the
operation of an abelian group with identity `O`, and that the stated map is an isomorphism. -/
theorem conic_chord_group (F : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) :
    (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → IsChordGroup (F '' std .ellipse) (F (a, b)) Circle
      (fun u => F (((⟨a, b⟩ : ℂ) * u).re, ((⟨a, b⟩ : ℂ) * u).im))) ∧
    (∀ a : ℝ, IsChordGroup (F '' std .parabola) (F (a, a ^ 2)) (Multiplicative ℝ)
      (fun t => F (a + t.toAdd, (a + t.toAdd) ^ 2))) ∧
    (∀ a : ℝ, a ≠ 0 → IsChordGroup (F '' std .hyperbola) (F (a, 1 / a)) ℝˣ
      (fun t => F (a * t, 1 / (a * t)))) :=
  ⟨fun _ _ h => ((ellipse_naming h).image F).group, fun a => ((parabola_naming a).image F).group,
    fun _ ha => ((hyperbola_naming ha).image F).group⟩

/-- The group in the table. -/
abbrev Model : Kind → Type
  | .ellipse => Circle
  | .parabola => Multiplicative ℝ
  | .hyperbola => ℝˣ

noncomputable instance : (k : Kind) → CommGroup (Model k)
  | .ellipse => inferInstanceAs (CommGroup Circle)
  | .parabola => inferInstanceAs (CommGroup (Multiplicative ℝ))
  | .hyperbola => inferInstanceAs (CommGroup ℝˣ)

/-- grp.zoo.conic-chord-group, parts 1 and 2 for every conic and every point `O` on it. The group is
isomorphic to the one in the table, so the kind of the conic decides it and `O` does not matter. -/
theorem every_conic {k : Kind} {Γ : Set (ℝ × ℝ)} (hΓ : IsConic k Γ) {O : ℝ × ℝ} (hO : O ∈ Γ) :
    ∃ f : Model k → ℝ × ℝ, IsChordGroup Γ O (Model k) f := by
  obtain ⟨F, rfl⟩ := hΓ
  obtain ⟨⟨a, b⟩, hQ, rfl⟩ := hO
  cases k with
  | ellipse => exact ⟨_, (conic_chord_group F).1 a b hQ⟩
  | parabola =>
    obtain rfl : b = a ^ 2 := hQ
    exact ⟨_, (conic_chord_group F).2.1 a⟩
  | hyperbola =>
    have h : a * b = 1 := hQ
    obtain rfl : b = 1 / a := by rw [one_div, inv_eq_of_mul_eq_one_right h]
    exact ⟨_, (conic_chord_group F).2.2 a (left_ne_zero_of_mul_eq_one h)⟩

/-- grp.zoo.conic-chord-group, closing remark: if `A` and `B` lie on different branches, their
product lies on the branch that does not contain `O`. The branch of a point with coordinates `Q` is
the sign of `Q.1`. -/
theorem branches (F : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) {O A B P : ℝ × ℝ} (hO : O ∈ std .hyperbola)
    (hA : A ∈ std .hyperbola) (hB : B ∈ std .hyperbola)
    (h : IsChordProduct (F '' std .hyperbola) (F O) (F A) (F B) (F P))
    (different : A.1 * B.1 < 0) : O.1 * P.1 < 0 := by
  rw [image_chordProduct] at h
  have name {Q : ℝ × ℝ} (hQ : Q ∈ std .hyperbola) : Q.1 ≠ 0 ∧ Q = Y Q.1 := by
    have e : Q.1 * Q.2 = 1 := hQ
    exact ⟨left_ne_zero_of_mul_eq_one e,
      Prod.ext rfl (by rw [Y, one_div, inv_eq_of_mul_eq_one_right e])⟩
  obtain ⟨hP, par⟩ := h
  obtain ⟨o0, oY⟩ := name hO
  obtain ⟨a0, aY⟩ := name hA
  obtain ⟨b0, bY⟩ := name hB
  obtain ⟨p0, pY⟩ := name hP
  rw [oY, pY, aY, bY, hyperbola_slope o0 p0, hyperbola_slope a0 b0, slopes,
    same_slope (mul_ne_zero o0 p0) (mul_ne_zero a0 b0)] at par
  rwa [par]

/-- grp.zoo.conic-chord-group.proof, lines that meet the curve only once: a vertical line meets the
parabola in one point and is parallel to no `ℓ(A, B)`. -/
theorem parabola_vertical (c : ℝ) :
    (∃! P, P ∈ std .parabola ∧ P ∈ lineAt (c, 0) ((0, 1) : ℝ × ℝ)) ∧
    ∀ s t, ¬ Par (lineAt (c, 0) ((0, 1) : ℝ × ℝ)) (ell (std .parabola) (X s) (X t)) := by
  constructor
  · refine ⟨X c, ⟨rfl, c ^ 2, by simp [X]⟩, ?_⟩
    rintro P ⟨hP, t, rfl⟩
    have e : ((c, 0) + t • (0, 1) : ℝ × ℝ).2 = ((c, 0) + t • (0, 1) : ℝ × ℝ).1 ^ 2 := hP
    simp at e
    simp [X, e]
  · intro s t
    rw [parabola_slope, par_iff (fun h => one_ne_zero (congrArg Prod.snd h))
      (fun h => one_ne_zero (congrArg Prod.fst h))]
    rintro ⟨r, h⟩
    have h1 : 0 = r * 1 := congrArg Prod.fst h
    have h2 : 1 = r * (s + t) := congrArg Prod.snd h
    rw [mul_one] at h1
    rw [← h1, zero_mul] at h2
    exact one_ne_zero h2

/-- The same for the vertical and the horizontal lines that meet `xy = 1`. -/
theorem hyperbola_axes {c : ℝ} (hc : c ≠ 0) :
    (∃! P, P ∈ std .hyperbola ∧ P ∈ lineAt (c, 0) ((0, 1) : ℝ × ℝ)) ∧
    (∃! P, P ∈ std .hyperbola ∧ P ∈ lineAt (0, c) ((1, 0) : ℝ × ℝ)) ∧
    ∀ s t, s ≠ 0 → t ≠ 0 →
      ¬ Par (lineAt (c, 0) ((0, 1) : ℝ × ℝ)) (ell (std .hyperbola) (Y s) (Y t)) ∧
      ¬ Par (lineAt (0, c) ((1, 0) : ℝ × ℝ)) (ell (std .hyperbola) (Y s) (Y t)) := by
  refine ⟨⟨(c, c⁻¹), ⟨mul_inv_cancel₀ hc, c⁻¹, by simp⟩, ?_⟩,
    ⟨(c⁻¹, c), ⟨inv_mul_cancel₀ hc, c⁻¹, by simp⟩, ?_⟩, fun s t hs ht => ?_⟩
  · rintro P ⟨hP, t, rfl⟩
    have e : ((c, 0) + t • (0, 1) : ℝ × ℝ).1 * ((c, 0) + t • (0, 1) : ℝ × ℝ).2 = 1 := hP
    simp at e
    simp [eq_inv_of_mul_eq_one_right e]
  · rintro P ⟨hP, t, rfl⟩
    have e : ((0, c) + t • (1, 0) : ℝ × ℝ).1 * ((0, c) + t • (1, 0) : ℝ × ℝ).2 = 1 := hP
    simp at e
    simp [eq_inv_of_mul_eq_one_left e]
  · have dir : ((1, -1 / (s * t)) : ℝ × ℝ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
    have slope : -1 / (s * t) ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero hs ht)
    rw [hyperbola_slope hs ht, par_iff (fun h => one_ne_zero (congrArg Prod.snd h)) dir,
      par_iff (fun h => one_ne_zero (congrArg Prod.fst h)) dir]
    constructor
    · rintro ⟨r, h⟩
      have h1 : 0 = r * 1 := congrArg Prod.fst h
      have h2 : 1 = r * (-1 / (s * t)) := congrArg Prod.snd h
      rw [mul_one] at h1
      rw [← h1, zero_mul] at h2
      exact one_ne_zero h2
    · rintro ⟨r, h⟩
      have h1 : 1 = r * 1 := congrArg Prod.fst h
      have h2 : 0 = r * (-1 / (s * t)) := congrArg Prod.snd h
      rw [mul_one] at h1
      rw [← h1, one_mul] at h2
      exact slope h2.symm

end Arche.Lessons.Zoo.ChordProduct
