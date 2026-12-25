import Arche.Developments.BoatInThePainting.Claim2

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.geo.infinity.frames.boat-in-the-painting`: the boat.

The space `ℝ³` is `ℝ × (ℝ × ℝ)`, with the height first. The basis `a, b, d` of `W` is `e 0, e 1, e 2`.
`IsPt P w` says that the vector `w` is not `0` and belongs to the point `P`, and `pl x y` is the point
of the vector `(1, x, y)`.
-/

namespace Arche.Developments.BoatInThePainting.Claim1

open Module
open scoped LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Infinity.AffineMaps (pmap pmap_eq_of_smul)
open Arche.Lessons.First.G1Infinity.CrossRatio (IsPt)
open Arche.Lessons.First.G1Infinity.FalseFourPoints (pl)
open Claim2 (independent isPt_pl dim_three det)
open Claim4 (isPt_pmap)

/-- The vector of the corner `A' = (0, 0)` of the photograph. -/
def a' : ℝ × (ℝ × ℝ) := (1, (0, 0))
/-- The vector of the corner `B' = (40, 10)`. -/
def b' : ℝ × (ℝ × ℝ) := (1, (40, 10))
/-- The vector of the corner `C' = (40, 40)`. -/
def c' : ℝ × (ℝ × ℝ) := (1, (40, 40))
/-- The vector of the corner `D' = (0, 60)`. -/
def d' : ℝ × (ℝ × ℝ) := (1, (0, 60))

theorem indep' : LinearIndependent ℝ ![a', b', d'] := independent (by norm_num [det])

/-- `a', b', d'` as a basis. -/
noncomputable def e' : Basis (Fin 3) ℝ (ℝ × (ℝ × ℝ)) :=
  basisOfLinearIndependentOfCardEqFinrank indep' (by simp)

theorem e'_coe : ⇑e' = ![a', b', d'] := coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- The coordinates in the basis `a', b', d'` are unique. -/
theorem coeffs {x y z x₁ y₁ z₁ : ℝ}
    (h : x • a' + y • b' + z • d' = x₁ • a' + y₁ • b' + z₁ • d') : x = x₁ ∧ y = y₁ ∧ z = z₁ := by
  simp [a', b', d', Prod.ext_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem ne_zero' : a' ≠ 0 ∧ b' ≠ 0 ∧ c' ≠ 0 ∧ d' ≠ 0 := by
  simp [a', b', c', d', Prod.ext_iff]

section
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The three images of the basis determine a linear bijection. -/
theorem existsUnique_map (e : Basis (Fin 3) ℝ W) {α β δ : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hδ : δ ≠ 0) :
    ∃! T : W ≃ₗ[ℝ] (ℝ × (ℝ × ℝ)), T (e 0) = α • a' ∧ T (e 1) = β • b' ∧ T (e 2) = δ • d' := by
  let u : Fin 3 → ℝˣ := ![Units.mk0 α hα, Units.mk0 β hβ, Units.mk0 δ hδ]
  refine ⟨e.equiv (e'.unitsSMul u) (Equiv.refl _), ⟨?_, ?_, ?_⟩, fun S hS => e.ext' fun i => ?_⟩
  · simp [Basis.unitsSMul_apply, e'_coe, u, Units.smul_def]
  · simp [Basis.unitsSMul_apply, e'_coe, u, Units.smul_def]
  · simp [Basis.unitsSMul_apply, e'_coe, u, Units.smul_def]
  · fin_cases i
    · simp [Basis.unitsSMul_apply, e'_coe, u, Units.smul_def, hS.1]
    · simp [Basis.unitsSMul_apply, e'_coe, u, Units.smul_def, hS.2.1]
    · simp [Basis.unitsSMul_apply, e'_coe, u, Units.smul_def, hS.2.2]

/-- Two triples give the same map of points if and only if they are proportional. -/
theorem same_map (e : Basis (Fin 3) ℝ W) {α β δ α₁ β₁ δ₁ : ℝ}
    {T S : W ≃ₗ[ℝ] (ℝ × (ℝ × ℝ))}
    (hT : T (e 0) = α • a' ∧ T (e 1) = β • b' ∧ T (e 2) = δ • d')
    (hS : S (e 0) = α₁ • a' ∧ S (e 1) = β₁ • b' ∧ S (e 2) = δ₁ • d') :
    pmap T = pmap S ↔ ∃ l : ℝ, l ≠ 0 ∧ α = l * α₁ ∧ β = l * β₁ ∧ δ = l * δ₁ := by
  constructor
  · intro h
    -- look at the image of the vector `a + b + d`
    have h0 : e 0 + e 1 + e 2 ≠ 0 := fun h0 => by
      have := Fintype.linearIndependent_iff.1 e.linearIndependent (fun _ => 1)
        (by simpa [Fin.sum_univ_three] using h0) 0
      exact one_ne_zero this
    have hP : IsPt (.mk ℝ _ h0) (e 0 + e 1 + e 2) := ⟨h0, rfl⟩
    obtain ⟨l, hl, h1⟩ := (isPt_pmap hP S).exists_smul (h ▸ isPt_pmap hP T)
    simp only [map_add, hT, hS, smul_add, smul_smul] at h1
    exact ⟨l, hl, coeffs h1⟩
  · rintro ⟨l, -, h1, h2, h3⟩
    have h4 : T.toLinearMap = l • S.toLinearMap := e.ext fun i => by
      fin_cases i <;> simp [hT, hS, h1, h2, h3, smul_smul]
    exact pmap_eq_of_smul T S l fun w => LinearMap.congr_fun h4 w

/-- Where the vector of a point of the painting goes. -/
theorem image (e : Basis (Fin 3) ℝ W) {T : W ≃ₗ[ℝ] (ℝ × (ℝ × ℝ))}
    (hT : T (e 0) = (1 : ℝ) • a' ∧ T (e 1) = (2 : ℝ) • b' ∧ T (e 2) = (1 : ℝ) • d') (u v : ℝ) :
    T (e 0 + u • (e 1 - e 0) + v • (e 2 - e 0)) = (1 + u, (80 * u, 20 * u + 60 * v)) := by
  simp only [map_add, map_smul, map_sub, hT]
  ext <;> simp [a', b', d'] <;> ring

/-- Where the point goes, if the height of the image is not `0`. -/
theorem image_point (e : Basis (Fin 3) ℝ W) {T : W ≃ₗ[ℝ] (ℝ × (ℝ × ℝ))}
    (hT : T (e 0) = (1 : ℝ) • a' ∧ T (e 1) = (2 : ℝ) • b' ∧ T (e 2) = (1 : ℝ) • d') {u v : ℝ}
    {P : ℙ ℝ W} (hP : IsPt P (e 0 + u • (e 1 - e 0) + v • (e 2 - e 0))) (hu : 1 + u ≠ 0) :
    pmap T P = pl (80 * u / (1 + u)) ((20 * u + 60 * v) / (1 + u)) := by
  have h := isPt_pmap hP T
  rw [image e hT] at h
  have h1 := h.smul (inv_ne_zero hu)
  refine h1.eq ?_
  convert isPt_pl (80 * u / (1 + u)) ((20 * u + 60 * v) / (1 + u)) using 1
  ext <;> simp <;> field_simp

end

/-- The claim `m1`. -/
theorem certificate (W : Type*) [AddCommGroup W] [Module ℝ W] (e : Basis (Fin 3) ℝ W)
    (a b c d : W) (ha : a = e 0) (hb : b = e 1) (hd : d = e 2) (hc : c = b + d - a) :
    -- `a', b', d'` are a basis, and `2 c' = -a' + 2 b' + d'` is the only way to write `2 c'` with them
    ((∃ E : Basis (Fin 3) ℝ (ℝ × (ℝ × ℝ)), ⇑E = ![a', b', d']) ∧
      (2 : ℝ) • c' = -a' + (2 : ℝ) • b' + d' ∧
      ∀ x y z : ℝ, (2 : ℝ) • c' = x • a' + y • b' + z • d' → x = -1 ∧ y = 2 ∧ z = 1) ∧
    -- for all numbers different from `0` there is a linear bijection, and only one
    (∀ α β δ : ℝ, α ≠ 0 → β ≠ 0 → δ ≠ 0 →
      ∃! T : W ≃ₗ[ℝ] (ℝ × (ℝ × ℝ)), T a = α • a' ∧ T b = β • b' ∧ T d = δ • d') ∧
    -- two triples give the same map of points if and only if they are proportional
    (∀ α β δ α₁ β₁ δ₁ : ℝ, α ≠ 0 → β ≠ 0 → δ ≠ 0 → α₁ ≠ 0 → β₁ ≠ 0 → δ₁ ≠ 0 →
      ∀ T S : W ≃ₗ[ℝ] (ℝ × (ℝ × ℝ)), (T a = α • a' ∧ T b = β • b' ∧ T d = δ • d') →
        (S a = α₁ • a' ∧ S b = β₁ • b' ∧ S d = δ₁ • d') →
        (pmap T = pmap S ↔ ∃ l : ℝ, l ≠ 0 ∧ α = l * α₁ ∧ β = l * β₁ ∧ δ = l * δ₁)) ∧
    -- `T(c) = -α a' + β b' + δ d'`, and `T` sends the point of `c` to the point of `c'` if and only if
    -- the triple is a multiple of `(1, 2, 1)`
    (∀ α β δ : ℝ, α ≠ 0 → β ≠ 0 → δ ≠ 0 → ∀ T : W ≃ₗ[ℝ] (ℝ × (ℝ × ℝ)),
      T a = α • a' ∧ T b = β • b' ∧ T d = δ • d' →
        T c = -α • a' + β • b' + δ • d' ∧
        ∀ C : ℙ ℝ W, IsPt C c →
          (pmap T C = pl 40 40 ↔ ∃ l : ℝ, α = l * 1 ∧ β = l * 2 ∧ δ = l * 1)) ∧
    -- now let `T` be the map of the triple `(1, 2, 1)`
    (∀ T : W ≃ₗ[ℝ] (ℝ × (ℝ × ℝ)), T a = a' ∧ T b = (2 : ℝ) • b' ∧ T d = d' → ∀ u v : ℝ,
      T (a + u • (b - a) + v • (d - a)) = (1 - u - v) • a' + (2 * u) • b' + v • d' ∧
      T (a + u • (b - a) + v • (d - a)) = (1 + u, (80 * u, 20 * u + 60 * v)) ∧
      -- the vector belongs to a point `P`, and this is the image of `P`
      ∃ P : ℙ ℝ W, IsPt P (a + u • (b - a) + v • (d - a)) ∧
        (1 + u ≠ 0 → pmap T P = pl (80 * u / (1 + u)) ((20 * u + 60 * v) / (1 + u))) ∧
        -- the boat
        (pmap T P = pl 20 20 ↔ u = 1 / 3 ∧ v = 1 / 3) ∧
        -- the middle of the painting
        (u = 1 / 2 ∧ v = 1 / 2 → pmap T P = pl (80 / 3) (80 / 3))) ∧
    -- `u = v = 1/2` is the middle of both diagonals of the painting, and `(80/3, 80/3)` is the only
    -- common point of the lines `A'C'` and `B'D'`
    (a + (1 / 2 : ℝ) • (b - a) + (1 / 2 : ℝ) • (d - a) = (1 / 2 : ℝ) • (a + c) ∧
      a + (1 / 2 : ℝ) • (b - a) + (1 / 2 : ℝ) • (d - a) = (1 / 2 : ℝ) • (b + d)) ∧
    ∀ q : ℝ × ℝ, (∃ s : ℝ, q = s • (40, 40)) ∧
      (∃ t : ℝ, q = (40, 10) + t • ((0, 60) - (40, 10))) ↔ q = (80 / 3, 80 / 3) := by
  subst ha hb hd hc
  have h2 : (2 : ℝ) • c' = -a' + (2 : ℝ) • b' + d' := by
    (ext <;> simp [a', b', c', d']); norm_num
  refine ⟨⟨⟨e', e'_coe⟩, h2, fun x y z h => ?_⟩, fun α β δ => existsUnique_map e,
    fun α β δ α₁ β₁ δ₁ _ _ _ _ _ _ T S => same_map e, fun α β δ hα hβ hδ T hT => ?_,
    fun T hT u v => ?_, ⟨by module, by module⟩, fun q => ⟨?_, ?_⟩⟩
  · refine coeffs (h.symm.trans ?_)
    rw [h2]; module
  · have hTc : T (e 1 + e 2 - e 0) = -α • a' + β • b' + δ • d' := by
      rw [map_sub, map_add, hT.1, hT.2.1, hT.2.2]; module
    refine ⟨hTc, fun C hC => ?_⟩
    have h := isPt_pmap hC T
    rw [hTc] at h
    constructor
    · intro h1
      rw [h1] at h
      obtain ⟨m, -, hm⟩ := (isPt_pl 40 40).exists_smul h
      have h3 : -α • a' + β • b' + δ • d' =
          (-(m / 2)) • a' + (m / 2 * 2) • b' + (m / 2 * 1) • d' := by
        rw [hm]; (ext <;> simp [a', b', d']); ring
      obtain ⟨k1, k2, k3⟩ := coeffs h3
      exact ⟨m / 2, by linarith, k2, k3⟩
    · rintro ⟨l, h1, h3, h4⟩
      refine IsPt.eq (w := (2 * l) • c') ?_ ?_
      · convert h using 1
        rw [h1, h3, h4, mul_comm, mul_smul, h2]; module
      · refine (isPt_pl 40 40).smul ?_
        rintro h0
        exact hα (by linarith)
  · have hT' : T (e 0) = (1 : ℝ) • a' ∧ T (e 1) = (2 : ℝ) • b' ∧ T (e 2) = (1 : ℝ) • d' := by
      simpa using hT
    have h := image e hT' u v
    have h0 : e 0 + u • (e 1 - e 0) + v • (e 2 - e 0) ≠ 0 := fun h0 => by
      rw [h0, map_zero] at h
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
      linarith [h.1, h.2.1]
    have hP : IsPt (.mk ℝ _ h0) (e 0 + u • (e 1 - e 0) + v • (e 2 - e 0)) := ⟨h0, rfl⟩
    refine ⟨?_, h, _, hP, image_point e hT' hP, ⟨fun h1 => ?_, ?_⟩, ?_⟩
    · rw [h]; ext <;> simp [a', b', d'] <;> ring
    · have h2 := isPt_pmap hP T
      rw [h, h1] at h2
      obtain ⟨m, -, hm⟩ := (isPt_pl 20 20).exists_smul h2
      simp [Prod.ext_iff] at hm
      obtain ⟨k1, k2, k3⟩ := hm
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      rw [image_point e hT' hP (by norm_num)]; norm_num
    · rintro ⟨rfl, rfl⟩
      rw [image_point e hT' hP (by norm_num)]; norm_num
  · rintro ⟨⟨s, rfl⟩, t, h⟩
    simp [Prod.ext_iff] at h
    ext <;> simp <;> linarith
  · rintro rfl
    exact ⟨⟨2 / 3, by ext <;> norm_num⟩, 1 / 3, by ext <;> norm_num⟩

end Arche.Developments.BoatInThePainting.Claim1
