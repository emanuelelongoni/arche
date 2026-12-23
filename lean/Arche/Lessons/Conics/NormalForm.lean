import Mathlib
import Arche.Lessons.ProjectivePlanes.Pascal

/-!
# One equation for all conics with a smooth point

Points of the plane are nonzero vectors of `Pt K = Fin 3 → K` up to a factor. `Apart a b` says that `a` is
not a multiple of `b`, and `join a b x` says that `x` is on the line through `a` and `b`. These definitions
are those of the certificate of Pascal's theorem. The form `F.polarBilin p` has the partial derivatives of
`F` at `p` as its coefficients.
-/

namespace Arche.Lessons.Conics.NormalForm
open Matrix
open scoped LinearAlgebra.Projectivization
open Arche.Lessons.ProjectivePlanes.Pascal (Pt join Apart)

variable {K : Type*} [Field K]

/-! ### Lines through two points -/

lemma cross_ne {a b : Pt K} (nb : b ≠ 0) (h : Apart a b) : crossProduct a b ≠ 0 := by
  rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_symm_iff,
    LinearIndependent.pair_iff' nb]
  exact fun k e => h k e.symm

lemma apart_of_cross {a b : Pt K} (h : crossProduct a b ≠ 0) : Apart a b := by
  rintro k rfl
  exact h (by simp)

/-- The product of two coefficient vectors gives the line through two points. -/
lemma join_iff {a b : Pt K} (h : crossProduct a b ≠ 0) (x : Pt K) :
    join a b x ↔ crossProduct a b ⬝ᵥ x = 0 := by
  constructor
  · rintro ⟨i, j, rfl⟩
    simp [cross_apply, dotProduct, Fin.sum_univ_succ]
    ring
  · intro e
    have det : (Matrix.of ![x, a, b]).det = 0 := by
      rw [← e, det_fin_three]
      simp [cross_apply, dotProduct, Fin.sum_univ_succ]
      ring
    obtain ⟨c, nc, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr det
    have rel : c 0 • x + c 1 • a + c 2 • b = 0 := by
      ext i
      have := congrFun hc i
      simpa [vecMul, dotProduct, Fin.sum_univ_succ, add_assoc] using this
    have n0 : c 0 ≠ 0 := by
      intro z
      rw [z, zero_smul, zero_add] at rel
      have ind := LinearIndependent.pair_iff.mp
        (crossProduct_ne_zero_iff_linearIndependent.mp h) _ _ rel
      exact nc (by ext i; fin_cases i <;> simp [z, ind.1, ind.2])
    refine ⟨-(c 1 / c 0), -(c 2 / c 0), ?_⟩
    ext i
    have := congrFun rel i
    simp at this ⊢
    field_simp
    linear_combination this

/-! ### Step 1: the change of coordinates -/

/-- The equation `y² - xz`. -/
def C (v : Pt K) : K := v 1 ^ 2 - v 0 * v 2

/-- Step 1. The lemma `coordinates` puts `p` at a vertex of the frame and makes the linear part of `F` at `p`
a coordinate. Its coordinates come in the order `z, y, x`. -/
lemma step_one (F : QuadraticForm K (Pt K)) (p : Pt K) (np : p ≠ 0) (hp : F p = 0)
    (smooth : F.polarBilin p ≠ 0)
    (irr : ¬ ∃ l m : Pt K →ₗ[K] K, ∀ x, F x = l x * m x) :
    ∃ (E : Pt K ≃ₗ[K] Pt K) (c : K), c ≠ 0 ∧ ∀ x, F x = c * C (E x) := by
  obtain ⟨B, g, β, c, -, eq⟩ :=
    Arche.Lessons.ProjectivePlanes.Pascal.coordinates F p np hp smooth
  -- If the coefficient of `y²` is zero, then `z` divides the form.
  have nc : c ≠ 0 := by
    rintro rfl
    let l (i : Fin 3) : Pt K →ₗ[K] K := (LinearMap.proj i).comp B.symm.toLinearMap
    refine irr ⟨l 0, l 2 + g • l 0 + β • l 1, fun w => ?_⟩
    obtain ⟨x, rfl⟩ := B.surjective w
    simp [eq, l, Arche.Lessons.ProjectivePlanes.Pascal.q]
    ring
  -- The new coordinate `x' = -(x + βy + γz)/λ`.
  let G : Pt K ≃ₗ[K] Pt K :=
    { toFun := fun w => ![-(w 2 + β * w 1 + g * w 0) / c, w 1, w 0]
      invFun := fun v => ![v 2, v 1, -c * v 0 - β * v 1 - g * v 2]
      map_add' := by intros; ext i; fin_cases i <;> simp; ring
      map_smul' := by intros; ext i; fin_cases i <;> simp; ring
      left_inv := by intro w; ext i; fin_cases i <;> simp; field_simp; ring
      right_inv := by intro v; ext i; fin_cases i <;> simp; field_simp; ring }
  refine ⟨B.symm.trans G, c, nc, fun w => ?_⟩
  obtain ⟨x, rfl⟩ := B.surjective w
  simp [eq, G, C, Arche.Lessons.ProjectivePlanes.Pascal.q]
  field_simp
  ring

/-! ### Step 2: the parametrisation -/

/-- The point `(s² : st : t²)`. -/
def par (u : Fin 2 → K) : Pt K := ![u 0 ^ 2, u 0 * u 1, u 1 ^ 2]

/-- Two parameters are equal as points of the projective line exactly when this is zero. -/
def d (u v : Fin 2 → K) : K := u 0 * v 1 - u 1 * v 0

lemma d_eq_zero {u v : Fin 2 → K} (nv : v ≠ 0) : d u v = 0 ↔ ∃ k : K, k • v = u := by
  constructor
  · intro h
    unfold d at h
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => nv (by ext i; fin_cases i <;> simp [h0, h1])
      have : u 0 = 0 := by simpa [h0, h1] using h
      exact ⟨u 1 / v 1, by ext i; fin_cases i <;> simp [h0, h1, this]⟩
    · refine ⟨u 0 / v 0, ?_⟩
      ext i; fin_cases i
      · simp [h0]
      · simp; field_simp; linear_combination h
  · rintro ⟨k, rfl⟩
    simp [d]; ring

lemma par_ne {u : Fin 2 → K} (h : u ≠ 0) : par u ≠ 0 := by
  intro e
  apply h
  have h0 := congrFun e 0
  have h2 := congrFun e 2
  simp [par] at h0 h2
  ext i; fin_cases i <;> simp [h0, h2]

lemma C_par (u : Fin 2 → K) : C (par u) = 0 := by simp [C, par]; ring

lemma par_smul (k : K) (u : Fin 2 → K) : par (k • u) = k ^ 2 • par u := by
  ext i; fin_cases i <;> simp [par] <;> ring

/-- Every solution of `y² = xz` comes from a parameter: the case `z ≠ 0`, then the case `z = 0`. -/
lemma par_onto {v : Pt K} (nv : v ≠ 0) (h : C v = 0) :
    ∃ u : Fin 2 → K, u ≠ 0 ∧ ∃ k : K, k ≠ 0 ∧ v = k • par u := by
  unfold C at h
  by_cases hz : v 2 = 0
  · have hy : v 1 = 0 := by simpa [hz] using h
    have hx : v 0 ≠ 0 := fun hx => nv (by ext i; fin_cases i <;> simp [hx, hy, hz])
    exact ⟨![1, 0], fun e => one_ne_zero (congrFun e 0), v 0, hx,
      by ext i; fin_cases i <;> simp [par, hy, hz]⟩
  · refine ⟨![v 1 / v 2, 1], fun e => one_ne_zero (congrFun e 1), v 2, hz, ?_⟩
    ext i; fin_cases i <;> simp [par] <;> field_simp
    linear_combination -h

/-- Only one parameter gives a point. -/
lemma par_inj {u v : Fin 2 → K} {k : K} (h : par u = k • par v) : d u v = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [par] at h0 h1 h2
  have : d u v ^ 2 = 0 := by
    unfold d
    linear_combination v 1 ^ 2 * h0 - 2 * v 0 * v 1 * h1 + v 0 ^ 2 * h2
  exact pow_eq_zero_iff two_ne_zero |>.mp this

/-- The map `(s : t) ↦ (s² : st : t²)` of projective spaces. -/
def param : ℙ K (Fin 2 → K) → ℙ K (Pt K) :=
  Projectivization.lift (fun u => .mk K (par u.1) (par_ne u.2)) (by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ k (rfl : u = k • v)
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨k ^ 2, (par_smul k v).symm⟩)

/-- Step 2. -/
lemma step_two : Set.BijOn (param (K := K)) Set.univ {P | C P.rep = 0} := by
  have C_smul (k : K) (v : Pt K) : C (k • v) = k ^ 2 * C v := by simp [C]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro U _
    induction U using Projectivization.ind with | h u hu =>
    obtain ⟨k, hk⟩ := Projectivization.exists_smul_eq_mk_rep K (par u) (par_ne hu)
    change C (Projectivization.mk K (par u) (par_ne hu)).rep = 0
    rw [← hk, Units.smul_def, C_smul, C_par, mul_zero]
  · intro U _ V _ e
    induction U using Projectivization.ind with | h u hu =>
    induction V using Projectivization.ind with | h v hv =>
    obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff' K _ _ (par_ne hu) (par_ne hv)).mp e
    exact (Projectivization.mk_eq_mk_iff' K _ _ hu hv).mpr ((d_eq_zero hv).mp (par_inj hk.symm))
  · intro P hP
    obtain ⟨u, hu, k, nk, e⟩ := par_onto P.rep_ne_zero hP
    refine ⟨.mk K u hu, trivial, ?_⟩
    rw [← P.mk_rep]
    refine (Projectivization.mk_eq_mk_iff' K _ _ (par_ne hu) P.rep_ne_zero).mpr ⟨k⁻¹, ?_⟩
    rw [e, inv_smul_smul₀ nk]

/-! ### Step 3: the lines -/

/-- The coefficients `(tt', -(st' + s't), ss')`. -/
def chord (u v : Fin 2 → K) : Pt K := ![u 1 * v 1, -(u 0 * v 1 + v 0 * u 1), u 0 * v 0]

/-- The value of the linear form at a point of the conic is a product. -/
lemma chord_par (u v w : Fin 2 → K) : chord u v ⬝ᵥ par w = d u w * d v w := by
  simp [chord, par, d, dotProduct, Fin.sum_univ_succ]; ring

lemma cross_par (u v : Fin 2 → K) : crossProduct (par u) (par v) = d u v • chord u v := by
  ext i; fin_cases i <;> simp [par, chord, d, cross_apply] <;> ring

/-- The projective line has a third point. -/
lemma third {u v : Fin 2 → K} (hu : u ≠ 0) (hv : v ≠ 0) : ∃ w, d u w ≠ 0 ∧ d v w ≠ 0 := by
  by_cases h : d u v = 0
  · obtain ⟨k, rfl⟩ := (d_eq_zero hv).mp h
    have nk : k ≠ 0 := by rintro rfl; simp at hu
    have : ∃ w, d v w ≠ 0 := by
      by_contra! H
      have a := H ![0, 1]
      have b := H ![1, 0]
      simp [d] at a b
      exact hv (by ext i; fin_cases i <;> simp [a, b])
    obtain ⟨w, hw⟩ := this
    refine ⟨w, ?_, hw⟩
    have : d (k • v) w = k * d v w := by simp [d]; ring
    rw [this]; exact mul_ne_zero nk hw
  · refine ⟨u + v, ?_, ?_⟩
    · have : d u (u + v) = d u v := by simp [d]; ring
      rwa [this]
    · have : d v (u + v) = -d u v := by simp [d]; ring
      rwa [this, neg_ne_zero]

lemma chord_ne {u v : Fin 2 → K} (hu : u ≠ 0) (hv : v ≠ 0) : chord u v ≠ 0 := by
  obtain ⟨w, a, b⟩ := third hu hv
  intro z
  have := chord_par u v w
  rw [z, zero_dotProduct] at this
  exact mul_ne_zero a b this.symm

lemma ne_zero_of_d {u v : Fin 2 → K} (h : d u v ≠ 0) : u ≠ 0 ∧ v ≠ 0 :=
  ⟨by rintro rfl; simp [d] at h, by rintro rfl; simp [d] at h⟩

/-- Step 3. The equation of the line through two points of the conic, -/
lemma step_three {u v : Fin 2 → K} (h : d u v ≠ 0) (x : Pt K) :
    join (par u) (par v) x ↔ chord u v ⬝ᵥ x = 0 := by
  have n := chord_ne (ne_zero_of_d h).1 (ne_zero_of_d h).2
  rw [join_iff (by rw [cross_par]; exact smul_ne_zero h n), cross_par, smul_dotProduct,
    smul_eq_mul, mul_eq_zero, or_iff_right h]

/-- and it contains no third point. -/
lemma step_three' {a b c : Pt K} (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (ha : C a = 0) (hb : C b = 0) (hc : C c = 0)
    (ab : Apart a b) (ac : Apart a c) (bc : Apart b c) : ¬ join a b c := by
  obtain ⟨u, hu, i, ni, rfl⟩ := par_onto na ha
  obtain ⟨v, hv, j, nj, rfl⟩ := par_onto nb hb
  obtain ⟨w, hw, k, nk, rfl⟩ := par_onto nc hc
  have apart {u v : Fin 2 → K} {i j : K} (hv : v ≠ 0) (nj : j ≠ 0)
      (h : Apart (i • par u) (j • par v)) : d u v ≠ 0 := by
    intro z
    obtain ⟨r, rfl⟩ := (d_eq_zero hv).mp z
    apply h (i * r ^ 2 / j)
    rw [par_smul, smul_smul, smul_smul, div_mul_cancel₀ _ nj]
  rintro ⟨r, s, e⟩
  have on : join (par u) (par v) (k • par w) := ⟨r * i, s * j, by rw [e, smul_smul, smul_smul]⟩
  rw [step_three (apart hv nj ab), dotProduct_smul, chord_par] at on
  exact mul_ne_zero nk (mul_ne_zero (apart hw nk ac) (apart hw nk bc)) on

/-- geo.conics.normal-form.proof. Part (a) is the first clause, for one change of coordinates `E`. The next
two are (b) and (c) in these coordinates. The last one is about the points with `F = 0` themselves. -/
theorem normal_form (F : QuadraticForm K (Pt K)) (p : Pt K) (np : p ≠ 0) (hp : F p = 0)
    (smooth : F.polarBilin p ≠ 0)
    (irr : ¬ ∃ l m : Pt K →ₗ[K] K, ∀ x, F x = l x * m x) :
    (∃ (E : Pt K ≃ₗ[K] Pt K) (c : K), c ≠ 0 ∧ ∀ x, F x = c * ((E x) 1 ^ 2 - (E x) 0 * (E x) 2)) ∧
    ((∀ (u : Fin 2 → K) (hu : u ≠ 0), ∃ h : ![u 0 ^ 2, u 0 * u 1, u 1 ^ 2] ≠ 0,
        param (.mk K u hu) = .mk K ![u 0 ^ 2, u 0 * u 1, u 1 ^ 2] h) ∧
      Set.BijOn (param (K := K)) Set.univ {P | P.rep 1 ^ 2 - P.rep 0 * P.rep 2 = 0}) ∧
    (∀ s t s' t' : K, s * t' - t * s' ≠ 0 →
      (![t * t', -(s * t' + s' * t), s * s'] : Pt K) ≠ 0 ∧
      ∀ x : Pt K, join ![s ^ 2, s * t, t ^ 2] ![s' ^ 2, s' * t', t' ^ 2] x ↔
        t * t' * x 0 - (s * t' + s' * t) * x 1 + s * s' * x 2 = 0) ∧
    (∀ a b c : Pt K, a ≠ 0 → b ≠ 0 → c ≠ 0 → F a = 0 → F b = 0 → F c = 0 →
      Apart a b → Apart a c → Apart b c → ¬ join a b c) := by
  obtain ⟨E, k, nk, eq⟩ := step_one F p np hp smooth irr
  refine ⟨⟨E, k, nk, eq⟩, ⟨fun u hu => ⟨par_ne hu, rfl⟩, step_two⟩, ?_, ?_⟩
  · intro s t s' t' h
    have h' : d ![s, t] ![s', t'] ≠ 0 := by simpa [d] using h
    refine ⟨by simpa [chord] using chord_ne (ne_zero_of_d h').1 (ne_zero_of_d h').2, fun x => ?_⟩
    have := step_three h' x
    simp only [par, chord, dotProduct, Fin.sum_univ_succ] at this
    simp at this
    rw [this]
    constructor <;> intro e <;> linear_combination e
  · intro a b c na nb nc ha hb hc ab ac bc
    have zero {x : Pt K} (h : F x = 0) : C (E x) = 0 := by
      rw [eq] at h; exact (mul_eq_zero.mp h).resolve_left nk
    have apart {x y : Pt K} (h : Apart x y) : Apart (E x) (E y) := by
      intro r e
      exact h r (E.injective (by rw [e, map_smul]))
    have := step_three' (by simpa using na) (by simpa using nb) (by simpa using nc)
      (zero ha) (zero hb) (zero hc) (apart ab) (apart ac) (apart bc)
    rintro ⟨r, s, rfl⟩
    exact this ⟨r, s, by simp⟩

end Arche.Lessons.Conics.NormalForm
