import Arche.Lessons.ClassicalVarieties.Quadric

/-!
# The chords of the twisted cubic

A quadratic form `f = f₀s² + f₁st + f₂t²` is the triple of its coefficients, and `ell f` is the
line of the points `p` with `f₀p₀ + f₁p₁ + f₂p₂ = 0` and `f₀p₁ + f₁p₂ + f₂p₃ = 0`.
-/

namespace Arche.Lessons.ClassicalVarieties.Secant

open Module Shared Quadric

variable {K : Type*} [Field K]

/-- `ν(s,t) = (s³, s²t, st², t³)`. -/
def nu (w : Fin 2 → K) : Fin 4 → K := ![w 0 ^ 3, w 0 ^ 2 * w 1, w 0 * w 1 ^ 2, w 1 ^ 3]

/-- `∂ₛν`. -/
def nuS (w : Fin 2 → K) : Fin 4 → K := ![3 * w 0 ^ 2, 2 * w 0 * w 1, w 1 ^ 2, 0]

/-- `∂ₜν`. -/
def nuT (w : Fin 2 → K) : Fin 4 → K := ![0, w 0 ^ 2, 2 * w 0 * w 1, 3 * w 1 ^ 2]

open MvPolynomial in
/-- `nuS` and `nuT` are the values of the partial derivatives of the components of `ν`. -/
lemma partials (w : Fin 2 → K) (i : Fin 4) :
    let N : Fin 4 → MvPolynomial (Fin 2) K :=
      ![X 0 ^ 3, X 0 ^ 2 * X 1, X 0 * X 1 ^ 2, X 1 ^ 3]
    eval w (N i) = nu w i ∧ eval w (pderiv 0 (N i)) = nuS w i ∧
      eval w (pderiv 1 (N i)) = nuT w i := by
  fin_cases i <;> simp [nu, nuS, nuT, pderiv_X, Derivation.leibniz_pow] <;> ring_nf

/-- `p` represents a point of the twisted cubic. -/
def OnCurve (p : Fin 4 → K) : Prop := ∃ (w : Fin 2 → K) (c : K), w ≠ 0 ∧ c ≠ 0 ∧ p = c • nu w

/-- `p` and `p'` represent the same point of projective space. -/
def SamePoint (p p' : Fin 4 → K) : Prop := Submodule.span K {p} = Submodule.span K {p'}

/-- The tangent at `ν(w)`. -/
def tangentAt (w : Fin 2 → K) : Submodule K (Fin 4 → K) := Submodule.span K {nuS w, nuT w}

/-- `L` is a line through two different points of the curve. -/
def Joins (L : Submodule K (Fin 4 → K)) : Prop := IsLine L ∧
  ∃ x y, OnCurve x ∧ OnCurve y ∧ ¬ SamePoint x y ∧ x ∈ L ∧ y ∈ L

/-- `L` is a tangent. -/
def IsTangent (L : Submodule K (Fin 4 → K)) : Prop := ∃ w, w ≠ 0 ∧ L = tangentAt w

/-- A chord. -/
def Chord (L : Submodule K (Fin 4 → K)) : Prop := Joins L ∨ IsTangent L

/-! ### Step 1: the line of a quadratic form -/

/-- The two linear equations for `p`. -/
def equations (f : Fin 3 → K) : (Fin 4 → K) →ₗ[K] (Fin 2 → K) where
  toFun p := ![f 0 * p 0 + f 1 * p 1 + f 2 * p 2, f 0 * p 1 + f 1 * p 2 + f 2 * p 3]
  map_add' p q := by ext j; fin_cases j <;> simp <;> ring
  map_smul' c p := by ext j; fin_cases j <;> simp <;> ring

/-- The line `ℓ_f`. -/
def ell (f : Fin 3 → K) : Submodule K (Fin 4 → K) := LinearMap.ker (equations f)

lemma mem_ell {f : Fin 3 → K} {p : Fin 4 → K} : p ∈ ell f ↔
    f 0 * p 0 + f 1 * p 1 + f 2 * p 2 = 0 ∧ f 0 * p 1 + f 1 * p 2 + f 2 * p 3 = 0 := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨a, b⟩
    change equations f p = 0
    ext j; fin_cases j
    exacts [a, b]

lemma ell_isLine {f : Fin 3 → K} (h : f ≠ 0) : IsLine (ell f) := by
  -- the two rows are independent, so the two equations can have any right sides
  have onto : Function.Surjective (equations f) := by
    intro y
    by_cases h0 : f 0 = 0
    · by_cases h1 : f 1 = 0
      · have h2 : f 2 ≠ 0 := fun h2 => h (by ext i; fin_cases i <;> assumption)
        refine ⟨![0, 0, y 0 / f 2, y 1 / f 2], ?_⟩
        ext j; fin_cases j <;> simp [equations, h0, h1] <;> field_simp
      · refine ⟨![0, (y 0 - f 2 * (y 1 / f 1)) / f 1, y 1 / f 1, 0], ?_⟩
        ext j; fin_cases j <;> simp [equations, h0] <;> field_simp; ring
    · refine ⟨![(y 0 - f 1 * (y 1 / f 0)) / f 0, y 1 / f 0, 0, 0], ?_⟩
      ext j; fin_cases j <;> simp [equations] <;> field_simp; ring
  have r := (equations f).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at r
  simp only [finrank_fin_fun] at r
  change finrank K (LinearMap.ker (equations f)) = 2
  omega

/-- The value `f(s,t)`. -/
def val (f : Fin 3 → K) (w : Fin 2 → K) : K := f 0 * w 0 ^ 2 + f 1 * w 0 * w 1 + f 2 * w 1 ^ 2

/-- For `p = ν(s,t)` the two equations are `s f(s,t) = 0` and `t f(s,t) = 0`. -/
lemma nu_mem_ell {f : Fin 3 → K} {w : Fin 2 → K} (hw : w ≠ 0) : nu w ∈ ell f ↔ val f w = 0 := by
  have e : nu w ∈ ell f ↔ w 0 * val f w = 0 ∧ w 1 * val f w = 0 := by
    rw [mem_ell]
    refine and_congr ?_ ?_ <;> simp only [nu, val, Matrix.cons_val] <;> ring_nf
  rw [e]
  constructor
  · rintro ⟨a, b⟩
    rcases nonzero hw with z | z
    exacts [(mul_eq_zero.mp a).resolve_left z, (mul_eq_zero.mp b).resolve_left z]
  · intro h; simp [h]

/-! ### Step 2: the lines of the forms are the chords -/

/-- The product of the linear forms with the zeros `u` and `u'`. -/
def prod (u u' : Fin 2 → K) : Fin 3 → K :=
  ![u 1 * u' 1, -(u 1 * u' 0 + u 0 * u' 1), u 0 * u' 0]

lemma val_prod (c : K) (u u' w : Fin 2 → K) : val (c • prod u u') w =
    c * ((u 1 * w 0 - u 0 * w 1) * (u' 1 * w 0 - u' 0 * w 1)) := by
  simp [val, prod]; ring

lemma prod_comm (u u' : Fin 2 → K) : prod u u' = prod u' u := by
  ext i; fin_cases i <;> simp [prod] <;> ring

lemma prod_smul (a b : K) (u u' : Fin 2 → K) : prod (a • u) (b • u') = (a * b) • prod u u' := by
  ext i; fin_cases i <;> simp [prod] <;> ring

lemma prod_ne_zero {u u' : Fin 2 → K} (h : u ≠ 0) (h' : u' ≠ 0) : prod u u' ≠ 0 := by
  intro z
  have z0 : u 1 * u' 1 = 0 := congrFun z 0
  have z1 : -(u 1 * u' 0 + u 0 * u' 1) = 0 := congrFun z 1
  have z2 : u 0 * u' 0 = 0 := congrFun z 2
  rcases nonzero h with a | a <;> rcases nonzero h' with b | b <;> simp_all

/-- `w` is a zero of the product only if it is proportional to `u` or to `u'`. -/
lemma zeros {c : K} (hc : c ≠ 0) {u u' w : Fin 2 → K} (h : u ≠ 0) (h' : u' ≠ 0) (hw : w ≠ 0) :
    val (c • prod u u') w = 0 ↔
      (∃ a : K, a ≠ 0 ∧ w = a • u) ∨ ∃ a : K, a ≠ 0 ∧ w = a • u' := by
  rw [val_prod]
  constructor
  · intro z
    rcases mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hc) with z | z
    · exact .inl (proportional h hw (by linear_combination -z))
    · exact .inr (proportional h' hw (by linear_combination -z))
  · rintro (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) <;> simp <;> ring_nf <;> simp

/-- As `K` is algebraically closed, each `f` is a product of two linear forms. -/
theorem factor [IsAlgClosed K] [CharZero K] {f : Fin 3 → K} (h : f ≠ 0) :
    ∃ (c : K) (u u' : Fin 2 → K), c ≠ 0 ∧ u ≠ 0 ∧ u' ≠ 0 ∧ f = c • prod u u' := by
  have two : (2 : K) ≠ 0 := two_ne_zero
  by_cases h0 : f 0 = 0
  · refine ⟨1, ![1, 0], ![f 2, -f 1], one_ne_zero, one_ne, ?_, ?_⟩
    · intro z
      have z2 : f 2 = 0 := congrFun z 0
      have z1 : f 1 = 0 := by simpa using congrFun z 1
      exact h (by ext i; fin_cases i <;> assumption)
    · ext i; fin_cases i <;> simp [prod, h0]
  · obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (f 1 ^ 2 - 4 * f 0 * f 2) (n := 2) (by norm_num)
    refine ⟨f 0, ![(-f 1 + d) / (2 * f 0), 1], ![(-f 1 - d) / (2 * f 0), 1], h0,
      fun z => one_ne_zero (congrFun z 1), fun z => one_ne_zero (congrFun z 1), ?_⟩
    ext i; fin_cases i <;> simp [prod] <;> field_simp
    · ring
    · linear_combination hd

lemma ell_smul {c : K} (hc : c ≠ 0) (f : Fin 3 → K) : ell (c • f) = ell f := by
  ext p
  have e (x y z : K) : c * f 0 * x + c * f 1 * y + c * f 2 * z = 0 ↔
      f 0 * x + f 1 * y + f 2 * z = 0 := by
    rw [← mul_eq_zero_iff_left hc (b := f 0 * x + f 1 * y + f 2 * z)]
    ring_nf
  simp only [mem_ell, Pi.smul_apply, smul_eq_mul, e]

lemma tangent_vectors [CharZero K] {w : Fin 2 → K} (h : w ≠ 0) :
    LinearIndependent K ![nuS w, nuT w] := by
  have three : (3 : K) ≠ 0 := three_ne_zero
  rw [LinearIndependent.pair_iff]
  intro a b e
  have e0 : a * (3 * w 0 ^ 2) + b * 0 = 0 := congrFun e 0
  have e1 : a * (2 * w 0 * w 1) + b * w 0 ^ 2 = 0 := congrFun e 1
  have e2 : a * w 1 ^ 2 + b * (2 * w 0 * w 1) = 0 := congrFun e 2
  have e3 : a * 0 + b * (3 * w 1 ^ 2) = 0 := congrFun e 3
  rcases nonzero h with z | z
  · have ha : a = 0 := by simpa [three, z] using e0
    exact ⟨ha, by simpa [ha, z] using e1⟩
  · have hb : b = 0 := by simpa [three, z] using e3
    exact ⟨by simpa [hb, z] using e2, hb⟩

lemma span_isLine {x y : Fin 4 → K} (h : LinearIndependent K ![x, y]) :
    IsLine (Submodule.span K {x, y}) := by
  have := finrank_span_eq_card h
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at this

lemma tangentAt_isLine [CharZero K] {w : Fin 2 → K} (h : w ≠ 0) : IsLine (tangentAt w) :=
  span_isLine (tangent_vectors h)

/-- The tangent contains its point: `3ν = s ∂ₛν + t ∂ₜν`. -/
lemma nu_mem_tangentAt [CharZero K] (w : Fin 2 → K) : nu w ∈ tangentAt w := by
  have three : (3 : K) ≠ 0 := three_ne_zero
  rw [tangentAt, Submodule.mem_span_pair]
  refine ⟨w 0 / 3, w 1 / 3, ?_⟩
  ext i; fin_cases i <;> simp [nu, nuS, nuT] <;> ring

/-- One double zero: `ℓ_f` is the tangent. -/
lemma ell_double [CharZero K] {u : Fin 2 → K} (h : u ≠ 0) : ell (prod u u) = tangentAt u := by
  refine (line_eq (tangentAt_isLine h) (ell_isLine (prod_ne_zero h h)) ?_).symm
  refine Submodule.span_le.mpr ?_
  rintro _ (rfl | rfl)
  all_goals
    refine mem_ell.mpr ⟨?_, ?_⟩ <;> simp [prod, nuS, nuT] <;> ring

lemma nu_smul (a : K) (w : Fin 2 → K) : nu (a • w) = a ^ 3 • nu w := by
  ext i; fin_cases i <;> simp [nu] <;> ring

lemma nu_ne_zero {w : Fin 2 → K} (h : w ≠ 0) : nu w ≠ 0 := by
  intro z
  rcases nonzero h with a | a
  · exact pow_ne_zero 3 a (congrFun z 0)
  · exact pow_ne_zero 3 a (congrFun z 3)

lemma samePoint_iff {p p' : Fin 4 → K} : SamePoint p p' ↔ ∃ c : K, c ≠ 0 ∧ p' = c • p := by
  rw [SamePoint, Submodule.span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨z, z.ne_zero, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨Units.mk0 c hc, rfl⟩

/-- Different parameters give different points of the curve. -/
lemma nu_samePoint {u w : Fin 2 → K} (hu : u ≠ 0) (hw : w ≠ 0) :
    SamePoint (nu u) (nu w) ↔ ∃ a : K, a ≠ 0 ∧ w = a • u := by
  rw [samePoint_iff]
  constructor
  · rintro ⟨c, hc, e⟩
    apply proportional hu hw
    -- the ratio is read off from the first or the last two coordinates
    have e0 : w 0 ^ 3 = c * u 0 ^ 3 := congrFun e 0
    have e1 : w 0 ^ 2 * w 1 = c * (u 0 ^ 2 * u 1) := congrFun e 1
    have e2 : w 0 * w 1 ^ 2 = c * (u 0 * u 1 ^ 2) := congrFun e 2
    have e3 : w 1 ^ 3 = c * u 1 ^ 3 := congrFun e 3
    rcases nonzero hw with z | z
    · apply mul_left_cancel₀ (pow_ne_zero 2 z)
      linear_combination u 0 * e1 - u 1 * e0
    · apply mul_left_cancel₀ (pow_ne_zero 2 z)
      linear_combination u 0 * e3 - u 1 * e2
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a ^ 3, pow_ne_zero 3 ha, nu_smul a u⟩

lemma independent {x y : Fin 4 → K} (hx : x ≠ 0) (hy : y ≠ 0) (h : ¬ SamePoint x y) :
    LinearIndependent K ![x, y] := by
  rw [LinearIndependent.pair_iff' hx]
  rintro a e
  refine h (samePoint_iff.mpr ⟨a, fun z => hy (by rw [← e, z, zero_smul]), e.symm⟩)

/-- A line through `ν(u)` and `ν(u')` is the line of the form with the zeros `u` and `u'`. -/
lemma join_eq {L : Submodule K (Fin 4 → K)} (hL : IsLine L) {u u' : Fin 2 → K} (h : u ≠ 0)
    (h' : u' ≠ 0) (ne : ¬ SamePoint (nu u) (nu u')) (m : nu u ∈ L) (m' : nu u' ∈ L) :
    L = ell (prod u u') := by
  have s := span_isLine (independent (nu_ne_zero h) (nu_ne_zero h') ne)
  have z (w) (hw : w ≠ 0) (z : val ((1 : K) • prod u u') w = 0) : nu w ∈ ell (prod u u') := by
    rw [nu_mem_ell hw]; simpa using z
  rw [← line_eq s hL (Submodule.span_le.mpr ?_),
    ← line_eq s (ell_isLine (prod_ne_zero h h')) (Submodule.span_le.mpr ?_)]
  · rintro _ (rfl | rfl)
    · exact z u h (by rw [val_prod]; ring)
    · exact z u' h' (by rw [val_prod]; ring)
  · rintro _ (rfl | rfl) <;> assumption

lemma onCurve_nu {w : Fin 2 → K} (h : w ≠ 0) : OnCurve (nu w) :=
  ⟨w, 1, h, one_ne_zero, (one_smul _ _).symm⟩

lemma joins_iff {L : Submodule K (Fin 4 → K)} : Joins L ↔ IsLine L ∧ ∃ u u' : Fin 2 → K,
    u ≠ 0 ∧ u' ≠ 0 ∧ ¬ SamePoint (nu u) (nu u') ∧ nu u ∈ L ∧ nu u' ∈ L := by
  constructor
  · rintro ⟨hL, _, _, ⟨u, c, hu, hc, rfl⟩, ⟨u', c', hu', hc', rfl⟩, ne, m, m'⟩
    refine ⟨hL, u, u', hu, hu', fun s => ne ?_, (L.smul_mem_iff hc).mp m,
      (L.smul_mem_iff hc').mp m'⟩
    obtain ⟨a, ha, e⟩ := samePoint_iff.mp s
    refine samePoint_iff.mpr ⟨c' * a * c⁻¹, by simp [*], ?_⟩
    rw [e, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  · rintro ⟨hL, u, u', hu, hu', ne, m, m'⟩
    exact ⟨hL, _, _, onCurve_nu hu, onCurve_nu hu', ne, m, m'⟩

/-- Step 2: the lines `ℓ_f` are exactly the chords. -/
theorem chord_iff [IsAlgClosed K] [CharZero K] {L : Submodule K (Fin 4 → K)} :
    Chord L ↔ ∃ f : Fin 3 → K, f ≠ 0 ∧ L = ell f := by
  constructor
  · rintro (h | ⟨w, hw, rfl⟩)
    · obtain ⟨hL, u, u', hu, hu', ne, m, m'⟩ := joins_iff.mp h
      exact ⟨_, prod_ne_zero hu hu', join_eq hL hu hu' ne m m'⟩
    · exact ⟨_, prod_ne_zero hw hw, (ell_double hw).symm⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨c, u, u', hc, hu, hu', rfl⟩ := factor hf
    by_cases s : SamePoint (nu u) (nu u')
    · obtain ⟨a, ha, rfl⟩ := (nu_samePoint hu hu').mp s
      right
      refine ⟨u, hu, ?_⟩
      have := prod_smul 1 a u u
      rw [one_smul, one_mul] at this
      rw [this, ell_smul hc, ell_smul ha, ell_double hu]
    · left
      refine joins_iff.mpr ⟨ell_isLine hf, u, u', hu, hu', s, ?_, ?_⟩
      · rw [nu_mem_ell hu, val_prod]; ring
      · rw [nu_mem_ell hu', val_prod]; ring

/-- Step 2: `ℓ_f = ℓ_g` only if `g` is a multiple of `f`. -/
theorem ell_injective [IsAlgClosed K] [CharZero K] {f g : Fin 3 → K} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ell f = ell g) : ∃ c : K, g = c • f := by
  obtain ⟨c, u, u', hc, hu, hu', rfl⟩ := factor hf
  obtain ⟨d, v, v', hd, hv, hv', rfl⟩ := factor hg
  -- the forms have the same zeros
  have same (w) (hw : w ≠ 0) : val (c • prod u u') w = 0 ↔ val (d • prod v v') w = 0 := by
    rw [← nu_mem_ell hw, ← nu_mem_ell hw, h]
  have finish (a b : K) (e : prod v v' = (a * b) • prod u u') :
      ∃ k : K, d • prod v v' = k • c • prod u u' :=
    ⟨d * (a * b) / c, by rw [e, smul_smul, smul_smul, div_mul_cancel₀ _ hc]⟩
  have zu := (zeros hd hv hv' hu).mp ((same u hu).mp ((zeros hc hu hu' hu).mpr
    (.inl ⟨1, one_ne_zero, (one_smul _ _).symm⟩)))
  have zu' := (zeros hd hv hv' hu').mp ((same u' hu').mp ((zeros hc hu hu' hu').mpr
    (.inr ⟨1, one_ne_zero, (one_smul _ _).symm⟩)))
  have zv := (zeros hc hu hu' hv).mp ((same v hv).mpr ((zeros hd hv hv' hv).mpr
    (.inl ⟨1, one_ne_zero, (one_smul _ _).symm⟩)))
  have zv' := (zeros hc hu hu' hv').mp ((same v' hv').mpr ((zeros hd hv hv' hv').mpr
    (.inr ⟨1, one_ne_zero, (one_smul _ _).symm⟩)))
  rcases zv with ⟨a, ha, ea⟩ | ⟨a, ha, ea⟩ <;> rcases zv' with ⟨b, hb, eb⟩ | ⟨b, hb, eb⟩
  · -- both zeros of `g` are `u`, so `u'` is `u` as well
    obtain ⟨k, hk, ek⟩ : ∃ k : K, k ≠ 0 ∧ u' = k • u := by
      rcases zu' with ⟨k, hk, ek⟩ | ⟨k, hk, ek⟩
      · exact ⟨k * a, mul_ne_zero hk ha, by rw [ek, ea, smul_smul]⟩
      · exact ⟨k * b, mul_ne_zero hk hb, by rw [ek, eb, smul_smul]⟩
    have ev : v' = (b / k) • u' := by rw [eb, ek, smul_smul, div_mul_cancel₀ _ hk]
    exact finish a (b / k) (by rw [ea, ev, prod_smul])
  · exact finish a b (by rw [ea, eb, prod_smul])
  · exact finish a b (by rw [ea, eb, prod_smul, prod_comm])
  · obtain ⟨k, hk, ek⟩ : ∃ k : K, k ≠ 0 ∧ u = k • u' := by
      rcases zu with ⟨k, hk, ek⟩ | ⟨k, hk, ek⟩
      · exact ⟨k * a, mul_ne_zero hk ha, by rw [ek, ea, smul_smul]⟩
      · exact ⟨k * b, mul_ne_zero hk hb, by rw [ek, eb, smul_smul]⟩
    have ev : v = (a / k) • u := by rw [ea, ek, smul_smul, div_mul_cancel₀ _ hk]
    exact finish (a / k) b (by rw [eb, ev, prod_smul])

/-! ### Step 3: one chord through each point -/

/-- The minors, as the solution of the linear system for `f`. -/
def minors (p : Fin 4 → K) : Fin 3 → K :=
  ![p 1 * p 3 - p 2 ^ 2, -(p 0 * p 3 - p 1 * p 2), p 0 * p 2 - p 1 ^ 2]

/-- A point at which all minors are 0 is on the curve. -/
lemma onCurve_of_minors {p : Fin 4 → K} (np : p ≠ 0) (h : minors p = 0) : OnCurve p := by
  have h0 : p 1 * p 3 - p 2 ^ 2 = 0 := congrFun h 0
  have h1 : -(p 0 * p 3 - p 1 * p 2) = 0 := congrFun h 1
  have h2 : p 0 * p 2 - p 1 ^ 2 = 0 := congrFun h 2
  by_cases z : p 0 = 0
  · have z1 : p 1 = 0 := by simpa [z] using h2
    have z2 : p 2 = 0 := by simpa [z1] using h0
    have z3 : p 3 ≠ 0 := fun z3 => np (by ext i; fin_cases i <;> assumption)
    exact ⟨![0, 1], p 3, ne_one, z3, by ext i; fin_cases i <;> simp [nu, z, z1, z2]⟩
  · refine ⟨![p 0, p 1], (p 0 ^ 2)⁻¹, fun e => z (congrFun e 0), inv_ne_zero (pow_ne_zero 2 z), ?_⟩
    ext i; fin_cases i <;> simp [nu] <;> field_simp
    · linear_combination h2
    · linear_combination -p 0 * h1 + p 1 * h2

/-- The solutions `f` are the multiples of the minors. -/
lemma mem_ell_iff {p : Fin 4 → K} (h : minors p ≠ 0) (f : Fin 3 → K) :
    p ∈ ell f ↔ ∃ c : K, f = c • minors p := by
  constructor
  · intro m
    obtain ⟨E0, E1⟩ := mem_ell.mp m
    have k01 : f 0 * minors p 1 = f 1 * minors p 0 := by
      simp only [minors, Matrix.cons_val]; linear_combination -p 3 * E0 + p 2 * E1
    have k02 : f 0 * minors p 2 = f 2 * minors p 0 := by
      simp only [minors, Matrix.cons_val]; linear_combination p 2 * E0 - p 1 * E1
    have k12 : f 1 * minors p 2 = f 2 * minors p 1 := by
      simp only [minors, Matrix.cons_val]; linear_combination p 0 * E1 - p 1 * E0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine ⟨f i / minors p i, ?_⟩
    change minors p i ≠ 0 at hi
    ext j
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first | assumption | (symm; assumption)
  · rintro ⟨c, rfl⟩
    refine mem_ell.mpr ⟨?_, ?_⟩ <;> simp [minors] <;> ring

/-- Step 3: exactly one chord, the line of the minors. -/
lemma unique_chord [IsAlgClosed K] [CharZero K] {p : Fin 4 → K} (h : minors p ≠ 0)
    {L : Submodule K (Fin 4 → K)} : Chord L ∧ p ∈ L ↔ L = ell (minors p) := by
  constructor
  · rintro ⟨c, m⟩
    obtain ⟨f, hf, rfl⟩ := chord_iff.mp c
    obtain ⟨k, rfl⟩ := (mem_ell_iff h f).mp m
    exact ell_smul (fun z => hf (by rw [z, zero_smul])) _
  · rintro rfl
    exact ⟨chord_iff.mpr ⟨_, h, rfl⟩, (mem_ell_iff h _).mpr ⟨1, (one_smul _ _).symm⟩⟩

/-! ### Step 4: tangents and points of the curve -/

lemma disc_prod (c : K) (u u' : Fin 2 → K) : (c • prod u u') 1 ^ 2 -
    4 * (c • prod u u') 0 * (c • prod u u') 2 = (c * (u 0 * u' 1 - u' 0 * u 1)) ^ 2 := by
  simp [prod]; ring

/-- `ℓ_f` is a tangent exactly if `f₁² = 4f₀f₂`. -/
lemma tangent_iff [IsAlgClosed K] [CharZero K] {f : Fin 3 → K} (hf : f ≠ 0) :
    IsTangent (ell f) ↔ f 1 ^ 2 = 4 * f 0 * f 2 := by
  constructor
  · rintro ⟨w, hw, e⟩
    rw [← ell_double hw] at e
    obtain ⟨c, rfl⟩ := ell_injective (prod_ne_zero hw hw) hf e.symm
    have := disc_prod c w w
    linear_combination this
  · intro d
    obtain ⟨c, u, u', hc, hu, hu', rfl⟩ := factor hf
    have := disc_prod c u u'
    rw [d, sub_self, eq_comm, sq_eq_zero_iff, mul_eq_zero] at this
    obtain ⟨a, ha, rfl⟩ := proportional hu hu' (sub_eq_zero.mp (this.resolve_left hc))
    have e := prod_smul 1 a u u
    rw [one_smul, one_mul] at e
    exact ⟨u, hu, by rw [e, ell_smul hc, ell_smul ha, ell_double hu]⟩

lemma samePoint_smul {c : K} (hc : c ≠ 0) (p : Fin 4 → K) : SamePoint p (c • p) :=
  samePoint_iff.mpr ⟨c, hc, rfl⟩

/-- `geo.classical-varieties.secant.proof`. The tangent at `ν(w)` is a line through `ν(w)`;
(a) every point outside the curve lies on exactly one chord; (b) this chord is a tangent if and
only if the equation holds; (c) a line through two different points of the curve contains no
third one, and a tangent contains only its own point of the curve. -/
theorem secant [IsAlgClosed K] [CharZero K] :
    (∀ w : Fin 2 → K, w ≠ 0 → IsLine (tangentAt w) ∧ nu w ∈ tangentAt w) ∧
    -- (a)
    (∀ p : Fin 4 → K, p ≠ 0 → ¬ OnCurve p → ∃! L, Chord L ∧ p ∈ L) ∧
    -- (b)
    (∀ p : Fin 4 → K, p ≠ 0 → ¬ OnCurve p → ∀ L, Chord L → p ∈ L → (IsTangent L ↔
      (p 0 * p 3 - p 1 * p 2) ^ 2 = 4 * (p 0 * p 2 - p 1 ^ 2) * (p 1 * p 3 - p 2 ^ 2))) ∧
    -- (c)
    (∀ L : Submodule K (Fin 4 → K), IsLine L → ∀ x y z, OnCurve x → OnCurve y → OnCurve z →
      ¬ SamePoint x y → x ∈ L → y ∈ L → z ∈ L → SamePoint x z ∨ SamePoint y z) ∧
    ∀ w : Fin 2 → K, w ≠ 0 → ∀ z, OnCurve z → z ∈ tangentAt w → SamePoint (nu w) z := by
  refine ⟨fun w hw => ⟨tangentAt_isLine hw, nu_mem_tangentAt w⟩, ?_, ?_, ?_, ?_⟩
  · intro p np hp
    have h : minors p ≠ 0 := fun z => hp (onCurve_of_minors np z)
    exact ⟨_, (unique_chord h).mpr rfl, fun L hL => (unique_chord h).mp hL⟩
  · intro p np hp L hL m
    have h : minors p ≠ 0 := fun z => hp (onCurve_of_minors np z)
    rw [(unique_chord h).mp ⟨hL, m⟩, tangent_iff h]
    simp only [minors, Matrix.cons_val]
    constructor <;> intro e <;> linear_combination e
  · rintro L hL _ _ _ ⟨u, a, hu, ha, rfl⟩ ⟨u', b, hu', hb, rfl⟩ ⟨w, c, hw, hc, rfl⟩ ne m m' mw
    have ne' : ¬ SamePoint (nu u) (nu u') := fun s => ne
      (((samePoint_smul ha _).symm.trans s).trans (samePoint_smul hb _))
    have e := join_eq hL hu hu' ne' ((L.smul_mem_iff ha).mp m) ((L.smul_mem_iff hb).mp m')
    have z := (L.smul_mem_iff hc).mp mw
    rw [e, nu_mem_ell hw, ← one_smul K (prod u u'), zeros one_ne_zero hu hu' hw,
      ← nu_samePoint hu hw, ← nu_samePoint hu' hw] at z
    exact z.imp (fun s => ((samePoint_smul ha _).symm.trans s).trans (samePoint_smul hc _))
      (fun s => ((samePoint_smul hb _).symm.trans s).trans (samePoint_smul hc _))
  · rintro w hw _ ⟨w', c, hw', hc, rfl⟩ m
    have z := (Submodule.smul_mem_iff _ hc).mp m
    rw [← ell_double hw, nu_mem_ell hw', ← one_smul K (prod w w), zeros one_ne_zero hw hw hw',
      or_self, ← nu_samePoint hw hw'] at z
    exact Eq.trans z (samePoint_smul hc _)

end Arche.Lessons.ClassicalVarieties.Secant
