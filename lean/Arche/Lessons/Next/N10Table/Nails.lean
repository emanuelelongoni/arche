import Arche.Lessons.Next.N10Table.ByMotion

/-!
# Four nails and a fifth

Certificate for `geo.table.eg-nails`. The kinds of the conics come from the first two steps of
`geo.table.by-motion.proof`.
-/

namespace Arche.Lessons.Next.N10Table.Nails

open Arche.Lessons.Conics.Focal (Plane ellipse hyperbola)
open ByMotion (IsLine isLine_eq step_one to_ellipse to_hyperbola)

/-- The left side of an equation of degree at most two with the coefficients of `x²`, `xy`, `y²`, `x`, `y`,
`1`. -/
def Q (k : Fin 6 → ℝ) (x y : ℝ) : ℝ := k 0 * x ^ 2 + k 1 * (x * y) + k 2 * y ^ 2 + k 3 * x + k 4 * y + k 5

/-- The equation is satisfied at the four nails. -/
def Holds (k : Fin 6 → ℝ) : Prop := Q k 4 0 = 0 ∧ Q k (-4) 0 = 0 ∧ Q k 0 3 = 0 ∧ Q k 0 (-3) = 0

/-- The conic `x²/16 + y²/9 + λxy = 1`. -/
def Conic (l : ℝ) : Set Plane := {X | X 0 ^ 2 / 16 + X 1 ^ 2 / 9 + l * (X 0 * X 1) = 1}

/-- The pair of the axes. -/
def axes : Set Plane := {X | X 0 * X 1 = 0}

/-- After a map that keeps distances the set is an ellipse. -/
def IsEllipse (S : Set Plane) : Prop := ∃ a b : ℝ, 0 < b ∧ b ≤ a ∧ ∃ g : Plane ≃ᵢ Plane, g ⁻¹' S = ellipse a b

/-- After a map that keeps distances the set is a hyperbola. -/
def IsHyperbola (S : Set Plane) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ g : Plane ≃ᵢ Plane, g ⁻¹' S = hyperbola a b

/-- A pair of different lines. -/
def IsPair (S : Set Plane) : Prop := ∃ L₁ L₂, IsLine L₁ ∧ IsLine L₂ ∧ L₁ ≠ L₂ ∧ S = L₁ ∪ L₂

/-- The equations of `x.geo.projective.pencil` for these four points: the combinations of the equation of the
ellipse and of `xy`. -/
lemma pencil (k : Fin 6 → ℝ) : Holds k ↔
    ∃ ν μ : ℝ, k = ν • ![1 / 16, 0, 1 / 9, 0, 0, -1] + μ • ![0, 1, 0, 0, 0, 0] := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [Q] at h1 h2 h3 h4
    refine ⟨-k 5, k 1, ?_⟩
    ext i; fin_cases i <;> simp <;> linarith
  · rintro ⟨ν, μ, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Q] <;> ring

/-- The conics through the four nails. -/
lemma members (S : Set Plane) : (∃ k, k ≠ 0 ∧ Holds k ∧ S = {X | Q k (X 0) (X 1) = 0}) ↔
    (∃ l, S = Conic l) ∨ S = axes := by
  have val (ν μ x y : ℝ) : Q (ν • ![1 / 16, 0, 1 / 9, 0, 0, -1] + μ • ![0, 1, 0, 0, 0, 0]) x y =
      ν * (x ^ 2 / 16 + y ^ 2 / 9 - 1) + μ * (x * y) := by simp [Q]; ring
  constructor
  · rintro ⟨k, k0, hk, rfl⟩
    obtain ⟨ν, μ, rfl⟩ := (pencil k).1 hk
    simp only [val]
    by_cases hν : ν = 0
    · right
      have hμ : μ ≠ 0 := by rintro rfl; exact k0 (by simp [hν])
      ext X; simp [hν, hμ, axes]
    · left
      refine ⟨μ / ν, ?_⟩
      ext X
      simp only [Conic, Set.mem_ofPred_eq]
      have : ν * (X 0 ^ 2 / 16 + X 1 ^ 2 / 9 - 1) + μ * (X 0 * X 1) =
          ν * (X 0 ^ 2 / 16 + X 1 ^ 2 / 9 + μ / ν * (X 0 * X 1) - 1) := by field_simp; ring
      rw [this, mul_eq_zero, or_iff_right hν, sub_eq_zero]
  · rintro (⟨l, rfl⟩ | rfl)
    · refine ⟨(1 : ℝ) • ![1 / 16, 0, 1 / 9, 0, 0, -1] + l • ![0, 1, 0, 0, 0, 0], fun e => ?_,
        (pencil _).2 ⟨_, _, rfl⟩, ?_⟩
      · have := congrFun e 5; simp at this
      · refine Set.ext fun X => ?_
        change X ∈ Conic l ↔ Q _ (X 0) (X 1) = 0
        rw [val]
        simp only [Conic, Set.mem_ofPred_eq]
        constructor <;> intro h <;> linarith
    · refine ⟨(0 : ℝ) • ![1 / 16, 0, 1 / 9, 0, 0, -1] + (1 : ℝ) • ![0, 1, 0, 0, 0, 0], fun e => ?_,
        (pencil _).2 ⟨_, _, rfl⟩, ?_⟩
      · have := congrFun e 1; simp at this
      · refine Set.ext fun X => ?_
        change X ∈ axes ↔ Q _ (X 0) (X 1) = 0
        rw [val]; simp [axes]

/-- The part of degree two. -/
noncomputable def q (l : ℝ) (x y : ℝ) : ℝ := x ^ 2 / 16 + y ^ 2 / 9 + l * (x * y)

/-- It is positive for `(x, y) ≠ 0` exactly if `λ² < 4 · 1/16 · 1/9`. -/
lemma positive (l : ℝ) : (∀ x y : ℝ, (x, y) ≠ (0, 0) → 0 < q l x y) ↔ l ^ 2 < 4 * (1 / 16) * (1 / 9) := by
  constructor
  · intro h
    have := h (-8 * l) 1 (by simp)
    unfold q at this
    linarith
  · intro h x y ne
    have e : q l x y = (x / 4 + 2 * l * y) ^ 2 + (1 / 9 - 4 * l ^ 2) * y ^ 2 := by unfold q; ring
    rw [e]
    have c : 0 < 1 / 9 - 4 * l ^ 2 := by linarith
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := fun hx => ne (by rw [hx])
      have : 0 < (x / 4) ^ 2 := by positivity
      simpa using this
    · have : 0 < (1 / 9 - 4 * l ^ 2) * y ^ 2 := by positivity
      linarith [sq_nonneg (x / 4 + 2 * l * y)]

lemma sq_lt (l : ℝ) : l ^ 2 < 4 * (1 / 16) * (1 / 9) ↔ |l| < 1 / 6 := by
  rw [show (4 * (1 / 16) * (1 / 9) : ℝ) = (1 / 6) ^ 2 by norm_num, ← sq_abs, sq_lt_sq₀ (abs_nonneg _) (by norm_num)]

/-- The equation in the coordinates of the eigenvectors. -/
lemma turned (l : ℝ) : ∃ (g : Plane ≃ₗᵢ[ℝ] Plane) (s t : ℝ),
    ∀ X : Plane, q l (g X 0) (g X 1) = s * X 0 ^ 2 + t * X 1 ^ 2 := by
  obtain ⟨g, s, t, h⟩ := step_one (1 / 16) l (1 / 9)
  exact ⟨g, s, t, fun X => by rw [← h]; unfold q; ring⟩

lemma form {s t : ℝ} (x y : ℝ) : s * x ^ 2 + t * y ^ 2 = 1 ↔ x ^ 2 / (1 / s) + y ^ 2 / (1 / t) = 1 := by
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_one, div_one, mul_comm s, mul_comm t]

theorem ellipse_of {l : ℝ} (h : |l| < 1 / 6) : IsEllipse (Conic l) := by
  have pos := (positive l).2 ((sq_lt l).2 h)
  obtain ⟨g, s, t, hg⟩ := turned l
  have at' (X : Plane) (hX : X ≠ 0) : 0 < s * X 0 ^ 2 + t * X 1 ^ 2 := by
    rw [← hg]
    refine pos _ _ fun e => hX ?_
    obtain ⟨e0, e1⟩ := Prod.mk.inj e
    apply (LinearIsometryEquiv.map_eq_zero_iff g).1
    ext i; fin_cases i
    · exact e0
    · exact e1
  have hs : 0 < s := by simpa using at' !₂[1, 0] fun e => by simpa using congrArg (fun X : Plane => X 0) e
  have ht : 0 < t := by simpa using at' !₂[0, 1] fun e => by simpa using congrArg (fun X : Plane => X 1) e
  obtain ⟨a, b, hb, hab, g', hg'⟩ := to_ellipse (one_div_pos.2 hs) (one_div_pos.2 ht)
  refine ⟨a, b, hb, hab, g'.trans g.toIsometryEquiv, ?_⟩
  rw [← hg']
  ext X
  change q l (g (g' X) 0) (g (g' X) 1) = 1 ↔ _
  rw [hg, form]; rfl

theorem hyperbola_of {l : ℝ} (h : 1 / 6 < |l|) : IsHyperbola (Conic l) := by
  have h2 : 4 * (1 / 16) * (1 / 9) < l ^ 2 := by
    rw [show (4 * (1 / 16) * (1 / 9) : ℝ) = (1 / 6) ^ 2 by norm_num, ← sq_abs l]
    exact pow_lt_pow_left₀ h (by norm_num) two_ne_zero
  obtain ⟨g, s, t, hg⟩ := turned l
  -- the part of degree two takes both signs
  have v (x y : ℝ) : s * g.symm !₂[x, y] 0 ^ 2 + t * g.symm !₂[x, y] 1 ^ 2 = q l x y := by
    rw [← hg, g.apply_symm_apply]; simp
  have p := v 1 0
  have n := v (-8 * l) 1
  have p' : 0 < q l 1 0 := by unfold q; norm_num
  have n' : q l (-8 * l) 1 < 0 := by unfold q; linarith
  rw [← p] at p'
  rw [← n] at n'
  have st : s * t < 0 := by
    by_contra! hst
    rcases mul_nonneg_iff.1 hst with ⟨a, b⟩ | ⟨a, b⟩
    · have := mul_nonneg a (sq_nonneg (g.symm !₂[-8 * l, 1] 0))
      have := mul_nonneg b (sq_nonneg (g.symm !₂[-8 * l, 1] 1))
      linarith
    · have := mul_nonneg (neg_nonneg.2 a) (sq_nonneg (g.symm !₂[1, 0] 0))
      have := mul_nonneg (neg_nonneg.2 b) (sq_nonneg (g.symm !₂[1, 0] 1))
      linarith
  obtain ⟨a, b, ha, hb, g', hg'⟩ := to_hyperbola (A := 1 / s) (B := 1 / t) (by
    rw [one_div_mul_one_div]; exact one_div_neg.2 st)
  refine ⟨a, b, ha, hb, g'.trans g.toIsometryEquiv, ?_⟩
  rw [← hg']
  ext X
  change q l (g (g' X) 0) (g (g' X) 1) = 1 ↔ _
  rw [hg, form]; rfl

/-- For `λ = ±1/6` the equation is a square, and the conic is a pair of parallel lines. -/
theorem parallel {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (∀ x y : ℝ, x ^ 2 / 16 + y ^ 2 / 9 + ε * (1 / 6) * (x * y) = (x / 4 + ε * (y / 3)) ^ 2) ∧
    IsLine {X | 1 / 4 * X 0 + ε / 3 * X 1 = 1} ∧ IsLine {X | 1 / 4 * X 0 + ε / 3 * X 1 = -1} ∧
    Disjoint {X : Plane | 1 / 4 * X 0 + ε / 3 * X 1 = 1} {X | 1 / 4 * X 0 + ε / 3 * X 1 = -1} ∧
    Conic (ε * (1 / 6)) = {X | 1 / 4 * X 0 + ε / 3 * X 1 = 1} ∪ {X | 1 / 4 * X 0 + ε / 3 * X 1 = -1} := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have sq (x y : ℝ) : x ^ 2 / 16 + y ^ 2 / 9 + ε * (1 / 6) * (x * y) = (x / 4 + ε * (y / 3)) ^ 2 := by
    linear_combination (-(y ^ 2 / 9)) * hε2
  refine ⟨sq, isLine_eq (Or.inl (by norm_num)), isLine_eq (Or.inl (by norm_num)), ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro X (h1 : _ = _) (h2 : _ = _)
    linarith
  · ext X
    change _ = _ ↔ _ = _ ∨ _ = _
    rw [sq, show X 0 / 4 + ε * (X 1 / 3) = 1 / 4 * X 0 + ε / 3 * X 1 by ring, pow_two, mul_self_eq_one_iff]

/-- An ellipse or a hyperbola of the family contains no line. -/
lemma no_line {l : ℝ} (hl : l ^ 2 ≠ 1 / 36) {L : Set Plane} (hL : IsLine L) : ¬ L ⊆ Conic l := by
  obtain ⟨p, u, u0, rfl⟩ := hL
  intro sub
  have on (t : ℝ) : (p 0 + t * u 0) ^ 2 / 16 + (p 1 + t * u 1) ^ 2 / 9 +
      l * ((p 0 + t * u 0) * (p 1 + t * u 1)) = 1 := by
    have : p + t • u ∈ Conic l := sub ⟨t, rfl⟩
    simpa [Conic] using this
  have h0 := on 0
  have h1 := on 1
  have h2 := on (-1)
  have ne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra! H
    exact u0 (by ext i; fin_cases i <;> simp [H.1, H.2])
  generalize p 0 = x at *
  generalize p 1 = y at *
  generalize u 0 = v at *
  generalize u 1 = w at *
  have a0 : x ^ 2 / 16 + y ^ 2 / 9 + l * (x * y) = 1 := by linear_combination h0
  have a1 : v ^ 2 / 16 + w ^ 2 / 9 + l * (v * w) = 0 := by linear_combination (h1 + h2) / 2 - h0
  have a2 : x * v / 8 + 2 * (y * w) / 9 + l * (x * w + y * v) = 0 := by linear_combination (h1 - h2) / 2
  -- Gram's determinant of the form
  have det : (l ^ 2 - 1 / 36) * (x * w - y * v) ^ 2 = 0 := by
    linear_combination (x * v / 8 + 2 * (y * w) / 9 + l * (x * w + y * v)) * a2 -
      4 * (x ^ 2 / 16 + y ^ 2 / 9 + l * (x * y)) * a1
  have par : x * w - y * v = 0 := by
    rcases mul_eq_zero.1 det with h | h
    · exact (hl (by linarith)).elim
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
  rcases ne with hv | hw
  · have : v ^ 2 = 0 := by
      linear_combination (-(v ^ 2)) * a0 + x ^ 2 * a1 - (y * v + x * w) / 9 * par - l * x * v * par
    exact hv (pow_eq_zero_iff two_ne_zero |>.1 this)
  · have : w ^ 2 = 0 := by
      linear_combination (-(w ^ 2)) * a0 + y ^ 2 * a1 + (y * v + x * w) / 16 * par + l * y * w * par
    exact hw (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- `geo.table.eg-nails`: all claims of the example, in the order of the text. -/
theorem eg_nails :
    -- the equations and the conics
    ((∀ k, Holds k ↔ ∃ ν μ : ℝ, k = ν • ![1 / 16, 0, 1 / 9, 0, 0, -1] + μ • ![0, 1, 0, 0, 0, 0]) ∧
      (∀ k₁ k₂, Holds k₁ → Holds k₂ → LinearIndependent ℝ ![k₁, k₂] →
        ∀ k, Holds k ↔ ∃ s t : ℝ, k = s • k₁ + t • k₂) ∧
      (∀ S : Set Plane, (∃ k, k ≠ 0 ∧ Holds k ∧ S = {X | Q k (X 0) (X 1) = 0}) ↔
        (∃ l, S = Conic l) ∨ S = axes) ∧
      axes = {X | 1 * X 0 + 0 * X 1 = 0} ∪ {X | 0 * X 0 + 1 * X 1 = 0}) ∧
    -- the kinds
    ((∀ l : ℝ, (∀ x y : ℝ, (x, y) ≠ (0, 0) → 0 < x ^ 2 / 16 + y ^ 2 / 9 + l * (x * y)) ↔
        l ^ 2 < 4 * (1 / 16) * (1 / 9)) ∧ (4 * (1 / 16) * (1 / 9) : ℝ) = 1 / 36 ∧
      (∀ l, |l| < 1 / 6 → IsEllipse (Conic l)) ∧ (∀ l, 1 / 6 < |l| → IsHyperbola (Conic l)) ∧
      (∀ ε : ℝ, ε = 1 ∨ ε = -1 →
        (∀ x y : ℝ, x ^ 2 / 16 + y ^ 2 / 9 + ε * (1 / 6) * (x * y) = (x / 4 + ε * (y / 3)) ^ 2) ∧
        IsLine {X | 1 / 4 * X 0 + ε / 3 * X 1 = 1} ∧ IsLine {X | 1 / 4 * X 0 + ε / 3 * X 1 = -1} ∧
        Disjoint {X : Plane | 1 / 4 * X 0 + ε / 3 * X 1 = 1} {X | 1 / 4 * X 0 + ε / 3 * X 1 = -1} ∧
        Conic (ε * (1 / 6)) =
          {X | 1 / 4 * X 0 + ε / 3 * X 1 = 1} ∪ {X | 1 / 4 * X 0 + ε / 3 * X 1 = -1}) ∧
      IsPair axes ∧ ∀ l, IsPair (Conic l) ↔ l = 1 / 6 ∨ l = -(1 / 6)) ∧
    -- the fifth nail
    ((!₂[3, 1] : Plane) ∉ axes ∧ (∀ l, (!₂[3, 1] : Plane) ∈ Conic l ↔ l = 47 / 432) ∧
      (47 / 432 : ℝ) < 72 / 432 ∧ IsEllipse (Conic (47 / 432)) ∧
      (!₂[1, 2] : Plane) ∉ axes ∧ (∀ l, (!₂[1, 2] : Plane) ∈ Conic l ↔ l = 71 / 288) ∧
      (48 / 288 : ℝ) < 71 / 288 ∧ IsHyperbola (Conic (71 / 288))) := by
  have ax : axes = {X | 1 * X 0 + 0 * X 1 = 0} ∪ {X | 0 * X 0 + 1 * X 1 = 0} := by
    ext X; simp [axes]
  have two (k₁ k₂ : Fin 6 → ℝ) (h₁ : Holds k₁) (h₂ : Holds k₂) (ind : LinearIndependent ℝ ![k₁, k₂])
      (k : Fin 6 → ℝ) : Holds k ↔ ∃ s t : ℝ, k = s • k₁ + t • k₂ := by
    obtain ⟨ν₁, μ₁, rfl⟩ := (pencil _).1 h₁
    obtain ⟨ν₂, μ₂, rfl⟩ := (pencil _).1 h₂
    have D : ν₁ * μ₂ - ν₂ * μ₁ ≠ 0 := by
      intro D
      have pair := LinearIndependent.pair_iff.1 ind
      have a := pair ν₂ (-ν₁) (by
        trans (-(ν₁ * μ₂ - ν₂ * μ₁)) • ![0, 1, 0, 0, 0, 0]
        · module
        · rw [D, neg_zero, zero_smul])
      have b := pair μ₂ (-μ₁) (by
        trans (ν₁ * μ₂ - ν₂ * μ₁) • ![1 / 16, 0, 1 / 9, 0, 0, -1]
        · module
        · rw [D, zero_smul])
      have c := pair 1 0 (by
        rw [neg_eq_zero.1 a.2, neg_eq_zero.1 b.2]; simp)
      exact one_ne_zero c.1
    constructor
    · intro hk
      obtain ⟨ν, μ, rfl⟩ := (pencil _).1 hk
      refine ⟨(ν * μ₂ - μ * ν₂) / (ν₁ * μ₂ - ν₂ * μ₁), (μ * ν₁ - ν * μ₁) / (ν₁ * μ₂ - ν₂ * μ₁), ?_⟩
      obtain ⟨s, hs⟩ : ∃ s, s = (ν * μ₂ - μ * ν₂) / (ν₁ * μ₂ - ν₂ * μ₁) := ⟨_, rfl⟩
      obtain ⟨t, ht⟩ : ∃ t, t = (μ * ν₁ - ν * μ₁) / (ν₁ * μ₂ - ν₂ * μ₁) := ⟨_, rfl⟩
      have e1 : ν = s * ν₁ + t * ν₂ := by
        apply mul_right_cancel₀ D
        linear_combination (-ν₁) * (eq_div_iff D).1 hs - ν₂ * (eq_div_iff D).1 ht
      have e2 : μ = s * μ₁ + t * μ₂ := by
        apply mul_right_cancel₀ D
        linear_combination (-μ₁) * (eq_div_iff D).1 hs - μ₂ * (eq_div_iff D).1 ht
      rw [← hs, ← ht]
      nth_rewrite 1 [e1, e2]
      module
    · rintro ⟨s, t, rfl⟩
      exact (pencil _).2 ⟨s * ν₁ + t * ν₂, s * μ₁ + t * μ₂, by module⟩
  refine ⟨⟨pencil, two, members, ax⟩, ⟨positive, by norm_num, fun l => ellipse_of, fun l => hyperbola_of,
    fun ε => parallel, ⟨_, _, isLine_eq (Or.inl one_ne_zero), isLine_eq (Or.inr one_ne_zero), fun e => ?_, ax⟩,
    fun l => ⟨?_, ?_⟩⟩, ?_, fun l => ?_, by norm_num, ellipse_of (by rw [abs_of_pos] <;> norm_num), ?_,
    fun l => ?_, by norm_num, hyperbola_of (by rw [abs_of_pos] <;> norm_num)⟩
  · have m : (!₂[0, 1] : Plane) ∈ {X : Plane | 1 * X 0 + 0 * X 1 = 0} := by change _ = _; simp
    rw [e] at m
    have m' : (0 : ℝ) * 0 + 1 * 1 = 0 := m
    norm_num at m'
  · rintro ⟨L₁, L₂, h1, -, -, h⟩
    by_contra! H
    refine no_line (l := l) (fun hl => ?_) h1 (h ▸ Set.subset_union_left)
    rw [show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg] at hl
    exact hl.elim H.1 H.2
  · have pr (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : IsPair (Conic (ε * (1 / 6))) := by
      obtain ⟨-, l1, l2, dis, e⟩ := parallel hε
      refine ⟨_, _, l1, l2, fun e' => ?_, e⟩
      rw [e', disjoint_self] at dis
      obtain ⟨p, u, -, hp⟩ := l2
      have : p ∈ {X : Plane | 1 / 4 * X 0 + ε / 3 * X 1 = -1} := by rw [hp]; exact ⟨0, by simp⟩
      rw [dis] at this
      exact this
    rintro (rfl | rfl)
    · have := pr 1 (Or.inl rfl); rwa [one_mul] at this
    · have := pr (-1) (Or.inr rfl); rwa [neg_one_mul] at this
  · simp [axes]
  · have : (!₂[3, 1] : Plane) ∈ Conic l ↔ (3 : ℝ) ^ 2 / 16 + 1 ^ 2 / 9 + l * (3 * 1) = 1 := Iff.rfl
    rw [this]; constructor <;> intro h <;> linarith
  · simp [axes]
  · have : (!₂[1, 2] : Plane) ∈ Conic l ↔ (1 : ℝ) ^ 2 / 16 + 2 ^ 2 / 9 + l * (1 * 2) = 1 := Iff.rfl
    rw [this]; constructor <;> intro h <;> linarith

end Arche.Lessons.Next.N10Table.Nails
