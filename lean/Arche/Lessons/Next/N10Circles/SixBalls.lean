import Arche.Lessons.Next.N10Circles.SharedC
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! geo.circles.six-balls.proof: balls of space as vectors of a space of dimension 5, and the ring
of six balls around three. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.SixBalls

open Module SharedC
open scoped RealInnerProductSpace

/-- The space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A ball, given by its centre and its positive radius. -/
@[ext] structure Ball where
  c : R3
  r : ℝ
  pos : 0 < r

/-- Two balls touch from outside. -/
def Touches (A B : Ball) : Prop := dist A.c B.c = A.r + B.r

/-! ### Step 1 -/

/-- The space of all triples `(k, w, m)`. -/
abbrev F := ℝ × R3 × ℝ

/-- The form `w · w' - (k m' + k' m) / 2`. -/
def form : LinearMap.BilinForm ℝ F :=
  LinearMap.mk₂ ℝ (fun u v => ⟪u.2.1, v.2.1⟫ - (u.1 * v.2.2 + v.1 * u.2.2) / 2)
    (fun u v x => by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun t u x => by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]; ring)
    (fun x u v => by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun t u x => by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul]; ring)

lemma form_eq (u v : F) :
    form u v = ⟪u.2.1, v.2.1⟫ - (u.1 * v.2.2 + v.1 * u.2.2) / 2 := rfl

lemma form_comm (u v : F) : form u v = form v u := by
  rw [form_eq, form_eq, real_inner_comm]; ring

/-- The vector of a ball. -/
def vec (A : Ball) : F := (1 / A.r, (1 / A.r) • A.c, (‖A.c‖ ^ 2 - A.r ^ 2) / A.r)

lemma form_vec (A B : Ball) :
    form (vec A) (vec B) = (A.r ^ 2 + B.r ^ 2 - dist A.c B.c ^ 2) / (2 * A.r * B.r) := by
  have a := A.pos.ne'
  have b := B.pos.ne'
  rw [form_eq, dist_eq_norm, norm_sub_sq_real]
  simp only [vec, real_inner_smul_left, real_inner_smul_right]
  field_simp; ring

lemma form_self (A : Ball) : form (vec A) (vec A) = 1 := by
  have a := A.pos.ne'
  rw [form_vec, dist_self]; field_simp; ring

lemma touches_iff (A B : Ball) : Touches A B ↔ form (vec A) (vec B) = -1 := by
  have a := A.pos
  have b := B.pos
  rw [form_vec, div_eq_iff (by positivity), Touches,
    ← pow_left_inj₀ dist_nonneg (by positivity : 0 ≤ A.r + B.r) two_ne_zero]
  constructor <;> intro h <;> linarith

/-- The vector determines the ball. -/
lemma vec_injective : Function.Injective vec := by
  intro A B h
  have h1 : 1 / A.r = 1 / B.r := congrArg Prod.fst h
  have h2 : (1 / A.r) • A.c = (1 / B.r) • B.c := congrArg (fun u : F => u.2.1) h
  have r : A.r = B.r := by simpa using h1
  rw [r] at h2
  exact Ball.ext (smul_right_injective _ (one_div_pos.mpr B.pos).ne' h2) r

/-! ### Step 2 -/

lemma finrank_F : finrank ℝ F = 5 := by simp

/-- The vectors `(k, w, -k)`. -/
def posPart : (ℝ × R3) →ₗ[ℝ] F where
  toFun x := (x.1, x.2, -x.1)
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change -(x.1 + y.1) = -x.1 + -y.1
    ring
  map_smul' c x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change -(c * x.1) = c * -x.1
    ring

lemma posPart_injective : Function.Injective posPart := by
  intro x y h
  have h1 : (posPart x).1 = (posPart y).1 := by rw [h]
  have h2 : (posPart x).2.1 = (posPart y).2.1 := by rw [h]
  exact Prod.ext h1 h2

lemma posPart_pos (x : ℝ × R3) (hx : x ≠ 0) : 0 < form (posPart x) (posPart x) := by
  have e : form (posPart x) (posPart x) = ‖x.2‖ ^ 2 + x.1 ^ 2 := by
    rw [form_eq, ← real_inner_self_eq_norm_sq]
    change ⟪x.2, x.2⟫ - (x.1 * -x.1 + x.1 * -x.1) / 2 = _
    ring
  rw [e]
  by_contra h
  apply hx
  have h1 : x.1 = 0 := by nlinarith [sq_nonneg ‖x.2‖, sq_nonneg x.1]
  have h2 : ‖x.2‖ = 0 := by nlinarith [sq_nonneg ‖x.2‖, sq_nonneg x.1]
  exact Prod.ext h1 (norm_eq_zero.mp h2)

/-- Three balls, each two of which touch from outside. -/
def Three (A B C : Ball) : Prop := Touches A B ∧ Touches A C ∧ Touches B C

lemma tri {A B C : Ball} (h : Three A B C) : Tri form (vec A) (vec B) (vec C) :=
  ⟨form_comm, form_self A, form_self B, form_self C, (touches_iff _ _).mp h.1,
    (touches_iff _ _).mp h.2.1, (touches_iff _ _).mp h.2.2⟩

/-- The space of all vectors orthogonal to the three. -/
abbrev Wt (A B C : Ball) : Submodule ℝ F := W form (vec A) (vec B) (vec C)

/-- `W` has dimension 2, and the form is positive on it. -/
lemma plane {A B C : Ball} (h : Three A B C) :
    finrank ℝ (Wt A B C) = 2 ∧ ∀ t ∈ Wt A B C, t ≠ 0 → 0 < form t t := by
  constructor
  · have : finrank ℝ (Wt A B C) + 3 = finrank ℝ F := finrank_W (tri h)
    rw [finrank_F] at this
    omega
  · intro t ht h0
    exact pos_W (tri h) posPart posPart_injective (by simp) posPart_pos ht h0

/-- Two orthogonal vectors of positive length span `W`. -/
lemma coordinates {A B C : Ball} (h : Three A B C) {t f x : F} (ht : t ∈ Wt A B C)
    (hf : f ∈ Wt A B C) (hx : x ∈ Wt A B C) (tt : 0 < form t t) (ff : 0 < form f f)
    (tf : form t f = 0) : ∃ a b : ℝ, x = a • t + b • f := by
  have li : LinearIndependent ℝ ![(⟨t, ht⟩ : Wt A B C), ⟨f, hf⟩] := by
    rw [LinearIndependent.pair_iff]
    intro a b e
    have e0 : a • t + b • f = 0 := congrArg Subtype.val e
    have e1 := congrArg (form t) e0
    have e2 := congrArg (form f) e0
    simp only [map_add, map_smul, smul_eq_mul, tf, form_comm f t, map_zero, mul_zero, add_zero,
      zero_add] at e1 e2
    exact ⟨(mul_eq_zero.mp e1).resolve_right tt.ne', (mul_eq_zero.mp e2).resolve_right ff.ne'⟩
  have sp := li.span_eq_top_of_card_eq_finrank' (by rw [(plane h).1]; rfl)
  have : (⟨x, hx⟩ : Wt A B C) ∈ Submodule.span ℝ (Set.range ![(⟨t, ht⟩ : Wt A B C), ⟨f, hf⟩]) := by
    rw [sp]; trivial
  rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at this
  obtain ⟨a, b, e⟩ := this
  exact ⟨a, b, (congrArg Subtype.val e).symm⟩

/-! ### Step 3 -/

/-- The sum of the vectors of the three balls. -/
def n (A B C : Ball) : F := vec A + vec B + vec C

/-- `t` and `y` have length 2 and the angle 60 degrees: their product is 2. -/
def Sixty (t y : F) : Prop := form t t = 4 ∧ form y y = 4 ∧ form t y = 2

/-- A ball that touches the three gives a vector of length 2 in `W`. -/
lemma t_mem {A B C S : Ball} (h : Three A B C) (hA : Touches S A) (hB : Touches S B)
    (hC : Touches S C) : vec S - n A B C ∈ Wt A B C ∧
      form (vec S - n A B C) (vec S - n A B C) = 4 := by
  obtain ⟨s1, s2, s3, ss⟩ := (tri h).sum
  rw [touches_iff] at hA hB hC
  constructor
  · refine mem_W.mpr ⟨?_, ?_, ?_⟩
    · rw [map_sub, LinearMap.sub_apply, hA, n, s1]; norm_num
    · rw [map_sub, LinearMap.sub_apply, hB, n, s2]; norm_num
    · rw [map_sub, LinearMap.sub_apply, hC, n, s3]; norm_num
  · have sn : form (vec S) (n A B C) = -3 := by
      rw [n, map_add, map_add, hA, hB, hC]; norm_num
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, form_self, sn,
      form_comm (n A B C), sn, n, ss]; norm_num

lemma t_next {A B C S T : Ball} (h : Three A B C) (hA : Touches S A) (hB : Touches S B)
    (hC : Touches S C) (kA : Touches T A) (kB : Touches T B) (kC : Touches T C)
    (hST : Touches S T) : Sixty (vec S - n A B C) (vec T - n A B C) := by
  refine ⟨(t_mem h hA hB hC).2, (t_mem h kA kB kC).2, ?_⟩
  obtain ⟨-, -, -, ss⟩ := (tri h).sum
  rw [touches_iff] at hA hB hC kA kB kC hST
  have sn : form (vec S) (n A B C) = -3 := by
    rw [n, map_add, map_add, hA, hB, hC]; norm_num
  have tn : form (vec T) (n A B C) = -3 := by
    rw [n, map_add, map_add, kA, kB, kC]; norm_num
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, hST, sn, form_comm (n A B C), tn,
    n, ss]; norm_num

/-- There are two vectors of this kind for each `t`, one on each side: two different ones have the
sum `t`. -/
lemma two_sides {A B C : Ball} (h : Three A B C) {t x y : F} (ht : t ∈ Wt A B C)
    (hx : x ∈ Wt A B C) (hy : y ∈ Wt A B C) (tx : Sixty t x) (ty : Sixty t y) (hne : x ≠ y) :
    x + y = t := by
  obtain ⟨tt, xx, txp⟩ := tx
  obtain ⟨-, yy, typ⟩ := ty
  -- the part of `x` orthogonal to `t`
  obtain ⟨f, hf⟩ : ∃ f, f = x - (1 / 2 : ℝ) • t := ⟨_, rfl⟩
  have tf : form t f = 0 := by rw [hf, map_sub, map_smul, txp, tt]; norm_num
  have ff : form f f = 3 := by
    simp only [hf, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, xx,
      tt, txp, form_comm x t]; norm_num
  obtain ⟨a, b, e⟩ := coordinates h ht (hf ▸ Submodule.sub_mem _ hx (Submodule.smul_mem _ _ ht)) hy
    (by rw [tt]; norm_num) (by rw [ff]; norm_num) tf
  have ha : a = 1 / 2 := by
    rw [e, map_add, map_smul, map_smul, tt, tf, smul_eq_mul, smul_eq_mul] at typ; linarith
  have hb : (b - 1) * (b + 1) = 0 := by
    rw [e] at yy
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, tt, tf,
      form_comm f t, ff, ha] at yy
    linarith
  rcases mul_eq_zero.mp hb with g | g
  · refine absurd ?_ hne
    rw [e, ha, show b = 1 by linarith, hf]; module
  · rw [e, ha, show b = -1 by linarith, hf]; module

/-! ### Step 4 -/

/-- A ring of balls around `A, B, C`: the balls `S 0, ..., S 6` of the statement. -/
structure Ring (A B C : Ball) (S : ℕ → Ball) : Prop where
  around : ∀ j ≤ 6, Touches (S j) A ∧ Touches (S j) B ∧ Touches (S j) C
  chain : ∀ j ≤ 5, Touches (S j) (S (j + 1))
  onward : ∀ j, 1 ≤ j → j ≤ 5 → S (j + 1) ≠ S (j - 1)

/-- The vector `t j` of the prose. -/
def t (A B C : Ball) (S : ℕ → Ball) (j : ℕ) : F := vec (S j) - n A B C

/-- The turn goes on in the same direction: `t (j + 2) = t (j + 1) - t j`, that is, `t (j + 1)` is
between its neighbours. -/
lemma turn {A B C : Ball} {S : ℕ → Ball} (h : Three A B C) (hS : Ring A B C S) {j : ℕ}
    (hj : j ≤ 4) : t A B C S (j + 2) = t A B C S (j + 1) - t A B C S j := by
  obtain ⟨a0, b0, c0⟩ := hS.around j (by omega)
  obtain ⟨a1, b1, c1⟩ := hS.around (j + 1) (by omega)
  obtain ⟨a2, b2, c2⟩ := hS.around (j + 2) (by omega)
  have back := t_next h a0 b0 c0 a1 b1 c1 (hS.chain j (by omega))
  have forth := t_next h a1 b1 c1 a2 b2 c2 (hS.chain (j + 1) (by omega))
  have ne := hS.onward (j + 1) (by omega) (by omega)
  have := two_sides h (t_mem h a1 b1 c1).1 (t_mem h a0 b0 c0).1 (t_mem h a2 b2 c2).1
    ⟨back.2.1, back.1, by rw [form_comm]; exact back.2.2⟩ forth
    fun e => ne (vec_injective (sub_left_injective e)).symm
  rw [t, t, t, ← this]; abel

/-- After three steps the vector is the opposite one. -/
lemma three_steps {A B C : Ball} {S : ℕ → Ball} (h : Three A B C) (hS : Ring A B C S) {j : ℕ}
    (hj : j ≤ 3) : t A B C S (j + 3) = -t A B C S j := by
  rw [turn h hS (j := j + 1) (by omega), turn h hS (j := j) (by omega)]; abel

/-- geo.circles.six-balls.proof. The balls are pairs of a centre and a positive radius, and
`Ring A B C S` are the three conditions on `S 0, ..., S 6`. -/
theorem six_balls {A B C : Ball} (h : Three A B C) {S : ℕ → Ball} (hS : Ring A B C S) :
    S 6 = S 0 ∧
    1 / (S 0).r + 1 / (S 3).r = 2 * (1 / A.r + 1 / B.r + 1 / C.r) ∧
    1 / (S 1).r + 1 / (S 4).r = 2 * (1 / A.r + 1 / B.r + 1 / C.r) ∧
    1 / (S 2).r + 1 / (S 5).r = 2 * (1 / A.r + 1 / B.r + 1 / C.r) := by
  have opposite {j : ℕ} (hj : j ≤ 3) :
      1 / (S j).r + 1 / (S (j + 3)).r = 2 * (1 / A.r + 1 / B.r + 1 / C.r) := by
    have e : vec (S j) + vec (S (j + 3)) = (2 : ℝ) • n A B C := by
      have := three_steps h hS hj
      rw [t, t] at this
      rw [sub_eq_iff_eq_add.mp this]; module
    exact congrArg Prod.fst e
  refine ⟨vec_injective ?_, opposite (by norm_num), opposite (by norm_num),
    opposite (by norm_num)⟩
  have a := three_steps h hS (j := 3) le_rfl
  rw [three_steps h hS (j := 0) (by norm_num), neg_neg] at a
  exact sub_left_injective a

end Arche.Lessons.Next.N10Circles.SixBalls
end
