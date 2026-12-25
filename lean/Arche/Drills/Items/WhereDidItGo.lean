import Arche.Drills.Items.ThreePoints
import Arche.Lessons.First.G1Affine.LinesWitnesses

set_option autoImplicit false

namespace Arche.Drills.Items.WhereDidItGo

/-!
Certificates for the drills of `library/drills/dev.geo.affine.lines.where-did-it-go.yaml`.

`line K P v` is the set of the points `P + t v`, and `IsLine K s` says that `s` is such a set with
`v ≠ 0`. `KeepsLines K K f` says that the image of every line is a line, and `IsAffine K f` that
`f (P + v) = f P + L v` with a linear map `L`. The definitions and the fundamental theorem of affine
geometry are in `Arche.Lessons.First.G1Affine.Lines` and `LinesConverse`.
-/

open Arche.Lessons.First.G1Affine.Lines Arche.Lessons.First.G1Affine.LinesConverse
  Arche.Lessons.First.G1Affine.LinesWitnesses

/-! ### Where is it now? -/

/-- A bijection of the real plane that is given by expressions of the first degree sends lines to
lines. -/
theorem keepsLines_of_degree_one (f : ℝ × ℝ → ℝ × ℝ) (a b c d p q : ℝ)
    (hf : Function.Bijective f)
    (h : ∀ x y, f (x, y) = (p + a * x + b * y, q + c * x + d * y)) : KeepsLines ℝ ℝ f :=
  keepsLines_of_affine hf (ThreePoints.isAffine_iff_eq.2 ⟨a, b, c, d, p, q, h⟩)

/-- `where-is-it`: a bijection of the real plane that sends lines to lines and has the three given
values sends `(1, 1)` to `(2, 5)` and `(2, -1)` to `(6, 0)`. It sends parallel lines to parallel
lines, from every point the step `(1, 0)` becomes `(2, 1)` and the step `(0, 1)` becomes `(-1, 3)`,
and there is exactly one such map. -/
theorem where_is_it :
    let Given (f : ℝ × ℝ → ℝ × ℝ) : Prop := Function.Bijective f ∧ KeepsLines ℝ ℝ f ∧
      f (0, 0) = (1, 1) ∧ f (1, 0) = (3, 2) ∧ f (0, 1) = (0, 4)
    (∀ f, Given f → f (1, 1) = (2, 5) ∧ f (2, -1) = (6, 0) ∧
      (∀ l m, Parallel ℝ l m → Parallel ℝ (f '' l) (f '' m)) ∧
      ∀ P, f (P + (1, 0)) = f P + (2, 1) ∧ f (P + (0, 1)) = f P + (-1, 3)) ∧
    ∃! f, Given f := by
  intro Given
  have key : ∀ f, Given f → f = fun p => (1 + 2 * p.1 - p.2, 1 + p.1 + 3 * p.2) := by
    rintro f ⟨hf, hl, h0, h1, h2⟩
    obtain ⟨a, b, c, d, p, q, h⟩ := ThreePoints.isAffine_iff_eq.1
      (claim_of_rigid (two_lt_of_infinite ℝ) aut_real f hf hl)
    rw [h, Prod.mk.injEq] at h0 h1 h2
    obtain ⟨h0, h0'⟩ := h0
    obtain ⟨h1, h1'⟩ := h1
    obtain ⟨h2, h2'⟩ := h2
    funext ⟨x, y⟩
    rw [h, Prod.mk.injEq]
    constructor
    · linear_combination (1 - x - y) * h0 + x * h1 + y * h2
    · linear_combination (1 - x - y) * h0' + x * h1' + y * h2'
  refine ⟨fun f hG => ⟨?_, ?_, fun l m h => step2 (two_lt_of_infinite ℝ) hG.1.1 hG.2.1 h,
    fun P => ⟨?_, ?_⟩⟩, _, ?_, key⟩
  · rw [key f hG]; norm_num
  · rw [key f hG]; norm_num
  · rw [key f hG]; ext <;> simp <;> ring
  · rw [key f hG]; ext <;> simp <;> ring
  · have hb : Function.Bijective
        fun p : ℝ × ℝ => (1 + 2 * p.1 - p.2, 1 + p.1 + 3 * p.2) := by
      refine ⟨fun p q h => ?_, fun p => ⟨((3 * p.1 + p.2 - 4) / 7, (2 * p.2 - p.1 - 1) / 7), ?_⟩⟩
      · simp only [Prod.mk.injEq] at h
        ext
        · linear_combination (3 * h.1 + h.2) / 7
        · linear_combination (2 * h.2 - h.1) / 7
      · ext <;> simp <;> ring
    refine ⟨hb, keepsLines_of_degree_one _ 2 (-1) 1 3 1 1 hb fun x y => ?_, ?_, ?_, ?_⟩
    · ext
      · simp; ring
      · simp
    all_goals norm_num

/-- If a line of the real plane contains `(a, b)` and `(c, d)`, which are different, then every
point `(x, y)` of it satisfies the equation of the line through these two points. -/
theorem on_line {s : Set (ℝ × ℝ)} (hs : IsLine ℝ s) {a b c d x y : ℝ} (hne : (a, b) ≠ (c, d))
    (h1 : (a, b) ∈ s) (h2 : (c, d) ∈ s) (h3 : (x, y) ∈ s) :
    (x - a) * (d - b) = (y - b) * (c - a) := by
  rw [line_unique hs hne h1 h2] at h3
  obtain ⟨t, ht⟩ := h3
  simp only [vsub_eq_sub, vadd_eq_add, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    Prod.mk.injEq] at ht
  rw [ht.1, ht.2]
  ring

/-- Every real number has exactly one third root. -/
theorem cube_bijective : Function.Bijective fun x : ℝ => x ^ 3 := by
  have hm : StrictMono fun x : ℝ => x ^ 3 := Odd.strictMono_pow (by decide)
  refine ⟨hm.injective, (continuous_pow 3).surjective (Filter.tendsto_pow_atTop (by decide)) ?_⟩
  refine Filter.tendsto_neg_atTop_iff.1 ?_
  refine ((Filter.tendsto_pow_atTop (α := ℝ) (n := 3) (by decide)).comp
    Filter.tendsto_neg_atBot_atTop).congr fun x => ?_
  simp only [Function.comp_apply]
  ring

/-- `which-keep-lines`: all five maps are bijections of the real plane. The first and the fourth send
every line to a line, as does every bijection that is given by expressions of the first degree. The
second sends the line `y = x` to the curve `x = y³`, the third sends the line `y = 0` to the parabola
`y = x²`, and these are not lines. The exchange of `(0, 0)` and `(0, 1)` sends no line through
`(0, 0)` that does not contain `(0, 1)` to a line; the line `y = x` keeps all points except
`(0, 0)`, and this point is missing in its image. -/
theorem which_keep_lines :
    let f₀ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + p.2, p.2 - 1)
    let f₁ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 ^ 3, p.2)
    let f₂ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + p.1 ^ 2)
    let f₃ : ℝ × ℝ → ℝ × ℝ := fun p => (-p.2, p.1)
    let f₄ : ℝ × ℝ → ℝ × ℝ := Equiv.swap (0, 0) (0, 1)
    let diagonal : Set (ℝ × ℝ) := {p | p.2 = p.1}
    let axis : Set (ℝ × ℝ) := {p | p.2 = 0}
    (Function.Bijective f₀ ∧ Function.Bijective f₁ ∧ Function.Bijective f₂ ∧
      Function.Bijective f₃ ∧ Function.Bijective f₄) ∧
    (KeepsLines ℝ ℝ f₀ ∧ ¬ KeepsLines ℝ ℝ f₁ ∧ ¬ KeepsLines ℝ ℝ f₂ ∧ KeepsLines ℝ ℝ f₃ ∧
      ¬ KeepsLines ℝ ℝ f₄) ∧
    (∀ (f : ℝ × ℝ → ℝ × ℝ) (a b c d p q : ℝ), Function.Bijective f →
      (∀ x y, f (x, y) = (p + a * x + b * y, q + c * x + d * y)) → KeepsLines ℝ ℝ f) ∧
    (IsLine ℝ diagonal ∧ IsLine ℝ axis) ∧
    (f₁ '' diagonal = {p | p.1 = p.2 ^ 3} ∧ ¬ IsLine ℝ (f₁ '' diagonal)) ∧
    (f₂ '' axis = {p | p.2 = p.1 ^ 2} ∧ ¬ IsLine ℝ (f₂ '' axis)) ∧
    ((∀ p ∈ diagonal, p.1 ≠ 0 → f₄ p = p) ∧ f₄ (0, 0) = (0, 1) ∧ (0, 0) ∉ f₄ '' diagonal) ∧
    ∀ s, IsLine ℝ s → (0, 0) ∈ s → (0, 1) ∉ s → ¬ IsLine ℝ (f₄ '' s) := by
  intro f₀ f₁ f₂ f₃ f₄ diagonal axis
  have cube : Function.Bijective fun x : ℝ => x ^ 3 :=
    cube_bijective
  have b0 : Function.Bijective f₀ := by
    refine ⟨fun p q h => ?_, fun p => ⟨(p.1 - p.2 - 1, p.2 + 1), ?_⟩⟩
    · simp only [f₀, Prod.mk.injEq] at h
      ext <;> linarith [h.1, h.2]
    · ext <;> simp [f₀]
  have b1 : Function.Bijective f₁ := cube.prodMap Function.bijective_id
  have b2 : Function.Bijective f₂ := by
    refine ⟨fun p q h => ?_, fun p => ⟨(p.1, p.2 - p.1 ^ 2), ?_⟩⟩
    · simp only [f₂, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h1] at h2
      exact Prod.ext h1 (add_right_cancel h2)
    · ext <;> simp [f₂]
  have b3 : Function.Bijective f₃ := by
    refine ⟨fun p q h => ?_, fun p => ⟨(p.2, -p.1), ?_⟩⟩
    · simp only [f₃, Prod.mk.injEq, neg_inj] at h
      exact Prod.ext h.2 h.1
    · ext <;> simp [f₃]
  have b4 : Function.Bijective f₄ := (Equiv.swap _ _).bijective
  have ld : IsLine ℝ diagonal := by
    refine ⟨(0, 0), (1, 1), by simp, ?_⟩
    ext ⟨x, y⟩
    constructor
    · intro h
      exact ⟨x, by simpa [diagonal] using h⟩
    · rintro ⟨t, ht⟩
      simp only [Prod.smul_mk, vadd_eq_add, Prod.mk_add_mk, Prod.mk.injEq] at ht
      exact ht.2.trans ht.1.symm
  have la : IsLine ℝ axis := by
    refine ⟨(0, 0), (1, 0), by simp, ?_⟩
    ext ⟨x, y⟩
    constructor
    · intro h
      exact ⟨x, by simpa [axis] using h⟩
    · rintro ⟨t, ht⟩
      simp only [Prod.smul_mk, vadd_eq_add, Prod.mk_add_mk, Prod.mk.injEq] at ht
      simpa [axis] using ht.2
  have i1 : f₁ '' diagonal = {p | p.1 = p.2 ^ 3} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨a, b⟩, h, e⟩
      simp only [f₁, Prod.mk.injEq] at e
      change b = a at h
      change x = y ^ 3
      rw [← e.1, ← e.2, h]
    · intro h
      exact ⟨(y, y), rfl, Prod.ext (Eq.symm h) rfl⟩
  have i2 : f₂ '' axis = {p | p.2 = p.1 ^ 2} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨a, b⟩, h, e⟩
      simp only [f₂, Prod.mk.injEq] at e
      change b = 0 at h
      change y = x ^ 2
      rw [← e.1, ← e.2, h, zero_add]
    · intro h
      exact ⟨(x, 0), rfl, Prod.ext rfl ((zero_add _).trans (Eq.symm h))⟩
  have n1 : ¬ IsLine ℝ (f₁ '' diagonal) := by
    rw [i1]
    intro h
    have := on_line h (a := 0) (b := 0) (c := 1) (d := 1) (x := 8) (y := 2) (by simp)
      (by simp) (by simp) (by norm_num)
    norm_num at this
  have n2 : ¬ IsLine ℝ (f₂ '' axis) := by
    rw [i2]
    intro h
    have := on_line h (a := 0) (b := 0) (c := 1) (d := 1) (x := 2) (y := 4) (by simp)
      (by simp) (by simp) (by norm_num)
    norm_num at this
  have h40 : f₄ (0, 0) = (0, 1) := Equiv.swap_apply_left _ _
  have h41 : f₄ (0, 1) = (0, 0) := Equiv.swap_apply_right _ _
  have n4 : ∀ s, IsLine ℝ s → (0, 0) ∈ s → (0, 1) ∉ s → ¬ IsLine ℝ (f₄ '' s) := by
    intro s hs h0 h1 h
    -- the line contains a point `v ≠ 0`, and `v` and `2 v` stay where they are
    obtain ⟨P, v, hv, rfl⟩ := hs
    rw [line_rebase h0] at h h1
    have fixed : ∀ t : ℝ, t ≠ 0 → t • v ∈ f₄ '' line ℝ ((0, 0) : ℝ × ℝ) v := by
      intro t ht
      have hm : t • v ∈ line ℝ ((0, 0) : ℝ × ℝ) v := ⟨t, by simp [← Prod.zero_eq_mk]⟩
      refine ⟨_, hm, Equiv.swap_apply_of_ne_of_ne (smul_ne_zero ht hv) fun e => h1 (e ▸ hm)⟩
    have m0 : ((0 : ℝ), (1 : ℝ)) ∈ f₄ '' line ℝ ((0, 0) : ℝ × ℝ) v :=
      ⟨_, self_mem_line _ _, h40⟩
    obtain ⟨x, y⟩ := v
    have m1 := fixed 1 one_ne_zero
    have m2 := fixed 2 two_ne_zero
    simp only [Prod.smul_mk, smul_eq_mul, one_mul] at m1 m2
    have hne : (x, y) ≠ (2 * x, 2 * y) := by
      intro e
      simp only [Prod.mk.injEq] at e
      exact hv (Prod.ext (by simp; linarith [e.1]) (by simp; linarith [e.2]))
    have hx : x = 0 := by linarith [on_line h hne m1 m2 m0]
    subst hx
    have hy : y ≠ 0 := by
      rintro rfl
      exact hv rfl
    exact h1 ⟨y⁻¹, by simp [hy]⟩
  refine ⟨⟨b0, b1, b2, b3, b4⟩, ⟨keepsLines_of_degree_one f₀ 1 1 0 1 0 (-1) b0 fun x y => ?_,
    fun h => n1 (h _ ld),
    fun h => n2 (h _ la), keepsLines_of_degree_one f₃ 0 (-1) 1 0 0 0 b3 fun x y => ?_,
    fun h => n4 _ ld rfl (by simp [diagonal]) (h _ ld)⟩,
    keepsLines_of_degree_one, ⟨ld, la⟩, ⟨i1, n1⟩, ⟨i2, n2⟩,
    ⟨fun p _ hp => ?_, h40, ?_⟩, n4⟩
  · simp only [f₀, Prod.mk.injEq]; constructor <;> ring
  · simp only [f₃, Prod.mk.injEq]; constructor <;> ring
  · exact Equiv.swap_apply_of_ne_of_ne (fun e => hp (by rw [e])) fun e => hp (by rw [e])
  · rintro ⟨p, hp, e⟩
    have : p = (0, 1) := b4.1 (e.trans h41.symm)
    rw [this] at hp
    simp [diagonal] at hp

/-! ### Numbers that move -/

/-- An automorphism of a field: a bijection to itself that respects sums and products. -/
def IsAut {F : Type*} [Field F] (f : F → F) : Prop :=
  Function.Bijective f ∧ (∀ x y, f (x + y) = f x + f y) ∧ ∀ x y, f (x * y) = f x * f y

/-- These maps are Mathlib's isomorphisms of the field with itself. -/
theorem isAut_iff {F : Type*} [Field F] {f : F → F} : IsAut f ↔ ∃ σ : F ≃+* F, ⇑σ = f :=
  ⟨fun ⟨h, ha, hm⟩ => ⟨{ Equiv.ofBijective f h with map_add' := ha, map_mul' := hm }, rfl⟩, by
    rintro ⟨σ, rfl⟩; exact ⟨σ.bijective, map_add σ, map_mul σ⟩⟩

/-- The field of all real numbers `a + b √d` with rational `a` and `b`. -/
def quad (d : ℕ) : Subfield ℝ where
  carrier := {x | ∃ a b : ℚ, x = a + b * √d}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    exact ⟨a + a', b + b', by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    have h : √(d : ℝ) * √d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
    exact ⟨a * a' + d * b * b', a * b' + b * a', by
      push_cast; linear_combination (b : ℝ) * b' * h⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    have h : √(d : ℝ) * √d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
    by_cases h0 : (a : ℝ) + b * √d = 0
    · exact ⟨0, 0, by simp [h0]⟩
    by_cases h1 : (a : ℝ) - b * √d = 0
    · have h2 : (a : ℝ) + b * √d = 2 * a := by linear_combination -h1
      exact ⟨(2 * a)⁻¹, 0, by rw [h2]; push_cast; ring⟩
    · have h2 : ((a : ℝ) + b * √d) * (a - b * √d) = a ^ 2 - d * b ^ 2 := by
        linear_combination -(b : ℝ) ^ 2 * h
      have h3 : (a : ℝ) ^ 2 - d * b ^ 2 ≠ 0 := h2 ▸ mul_ne_zero h0 h1
      refine ⟨a / (a ^ 2 - d * b ^ 2), -b / (a ^ 2 - d * b ^ 2), ?_⟩
      push_cast
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← div_self h3]
      linear_combination h2 / ((a : ℝ) ^ 2 - d * b ^ 2)

/-- The number `a + b √d`. -/
noncomputable def num (d : ℕ) (a b : ℚ) : quad d := ⟨a + b * √d, a, b, rfl⟩

section Quad
variable {d : ℕ}

theorem coe_num (a b : ℚ) : (num d a b : ℝ) = a + b * √d := rfl

theorem exists_num (x : quad d) : ∃ a b : ℚ, x = num d a b := by
  obtain ⟨_, a, b, rfl⟩ := x
  exact ⟨a, b, rfl⟩

theorem num_add (a b a' b' : ℚ) : num d a b + num d a' b' = num d (a + a') (b + b') :=
  Subtype.ext (by simp only [Subfield.coe_add, coe_num]; push_cast; ring)

theorem num_mul (a b a' b' : ℚ) :
    num d a b * num d a' b' = num d (a * a' + d * b * b') (a * b' + b * a') := by
  have h : √(d : ℝ) * √d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  exact Subtype.ext (by
    simp only [Subfield.coe_mul, coe_num]; push_cast; linear_combination (b : ℝ) * b' * h)

/-- If `√d` is irrational, the rational numbers `a` and `b` are determined by `a + b √d`. -/
theorem num_inj (hd : Irrational √d) {a b a' b' : ℚ} : num d a b = num d a' b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h1 : (a : ℝ) + b * √d = a' + b' * √d := congrArg Subtype.val h
  have hb : b = b' := by
    by_contra hne
    have h2 : (b : ℝ) - b' ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    refine hd ⟨(a' - a) / (b - b'), ?_⟩
    push_cast
    rw [div_eq_iff h2]
    linear_combination -h1
  subst hb
  exact ⟨by exact_mod_cast add_right_cancel h1, rfl⟩

/-- `σ` is the map `a + b √d ↦ a - b √d`. -/
def ChangesSign (σ : quad d → quad d) : Prop := ∀ a b : ℚ, σ (num d a b) = num d a (-b)

/-- If `√d` is irrational, there is exactly one map with this property. -/
theorem existsUnique_changesSign (hd : Irrational √d) :
    ∃! σ : quad d → quad d, ChangesSign σ := by
  choose a b h using exists_num (d := d)
  refine ⟨fun x => num d (a x) (-b x), fun p q => ?_, fun σ hσ => funext fun x => ?_⟩
  · obtain ⟨h1, h2⟩ := (num_inj hd).1 (h (num d p q))
    simp only [← h1, ← h2]
  · conv_lhs => rw [h x]
    exact hσ _ _

/-- The map `a + b √d ↦ a - b √d` is a bijection and respects sums and products. -/
theorem ChangesSign.isAut {σ : quad d → quad d} (h : ChangesSign σ) : IsAut σ := by
  have h2 : ∀ x, σ (σ x) = x := by
    intro x
    obtain ⟨a, b, rfl⟩ := exists_num x
    rw [h, h, neg_neg]
  refine ⟨Function.Involutive.bijective h2, fun x y => ?_, fun x y => ?_⟩ <;>
    obtain ⟨a, b, rfl⟩ := exists_num x <;> obtain ⟨a', b', rfl⟩ := exists_num y
  · rw [num_add, h, h, h, num_add, neg_add]
  · rw [num_mul, h, h, h, num_mul]
    congr 1 <;> ring

end Quad

theorem irr2 : Irrational √((2 : ℕ) : ℝ) := by exact_mod_cast irrational_sqrt_two

theorem irr3 : Irrational √((3 : ℕ) : ℝ) := Nat.prime_three.irrational_sqrt

/-- `move-a-quotient`: the map `σ (a + b √2) = a - b √2` of the field of these numbers exists, is
unique, and respects sums, products and quotients. The image of `1 / (1 + √2)` is `a + b √2` with
rational `a`, `b` exactly for `a = -1`, `b = -1`. It is `1 / (1 - √2)`, the number itself is about
`0.41`, and its image about `-2.41`. -/
theorem move_a_quotient :
    (∃! σ : quad 2 → quad 2, ChangesSign σ) ∧
    ∀ σ : quad 2 → quad 2, ChangesSign σ →
      IsAut σ ∧ σ 1 = 1 ∧ (∀ x y, σ (x / y) = σ x / σ y) ∧
      (∀ a b : ℚ, σ (1 / num 2 1 1) = num 2 a b ↔ a = -1 ∧ b = -1) ∧
      ((1 / num 2 1 1 : quad 2) : ℝ) = 1 / (1 + √2) ∧
      ((σ (1 / num 2 1 1) : quad 2) : ℝ) = 1 / (1 - √2) ∧
      (1 - √2) * (1 + √2) = -1 ∧
      |1 / (1 + √2) - 0.41| < 0.005 ∧ |1 / (1 - √2) - (-2.41)| < 0.005 := by
  refine ⟨existsUnique_changesSign irr2, fun σ hσ => ?_⟩
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have l1 : 1.4142 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have l2 : √2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : (1 - √2) * (1 + √2) = -1 := by linear_combination -hs
  have e1 : 1 / (1 + √2) = √2 - 1 := by
    rw [div_eq_iff (by linarith)]; linear_combination -hs
  have e2 : 1 / (1 - √2) = -1 - √2 := by
    rw [div_eq_iff (by linarith)]; linear_combination -hs
  have inv : 1 / num 2 1 1 = num 2 (-1) 1 := by
    apply Subtype.ext
    simp only [Subfield.coe_div, Subfield.coe_one, coe_num]
    push_cast
    rw [one_mul, e1]
    ring
  obtain ⟨τ, rfl⟩ := isAut_iff.1 hσ.isAut
  refine ⟨hσ.isAut, map_one τ, map_div₀ τ, fun a b => ?_, ?_, ?_, hp, ?_, ?_⟩
  · rw [inv, hσ, num_inj irr2]
    exact and_congr eq_comm eq_comm
  · simp only [Subfield.coe_div, Subfield.coe_one, coe_num]
    push_cast
    rw [one_mul]
  · rw [inv, hσ, e2, coe_num]
    push_cast
    ring
  · rw [e1, abs_lt]; constructor <;> linarith
  · rw [e2, abs_lt]; constructor <;> linarith

/-- `which-are-automorphisms`: all five maps are bijections. Conjugation of the complex numbers and
the identity of the rational numbers respect sums and products. `x ↦ -x` and `x ↦ 2 x` respect sums,
but not the product `1 · 1 = 1`, and `x ↦ x³` respects products, but not the sum `1 + 1 = 2`. -/
theorem which_are_automorphisms :
    let conj : ℂ → ℂ := fun z => star z
    let minus : ℝ → ℝ := fun x => -x
    let cube : ℝ → ℝ := fun x => x ^ 3
    let same : ℚ → ℚ := fun x => x
    let double : ℚ → ℚ := fun x => 2 * x
    (Function.Bijective conj ∧ Function.Bijective minus ∧ Function.Bijective cube ∧
      Function.Bijective same ∧ Function.Bijective double) ∧
    (IsAut conj ∧ ¬ IsAut minus ∧ ¬ IsAut cube ∧ IsAut same ∧ ¬ IsAut double) ∧
    ((∀ x y, minus (x + y) = minus x + minus y) ∧ minus (1 * 1) ≠ minus 1 * minus 1) ∧
    ((∀ x y, cube (x * y) = cube x * cube y) ∧ cube (1 + 1) ≠ cube 1 + cube 1) ∧
    ((∀ x y, double (x + y) = double x + double y) ∧ double 1 ≠ 1 ∧
      double (1 * 1) ≠ double 1 * double 1) := by
  intro conj minus cube same double
  have hc : IsAut conj := isAut_iff.2 ⟨conjAut, rfl⟩
  have hs : IsAut same := isAut_iff.2 ⟨RingEquiv.refl ℚ, rfl⟩
  have hm : minus (1 * 1) ≠ minus 1 * minus 1 := by norm_num [minus]
  have h3 : cube (1 + 1) ≠ cube 1 + cube 1 := by norm_num [cube]
  have h2 : double (1 * 1) ≠ double 1 * double 1 := by norm_num [double]
  refine ⟨⟨hc.1, neg_bijective, cube_bijective, hs.1, mulLeft_bijective₀ 2 two_ne_zero⟩,
    ⟨hc, fun h => hm (h.2.2 1 1), fun h => h3 (h.2.1 1 1), hs, fun h => h2 (h.2.2 1 1)⟩,
    ⟨fun x y => neg_add x y, hm⟩, ⟨fun x y => mul_pow x y 3, h3⟩,
    ⟨fun x y => mul_add 2 x y, by norm_num [double], h2⟩⟩

/-- An automorphism fixes `1` and all rational numbers. -/
theorem IsAut.fix {F : Type*} [Field F] [CharZero F] {f : F → F} (hf : IsAut f) :
    f 1 = 1 ∧ ∀ r : ℚ, f r = r := by
  obtain ⟨σ, rfl⟩ := isAut_iff.1 hf
  exact ⟨map_one σ, fix_rat σ⟩

/-- `how-many-automorphisms`: the rational numbers have one automorphism, the numbers `a + b √3` have
two, and the real numbers have one. An automorphism of a field that contains the rational numbers
fixes `1` and all rational numbers. In the second field it sends `√3` to `√3` or `-√3`, and it is the
identity or changes the sign of `b`. In the real numbers it respects the order. -/
theorem how_many_automorphisms :
    {f : ℚ → ℚ | IsAut f}.ncard = 1 ∧ {f : quad 3 → quad 3 | IsAut f}.ncard = 2 ∧
    {f : ℝ → ℝ | IsAut f}.ncard = 1 ∧
    (∀ (F : Type*) [Field F] [CharZero F] (f : F → F), IsAut f → f 1 = 1 ∧ ∀ r : ℚ, f r = r) ∧
    (∀ f : quad 3 → quad 3, IsAut f →
      f (num 3 0 1) ^ 2 = 3 ∧ (f (num 3 0 1) = num 3 0 1 ∨ f (num 3 0 1) = -num 3 0 1)) ∧
    (∀ f : quad 3 → quad 3, IsAut f ↔ f = id ∨ ChangesSign f) ∧
    (∀ x : ℝ, 0 < x → ∃ y, y ≠ 0 ∧ x = y ^ 2) ∧
    (∀ f : ℝ → ℝ, IsAut f → StrictMono f ∧ f = id) := by
  have hid : ∀ (F : Type) [Field F], IsAut (id : F → F) :=
    fun F _ => isAut_iff.2 ⟨RingEquiv.refl F, rfl⟩
  have hs : num 3 0 1 ^ 2 = 3 := by
    have h : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Subtype.ext
    simp [coe_num, h]
    rfl
  have root : ∀ f : quad 3 → quad 3, IsAut f →
      f (num 3 0 1) ^ 2 = 3 ∧ (f (num 3 0 1) = num 3 0 1 ∨ f (num 3 0 1) = -num 3 0 1) := by
    intro f hf
    obtain ⟨σ, rfl⟩ := isAut_iff.1 hf
    have h1 : σ (num 3 0 1) ^ 2 = 3 := by
      rw [← map_pow, hs]
      exact map_ofNat σ 3
    exact ⟨h1, sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans hs.symm)⟩
  have split : ∀ a b : ℚ, num 3 a b = (a : quad 3) + (b : quad 3) * num 3 0 1 := fun a b =>
    Subtype.ext (by simp [coe_num])
  have two : ∀ f : quad 3 → quad 3, IsAut f ↔ f = id ∨ ChangesSign f := by
    intro f
    refine ⟨fun hf => ?_, ?_⟩
    · have hr := hf.fix.2
      have key : ∀ a b : ℚ, f (num 3 a b) = a + b * f (num 3 0 1) := fun a b => by
        rw [split, hf.2.1, hf.2.2, hr, hr]
      rcases (root f hf).2 with h | h
      · left
        funext x
        obtain ⟨a, b, rfl⟩ := exists_num x
        rw [key, h, ← split, id]
      · right
        intro a b
        rw [key, h, split a (-b)]
        push_cast
        ring
    · rintro (rfl | h)
      · exact hid _
      · exact h.isAut
  have real : ∀ f : ℝ → ℝ, IsAut f → StrictMono f ∧ f = id := by
    intro f hf
    obtain ⟨σ, rfl⟩ := isAut_iff.1 hf
    exact ⟨fun _ _ => aut_real_lt σ, by rw [aut_real σ]; rfl⟩
  refine ⟨?_, ?_, ?_, fun _ _ _ _ => IsAut.fix, root, two, fun x hx => ?_, real⟩
  · rw [Set.ncard_eq_one]
    refine ⟨id, Set.eq_singleton_iff_unique_mem.2 ⟨hid ℚ, fun f hf => ?_⟩⟩
    exact funext fun r => by simpa using hf.fix.2 r
  · obtain ⟨σ, hσ, hu⟩ := existsUnique_changesSign irr3
    rw [Set.ncard_eq_two]
    refine ⟨id, σ, fun h => ?_, ?_⟩
    · have h1 := hσ 0 1
      rw [← h, id, num_inj irr3] at h1
      norm_num at h1
    · ext f
      exact (two f).trans (or_congr Iff.rfl ⟨hu f, fun h => h ▸ hσ⟩)
  · rw [Set.ncard_eq_one]
    exact ⟨id, Set.eq_singleton_iff_unique_mem.2 ⟨hid ℝ, fun f hf => (real f hf).2⟩⟩
  · exact ⟨√x, (Real.sqrt_pos.2 hx).ne', (Real.sq_sqrt hx.le).symm⟩

/-- `R` lies between `P` and `Q`, and is different from them: `R = P + t (Q - P)` with `0 < t < 1`. -/
def Between (P R Q : quad 2 × quad 2) : Prop :=
  ∃ t : quad 2, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ R = P + t • (Q - P)

/-- `R` lies between `P` and `Q` or is one of them. -/
def BetweenOrEqual (P R Q : quad 2 × quad 2) : Prop :=
  ∃ t : quad 2, 0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 ∧ R = P + t • (Q - P)

/-- The distance of two points of the plane over the numbers `a + b √2`. -/
noncomputable def distance (P Q : quad 2 × quad 2) : ℝ :=
  √(((P.1 : ℝ) - Q.1) ^ 2 + ((P.2 : ℝ) - Q.2) ^ 2)

/-- `what-survives`: the map `f (x, y) = (σ x, σ y)` sends midpoints to midpoints, lines to lines,
parallel lines to parallel lines, and the points with `x² + y² = 1` to such points (and no others).
It does not respect the order on a line: `(√2, 0)` lies between `(0, 0)` and `(2, 0)`, but its image
does not. And the points `(0, 0)` and `(1 + √2, 0)` have the distance `1 + √2`, and their images the
distance `√2 - 1`, which is a different number. -/
theorem what_survives (σ : quad 2 → quad 2) (hσ : ChangesSign σ) :
    let f : quad 2 × quad 2 → quad 2 × quad 2 := fun P => (σ P.1, σ P.2)
    let K := quad 2
    (∀ P Q : K × K, f ((1 / 2 : K) • (P + Q)) = (1 / 2 : K) • (f P + f Q)) ∧
    (KeepsLines K K f ∧ ∀ l m : Set (K × K), Parallel K l m → Parallel K (f '' l) (f '' m)) ∧
    (¬ (∀ P R Q, Between P R Q → BetweenOrEqual (f P) (f R) (f Q)) ∧
      Between (0, 0) (num 2 0 1, 0) (2, 0) ∧
      ¬ BetweenOrEqual (f (0, 0)) (f (num 2 0 1, 0)) (f (2, 0))) ∧
    (∀ P : K × K, P.1 ^ 2 + P.2 ^ 2 = 1 ↔ (f P).1 ^ 2 + (f P).2 ^ 2 = 1) ∧
    (¬ (∀ P Q, distance (f P) (f Q) = distance P Q) ∧
      distance (0, 0) (num 2 1 1, 0) = 1 + √2 ∧
      distance (f (0, 0)) (f (num 2 1 1, 0)) = √2 - 1 ∧ √2 - 1 ≠ 1 + √2) := by
  intro f K
  obtain ⟨τ, rfl⟩ := isAut_iff.1 hσ.isAut
  have hf : f = both τ := rfl
  have l0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have l1 : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have l2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : τ 2 = 2 := map_ofNat τ 2
  have b1 : Between (0, 0) (num 2 0 1, 0) (2, 0) := by
    refine ⟨num 2 0 (1 / 2), ?_, ?_, ?_⟩
    · rw [coe_num]; push_cast; linarith
    · rw [coe_num]; push_cast; linarith
    · ext
      · have h4 : ((2 : quad 2) : ℝ) = 2 := rfl
        simp [coe_num, h4]
        ring
      · simp
  have b2 : ¬ BetweenOrEqual (f (0, 0)) (f (num 2 0 1, 0)) (f (2, 0)) := by
    rintro ⟨t, ht, -, h⟩
    have h3 := congrArg (fun P : K × K => ((P.1 : K) : ℝ)) h
    simp only [f, map_zero, h2, hσ 0 1, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, sub_zero,
      zero_add, smul_eq_mul, Subfield.coe_mul, coe_num] at h3
    push_cast at h3
    have h4 : ((2 : quad 2) : ℝ) = 2 := rfl
    rw [h4] at h3
    linarith
  have d1 : distance (0, 0) (num 2 1 1, 0) = 1 + √2 := by
    rw [distance, ← Real.sqrt_sq (by linarith : 0 ≤ 1 + √2)]
    congr 1
    simp only [coe_num, Subfield.coe_zero]
    push_cast
    ring
  have d2 : distance (f (0, 0)) (f (num 2 1 1, 0)) = √2 - 1 := by
    rw [distance, ← Real.sqrt_sq (by linarith : 0 ≤ √2 - 1)]
    congr 1
    simp only [f, map_zero, hσ 1 1, coe_num, Subfield.coe_zero]
    push_cast
    ring
  have dn : √2 - 1 ≠ 1 + √2 := by intro h; linarith
  have : CharZero K := inferInstance
  have hl : KeepsLines K K f := both_keepsLines τ
  refine ⟨fun P Q => ?_, ⟨hl, fun l m => step2 (two_lt_of_infinite K) (both_bijective τ).1 hl⟩,
    ⟨fun h => b2 (h _ _ _ b1), b1, b2⟩, fun P => ?_, ⟨fun h => dn ?_, d1, d2, dn⟩⟩
  · ext1 <;> simp [f, h2, mul_add]
  · change _ ↔ τ P.1 ^ 2 + τ P.2 ^ 2 = 1
    rw [← map_pow, ← map_pow, ← map_add, map_eq_one_iff τ τ.injective]
  · rw [← d1, ← d2, h]

/-! ### With few numbers -/

section FewNumbers
variable {K : Type*} [Field K]

/-- The line through `P` with the slope `m`, and for `none` the vertical line through `P`. -/
def lineOfSlope (P : K × K) : Option K → Set (K × K)
  | some m => line K P (1, m)
  | none => line K P (0, 1)

/-- The lines through `P` are the lines with a slope and the vertical line, each of them once. -/
theorem lineOfSlope_bijOn (P : K × K) :
    Set.BijOn (lineOfSlope P) Set.univ {s | IsLine K s ∧ P ∈ s} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | m) -
    · exact ⟨⟨P, (0, 1), by simp, rfl⟩, self_mem_line _ _⟩
    · exact ⟨⟨P, (1, m), by simp, rfl⟩, self_mem_line _ _⟩
  · have key : ∀ v w : K × K, line K P v = line K P w → ∃ t : K, v = t • w := fun v w h => by
      obtain ⟨t, ht⟩ := h ▸ vadd_mem_line (K := K) P v
      exact ⟨t, vadd_right_cancel _ ht⟩
    rintro (_ | m) - (_ | n) - h
    · rfl
    · obtain ⟨t, ht⟩ := key _ _ h
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at ht
      obtain ⟨h1, h2⟩ := ht
      rw [← h1, zero_mul] at h2
      exact absurd h2 one_ne_zero
    · obtain ⟨t, ht⟩ := key _ _ h
      simp at ht
    · obtain ⟨t, ht⟩ := key _ _ h
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at ht
      obtain ⟨h1, h2⟩ := ht
      rw [← h1, one_mul] at h2
      rw [h2]
  · rintro s ⟨⟨Q, ⟨x, y⟩, hv, rfl⟩, hP⟩
    rw [line_rebase hP]
    by_cases hx : x = 0
    · subst hx
      have hy : y ≠ 0 := fun h => hv (by rw [h]; rfl)
      refine ⟨none, trivial, ?_⟩
      rw [lineOfSlope, ← line_smul P (0, 1) hy]
      simp
    · refine ⟨some (y / x), trivial, ?_⟩
      rw [lineOfSlope, ← line_smul P (1, y / x) hx]
      simp [mul_div_cancel₀ _ hx]

/-- Over a field with `q` elements, `q + 1` lines go through a point of the plane. -/
theorem card_lines [Finite K] (P : K × K) :
    {s | IsLine K s ∧ P ∈ s}.ncard = Nat.card K + 1 := by
  have h := lineOfSlope_bijOn P
  rw [← h.image_eq, h.injOn.ncard_image, Set.ncard_univ, Finite.card_option]

/-- A point on each line with the direction `o`: `(0, c)` if `o` is a slope, `(c, 0)` for the vertical
lines. -/
def basePoint : Option K → K → K × K
  | some _, c => (0, c)
  | none, c => (c, 0)

/-- Every point lies on exactly one of the lines with a given direction. -/
theorem existsUnique_base (o : Option K) (P : K × K) :
    ∃! c, P ∈ lineOfSlope (basePoint o c) o := by
  obtain ⟨x, y⟩ := P
  rcases o with _ | m
  · refine ⟨x, ⟨y, by simp [basePoint]⟩, ?_⟩
    rintro c ⟨t, ht⟩
    simpa [basePoint] using (congrArg Prod.fst ht).symm
  · refine ⟨y - x * m, ⟨x, by simp [basePoint]⟩, ?_⟩
    rintro c ⟨t, ht⟩
    simp only [basePoint, vadd_eq_add, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero,
      Prod.mk.injEq] at ht
    rw [ht.1, ht.2, add_sub_cancel_left]

theorem self_mem_lineOfSlope (P : K × K) (o : Option K) : P ∈ lineOfSlope P o := by
  cases o <;> exact self_mem_line _ _

theorem isLine_lineOfSlope (P : K × K) (o : Option K) : IsLine K (lineOfSlope P o) :=
  ((lineOfSlope_bijOn P).mapsTo (Set.mem_univ o)).1

theorem lineOfSlope_rebase {P Q : K × K} {o : Option K} (h : Q ∈ lineOfSlope P o) :
    lineOfSlope P o = lineOfSlope Q o := by
  cases o <;> exact line_rebase h

/-- Each line of the plane is given by its direction and one number, and by only one such pair. -/
theorem all_bijOn :
    Set.BijOn (fun p : Option K × K => lineOfSlope (basePoint p.1 p.2) p.1) Set.univ
      {s | IsLine K s} := by
  refine ⟨fun p _ => isLine_lineOfSlope _ _, ?_, ?_⟩
  · rintro ⟨o, c⟩ - ⟨o', c'⟩ - h
    change lineOfSlope (basePoint o c) o = lineOfSlope (basePoint o' c') o' at h
    have h1 : basePoint o' c' ∈ lineOfSlope (basePoint o c) o :=
      h ▸ self_mem_lineOfSlope _ _
    obtain rfl : o = o' := (lineOfSlope_bijOn (basePoint o' c')).injOn trivial trivial
      ((lineOfSlope_rebase h1).symm.trans h)
    rw [(existsUnique_base o _).unique h1 (self_mem_lineOfSlope _ _)]
  · intro s hs
    obtain ⟨P, v, hv, rfl⟩ := hs
    obtain ⟨o, -, ho⟩ := (lineOfSlope_bijOn P).surjOn
      ⟨⟨P, v, hv, rfl⟩, self_mem_line (K := K) P v⟩
    obtain ⟨c, hc, -⟩ := existsUnique_base o P
    exact ⟨(o, c), trivial, (lineOfSlope_rebase hc).trans ho⟩

/-- The parallels of a line with the direction `o` are the lines with this direction. -/
theorem parallel_iff {P : K × K} {o : Option K} {m : Set (K × K)} :
    Parallel K (lineOfSlope P o) m ↔ ∃ c, lineOfSlope (basePoint o c) o = m := by
  have dir : ∃ d : K × K, d ≠ 0 ∧ ∀ Q, lineOfSlope Q o = line K Q d := by
    cases o
    exacts [⟨(0, 1), by simp, fun _ => rfl⟩, ⟨(1, _), by simp, fun _ => rfl⟩]
  obtain ⟨d, hd, hdir⟩ := dir
  constructor
  · rintro ⟨A, B, v, hv, h1, rfl⟩
    have hA : A ∈ lineOfSlope P o := h1 ▸ self_mem_line A v
    rw [lineOfSlope_rebase hA, hdir] at h1
    obtain ⟨t, ht⟩ := h1 ▸ vadd_mem_line (K := K) A v
    have ht' : v = t • d := vadd_right_cancel _ ht
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hv (by rw [ht', zero_smul])
    obtain ⟨c, hc, -⟩ := existsUnique_base o B
    exact ⟨c, by rw [lineOfSlope_rebase hc, hdir, ht', line_smul B d ht0]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨P, _, d, hd, hdir _, hdir _⟩

/-- Every line has as many points as the field has elements. -/
theorem card_line {s : Set (K × K)} (hs : IsLine K s) : s.ncard = Nat.card K := by
  obtain ⟨Q, v, hv, rfl⟩ := hs
  have : line K Q v = Set.range fun t : K => t • v +ᵥ Q := by
    ext R; exact exists_congr fun t => eq_comm
  rw [this, Set.ncard_range_of_injective fun s t h =>
    smul_left_injective K hv (vadd_right_cancel _ h)]

/-- A finite set with `n` elements has `n (n - 1) / 2` pairs of different elements. -/
theorem card_pairs {X : Type*} [Finite X] (s : Set X) :
    {e : Set X | e ⊆ s ∧ e.ncard = 2}.ncard = s.ncard * (s.ncard - 1) / 2 := by
  classical
  have := Fintype.ofFinite X
  have h : {e : Set X | e ⊆ s ∧ e.ncard = 2} =
      (fun t : Finset X => (t : Set X)) '' (s.toFinset.powersetCard 2 : Set (Finset X)) := by
    ext e
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨e.toFinset, ?_, by simp⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Set.toFinset_subset_toFinset.2 h1, by rw [← Set.ncard_eq_toFinset_card', h2]⟩
    · rintro ⟨t, ht, rfl⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard] at ht
      exact ⟨fun x hx => Set.mem_toFinset.1 (ht.1 hx), by rw [Set.ncard_coe_finset, ht.2]⟩
  rw [h, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
    Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card', Nat.choose_two_right]

/-- Over a field with `q` elements the plane has `q (q + 1)` lines. -/
theorem card_all_lines [Finite K] : {s : Set (K × K) | IsLine K s}.ncard =
    Nat.card K * (Nat.card K + 1) := by
  have h := all_bijOn (K := K)
  rw [← h.image_eq, h.injOn.ncard_image, Set.ncard_univ, Nat.card_prod, Finite.card_option,
    mul_comm]

/-- `all-lines-of-a-plane`: the plane over a field with `q` elements has `q (q + 1)` lines, so `12`
for `q = 3` and `30` for `q = 5`, and there are such fields. Through each point there are `q + 1`
lines, one for each slope and the vertical one. Each line has `q` points and `q` parallels, itself
included, and each of the `q²` points is on exactly one of these. There are `q² (q² - 1) / 2` pairs of
points, each on exactly one line, and every line has `q (q - 1) / 2` of them, which gives the same
number of lines. -/
theorem all_lines_of_a_plane :
    (∀ (K : Type*) [Field K], Nat.card K = 3 → {s : Set (K × K) | IsLine K s}.ncard = 12) ∧
    (∀ (K : Type*) [Field K], Nat.card K = 5 → {s : Set (K × K) | IsLine K s}.ncard = 30) ∧
    (Nat.card (ZMod 3) = 3 ∧ Nat.card (ZMod 5) = 5) ∧
    ∀ (K : Type*) [Field K] [Finite K], let q := Nat.card K
      {s : Set (K × K) | IsLine K s}.ncard = q * (q + 1) ∧
      (∀ P : K × K, {s | IsLine K s ∧ P ∈ s}.ncard = q + 1 ∧
        Set.BijOn (lineOfSlope P) Set.univ {s | IsLine K s ∧ P ∈ s}) ∧
      Nat.card (K × K) = q ^ 2 ∧
      (∀ s : Set (K × K), IsLine K s → s.ncard = q ∧ Parallel K s s ∧
        {m | Parallel K s m}.ncard = q ∧ ∀ P : K × K, ∃! m, Parallel K s m ∧ P ∈ m) ∧
      {e : Set (K × K) | e.ncard = 2}.ncard = q ^ 2 * (q ^ 2 - 1) / 2 ∧
      (∀ s : Set (K × K), IsLine K s →
        {e : Set (K × K) | e ⊆ s ∧ e.ncard = 2}.ncard = q * (q - 1) / 2) ∧
      (∀ e : Set (K × K), e.ncard = 2 → ∃! s : Set (K × K), IsLine K s ∧ e ⊆ s) ∧
      q ^ 2 * (q ^ 2 - 1) / 2 / (q * (q - 1) / 2) = q * (q + 1) := by
  refine ⟨fun K _ hK => ?_, fun K _ hK => ?_, ⟨Nat.card_zmod 3, Nat.card_zmod 5⟩,
    fun K _ _ => ⟨card_all_lines, fun P => ⟨card_lines P, lineOfSlope_bijOn P⟩, ?_,
      fun s hs => ⟨card_line hs, ?_⟩, ?_, fun s hs => ?_, fun e he => ?_, ?_⟩⟩
  · have := Nat.finite_of_card_ne_zero (α := K) (by rw [hK]; norm_num)
    rw [card_all_lines, hK]
  · have := Nat.finite_of_card_ne_zero (α := K) (by rw [hK]; norm_num)
    rw [card_all_lines, hK]
  · rw [Nat.card_prod, sq]
  · obtain ⟨⟨o, c⟩, -, rfl⟩ := all_bijOn.surjOn hs
    refine ⟨parallel_iff.2 ⟨c, rfl⟩, ?_, fun P => ?_⟩
    · have h : {m | Parallel K (lineOfSlope (basePoint o c) o) m} =
          Set.range fun c => lineOfSlope (basePoint o c) o := by
        ext m
        exact parallel_iff
      change {m | Parallel K (lineOfSlope (basePoint o c) o) m}.ncard = _
      rw [h, Set.ncard_range_of_injective]
      intro a b hab
      exact congrArg Prod.snd (all_bijOn.injOn (Set.mem_univ (o, a)) (Set.mem_univ (o, b)) hab)
    · obtain ⟨a, ha, hu⟩ := existsUnique_base o P
      refine ⟨_, ⟨parallel_iff.2 ⟨a, rfl⟩, ha⟩, ?_⟩
      rintro m ⟨hm, hP⟩
      obtain ⟨b, rfl⟩ := parallel_iff.1 hm
      rw [hu b hP]
  · have h := card_pairs (Set.univ : Set (K × K))
    simpa [Set.ncard_univ, Nat.card_prod, ← sq] using h
  · rw [card_pairs, card_line hs]
  · obtain ⟨A, B, hAB, rfl⟩ := Set.ncard_eq_two.1 he
    refine ⟨line K A (B -ᵥ A), ⟨isLine_through hAB, ?_⟩, fun s h => ?_⟩
    · rintro R (rfl | rfl)
      exacts [self_mem_line _ _, mem_through_right _ _]
    · exact line_unique h.1 hAB (h.2 (by simp)) (h.2 (by simp))
  · have h1 : 1 < Nat.card K := Finite.one_lt_card
    obtain ⟨r, hr⟩ : ∃ r, Nat.card K = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    obtain ⟨k, hk⟩ : 2 ∣ (r + 1) * r := by
      rw [mul_comm]; exact (Nat.even_mul_succ_self r).two_dvd
    have hr0 : 0 < r := by omega
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · have := Nat.mul_pos (by omega : 0 < r + 1) hr0
        omega
      · exact h
    have e : (r + 1) ^ 2 * ((r + 1) ^ 2 - 1) = 2 * (k * ((r + 1) * (r + 1 + 1))) := by
      rw [show (r + 1) ^ 2 - 1 = r * (r + 2) by
        rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow 2 (r + 1) (by omega))]; ring]
      linear_combination ((r + 1) * (r + 2)) * hk
    rw [hr, e, Nat.add_sub_cancel, hk, Nat.mul_div_cancel_left _ two_pos,
      Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ hk0]

end FewNumbers

section TwoElements

/-- The four points lie in one plane of the space `K³` over the field `K` with two elements. -/
def InOnePlane (A B C D : Cube) : Prop :=
  ∃ P v w : Cube, LinearIndependent (ZMod 2) ![v, w] ∧ A ∈ plane (ZMod 2) P v w ∧
    B ∈ plane (ZMod 2) P v w ∧ C ∈ plane (ZMod 2) P v w ∧ D ∈ plane (ZMod 2) P v w

/-- Over the field with two elements, two vectors are independent if they are different from each
other and from `0`. -/
theorem indep_two {v w : Cube} :
    LinearIndependent (ZMod 2) ![v, w] ↔ v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w := by
  rw [LinearIndependent.pair_iff]
  revert v w
  decide +kernel

/-- The points of the plane through `P` with the directions `v` and `w`. -/
theorem plane_two (P v w : Cube) :
    plane (ZMod 2) P v w = {P, v + P, w + P, v + w + P} := by
  have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  ext R
  constructor
  · rintro ⟨x, y, rfl⟩
    rcases two x with rfl | rfl <;> rcases two y with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp⟩

/-- Four points are in one plane exactly when two of the first three are equal, or the fourth is one
of the points `A`, `B`, `C`, `A + B + C`. -/
theorem inOnePlane_iff {A B C D : Cube} : ¬ InOnePlane A B C D ↔
    B ≠ A ∧ C ≠ A ∧ C ≠ B ∧ D ≠ A ∧ D ≠ B ∧ D ≠ C ∧ D ≠ A + B + C := by
  have hP : ∀ P : Cube, P + P = 0 := by decide +kernel
  constructor
  · intro h
    by_contra hn
    apply h
    -- the plane through `A` with two directions that give the other points
    have two : ∀ a b : Cube, ∃ v w : Cube, (v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w) ∧
        a ∈ [0, v, w, v + w] ∧ b ∈ [0, v, w, v + w] ∧ a + b ∈ [0, v, w, v + w] := by
      have pairs : ∀ a b : Cube, ∃ p : Cube × Cube, (p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2) ∧
          a ∈ [0, p.1, p.2, p.1 + p.2] ∧ b ∈ [0, p.1, p.2, p.1 + p.2] ∧
          a + b ∈ [0, p.1, p.2, p.1 + p.2] := by decide +kernel
      exact fun a b => let ⟨p, h⟩ := pairs a b; ⟨p.1, p.2, h⟩
    have mem : ∀ {v w R : Cube}, R - A ∈ [0, v, w, v + w] →
        R ∈ plane (ZMod 2) A v w := by
      intro v w R h
      rw [plane_two]
      simpa [sub_eq_iff_eq_add] using h
    have self : ∀ v w : Cube, A ∈ plane (ZMod 2) A v w := fun v w => mem (by simp)
    by_cases h1 : B = A
    · obtain ⟨v, w, hv, h2, h3, -⟩ := two (C - A) (D - A)
      exact ⟨A, v, w, indep_two.2 hv, self v w, h1 ▸ self v w, mem h2, mem h3⟩
    obtain ⟨v, w, hv, h2, h3, h4⟩ := two (B - A) (D - A)
    by_cases h5 : C = A
    · exact ⟨A, v, w, indep_two.2 hv, self v w, mem h2, h5 ▸ self v w, mem h3⟩
    by_cases h6 : C = B
    · exact ⟨A, v, w, indep_two.2 hv, self v w, mem h2, h6 ▸ mem h2, mem h3⟩
    obtain ⟨v, w, hv, h2, h3, h4⟩ := two (B - A) (C - A)
    refine ⟨A, v, w, indep_two.2 hv, self v w, mem h2, mem h3, ?_⟩
    by_cases h7 : D = A
    · exact h7 ▸ self v w
    by_cases h8 : D = B
    · exact h8 ▸ mem h2
    by_cases h9 : D = C
    · exact h9 ▸ mem h3
    have h10 : D = A + B + C := by
      by_contra h10
      exact hn ⟨h1, h5, h6, h7, h8, h9, h10⟩
    have h11 : D - A = B - A + (C - A) := by
      rw [h10, sub_add_sub_comm, hP, sub_zero]
      abel
    exact mem (h11 ▸ h4)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ ⟨P, v, w, -, ⟨a, a', rfl⟩, ⟨b, b', rfl⟩, ⟨c, c', rfl⟩,
      ⟨d, d', rfl⟩⟩
    have key : ∀ a b c d : ZMod 2 × ZMod 2, b = a ∨ c = a ∨ c = b ∨ d = a ∨ d = b ∨ d = c ∨
        d = a + b + c := by decide +kernel
    rcases key (a, a') (b, b') (c, c') (d, d') with h | h | h | h | h | h | h <;>
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 rfl
    · exact h4 rfl
    · exact h5 rfl
    · exact h6 rfl
    · refine h7 ?_
      simp only [vadd_eq_add]
      rw [← sub_eq_zero, ← neg_eq_zero, ← hP P]
      module

/-- Four points are a frame of the space exactly when they do not lie in one plane. -/
theorem frame_iff {T : Fin (3 + 1) → Cube} :
    Arche.Lessons.First.G1Affine.Frames.Independent (ZMod 2) T ↔
      ¬ InOnePlane (T 0) (T 1) (T 2) (T 3) := by
  have h1 : ∀ u s t : Cube, (∀ g : Fin 3 → ZMod 2, g 0 • u + g 1 • s + g 2 • t = 0 →
      g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0) ↔
      u ≠ 0 ∧ s ≠ 0 ∧ s ≠ u ∧ t ≠ 0 ∧ t ≠ u ∧ t ≠ s ∧ t ≠ u + s := by decide +kernel
  have hP : ∀ P : Cube, P + P = 0 := by decide +kernel
  have h2 : T 1 - T 0 + (T 2 - T 0) = T 0 + T 1 + T 2 - T 0 := by
    rw [sub_add_sub_comm, hP, sub_zero]
    abel
  rw [inOnePlane_iff, Arche.Lessons.First.G1Affine.Frames.Independent,
    Fintype.linearIndependent_iff]
  have h3 := h1 (T 1 - T 0) (T 2 - T 0) (T 3 - T 0)
  rw [h2] at h3
  simp only [ne_eq, sub_eq_zero, sub_left_inj] at h3
  simpa [Fin.sum_univ_three, Fin.forall_fin_succ] using h3

/-- `count-the-bijections`: the space `K³` over the field `K` with two elements has eight points, and
its lines are the sets of two different points. So every bijection sends lines to lines, and there
are `8! = 40320` of them. An affine bijection is given by the images of `(0,0,0)`, `(1,0,0)`,
`(0,1,0)`, `(0,0,1)`, and these are any four points that do not lie in one plane. For the second point
there are `7` choices, for the third `6`, because three different points are never on one line, and for
the fourth `4`, the points outside the plane of the first three, which has four points. So there are
`8 · 7 · 6 · 4 = 1344` affine bijections, one in thirty of all. -/
theorem count_the_bijections :
    let all : Set (Cube → Cube) := {f | Function.Bijective f ∧ KeepsLines (ZMod 2) (ZMod 2) f}
    let affine : Set (Cube → Cube) := {f | Function.Bijective f ∧ IsAffine (ZMod 2) f}
    all.ncard = 40320 ∧ affine.ncard = 1344 ∧
    Nat.card Cube = 8 ∧
    (∀ s : Set Cube, IsLine (ZMod 2) s ↔ ∃ P Q : Cube, P ≠ Q ∧ s = {P, Q}) ∧
    all = {f | Function.Bijective f} ∧ affine ⊆ all ∧
    Set.BijOn (fun f => (f ![0, 0, 0], f ![1, 0, 0], f ![0, 1, 0], f ![0, 0, 1])) affine
      {T | ¬ InOnePlane T.1 T.2.1 T.2.2.1 T.2.2.2} ∧
    (∀ P v w : Cube, LinearIndependent (ZMod 2) ![v, w] → (plane (ZMod 2) P v w).ncard = 4) ∧
    (∀ A : Cube, {B | B ≠ A}.ncard = 7) ∧
    (∀ A B : Cube, B ≠ A → {C | ¬ OnOneLine (ZMod 2) A B C} = {C | C ≠ A ∧ C ≠ B} ∧
      {C | ¬ OnOneLine (ZMod 2) A B C}.ncard = 6) ∧
    (∀ A B C : Cube, ¬ OnOneLine (ZMod 2) A B C → {D | ¬ InOnePlane A B C D}.ncard = 4 ∧
      ∀ P v w : Cube, LinearIndependent (ZMod 2) ![v, w] → A ∈ plane (ZMod 2) P v w →
        B ∈ plane (ZMod 2) P v w → C ∈ plane (ZMod 2) P v w →
        {D | ¬ InOnePlane A B C D} = (plane (ZMod 2) P v w)ᶜ) ∧
    Nat.factorial 8 = 40320 ∧ 8 * 7 * 6 * 4 = 1344 ∧ 30 * 1344 = 40320 := by
  intro all affine
  have h8 : Nat.card Cube = 8 := by simp
  have four : ∀ {A B C D : Cube}, B ≠ A → C ≠ A → C ≠ B → D ≠ A → D ≠ B → D ≠ C →
      ({A, B, C, D} : Set Cube).ncard = 4 := by
    intro A B C D h1 h2 h3 h4 h5 h6
    rw [Set.ncard_insert_of_notMem (by simp [h1.symm, h2.symm, h4.symm]),
      Set.ncard_insert_of_notMem (by simp [h3.symm, h5.symm]), Set.ncard_pair h6.symm]
  have planes : ∀ P v w : Cube, LinearIndependent (ZMod 2) ![v, w] →
      (plane (ZMod 2) P v w).ncard = 4 := by
    intro P v w h
    obtain ⟨h1, h2, h3⟩ := indep_two.1 h
    have h4 : v + w ≠ 0 := by
      have : ∀ v w : Cube, v + w = 0 → v = w := by decide +kernel
      exact fun e => h3 (this v w e)
    rw [plane_two]
    exact four (by simpa) (by simpa) (by simpa using h3.symm) (by simpa) (by simpa) (by simpa)
  -- three different points are never on one line
  have line3 : ∀ A B C : Cube, ¬ OnOneLine (ZMod 2) A B C ↔ B ≠ A ∧ C ≠ A ∧ C ≠ B := by
    intro A B C
    constructor
    · have pair : ∀ A B : Cube, OnOneLine (ZMod 2) A B A ∧ OnOneLine (ZMod 2) A B B ∧
          OnOneLine (ZMod 2) A A B := by
        intro A B
        by_cases h : A = B
        · subst h
          have : OnOneLine (ZMod 2) A A A :=
            ⟨_, ⟨A, ![1, 0, 0], by decide, rfl⟩, self_mem_line _ _, self_mem_line _ _,
              self_mem_line _ _⟩
          exact ⟨this, this, this⟩
        · have h1 := isLine_through (K := ZMod 2) h
          have h2 := self_mem_line (K := ZMod 2) A (B -ᵥ A)
          have h3 := mem_through_right (K := ZMod 2) A B
          exact ⟨⟨_, h1, h2, h3, h2⟩, ⟨_, h1, h2, h3, h3⟩, ⟨_, h1, h2, h2, h3⟩⟩
      intro h
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> apply h
      exacts [(pair _ _).2.2, (pair _ _).1, (pair _ _).2.1]
    · rintro ⟨h1, h2, h3⟩ ⟨s, hs, hA, hB, hC⟩
      obtain ⟨P, Q, -, rfl⟩ := (isLine_two_iff s).1 hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB hC
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;>
        simp_all
  have second : ∀ A : Cube, {B | B ≠ A}.ncard = 7 := fun A => by
    rw [show {B | B ≠ A} = {A}ᶜ from rfl, Set.ncard_compl, Set.ncard_singleton, h8]
  have third : ∀ A B : Cube, B ≠ A → {C | ¬ OnOneLine (ZMod 2) A B C} = {C | C ≠ A ∧ C ≠ B} ∧
      {C | ¬ OnOneLine (ZMod 2) A B C}.ncard = 6 := by
    intro A B h
    have e : {C | ¬ OnOneLine (ZMod 2) A B C} = {C | C ≠ A ∧ C ≠ B} := by
      ext C
      exact (line3 A B C).trans (and_iff_right h)
    refine ⟨e, ?_⟩
    rw [e, show {C | C ≠ A ∧ C ≠ B} = ({A, B} : Set Cube)ᶜ by ext C; simp, Set.ncard_compl,
      Set.ncard_pair h.symm, h8]
  have fourth : ∀ A B C : Cube, ¬ OnOneLine (ZMod 2) A B C →
      {D | ¬ InOnePlane A B C D}.ncard = 4 ∧
      ∀ P v w : Cube, LinearIndependent (ZMod 2) ![v, w] → A ∈ plane (ZMod 2) P v w →
        B ∈ plane (ZMod 2) P v w → C ∈ plane (ZMod 2) P v w →
        {D | ¬ InOnePlane A B C D} = (plane (ZMod 2) P v w)ᶜ := by
    intro A B C h
    obtain ⟨h1, h2, h3⟩ := (line3 A B C).1 h
    have e : {D | ¬ InOnePlane A B C D} = ({A, B, C, A + B + C} : Set Cube)ᶜ := by
      ext D
      simp only [Set.mem_ofPred_eq, inOnePlane_iff, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      tauto
    have new : ∀ A B C : Cube, B ≠ A → C ≠ A → C ≠ B →
        A + B + C ≠ A ∧ A + B + C ≠ B ∧ A + B + C ≠ C := by decide +kernel
    obtain ⟨h4, h5, h6⟩ := new A B C h1 h2 h3
    have c4 := four h1 h2 h3 h4 h5 h6
    refine ⟨by rw [e, Set.ncard_compl, c4, h8], fun P v w hv hA hB hC => ?_⟩
    rw [e]
    congr 1
    refine (Set.eq_of_subset_of_ncard_le (fun D hD => ?_) (by rw [c4, planes P v w hv])).symm
    by_contra hn
    have h7 : D ∈ {D | ¬ InOnePlane A B C D} := e ▸ hn
    exact h7 ⟨P, v, w, hv, hA, hB, hC, hD⟩
  have quads : {T : Cube × Cube × Cube × Cube |
      ¬ InOnePlane T.1 T.2.1 T.2.2.1 T.2.2.2}.ncard = 1344 := by
    have start : ∀ {A B C D : Cube}, ¬ InOnePlane A B C D → B ≠ A ∧ ¬ OnOneLine (ZMod 2) A B C :=
      fun h => by
        obtain ⟨h1, h2, h3, -⟩ := inOnePlane_iff.1 h
        exact ⟨h1, (line3 _ _ _).2 ⟨h1, h2, h3⟩⟩
    let e : {T : Cube × Cube × Cube × Cube | ¬ InOnePlane T.1 T.2.1 T.2.2.1 T.2.2.2} ≃
        Σ A : Cube, Σ B : {B | B ≠ A}, Σ C : {C | ¬ OnOneLine (ZMod 2) A B.1 C},
          {D | ¬ InOnePlane A B.1 C.1 D} :=
      { toFun := fun T => ⟨T.1.1, ⟨T.1.2.1, (start T.2).1⟩, ⟨T.1.2.2.1, (start T.2).2⟩,
          T.1.2.2.2, T.2⟩
        invFun := fun S => ⟨(S.1, S.2.1.1, S.2.2.1.1, S.2.2.2.1), S.2.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    classical
    have sum : ∀ {ι : Type} [Finite ι] {β : ι → Type} [∀ i, Finite (β i)] {n : ℕ},
        (∀ i, Nat.card (β i) = n) → Nat.card (Σ i, β i) = Nat.card ι * n := by
      intro ι _ β _ n h
      have := Fintype.ofFinite ι
      rw [Nat.card_sigma, Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, Nat.card_eq_fintype_card]
    rw [← Nat.card_coe_set_eq, Nat.card_congr e]
    rw [sum (n := 7 * (6 * 4)) fun A => ?_, h8]
    rw [sum (n := 6 * 4) fun B => ?_, Nat.card_coe_set_eq, second]
    rw [sum (n := 4) fun C => ?_, Nat.card_coe_set_eq, (third A B.1 B.2).2]
    rw [Nat.card_coe_set_eq, (fourth _ _ _ C.2).1]
  have hd : Arche.Lessons.First.G1Affine.Frames.HasDim (K := ZMod 2) Cube 3 :=
    ⟨inferInstance, by simp⟩
  have bij : Set.BijOn (fun f : Cube → Cube =>
      (f ![0, 0, 0], f ![1, 0, 0], f ![0, 1, 0], f ![0, 0, 1])) affine
      {T | ¬ InOnePlane T.1 T.2.1 T.2.2.1 T.2.2.2} := by
    have hP : Arche.Lessons.First.G1Affine.Frames.Independent (ZMod 2)
        (![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin (3 + 1) → Cube) :=
      frame_iff.2 (inOnePlane_iff.2 (by decide +kernel))
    have det := fun Q : Fin (3 + 1) → Cube =>
      Arche.Lessons.First.G1Affine.Determined.determined (Y := Cube) hd hP Q
    refine ⟨fun f hf => ?_, fun f hf g hg e => ?_, fun T hT => ?_⟩
    · have := ((det (fun i => f (![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] i))).2 f hf.2
        fun _ => rfl).2.2.1 hf.1
      exact frame_iff.1 this.1
    · simp only [Prod.mk.injEq] at e
      refine (det (fun i => g (![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] i))).1.unique
        ⟨hf.2, fun i => ?_⟩ ⟨hg.2, fun _ => rfl⟩
      fin_cases i
      exacts [e.1, e.2.1, e.2.2.1, e.2.2.2]
    · obtain ⟨⟨f, ⟨hf, hq⟩, -⟩, h2⟩ := det ![T.1, T.2.1, T.2.2.1, T.2.2.2]
      have hb := (h2 f hf hq).2.2.2 ⟨frame_iff.2 hT, hd⟩
      exact ⟨f, ⟨hb, hf⟩, Prod.ext (hq 0) (Prod.ext (hq 1) (Prod.ext (hq 2) (hq 3)))⟩
  have hall : all = {f | Function.Bijective f} :=
    Set.ext fun f => ⟨fun h => h.1, fun h => ⟨h, keepsLines_two h⟩⟩
  refine ⟨?_, ?_, h8, isLine_two_iff, hall, fun f hf => ⟨hf.1, keepsLines_two hf.1⟩, bij, planes,
    second, third, fourth, by decide, by norm_num, by norm_num⟩
  · rw [hall, ← Nat.card_coe_set_eq,
      show Nat.card {f : Cube → Cube | Function.Bijective f} = Nat.card (Equiv.Perm Cube) from
        Nat.card_congr { toFun := fun f => Equiv.ofBijective f.1 f.2
                         invFun := fun e => ⟨e, e.bijective⟩
                         left_inv := fun _ => rfl
                         right_inv := fun _ => Equiv.ext fun _ => rfl },
      Nat.card_perm, h8]
    decide
  · rw [← quads, ← bij.image_eq, bij.injOn.ncard_image]

end TwoElements

/-- Every bijection of `K³` that sends lines to lines is affine. -/
def OnlyAffine (K : Type*) [Field K] : Prop :=
  ∀ f : (Fin 3 → K) → (Fin 3 → K), Function.Bijective f → KeepsLines K K f → IsAffine K f

/-- An automorphism `σ` that is not the identity, applied to the three coordinates, is a bijection
that sends lines to lines and is not affine. -/
theorem coordinates_example {K : Type*} [Field K] (σ : K ≃+* K) (h : σ ≠ RingEquiv.refl K) :
    let f : (Fin 3 → K) → (Fin 3 → K) := fun x i => σ (x i)
    Function.Bijective f ∧ KeepsLines K K f ∧ ¬ IsAffine K f := by
  intro f
  have hb : Function.Bijective f := by
    refine ⟨fun x y e => funext fun i => σ.injective (congrFun e i), fun y =>
      ⟨fun i => σ.symm (y i), funext fun i => σ.apply_symm_apply _⟩⟩
  refine ⟨hb, part_b hb σ (g := f) (fun P v => ?_) (fun a v => ?_), ?_⟩
  · funext i; simp [f]
  · funext i; simp [f]
  · rintro ⟨L, hL⟩
    apply h
    ext a
    have h0 : ∀ v, f v = L v := fun v => by
      have h1 : f 0 = 0 := funext fun i => map_zero σ
      simpa [h1] using hL 0 v
    have h1 : f (a • fun _ => 1) = a • f fun _ => 1 := by rw [h0, h0, map_smul]
    simpa [f] using congrFun h1 0

theorem rank_space (K : Type*) [Field K] : 2 ≤ Module.rank K (Fin 3 → K) := by
  rw [rank_fin_fun]
  exact_mod_cast (by norm_num : 2 ≤ 3)

/-- Part (c) of the fundamental theorem for `K³`. -/
theorem onlyAffine_of_rigid {K : Type*} [Field K] (hK : 2 < Cardinal.mk K)
    (h : ∀ σ : K ≃+* K, σ = RingEquiv.refl K) : OnlyAffine K :=
  fun _ hf => (part_c (rank_space K) hK h hf).1

/-- `which-fields`: every bijection of `K³` that sends lines to lines is affine if `K` is a field with
three elements or the field of the rational numbers. This is false for the field with two elements and
for the complex numbers. If `K` has more than two elements, such a map is affine up to an automorphism
of `K`, and all of them are affine exactly when the identity is the only automorphism. Over the field
with two elements every bijection sends lines to lines, and more than half of them are not affine. -/
theorem which_fields :
    (¬ OnlyAffine (ZMod 2) ∧ (∀ (K : Type*) [Field K], Nat.card K = 3 → OnlyAffine K) ∧
      OnlyAffine ℚ ∧ ¬ OnlyAffine ℂ) ∧
    (∀ (K : Type*) [Field K], 2 < Cardinal.mk K →
      (∀ f : (Fin 3 → K) → (Fin 3 → K), Function.Bijective f → KeepsLines K K f →
        ∃ (σ : K ≃+* K) (g : (Fin 3 → K) → (Fin 3 → K)), (∀ P v, f (P + v) = f P + g v) ∧
          (∀ v w, g (v + w) = g v + g w) ∧ ∀ (a : K) v, g (a • v) = σ a • g v) ∧
      (OnlyAffine K ↔ ∀ σ : K ≃+* K, σ = RingEquiv.refl K)) ∧
    (∀ (K : Type*) [Field K], Nat.card K = 3 → ∀ σ : K ≃+* K, σ = RingEquiv.refl K) ∧
    (∀ σ : ℚ ≃+* ℚ, σ = RingEquiv.refl ℚ) ∧ conjAut ≠ RingEquiv.refl ℂ ∧
    (∀ f : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2), Function.Bijective f →
      KeepsLines (ZMod 2) (ZMod 2) f) ∧
    2 * {f : Cube → Cube | Function.Bijective f ∧ IsAffine (ZMod 2) f}.ncard <
      {f : Cube → Cube | Function.Bijective f}.ncard := by
  have hc : conjAut ≠ RingEquiv.refl ℂ := fun h => conjAut_I (by rw [h]; rfl)
  refine ⟨⟨fun h => exchange_not_affine (h _ exchange.bijective (keepsLines_two exchange.bijective)),
    fun K _ h => onlyAffine_of_rigid ?_ (aut_prime Nat.prime_three h),
    onlyAffine_of_rigid (two_lt_of_infinite ℚ) aut_rat, fun h => ?_⟩,
    fun K _ hK => ⟨fun f hf hl => ?_, fun h σ => ?_, onlyAffine_of_rigid hK⟩,
    fun K _ h => aut_prime Nat.prime_three h, aut_rat, hc,
    fun f hf => keepsLines_two hf, ?_⟩
  · have := Nat.finite_of_card_ne_zero (α := K) (by rw [h]; norm_num)
    rw [← Nat.cast_card, h]
    norm_num
  · obtain ⟨h1, h2, h3⟩ := coordinates_example conjAut hc
    exact h3 (h _ h1 h2)
  · obtain ⟨σ, g, h1, h2, h3⟩ := part_a (rank_space K) hK hf hl
    exact ⟨σ, g, fun P v => by simpa [add_comm] using h1 P v, h2, h3⟩
  · by_contra hne
    obtain ⟨h1, h2, h3⟩ := coordinates_example σ hne
    exact h3 (h _ h1 h2)
  · obtain ⟨h1, h2, -, -, h3, -⟩ := count_the_bijections
    rw [h3] at h1
    rw [h1, h2]
    norm_num

end Arche.Drills.Items.WhereDidItGo
