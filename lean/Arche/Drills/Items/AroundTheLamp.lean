import Arche.Lessons.Sheaves.Exact
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.AroundTheLamp

/-!
Certificates for the drills of
`library/drills/dev.top.sheaves.exact.around-the-lamp.yaml`.
-/

/-! ### Corrections -/

section Corrections

variable {P : Type*}

/-- Where the regions of the persons `i` and `j` overlap, and they do, the result of `j` minus the
result of `i` is `c`. The result of the person `i` at the place `x` is `r i x`. -/
def Differ (S : Fin 3 → Set P) (r : Fin 3 → P → ℝ) (i j : Fin 3) (c : ℤ) : Prop :=
  (S i ∩ S j).Nonempty ∧ ∀ x ∈ S i ∩ S j, r j x - r i x = c

/-- The three differences of the drills: `c₀₁ = a`, `c₁₂ = b` and `c₀₂ = c`. -/
def Table (S : Fin 3 → Set P) (r : Fin 3 → P → ℝ) (a b c : ℤ) : Prop :=
  Differ S r 0 1 a ∧ Differ S r 1 2 b ∧ Differ S r 0 2 c

/-- The person `i` adds `n i` to all of their own results. -/
def add (n : Fin 3 → ℤ) (r : Fin 3 → P → ℝ) : Fin 3 → P → ℝ := fun i x => r i x + n i

/-- A difference is changed by `n j - n i`, and there is only one number that is the difference. -/
theorem differ_add {S : Fin 3 → Set P} {r : Fin 3 → P → ℝ} {i j : Fin 3} {c : ℤ}
    (h : Differ S r i j c) (n : Fin 3 → ℤ) (d : ℤ) :
    Differ S (add n r) i j d ↔ d = c + (n j - n i) := by
  have e : ∀ x ∈ S i ∩ S j, add n r j x - add n r i x = (c + (n j - n i) : ℤ) := by
    intro x hx
    have := h.2 x hx
    simp only [add]
    push_cast
    linarith
  constructor
  · rintro ⟨⟨x, hx⟩, h'⟩
    exact_mod_cast (h' x hx).symm.trans (e x hx)
  · rintro rfl
    exact ⟨h.1, e⟩

/-- After the changes the differences are `a + (n₁ - n₀)`, `b + (n₂ - n₁)`, `c + (n₂ - n₀)` and nothing
else. -/
theorem table_add {S : Fin 3 → Set P} {r : Fin 3 → P → ℝ} {a b c : ℤ} (h : Table S r a b c)
    (n : Fin 3 → ℤ) (a' b' c' : ℤ) : Table S (add n r) a' b' c' ↔
      a' = a + (n 1 - n 0) ∧ b' = b + (n 2 - n 1) ∧ c' = c + (n 2 - n 0) := by
  rw [Table, differ_add h.1, differ_add h.2.1, differ_add h.2.2]

/-- Any three whole numbers are the differences of such measurements. There are three places, and each
person has measured at two of them. -/
theorem table_exists (a b c : ℤ) :
    ∃ (S : Fin 3 → Set (Fin 3)) (r : Fin 3 → Fin 3 → ℝ), Table S r a b c := by
  refine ⟨fun i => {x | x ≠ i}, ![![0, 0, 0], ![0, 0, a], ![b, c, 0]], ⟨⟨2, by decide⟩, ?_⟩,
    ⟨⟨0, by decide⟩, ?_⟩, ⟨⟨1, by decide⟩, ?_⟩⟩ <;>
  · intro x hx
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hx
    fin_cases x <;> simp_all

/-- Drill `dev.top.sheaves.exact.around-the-lamp/three-corrections`. Three people have measured in
three regions, any two of which overlap, with the differences `0`, `0`, `1`. They add `2`, `-1` and `1`.
Then the differences are `-3`, `2`, `0` and nothing else.

For all numbers and all changes, the three differences change by `n₁ - n₀`, `n₂ - n₁` and `n₂ - n₀`, and
`c₀₁ + c₁₂ - c₀₂` remains the same. Here it is `-1` before and after. Such measurements exist.

For the note: if only the first or only the third person changes the numbers, two differences change,
and by the *same* amount. Only if the second does it, one changes with the other sign. -/
theorem three_corrections :
    (∀ (P : Type*) (S : Fin 3 → Set P) (r : Fin 3 → P → ℝ), Table S r 0 0 1 →
      ∀ a b c : ℤ, Table S (add ![2, -1, 1] r) a b c ↔ a = -3 ∧ b = 2 ∧ c = 0) ∧
    ((-1 - 2 : ℤ) = -3 ∧ (1 - (-1) : ℤ) = 2 ∧ (1 - 2 : ℤ) = -1 ∧ (1 + -1 : ℤ) = 0 ∧
      (0 + 0 - 1 : ℤ) = -1 ∧ (-3 + 2 - 0 : ℤ) = -1) ∧
    (∀ (P : Type*) (S : Fin 3 → Set P) (r : Fin 3 → P → ℝ) (a b c : ℤ), Table S r a b c →
      ∀ (n : Fin 3 → ℤ) (a' b' c' : ℤ), Table S (add n r) a' b' c' →
        (a' - a = n 1 - n 0 ∧ b' - b = n 2 - n 1 ∧ c' - c = n 2 - n 0) ∧
        a' + b' - c' = a + b - c) ∧
    (∃ (S : Fin 3 → Set (Fin 3)) (r : Fin 3 → Fin 3 → ℝ), Table S r 0 0 1) ∧
    (∀ (P : Type*) (S : Fin 3 → Set P) (r : Fin 3 → P → ℝ) (a b c : ℤ), Table S r a b c →
      ∀ k : ℤ, Table S (add ![k, 0, 0] r) (a - k) b (c - k) ∧
        Table S (add ![0, k, 0] r) (a + k) (b - k) c ∧
        Table S (add ![0, 0, k] r) a (b + k) (c + k)) := by
  refine ⟨fun P S r h a b c => ?_, by norm_num, fun P S r a b c h n a' b' c' h' => ?_,
    table_exists 0 0 1, fun P S r a b c h k => ⟨?_, ?_, ?_⟩⟩
  · rw [table_add h]; simp
  · obtain ⟨rfl, rfl, rfl⟩ := (table_add h n _ _ _).1 h'
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> ring
  all_goals
    rw [table_add h]
    simp [sub_eq_add_neg]

/-- Whole numbers can be added so that all differences become `0`, exactly if `c₀₁ + c₁₂ = c₀₂`. -/
theorem correctable_iff {S : Fin 3 → Set P} {r : Fin 3 → P → ℝ} {a b c : ℤ}
    (h : Table S r a b c) : (∃ n : Fin 3 → ℤ, Table S (add n r) 0 0 0) ↔ a + b - c = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    have := (table_add h n _ _ _).1 hn
    omega
  · intro h0
    refine ⟨![0, -a, -c], (table_add h _ _ _ _).2 ?_⟩
    simp only [Matrix.cons_val]
    omega

/-- Drill `dev.top.sheaves.exact.around-the-lamp/which-can-be-corrected`. For all measurements with
the given differences: the three can reach that all differences are `0` for `(1, 1, 2)`, `(2, -2, 0)`
and `(-1, 3, 2)` (options 0, 1, 3), and they cannot for `(1, 1, 1)` and `(0, 5, -5)` (options 2, 4).

In general `c₀₁ + c₁₂ - c₀₂` does not change, and they can reach it exactly if this number is `0`. Then
it is enough that the first adds nothing, the second `-c₀₁` and the third `-c₀₂`. Measurements with any
three given differences exist. -/
theorem which_can_be_corrected :
    (∀ (P : Type*) (S : Fin 3 → Set P) (r : Fin 3 → P → ℝ),
      (Table S r 1 1 2 → ∃ n : Fin 3 → ℤ, Table S (add n r) 0 0 0) ∧
      (Table S r 2 (-2) 0 → ∃ n : Fin 3 → ℤ, Table S (add n r) 0 0 0) ∧
      (Table S r 1 1 1 → ¬∃ n : Fin 3 → ℤ, Table S (add n r) 0 0 0) ∧
      (Table S r (-1) 3 2 → ∃ n : Fin 3 → ℤ, Table S (add n r) 0 0 0) ∧
      (Table S r 0 5 (-5) → ¬∃ n : Fin 3 → ℤ, Table S (add n r) 0 0 0)) ∧
    (∀ (P : Type*) (S : Fin 3 → Set P) (r : Fin 3 → P → ℝ) (a b c : ℤ), Table S r a b c →
      (∀ n : Fin 3 → ℤ, Table S (add n r) (a + (n 1 - n 0)) (b + (n 2 - n 1)) (c + (n 2 - n 0)) ∧
        (a + (n 1 - n 0)) + (b + (n 2 - n 1)) - (c + (n 2 - n 0)) = a + b - c) ∧
      ((∃ n : Fin 3 → ℤ, Table S (add n r) 0 0 0) ↔ a + b - c = 0) ∧
      (a + b - c = 0 → Table S (add ![0, -a, -c] r) 0 0 0)) ∧
    (∀ a b c : ℤ, ∃ (S : Fin 3 → Set (Fin 3)) (r : Fin 3 → Fin 3 → ℝ), Table S r a b c) := by
  refine ⟨fun P S r => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    fun P S r a b c h => ⟨fun n => ⟨(table_add h n _ _ _).2 ⟨rfl, rfl, rfl⟩, by ring⟩,
      correctable_iff h, fun h0 => (table_add h _ _ _ _).2 ?_⟩, table_exists⟩
  · exact (correctable_iff h).2 (by norm_num)
  · exact (correctable_iff h).2 (by norm_num)
  · rw [correctable_iff h]; norm_num
  · exact (correctable_iff h).2 (by norm_num)
  · rw [correctable_iff h]; norm_num
  · simp only [Matrix.cons_val]
    omega

end Corrections

/-! ### The rule for three indices -/

section Rule
open TopologicalSpace Arche.Lessons.Sheaves

/-- Drill `dev.top.sheaves.exact.around-the-lamp/fill-the-table`. If `f i j + f j k = f i k` for all
indices from `0` to `3`, and `f₀₁ = 2`, `f₁₂ = -5`, `f₂₃ = 4`, then `f₀₂ = -3`, `f₁₃ = -1`, `f₀₃ = 1` and
`f₃₀ = -1`. Exactly one family of whole numbers is like this. The steps of the explanation are proved for
every abelian group: `f i i = 0` and `f j i = -f i j`.

The last part is the note: if a point lies in all the sets, the values there of a cocycle of functions
that are constant near each point satisfy the rule for all indices. -/
theorem fill_the_table :
    (∀ f : Fin 4 → Fin 4 → ℤ, (∀ i j k, f i j + f j k = f i k) →
      f 0 1 = 2 → f 1 2 = -5 → f 2 3 = 4 →
        f 0 2 = -3 ∧ f 1 3 = -1 ∧ f 0 3 = 1 ∧ f 3 0 = -1) ∧
    (∃! f : Fin 4 → Fin 4 → ℤ, (∀ i j k, f i j + f j k = f i k) ∧
      f 0 1 = 2 ∧ f 1 2 = -5 ∧ f 2 3 = 4) ∧
    (∀ (A ι : Type*) [AddCommGroup A] (f : ι → ι → A), (∀ i j k, f i j + f j k = f i k) →
      (∀ i, f i i = 0) ∧ ∀ i j, f j i = -f i j) ∧
    (∀ (X A : Type) [TopologicalSpace X] [AddCommGroup A] (m : ℕ) (U : Fin m → Opens X)
      (f : Z1 (constantSheaf X A) U) (x : X) (hx : ∀ i, x ∈ U i) (i j k : Fin m),
      (f.1 i j).1 ⟨x, hx i, hx j⟩ + (f.1 j k).1 ⟨x, hx j, hx k⟩ =
        (f.1 i k).1 ⟨x, hx i, hx k⟩) := by
  refine ⟨fun f h h1 h2 h3 => ?_, ?_, fun A ι _ f h => ?_, fun X A _ _ m U f x hx i j k =>
    congrFun (congrArg Subtype.val (f.2 i j k)) ⟨x, ⟨hx i, hx j⟩, hx k⟩⟩
  · have a := h 0 1 2
    have b := h 1 2 3
    have c := h 0 2 3
    have d := h 3 0 3
    have e := h 3 3 3
    omega
  · let s : Fin 4 → ℤ := ![0, 2, -3, 1]
    refine ⟨fun i j => s j - s i, ⟨fun i j k => by ring, by simp [s], by simp [s], by simp [s]⟩, ?_⟩
    rintro f ⟨h, h1, h2, h3⟩
    have a := h 0 1 2
    have c := h 0 2 3
    have h0 : ∀ j, f 0 j = s j := by
      have := h 0 0 0
      intro j
      fin_cases j <;> simp [s] <;> omega
    funext i j
    have := h 0 i j
    rw [h0, h0] at this
    linarith
  · have h0 : ∀ i, f i i = 0 := fun i => by simpa using h i i i
    exact ⟨h0, fun i j => eq_neg_of_add_eq_zero_left ((h j i j).trans (h0 j))⟩

end Rule

/-! ### Once around -/

section Angles
open Complex
open scoped Real

/-- The plane without `0`. -/
abbrev Plane : Type := {z : ℂ // z ≠ 0}

/-- The number `t` is an angle, in radians, of the complex number `w`. -/
def IsAngle (t : ℝ) (w : ℂ) : Prop := w = ‖w‖ * exp (t * I)

/-- The place on the unit circle with the angle `t`. If `t` goes from `0` to `2π`, one walks once
around `0`. -/
noncomputable def walk (t : ℝ) : Plane := ⟨exp (t * I), exp_ne_zero _⟩

theorem walk_continuous : Continuous walk := by
  unfold walk
  fun_prop

theorem walk_closed : walk (2 * π) = walk 0 := Subtype.ext (by simp [walk])

/-- Two continuous angles of the same values along a walk differ by a constant. -/
theorem angle_unique {w : ℝ → ℂ} {a b : ℝ → ℝ} (hw : ∀ t, w t ≠ 0) (ha : Continuous a)
    (hb : Continuous b) (h : ∀ t, IsAngle (a t) (w t)) (h' : ∀ t, IsAngle (b t) (w t)) (s t : ℝ) :
    a s - b s = a t - b t := by
  have ex (t : ℝ) : ∃ n : ℤ, a t = b t + n * (2 * π) := by
    have e : exp (a t * I) = exp (b t * I) := by
      have hn : (‖w t‖ : ℂ) ≠ 0 := by simpa using hw t
      exact mul_left_cancel₀ hn ((h t).symm.trans (h' t))
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e
    refine ⟨n, ?_⟩
    have := congrArg im hn
    simpa using this
  choose n hn using ex
  have e : (fun t => (n t : ℝ)) = fun t => (a t - b t) / (2 * π) := by
    funext t
    rw [hn t]
    field_simp
    ring
  have hc : IsLocallyConstant n := (IsLocallyConstant.iff_continuous n).2
    (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 (by
      change Continuous fun t => (n t : ℝ)
      rw [e]
      exact (ha.sub hb).div_const _))
  have := hc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ s) (Set.mem_univ t)
  rw [hn s, hn t, this]
  ring

/-- If the direction of the value of `f` on the walk has the angle `k t` at the time `t`, and `k` is not
`0`, then no continuous function on the plane without `0` gives an angle of each value of `f`. -/
theorem no_angle {f : Plane → ℂ} (hf : ∀ z, f z ≠ 0) {k : ℝ} (hk : k ≠ 0)
    (h : ∀ t, IsAngle (k * t) (f (walk t))) :
    ¬∃ g : Plane → ℝ, Continuous g ∧ ∀ z, IsAngle (g z) (f z) := by
  rintro ⟨g, hg, h'⟩
  have := angle_unique (a := fun t => g (walk t)) (b := fun t => k * t) (fun t => hf (walk t))
    (hg.comp walk_continuous) (by fun_prop) (fun t => h' (walk t)) h (2 * π) 0
  simp only [walk_closed] at this
  have h0 : k * (2 * π) = 0 := by linarith
  exact mul_ne_zero hk Real.two_pi_pos.ne' h0

theorem walk_sq (t : ℝ) : IsAngle (2 * t) ((walk t : ℂ) ^ 2) := by
  have : (walk t : ℂ) ^ 2 = exp ((2 * t : ℝ) * I) := by
    change exp _ ^ 2 = _
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [IsAngle, this, norm_exp_ofReal_mul_I, ofReal_one, one_mul]

theorem walk_conj (t : ℝ) : IsAngle (-1 * t) (starRingEnd ℂ (walk t)) := by
  have : starRingEnd ℂ (walk t) = exp ((-1 * t : ℝ) * I) := by
    change starRingEnd ℂ (exp _) = _
    rw [← exp_conj]
    congr 1
    simp
  rw [IsAngle, this, norm_exp_ofReal_mul_I, ofReal_one, one_mul]

theorem re_pos (z : Plane) : 0 < ((z : ℂ) + 3 * ‖(z : ℂ)‖).re := by
  have h1 := (abs_le.1 (abs_re_le_norm (z : ℂ))).1
  have h2 : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.2
  simp
  linarith

/-- Drill `dev.top.sheaves.exact.around-the-lamp/which-have-an-angle`. All five functions have values
other than `0`. On the plane without `0` there is a continuous real function that gives an angle of each
value for `z z̄`, `z + 3|z|` and `e^z` (options 1, 2, 4), and there is none for `z²` and `z̄` (options 0, 3).

The reasons are proved too. `z z̄` is positive and `0` is its angle; `z + 3|z|` has a positive real part,
and a continuous angle between `-π/2` and `π/2`; the imaginary part of `z` is an angle of `e^z`. While `z`
goes once around the unit circle, any continuous angle of `z²` grows by `2 · 2π`, and any continuous
angle of `z̄` by `-2π`. -/
theorem which_have_an_angle :
    (∀ z : Plane, (z : ℂ) ^ 2 ≠ 0 ∧ (z : ℂ) * starRingEnd ℂ z ≠ 0 ∧ (z : ℂ) + 3 * ‖(z : ℂ)‖ ≠ 0 ∧
      starRingEnd ℂ (z : ℂ) ≠ 0 ∧ exp (z : ℂ) ≠ 0) ∧
    ((¬∃ g : Plane → ℝ, Continuous g ∧ ∀ z, IsAngle (g z) ((z : ℂ) ^ 2)) ∧
      (∃ g : Plane → ℝ, Continuous g ∧ ∀ z, IsAngle (g z) ((z : ℂ) * starRingEnd ℂ z)) ∧
      (∃ g : Plane → ℝ, Continuous g ∧ ∀ z, IsAngle (g z) ((z : ℂ) + 3 * ‖(z : ℂ)‖)) ∧
      (¬∃ g : Plane → ℝ, Continuous g ∧ ∀ z, IsAngle (g z) (starRingEnd ℂ (z : ℂ))) ∧
      (∃ g : Plane → ℝ, Continuous g ∧ ∀ z, IsAngle (g z) (exp (z : ℂ)))) ∧
    (∀ z : Plane, (∃ p : ℝ, 0 < p ∧ (z : ℂ) * starRingEnd ℂ z = p) ∧
      IsAngle 0 ((z : ℂ) * starRingEnd ℂ z)) ∧
    ((∀ z : Plane, 0 < ((z : ℂ) + 3 * ‖(z : ℂ)‖).re) ∧
      ∃ g : Plane → ℝ, Continuous g ∧ ∀ z, IsAngle (g z) ((z : ℂ) + 3 * ‖(z : ℂ)‖) ∧
        -(π / 2) < g z ∧ g z < π / 2) ∧
    (∀ z : Plane, IsAngle (z : ℂ).im (exp (z : ℂ))) ∧
    (∀ a : ℝ → ℝ, Continuous a →
      ((∀ t, IsAngle (a t) ((walk t : ℂ) ^ 2)) → a (2 * π) - a 0 = 2 * (2 * π)) ∧
      ((∀ t, IsAngle (a t) (starRingEnd ℂ (walk t))) → a (2 * π) - a 0 = -(2 * π))) := by
  have n0 (z : Plane) : (z : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 z.2
  have n3 (z : Plane) : starRingEnd ℂ (z : ℂ) ≠ 0 := (map_ne_zero _).2 z.2
  have p1 (z : Plane) : 0 < normSq (z : ℂ) := normSq_pos.2 z.2
  have a1 (z : Plane) : IsAngle 0 ((z : ℂ) * starRingEnd ℂ z) := by
    rw [IsAngle, mul_conj, norm_real, Real.norm_of_nonneg (p1 z).le]
    simp
  have a4 (z : Plane) : IsAngle (z : ℂ).im (exp (z : ℂ)) := by
    rw [IsAngle, norm_exp, ofReal_exp, ← exp_add, re_add_im]
  have a2 : ∃ g : Plane → ℝ, Continuous g ∧ ∀ z, IsAngle (g z) ((z : ℂ) + 3 * ‖(z : ℂ)‖) ∧
      -(π / 2) < g z ∧ g z < π / 2 := by
    refine ⟨fun z => arg ((z : ℂ) + 3 * ‖(z : ℂ)‖), continuous_iff_continuousAt.2 fun z => ?_,
      fun z => ⟨(norm_mul_exp_arg_mul_I _).symm,
        abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_pos z)))⟩⟩
    exact ContinuousAt.comp (f := fun z : Plane => (z : ℂ) + 3 * ‖(z : ℂ)‖)
      (continuousAt_arg (Or.inl (re_pos z))) (by fun_prop)
  refine ⟨fun z => ⟨n0 z, mul_ne_zero z.2 (n3 z), fun h => ?_, n3 z, exp_ne_zero _⟩,
    ⟨no_angle n0 two_ne_zero walk_sq, ⟨fun _ => 0, continuous_const, a1⟩,
      a2.imp fun g h => ⟨h.1, fun z => (h.2 z).1⟩,
      no_angle n3 (by norm_num) walk_conj, ⟨fun z => (z : ℂ).im, by fun_prop, a4⟩⟩,
    fun z => ⟨⟨_, p1 z, mul_conj _⟩, a1 z⟩, ⟨re_pos, a2⟩, a4, fun a ha => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := re_pos z
    rw [h] at this
    simp at this
  · have := angle_unique (b := fun t => 2 * t) (fun t => n0 (walk t)) ha (by fun_prop) h walk_sq
      (2 * π) 0
    linarith
  · have := angle_unique (b := fun t => -1 * t) (fun t => n3 (walk t)) ha (by fun_prop) h
      walk_conj (2 * π) 0
    linarith

end Angles

/-! ### Too good to be true -/

section Lift
open TopologicalSpace Arche.Lessons.Sheaves
open Arche.Lessons.Sheaves.Exact (ShortExact Lifts)
open scoped Real

variable {X : Type} [TopologicalSpace X] {m : ℕ}

/-- `ι(f_ij) = g_j - g_i` on `U_i ∩ U_j`, for all `i` and `j`. -/
def Compares {F G : Presheaf X} (i : Hom F G) (U : Fin m → Opens X) (g : ∀ a, G.sec (U a))
    (f : ∀ a b, F.sec (U a ⊓ U b)) : Prop :=
  ∀ a b, i.app _ (f a b) = G.res inf_le_right (g b) - G.res inf_le_left (g a)

/-- `f_ij = s_j - s_i` on `U_i ∩ U_j`, for all `i` and `j`. -/
def IsCorrection {F : Presheaf X} (U : Fin m → Opens X) (f : ∀ a b, F.sec (U a ⊓ U b))
    (s : ∀ a, F.sec (U a)) : Prop :=
  ∀ a b, f a b = F.res inf_le_right (s b) - F.res inf_le_left (s a)

/-- A whole number `n` of turns is the real number `2πn`. -/
noncomputable def turns (X : Type) [TopologicalSpace X] :
    Hom (constantSheaf X ℤ) (continuousSheaf X ℝ) where
  app _ := AddMonoidHom.mk' (fun n => ⟨fun x => 2 * π * (n.1 x : ℝ),
      continuous_const.mul ((continuous_of_discreteTopology (f := fun k : ℤ => (k : ℝ))).comp
        ((IsLocallyConstant.iff_continuous _).1 n.2))⟩)
    fun n k => Subtype.ext (funext fun x => by
      change 2 * π * ((n.1 x + k.1 x : ℤ) : ℝ) = 2 * π * (n.1 x : ℝ) + 2 * π * (k.1 x : ℝ)
      push_cast
      ring)
  naturality _ _ := rfl

/-- A real number has a direction, its class modulo `2π`. -/
noncomputable def direction (X : Type) [TopologicalSpace X] :
    Hom (continuousSheaf X ℝ) (continuousSheaf X Real.Angle) where
  app _ := AddMonoidHom.mk' (fun g => ⟨fun x => (g.1 x : Real.Angle),
      Real.Angle.continuous_coe.comp g.2⟩) fun _ _ => rfl
  naturality _ _ := rfl

/-- The angle in `(-π, π]` is a continuous function of the direction, except at the direction `π`. -/
theorem continuousAt_toReal {θ : Real.Angle} (h : θ ≠ (π : Real.Angle)) :
    ContinuousAt Real.Angle.toReal θ := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have h' : θ ≠ ((-π : ℝ) : Real.Angle) := by
    rwa [Real.Angle.coe_neg, Real.Angle.neg_coe_pi]
  have e : Real.Angle.toReal = fun x : Real.Angle => (AddCircle.equivIoc (2 * π) (-π) x : ℝ) := by
    funext x
    induction x using Real.Angle.induction_on
    rfl
  rw [e]
  exact continuous_subtypeVal.continuousAt.comp (AddCircle.continuousAt_equivIoc (2 * π) (-π) h')

/-- Whole turns, numbers and directions form an exact sequence of sheaves on every space. -/
theorem turns_exact (X : Type) [TopologicalSpace X] : ShortExact (turns X) (direction X) where
  inj := Stalks.stalk_injective _ fun U n k h => Subtype.ext (funext fun x => by
    have : 2 * π * (n.1 x : ℝ) = 2 * π * (k.1 x : ℝ) := congrFun (congrArg Subtype.val h) x
    exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' this)
  mid x g := by
    constructor
    · intro hg
      obtain ⟨U, hU, g, rfl⟩ := Presheaf.exists_germ _ g
      rw [Hom.stalk_germ, Presheaf.germ_eq_zero_iff] at hg
      obtain ⟨W, hW, k, e⟩ := hg
      have ex (y : W) : ∃ n : ℤ, 2 * π * (n : ℝ) = g.1 ⟨y.1, k y.2⟩ := by
        have h : ((g.1 ⟨y.1, k y.2⟩ : ℝ) : Real.Angle) = ((0 : ℝ) : Real.Angle) :=
          congrFun (congrArg Subtype.val e) y
        obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
        exact ⟨n, by linarith⟩
      choose n hn using ex
      have hc : IsLocallyConstant n := (IsLocallyConstant.iff_continuous n).2
        (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 (by
          have e : (fun y => (n y : ℝ)) = fun y : W => g.1 ⟨y.1, k y.2⟩ / (2 * π) := by
            funext y
            rw [← hn y]
            field_simp
          change Continuous fun y => (n y : ℝ)
          rw [e]
          exact (Continuous.comp g.2 (continuous_subtypeVal.subtype_mk _)).div_const _))
      exact (Stalks.mem_range_stalk _ hU g).2 ⟨W, hW, k, ⟨n, hc⟩, Subtype.ext (funext hn)⟩
    · rintro ⟨n, rfl⟩
      obtain ⟨U, hU, n, rfl⟩ := Presheaf.exists_germ _ n
      rw [Hom.stalk_germ, Hom.stalk_germ, ← map_zero (Presheaf.germ _ hU)]
      refine congrArg _ (Subtype.ext (funext fun y => ?_))
      change ((2 * π * (n.1 y : ℝ) : ℝ) : Real.Angle) = ((0 : ℝ) : Real.Angle)
      exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨n.1 y, by ring⟩
  surj x h := by
    obtain ⟨U, hU, h, rfl⟩ := Presheaf.exists_germ _ h
    -- near `x` the direction differs from the one at `x` by less than half a turn
    let c : Real.Angle := h.1 ⟨x, hU⟩
    have hc : Continuous fun y : U => h.1 y - c := Continuous.sub h.2 continuous_const
    let W : Opens X := ⟨Subtype.val '' {y : U | h.1 y - c ≠ (π : Real.Angle)},
      U.2.isOpenMap_subtypeVal _ (isOpen_ne.preimage hc)⟩
    have k : W ≤ U := by
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    refine (Stalks.mem_range_stalk _ hU h).2 ⟨W, ⟨⟨x, hU⟩, ?_, rfl⟩, k,
      ⟨fun y => (h.1 ⟨y.1, k y.2⟩ - c).toReal + c.toReal, ?_⟩, Subtype.ext (funext fun y => ?_)⟩
    · change c - c ≠ (π : Real.Angle)
      rw [sub_self]
      exact Real.Angle.pi_ne_zero.symm
    · refine Continuous.add (continuous_iff_continuousAt.2 fun y => ?_) continuous_const
      have hy : h.1 ⟨y.1, k y.2⟩ - c ≠ (π : Real.Angle) := by
        obtain ⟨_, z, hz, rfl⟩ := y
        exact hz
      exact ContinuousAt.comp (f := fun y : W => h.1 ⟨y.1, k y.2⟩ - c)
        (continuousAt_toReal hy)
        (hc.comp (continuous_subtypeVal.subtype_mk _)).continuousAt
    · change (((h.1 ⟨y.1, k y.2⟩ - c).toReal + c.toReal : ℝ) : Real.Angle) = h.1 ⟨y.1, k y.2⟩
      rw [Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_toReal, sub_add_cancel]

/-- The direction in which a place `z ≠ 0` is seen from `0`. -/
noncomputable def seen : (continuousSheaf Plane Real.Angle).sec ⊤ :=
  ⟨fun z => (Complex.arg (z.1 : ℂ) : Real.Angle), continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (f := fun z : (⊤ : Opens Plane) => (z.1 : ℂ))
      (Complex.continuousAt_arg_coe_angle z.1.2) (by fun_prop)⟩

/-- There is no continuous angle for all places around `0`. -/
theorem seen_no_lift : ¬∃ t, (direction Plane).app ⊤ t = seen := by
  rintro ⟨t, ht⟩
  refine no_angle (f := fun z => (z : ℂ)) (fun z => z.2) one_ne_zero (fun s => ?_)
    ⟨fun z => t.1 ⟨z, trivial⟩, Continuous.comp t.2 (continuous_id.subtype_mk _), fun z => ?_⟩
  · change Complex.exp _ = _
    rw [walk, Complex.norm_exp_ofReal_mul_I]
    simp
  · have h : ((t.1 ⟨z, trivial⟩ : ℝ) : Real.Angle) = (Complex.arg (z : ℂ) : Real.Angle) :=
      congrFun (congrArg Subtype.val ht) ⟨z, trivial⟩
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
    rw [IsAngle]
    have e : Complex.exp (t.1 ⟨z, trivial⟩ * Complex.I) =
        Complex.exp (Complex.arg (z : ℂ) * Complex.I) := by
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
      rw [show t.1 ⟨z, trivial⟩ = Complex.arg (z : ℂ) + 2 * π * n by linarith]
      push_cast
      ring
    rw [e, Complex.norm_mul_exp_arg_mul_I]

/-- The plane without the numbers that are real and at most `0`, and the plane without those that are
real and at least `0`. -/
def halves : Fin 2 → Opens Plane := ![
  ⟨{z | (z : ℂ) ∈ Complex.slitPlane}, Complex.isOpen_slitPlane.preimage continuous_subtypeVal⟩,
  ⟨{z | -(z : ℂ) ∈ Complex.slitPlane},
    Complex.isOpen_slitPlane.preimage continuous_subtypeVal.neg⟩]

theorem halves_cover : ⨆ a, halves a = ⊤ := by
  refine top_le_iff.1 fun z _ => Opens.mem_iSup.2 ?_
  by_cases h : (z : ℂ) ∈ Complex.slitPlane
  · exact ⟨0, h⟩
  · refine ⟨1, ?_⟩
    change -(z : ℂ) ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff] at h ⊢
    push Not at h
    refine Or.inl ?_
    rw [Complex.neg_re]
    have : (z : ℂ).re ≠ 0 := fun h0 => z.2 (Complex.ext h0 h.2)
    exact neg_pos.2 (lt_of_le_of_ne h.1 this)

/-- On each of the two sets there is a continuous angle. -/
theorem halves_lift : ∀ a, ∃ g, (direction Plane).app (halves a) g =
    (continuousSheaf Plane Real.Angle).res le_top seen := by
  intro a
  fin_cases a
  · refine ⟨⟨fun z => Complex.arg (z.1 : ℂ), continuous_iff_continuousAt.2 fun z => ?_⟩, rfl⟩
    exact ContinuousAt.comp (f := fun z : halves 0 => (z.1 : ℂ))
      (Complex.continuousAt_arg z.2) (by fun_prop)
  · refine ⟨⟨fun z => Complex.arg (-(z.1 : ℂ)) + π,
      Continuous.add (continuous_iff_continuousAt.2 fun z => ?_) continuous_const⟩,
      Subtype.ext (funext fun z => ?_)⟩
    · exact ContinuousAt.comp (f := fun z : halves 1 => -(z.1 : ℂ))
        (Complex.continuousAt_arg z.2) (by fun_prop)
    · change ((Complex.arg (-(z.1 : ℂ)) + π : ℝ) : Real.Angle) = (Complex.arg (z.1 : ℂ) : Real.Angle)
      rw [Real.Angle.coe_add, Complex.arg_neg_coe_angle z.1.2, add_assoc, ← Real.Angle.coe_add,
        ← two_mul, Real.Angle.coe_two_pi, add_zero]

/-- Drill `dev.top.sheaves.exact.around-the-lamp/always-liftable`. Let `0 → F → G → H → 0` be an exact
sequence of sheaves of abelian groups on `X`, with the maps `i` and `p`, let `h` be a section of `H` over
`X`, and let `X` be covered by finitely many open sets `U a` on which `h` has lifts.

* Line 0 follows: there are lifts `g a` over all `U a` together.
* Line 1 follows: for all `a` and `b` exactly one section of `F` over `U a ∩ U b` goes to `g b - g a`.
* Line 2 follows: these sections satisfy the rule on `U a ∩ U b ∩ U c`.
* Line 4 follows from line 3: if `f a b = s b - s a`, the sections `g a - i (s a)` agree wherever two of
  the sets meet, they come from a section over `X`, and any such section is a lift of `h`.
* Lines 0 to 2 can hold and line 3 fail. More exactly, there are such `s a` if and only if `h` has a lift
  over `X`.

The example against line 3 is the lamp: on the plane without `0` whole turns, continuous real functions
and continuous directions form an exact sequence, and `h` is the direction seen from `0`. It has lifts on
two open sets that cover the plane without `0`, and none on the whole. For *any* lifts on the two sets
the differences are not differences of sections of `F`. -/
theorem always_liftable :
    (∀ (X : Type) [TopologicalSpace X] (F G H : Presheaf X) (i : Hom F G) (p : Hom G H),
      F.IsSheaf → G.IsSheaf → H.IsSheaf → ShortExact i p →
      ∀ (h : H.sec ⊤) (m : ℕ) (U : Fin m → Opens X), ⨆ a, U a = ⊤ →
        (∀ a, ∃ g, p.app (U a) g = H.res le_top h) →
      (∃ g : ∀ a, G.sec (U a), Lifts p U h g) ∧
      ∀ g : ∀ a, G.sec (U a), Lifts p U h g →
        (∀ a b, ∃! f : F.sec (U a ⊓ U b),
          i.app _ f = G.res inf_le_right (g b) - G.res inf_le_left (g a)) ∧
        ∀ f : ∀ a b, F.sec (U a ⊓ U b), Compares i U g f →
          f ∈ Z1 F U ∧
          (∀ s : ∀ a, F.sec (U a), IsCorrection U f s →
            (∀ a b, G.res (inf_le_left : U a ⊓ U b ≤ U a) (g a - i.app _ (s a)) =
              G.res inf_le_right (g b - i.app _ (s b))) ∧
            (∃ t : G.sec ⊤, ∀ a, G.res le_top t = g a - i.app _ (s a)) ∧
            ∀ t : G.sec ⊤, (∀ a, G.res le_top t = g a - i.app _ (s a)) → p.app ⊤ t = h) ∧
          ((∃ s, IsCorrection U f s) ↔ ∃ t : G.sec ⊤, p.app ⊤ t = h)) ∧
    ((constantSheaf Plane ℤ).IsSheaf ∧ (continuousSheaf Plane ℝ).IsSheaf ∧
      (continuousSheaf Plane Real.Angle).IsSheaf ∧ ShortExact (turns Plane) (direction Plane) ∧
      ⨆ a, halves a = ⊤ ∧
      (∃ g f, Lifts (direction Plane) halves seen g ∧ Compares (turns Plane) halves g f) ∧
      (∀ g f, Lifts (direction Plane) halves seen g → Compares (turns Plane) halves g f →
        ¬∃ s, IsCorrection halves f s) ∧
      ¬∃ t, (direction Plane).app ⊤ t = seen) := by
  have main : ∀ (X : Type) [TopologicalSpace X] (F G H : Presheaf X) (i : Hom F G) (p : Hom G H),
      F.IsSheaf → G.IsSheaf → H.IsSheaf → ShortExact i p →
      ∀ (h : H.sec ⊤) (m : ℕ) (U : Fin m → Opens X), ⨆ a, U a = ⊤ →
        (∀ a, ∃ g, p.app (U a) g = H.res le_top h) →
      (∃ g : ∀ a, G.sec (U a), Lifts p U h g) ∧
      ∀ g : ∀ a, G.sec (U a), Lifts p U h g →
        (∀ a b, ∃! f : F.sec (U a ⊓ U b),
          i.app _ f = G.res inf_le_right (g b) - G.res inf_le_left (g a)) ∧
        ∀ f : ∀ a b, F.sec (U a ⊓ U b), Compares i U g f →
          f ∈ Z1 F U ∧
          (∀ s : ∀ a, F.sec (U a), IsCorrection U f s →
            (∀ a b, G.res (inf_le_left : U a ⊓ U b ≤ U a) (g a - i.app _ (s a)) =
              G.res inf_le_right (g b - i.app _ (s b))) ∧
            (∃ t : G.sec ⊤, ∀ a, G.res le_top t = g a - i.app _ (s a)) ∧
            ∀ t : G.sec ⊤, (∀ a, G.res le_top t = g a - i.app _ (s a)) → p.app ⊤ t = h) ∧
          ((∃ s, IsCorrection U f s) ↔ ∃ t : G.sec ⊤, p.app ⊤ t = h) := by
    intro X _ F G H i p hF hG hH e h m U hU hl
    refine ⟨Classical.skolem.1 hl, fun g hg => ?_⟩
    obtain ⟨f₀, hf₀, -⟩ := Exact.exists_cocycle hF hG hH e hg
    have inj := fun V => (Exact.sections_exact hF hG hH e V).1
    refine ⟨fun a b => ⟨f₀.1 a b, hf₀ a b, fun f' hf' => inj _ (hf'.trans (hf₀ a b).symm)⟩,
      fun f hf => ?_⟩
    obtain rfl : f = f₀.1 := funext fun a => funext fun b =>
      inj _ ((hf a b).trans (hf₀ a b).symm)
    refine ⟨f₀.2, fun s hs => ?_, ?_⟩
    · have agree (a b) : G.res (inf_le_left : U a ⊓ U b ≤ U a) (g a - i.app _ (s a)) =
          G.res inf_le_right (g b - i.app _ (s b)) := by
        have h1 := hf a b
        rw [hs a b, map_sub, i.naturality, i.naturality] at h1
        rw [map_sub, map_sub]
        rw [sub_eq_sub_iff_add_eq_add] at h1 ⊢
        rw [add_comm, h1, add_comm]
      refine ⟨agree, hG.glue (fun a => (le_top : U a ≤ ⊤)) hU.ge _ agree, fun t ht => ?_⟩
      refine hH.ext (fun a => (le_top : U a ≤ ⊤)) hU.ge fun a => ?_
      rw [← p.naturality, ht, map_sub, Exact.comp_zero hH e, sub_zero, hg]
    · rw [Exact.class_eq_zero_iff hF hG hH e hU hg hf₀, cls_eq_zero_iff]
      rfl
  have sF : (constantSheaf Plane ℤ).IsSheaf := functions_isSheaf _
  have sG : (continuousSheaf Plane ℝ).IsSheaf := functions_isSheaf _
  have sH : (continuousSheaf Plane Real.Angle).IsSheaf := functions_isSheaf _
  have ex := main Plane _ _ _ _ _ sF sG sH (turns_exact Plane) seen 2 halves halves_cover
    halves_lift
  refine ⟨main, sF, sG, sH, turns_exact Plane, halves_cover, ?_, fun g f hg hf hs =>
    seen_no_lift ((((ex.2 g hg).2 f hf).2.2).1 hs), seen_no_lift⟩
  obtain ⟨g, hg⟩ := ex.1
  choose f hf using fun a b => ((ex.2 g hg).1 a b).exists
  exact ⟨g, f, hg, hf⟩

end Lift

end Arche.Drills.Items.AroundTheLamp
