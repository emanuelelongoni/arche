import Arche.Lessons.GeoBlowUps.Points

/-! Three examples: the cusp, a knot and the sharper cusps. -/

open Filter Topology Polynomial
namespace Arche.Lessons.GeoBlowUps.Cusp
open Shared Points
noncomputable section

/-- A line `a x + b y + c`. -/
def line (a b c : ℂ) (z : ℂ × ℂ) : ℂ := a * z.1 + b * z.2 + c

lemma line_an (a b c : ℂ) (q : ℂ × ℂ) : AnalyticAt ℂ (line a b c) q :=
  ((analyticAt_const.fun_mul analyticAt_fst).fun_add (analyticAt_const.fun_mul analyticAt_snd)).fun_add
    analyticAt_const

lemma line_form (a b c : ℂ) (k : ℕ) (z : ℂ × ℂ) :
    form (line a b c) 0 k z = (C (a * z.1 + b * z.2) * X + C c : ℂ[X]).coeff k :=
  form_poly _ (fun lam => by simp [line]; ring) k

lemma line_order {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : HasOrder (line a b 0) 0 1 := by
  refine ⟨line_an _ _ _ _, fun k hk z => ?_, ?_⟩
  · obtain rfl : k = 0 := by omega
    simp [line_form]
  · rcases h with h | h
    · exact ⟨(1, 0), by simp [line_form, h]⟩
    · exact ⟨(0, 1), by simp [line_form, h]⟩

/-- The strict transform of a line through `0`, in both charts. -/
lemma line_strict {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : strict (line a b 0) 1 = line 0 b a :=
  strict_of (line_order h) (by unfold line; fun_prop) fun x t => by simp only [line]; ring

lemma line_swap (a b : ℂ) : line a b 0 ∘ Prod.swap = line b a 0 := by
  funext z; simp only [line, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]; ring

/-- The cusp: after the first blow-up the curve is `t ^ 2 = x`; it is smooth and has the contact `2`
with the exceptional curve `x = 0`. -/
lemma cusp_first : HasOrder (two 1 2 3) 0 2 ∧ (∀ x y, form (two 1 2 3) 0 2 (x, y) = y ^ 2) ∧
    (∀ x t, chart (two 1 2 3) 2 (some 0) (x, t) = t ^ 2 - x) ∧
    (∀ e, chart (two 1 2 3) 2 e (base e) = 0 ↔ e = some 0) ∧
    HasOrder (chart (two 1 2 3) 2 (some 0)) (base (some 0)) 1 ∧
    (∀ x t, chart (two 1 2 3) 2 (some 0) (x, t) = 0 ↔ (x, t) = (t ^ 2, t)) ∧
    analyticOrderAt (fun t : ℂ => ((t ^ 2, t) : ℂ × ℂ).1) 0 = 2 := by
  have o : HasOrder (two 1 2 3) 0 2 := two_order (u := 1) one_ne_zero (a := 2) (b := 3) (by norm_num) (by norm_num)
  have c : chart (two 1 2 3) 2 (some 0) = two 1 2 1 := two_strict one_ne_zero (by norm_num) (by norm_num)
  refine ⟨o, fun x y => by rw [two_form]; simp, fun x t => by rw [c]; simp [two],
    two_points one_ne_zero (by norm_num) (by norm_num), ?_, fun x t => ?_, ?_⟩
  · rw [c]; exact two_order (u := 1) one_ne_zero (a := 2) (b := 1) (by norm_num) (by norm_num)
  · rw [c]; simp only [two, one_mul, pow_one, sub_eq_zero, Prod.mk.injEq, and_true]; exact eq_comm
  · have := (analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).analyticOrderAt_eq_natCast (n := 1) |>.mpr
      ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun z => by simp⟩
    have an : AnalyticAt ℂ (fun t : ℂ => t ^ 2) 0 := analyticAt_id.fun_pow 2
    exact (an.analyticOrderAt_eq_natCast (n := 2)).mpr
      ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun z => by simp⟩

/-- The second blow-up, at the point of contact: the curve `t ^ 2 = x` has only the direction `(0 : 1)`,
that of the exceptional curve. In the chart `(t, s)` with `x = s t` it becomes `t - s`, the old
exceptional curve becomes `s = 0`, and the new one is `t = 0`. -/
lemma cusp_second : (∀ e, chart (two 1 2 1) 1 e (base e) = 0 ↔ e = none) ∧
    chart (two 1 2 1) 1 none = line 1 (-1) 0 ∧ chart (line 1 0 0) 1 none = line 0 1 0 := by
  refine ⟨two_points' one_ne_zero one_pos (by norm_num), ?_, ?_⟩
  · have o := swapped (two_order (u := 1) one_ne_zero (a := 2) (b := 1) (by norm_num) (by norm_num))
    exact strict_of o (by unfold line; fun_prop) fun x t => by
      simp only [two, line, Function.comp_apply, Prod.swap_prod_mk]; norm_num; ring
  · simp only [chart, line_swap]
    exact line_strict (Or.inr one_ne_zero)

/-- The third blow-up, at `t = s = 0`: three lines with three directions pass through this point. They
are separated, and the curve meets only the newest exceptional curve, with another tangent. -/
lemma cusp_third : (∀ e, chart (line 1 (-1) 0) 1 e (base e) = 0 ↔ e = some 1) ∧
    (∀ e, chart (line 0 1 0) 1 e (base e) = 0 ↔ e = some 0) ∧
    (∀ e, chart (line 1 0 0) 1 e (base e) = 0 ↔ e = none) ∧
    chart (line 1 (-1) 0) 1 (some 1) = line 0 (-1) 1 ∧
    form (chart (line 1 (-1) 0) 1 (some 1)) (base (some 1)) 1 (0, 1) ≠ 0 := by
  have c : chart (line 1 (-1) 0) 1 (some 1) = line 0 (-1) 1 := line_strict (Or.inl one_ne_zero)
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, c, ?_⟩
  · rw [chart_base, line_form]
    cases e with
    | none => simp [dir]
    | some d => simp only [dir, Option.some.injEq]; simp [← sub_eq_add_neg, sub_eq_zero]; exact eq_comm
  · rw [chart_base, line_form]; cases e <;> simp [dir]
  · rw [chart_base, line_form]; cases e <;> simp [dir]
  · rw [c, form_poly (C (-1) * X) (fun lam => by simp [line, base])]
    simp

/-- The curve `y ^ 2 = x ^ 2 + x ^ 3`. -/
def knot (z : ℂ × ℂ) : ℂ := z.2 ^ 2 - z.1 ^ 2 - z.1 ^ 3

/-- Its strict transform. -/
def knot' (z : ℂ × ℂ) : ℂ := z.2 ^ 2 - 1 - z.1

lemma knot_line (z : ℂ × ℂ) (lam : ℂ) : knot (0 + lam • z) =
    (C (z.2 ^ 2 - z.1 ^ 2) * X ^ 2 - C (z.1 ^ 3) * X ^ 3 : ℂ[X]).eval lam := by simp [knot]; ring

lemma knot_an (q : ℂ × ℂ) : AnalyticAt ℂ knot q :=
  ((analyticAt_snd.fun_pow 2).fun_sub (analyticAt_fst.fun_pow 2)).fun_sub (analyticAt_fst.fun_pow 3)

lemma knot'_an (q : ℂ × ℂ) : AnalyticAt ℂ knot' q :=
  ((analyticAt_snd.fun_pow 2).fun_sub analyticAt_const).fun_sub analyticAt_fst

lemma knot'_line {c : ℂ} (h : c ^ 2 = 1) (z : ℂ × ℂ) (lam : ℂ) : knot' ((0, c) + lam • z) =
    (C (2 * c * z.2 - z.1) * X + C (z.2 ^ 2) * X ^ 2 : ℂ[X]).eval lam := by
  simp [knot']; linear_combination h

/-- One blow-up separates the branches of the knot. -/
lemma knot_blow : HasOrder knot 0 2 ∧ (∀ x y, form knot 0 2 (x, y) = y ^ 2 - x ^ 2) ∧
    (∀ x t, strict knot 2 (x, t) = t ^ 2 - 1 - x) ∧
    (∀ e, chart knot 2 e (base e) = 0 ↔ e = some 1 ∨ e = some (-1)) ∧
    ∀ c : ℂ, c ^ 2 = 1 → HasOrder (chart knot 2 (some c)) (base (some c)) 1 ∧
      form (chart knot 2 (some c)) (base (some c)) 1 (0, 1) ≠ 0 := by
  have f (x y : ℂ) : form knot 0 2 (x, y) = y ^ 2 - x ^ 2 := by
    rw [form_poly _ (knot_line (x, y))]; simp [coeff_X_pow, -map_sub, -map_pow]
  have o : HasOrder knot 0 2 := by
    refine order_of (knot_an 0) _ knot_line (fun k hk z => ?_) ⟨(0, 1), ?_⟩
    · have h2 : k ≠ 2 := by omega
      have h3 : k ≠ 3 := by omega
      simp [coeff_X_pow, h2, h3, -map_sub, -map_pow]
    · simp [coeff_X_pow, -map_sub, -map_pow]
  have s : strict knot 2 = knot' :=
    strict_of o (by unfold knot'; fun_prop) fun x t => by simp only [knot, knot']; ring
  refine ⟨o, f, fun x t => by rw [s]; rfl, fun e => ?_, fun c hc => ?_⟩
  · rw [chart_base]
    cases e with
    | none => simp [dir, f]
    | some c => simp [dir, f, sub_eq_zero]
  · have c0 : c ≠ 0 := by rintro rfl; simp at hc
    have t : (C (2 * c * ((0 : ℂ), (1 : ℂ)).2 - ((0 : ℂ), (1 : ℂ)).1) * X +
        C (((0 : ℂ), (1 : ℂ)).2 ^ 2) * X ^ 2 : ℂ[X]).coeff 1 ≠ 0 := by
      simp [coeff_X_pow, -map_mul, c0]
    simp only [chart, s, base]
    refine ⟨order_of (knot'_an _) _ (knot'_line hc) (fun k hk z => ?_) ⟨_, t⟩, ?_⟩
    · obtain rfl : k = 0 := by omega
      simp
    · rw [form_poly _ (knot'_line hc (0, 1))]; exact t

/-- The curve `y ^ 2 = x ^ (2 k + 1)` after `j` blow-ups. -/
lemma sharper {k : ℕ} : ∀ j ≤ k, (fun F => chart F 2 (some 0))^[j] (two 1 2 (2 * k + 1)) =
    two 1 2 (2 * (k - j) + 1) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    rw [Function.iterate_succ_apply', ih (by omega)]
    refine (two_strict one_ne_zero (by norm_num) (by omega)).trans ?_
    congr 1; omega

/-- geo.blow-ups.eg-cusp. The cusp `y ^ 2 = x ^ 3`: one blow-up makes it smooth with the contact `2`
with the exceptional curve; after a second one three curves with three tangents pass through one
point; a third one separates them. The knot `y ^ 2 = x ^ 2 + x ^ 3`: one blow-up is enough. The curve
`y ^ 2 = x ^ (2 k + 1)`: before each of the first `k` blow-ups the order is `2` and there is one point
over `0`, and after them it is `1`; the slope is `k + 1 / 2`. -/
theorem cusp :
    (HasOrder (two 1 2 3) 0 2 ∧ (∀ x y, form (two 1 2 3) 0 2 (x, y) = y ^ 2) ∧
      (∀ x t, chart (two 1 2 3) 2 (some 0) (x, t) = t ^ 2 - x) ∧
      (∀ e, chart (two 1 2 3) 2 e (base e) = 0 ↔ e = some 0) ∧
      HasOrder (chart (two 1 2 3) 2 (some 0)) (base (some 0)) 1 ∧
      (∀ x t, chart (two 1 2 3) 2 (some 0) (x, t) = 0 ↔ (x, t) = (t ^ 2, t)) ∧
      analyticOrderAt (fun t : ℂ => ((t ^ 2, t) : ℂ × ℂ).1) 0 = 2) ∧
    ((∀ e, chart (two 1 2 1) 1 e (base e) = 0 ↔ e = none) ∧
      chart (two 1 2 1) 1 none = line 1 (-1) 0 ∧ chart (line 1 0 0) 1 none = line 0 1 0) ∧
    ((∀ e, chart (line 1 (-1) 0) 1 e (base e) = 0 ↔ e = some 1) ∧
      (∀ e, chart (line 0 1 0) 1 e (base e) = 0 ↔ e = some 0) ∧
      (∀ e, chart (line 1 0 0) 1 e (base e) = 0 ↔ e = none) ∧
      chart (line 1 (-1) 0) 1 (some 1) = line 0 (-1) 1 ∧
      form (chart (line 1 (-1) 0) 1 (some 1)) (base (some 1)) 1 (0, 1) ≠ 0) ∧
    (HasOrder knot 0 2 ∧ (∀ x y, form knot 0 2 (x, y) = y ^ 2 - x ^ 2) ∧
      (∀ x t, strict knot 2 (x, t) = t ^ 2 - 1 - x) ∧
      (∀ e, chart knot 2 e (base e) = 0 ↔ e = some 1 ∨ e = some (-1)) ∧
      ∀ c : ℂ, c ^ 2 = 1 → HasOrder (chart knot 2 (some c)) (base (some c)) 1 ∧
        form (chart knot 2 (some c)) (base (some c)) 1 (0, 1) ≠ 0) ∧
    ∀ k : ℕ, 1 ≤ k → (∀ x t, chart (two 1 2 (2 * k + 1)) 2 (some 0) (x, t) = t ^ 2 - x ^ (2 * k - 1)) ∧
      (∀ j < k, ∃ F, (fun F => chart F 2 (some 0))^[j] (two 1 2 (2 * k + 1)) = F ∧ HasOrder F 0 2 ∧
        ∀ e, chart F 2 e (base e) = 0 ↔ e = some 0) ∧
      HasOrder ((fun F => chart F 2 (some 0))^[k] (two 1 2 (2 * k + 1))) 0 1 ∧
      ∃ n : ℕ, analyticOrderAt (fun x : ℂ => -x ^ (2 * k + 1)) 0 = n ∧ (n : ℚ) / 2 = k + 1 / 2 := by
  refine ⟨cusp_first, cusp_second, cusp_third, knot_blow, fun k hk => ⟨fun x t => ?_, fun j hj => ?_, ?_, ?_⟩⟩
  · rw [show chart (two 1 2 (2 * k + 1)) 2 (some 0) = two 1 2 (2 * k + 1 - 2) from
      two_strict one_ne_zero (by norm_num) (by omega), show 2 * k + 1 - 2 = 2 * k - 1 by omega]
    simp [two]
  · refine ⟨_, sharper j hj.le, ?_, two_points one_ne_zero (by norm_num) (by omega)⟩
    have := two_order (u := 1) one_ne_zero (a := 2) (b := 2 * (k - j) + 1) (by norm_num) (by omega)
    rwa [min_eq_left (by omega)] at this
  · rw [sharper k le_rfl, Nat.sub_self]
    exact two_order (u := 1) one_ne_zero (a := 2) (b := 1) (by norm_num) (by norm_num)
  · refine ⟨2 * k + 1, ?_, by push_cast; ring⟩
    have an : AnalyticAt ℂ (fun x : ℂ => -x ^ (2 * k + 1)) 0 := (analyticAt_id.fun_pow _).fun_neg
    exact an.analyticOrderAt_eq_natCast.mpr
      ⟨fun _ => -1, analyticAt_const, by simp, Eventually.of_forall fun z => by simp⟩
end
end Arche.Lessons.GeoBlowUps.Cusp
