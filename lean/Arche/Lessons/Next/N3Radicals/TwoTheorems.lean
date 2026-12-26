import Arche.Lessons.Next.N3Radicals.Star
import Arche.Lessons.MissingAlgebra.Parameters.NoFormula

/-! # What the two theorems forbid (`x.fld.parameter.two-theorems`) -/

namespace Arche.Lessons.Next.N3Radicals.TwoTheorems

open Polynomial Set Topology unitInterval Arche.Lessons.MissingAlgebra.Parameters
open Arche.Lessons.Next.N3Radicals.Star

/-! ### Step 1. The real root for `t > 4` -/

/-- The function `g(x) = 5x - x⁵`. -/
def h (x : ℝ) : ℝ := 5 * x - x ^ 5

theorem h_continuous : Continuous h := by unfold h; fun_prop

theorem h_deriv (x : ℝ) : deriv h x = 5 * (1 - x ^ 4) := by
  have e : HasDerivAt h (5 * 1 - (5 : ℕ) * x ^ (5 - 1)) x :=
    ((hasDerivAt_id x).const_mul 5).sub (hasDerivAt_pow 5 x)
  rw [e.deriv]; norm_num; ring

/-- `g` increases on `[-1, 1]`. -/
theorem h_mid : StrictMonoOn h (Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) h_continuous.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  have h2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  rw [h_deriv]; nlinarith [sq_nonneg x]

/-- `g` decreases from `1` on. -/
theorem h_right : StrictAntiOn h (Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) h_continuous.continuousOn fun x hx => ?_
  rw [interior_Ici, mem_Ioi] at hx
  have h2 : 1 < x ^ 2 := by nlinarith
  rw [h_deriv]; nlinarith

/-- `g` decreases up to `-1`. -/
theorem h_left : StrictAntiOn h (Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) h_continuous.continuousOn fun x hx => ?_
  rw [interior_Iic, mem_Iio] at hx
  have h2 : 1 < x ^ 2 := by nlinarith
  rw [h_deriv]; nlinarith

theorem h_le {x : ℝ} (hx : -1 ≤ x) : h x ≤ 4 := by
  have h1 : h 1 = 4 := by norm_num [h]
  rw [← h1]
  rcases le_total x 1 with h2 | h2
  · exact h_mid.monotoneOn ⟨hx, h2⟩ ⟨by norm_num, le_rfl⟩ h2
  · exact h_right.antitoneOn self_mem_Ici h2 h2

/-- `g` takes on `(-∞, -1]` each value from `-4` on. -/
theorem h_surj {t : ℝ} (ht : -4 ≤ t) : ∃ x ≤ -1, h x = t := by
  have h1 : h (-1) = -4 := by norm_num [h]
  have h2 : t ≤ h (-(t + 6)) := by
    have e : h (-(t + 6)) = (t + 6) * ((t + 6) ^ 4 - 5) := by unfold h; ring
    have h4 : 1 * 1 ≤ (t + 6) ^ 2 * (t + 6) ^ 2 := mul_le_mul (by nlinarith) (by nlinarith)
      zero_le_one (sq_nonneg _)
    have h6 : 4 ≤ (t + 6) ^ 2 := by nlinarith
    have h5 : 6 ≤ (t + 6) ^ 4 := by nlinarith
    rw [e]; nlinarith
  obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc' (by linarith : -(t + 6) ≤ -1)
    h_continuous.continuousOn ⟨h1 ▸ ht, h2⟩
  exact ⟨x, hx.2, hxt⟩

/-- Part (a): the root is the inverse of a continuous monotone function. -/
theorem half_line : ∃ s : ℝ → ℝ, ContinuousOn s (Ioi 4) ∧
    ∀ t > 4, ∀ x : ℝ, x ^ 5 - 5 * x + t = 0 ↔ x = s t := by
  -- `-g` as an increasing bijection from `(-∞, -1]` to `(-∞, 4]`
  let k : Iic (-1 : ℝ) → Iic (4 : ℝ) := fun x => ⟨-h x, by
    have h1 : h (-1) = -4 := by norm_num [h]
    have := h_left.antitoneOn x.2 (self_mem_Iic (a := (-1 : ℝ))) x.2
    rw [h1] at this; exact mem_Iic.2 (by linarith)⟩
  have hk : StrictMono k := fun x y hxy => neg_lt_neg (h_left x.2 y.2 hxy)
  have hs : Function.Surjective k := fun t => by
    obtain ⟨x, hx, hxt⟩ := h_surj (t := -t) (by have := mem_Iic.1 t.2; linarith)
    exact ⟨⟨x, hx⟩, Subtype.ext (by change -h x = t; rw [hxt, neg_neg])⟩
  let e := hk.orderIsoOfSurjective k hs
  have he (u : Iic (4 : ℝ)) : h (e.symm u) = -u := by
    have := congrArg Subtype.val (e.apply_symm_apply u)
    change -h (e.symm u) = u at this
    linarith
  classical
  refine ⟨fun t => if ht : -t ≤ 4 then e.symm ⟨-t, ht⟩ else 0, ?_, fun t ht x => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun t : Ioi (4 : ℝ) => (e.symm ⟨-t, by
        have := mem_Ioi.1 t.2; exact mem_Iic.2 (by linarith)⟩ : ℝ) :=
      continuous_subtypeVal.comp (e.symm.continuous.comp (by fun_prop))
    convert this using 1
    ext t
    exact dite_eq_left _
  · have ht : 4 < t := ht
    have ht' : -t ≤ 4 := by linarith
    have hr := he ⟨-t, ht'⟩
    simp only [ht', dite_true]
    have e1 : x ^ 5 - 5 * x + t = 0 ↔ h x = t := by
      unfold h; constructor <;> intro h' <;> linarith
    rw [neg_neg] at hr
    rw [e1]
    constructor
    · intro hx
      have : x ≤ -1 := by
        by_contra! h'
        have := h_le h'.le
        linarith
      exact h_left.injOn this (e.symm ⟨-t, ht'⟩).2 (hx.trans hr.symm)
    · rintro rfl; exact hr

/-! ### Step 2. No continuous choice on the whole plane -/

/-- The plane without the points `4, 4i, -4, -4i`. -/
def Plane : Set ℂ := {t | t ≠ 4 ∧ t ≠ 4 * Complex.I ∧ t ≠ -4 ∧ t ≠ -(4 * Complex.I)}

theorem plane_eq : Plane = B 5 := by
  ext t
  have e : t ^ 4 - 4 ^ 4 =
      (t - 4) * ((t - 4 * Complex.I) * ((t - -4) * (t - -(4 * Complex.I)))) := by
    linear_combination (16 * t ^ 2 - 256) * Complex.I_sq
  have h1 : t ∈ B 5 ↔ t ^ 4 - 4 ^ 4 ≠ 0 := by
    change t ^ (5 - 1) ≠ _ ↔ _
    rw [sub_ne_zero]; norm_num
  rw [h1, e]
  simp only [mul_ne_zero_iff, sub_ne_zero, Plane, mem_ofPred_eq]

theorem root5 {t x : ℂ} : (fam 5 t).IsRoot x ↔ x ^ 5 - 5 * x + t = 0 := by
  rw [root_iff]; norm_num

theorem no_choice : ¬ ∃ g : C(Plane, ℂ), ∀ t, g t ^ 5 - 5 * g t + (t : ℂ) = 0 := by
  rintro ⟨g, hg⟩
  have hB (t : B 5) : (t : ℂ) ∈ Plane := by rw [plane_eq]; exact t.2
  let g' : C(B 5, ℂ) := ⟨fun t => g ⟨t, hB t⟩, by fun_prop⟩
  have hg' (t : B 5) : (fam 5 (t : ℂ)).IsRoot (g' t) := root5.2 (hg _)
  -- the root `x₀ = g(0)`, another root, and a loop that exchanges them
  let o := origin (n := 5) (by norm_num)
  obtain ⟨y, hy, hne⟩ : ∃ y, (fam 5 0).IsRoot y ∧ y ≠ g' o := by
    have hc := (ncard_iff (n := 5) (by norm_num)).2 o.2
    exact Set.exists_ne_of_one_lt_ncard (by rw [hc]; norm_num) (g' o)
  classical
  obtain ⟨γ, hγ⟩ := permutation (n := 5) (by norm_num)
    (Equiv.swap ⟨g' o, hg' o⟩ ⟨y, hy⟩)
  have h1 := hγ ⟨g' o, hg' o⟩
  rw [Equiv.swap_apply_left] at h1
  -- `g` along the loop follows `x₀` and returns
  have h2 : Moves 5 (fun s => (γ s : ℂ)) (g' o) (g' o) :=
    ⟨g'.comp γ.toContinuousMap, by simp [o], by simp [o], fun s => hg' (γ s)⟩
  exact hne (moves_unique (by norm_num) (γ := γ.map continuous_subtypeVal)
    (fun s => (γ s).2) h1 h2)

/-- A path in the half line that returns to its beginning returns the root as well. -/
theorem returns {s : ℝ → ℝ} (hs : ContinuousOn s (Ioi 4))
    (hr : ∀ t > 4, ∀ x : ℝ, x ^ 5 - 5 * x + t = 0 ↔ x = s t) (γ : C(I, ℝ)) (hγ : ∀ u, 4 < γ u)
    (h01 : γ 0 = γ 1) (ξ : C(I, ℂ)) (h0 : ξ 0 = s (γ 0))
    (hξ : ∀ u, ξ u ^ 5 - 5 * ξ u + (γ u : ℂ) = 0) : ξ 1 = ξ 0 := by
  have hB (u : I) : ((γ u : ℝ) : ℂ) ∈ B 5 := by
    change ((γ u : ℝ) : ℂ) ^ 4 ≠ _
    intro h
    have h' : γ u ^ 4 = 4 ^ 4 := by
      have : ((γ u : ℝ) : ℂ) ^ 4 = 4 ^ 4 := by rw [h]; norm_num
      exact_mod_cast this
    exact (pow_lt_pow_left₀ (hγ u) (by norm_num) (by norm_num : 4 ≠ 0)).ne' h'
  let η : C(I, ℂ) := ⟨fun u => (s (γ u) : ℂ),
    Complex.continuous_ofReal.comp (hs.comp_continuous γ.continuous hγ)⟩
  have hη (u : I) : (fam 5 (γ u : ℂ)).IsRoot (η u) :=
    root5.2 (by
    have := (hr _ (hγ u) _).2 rfl
    change (s (γ u) : ℂ) ^ 5 - 5 * (s (γ u) : ℂ) + (γ u : ℂ) = 0
    exact_mod_cast this)
  have := (follow (n := 5) (by norm_num) ⟨fun u => ⟨(γ u : ℂ), hB u⟩, by fun_prop⟩
    (x := (s (γ 0) : ℂ)) (hη 0)).unique (y₁ := ξ) (y₂ := η) ⟨h0, fun u => root5.2 (hξ u)⟩ ⟨rfl, hη⟩
  rw [this]
  change (s (γ 1) : ℂ) = s (γ 0)
  rw [h01]

/-! ### Step 3. The family `x⁵ - t` -/

/-- The plane without `0`. -/
abbrev Punctured := {t : ℂ // t ≠ 0}

/-- `ξ` follows a root of `x⁵ - t` along the path `γ`. -/
def Follows {a b : Punctured} (γ : Path a b) (ξ : C(I, ℂ)) : Prop := ∀ s, ξ s ^ 5 = γ s

theorem exists_follow {a b : Punctured} (γ : Path a b) {x : ℂ} (hx : x ^ 5 = a) :
    ∃ ξ, Follows γ ξ ∧ ξ 0 = x := by
  obtain ⟨ξ, h0, h⟩ := NoFormula.root_path (m := 5) (by norm_num)
    ⟨fun s => (γ s : ℂ), by fun_prop⟩ (ρ₀ := x) (by simpa using hx)
  exact ⟨ξ, h, h0⟩

/-- Two roots along one path keep their quotient, a fifth root of `1`. -/
theorem quotient {a b : Punctured} (γ : Path a b) {ξ η : C(I, ℂ)} (h : Follows γ ξ)
    (h' : Follows γ η) : ξ 1 / η 1 = ξ 0 / η 0 := by
  have hη (s) : η s ≠ 0 := fun h0 => (γ s).2 (by rw [← h' s, h0]; norm_num)
  have hfin : {z : ℂ | z ^ 5 = 1}.Finite :=
    ((nthRootsFinset 5 (1 : ℂ)).finite_toSet).subset fun z hz => by
      simpa [mem_nthRootsFinset] using hz
  obtain ⟨y, -, hy⟩ := (isPreconnected_univ (α := I)).eqOn_const_of_mapsTo
    (T := {z : ℂ | z ^ 5 = 1}) (f := fun s => ξ s / η s) hfin.isDiscrete
    (ξ.continuous.div η.continuous hη).continuousOn
    (fun s _ => by
      change (ξ s / η s) ^ 5 = 1
      rw [div_pow, h s, h' s, div_self (γ s).2]) ⟨1, one_pow 5⟩
  exact (hy (mem_univ 1)).trans (hy (mem_univ 0)).symm

/-- A loop multiplies all five roots by the same fifth root of `1`. -/
theorem turn {t : Punctured} (γ : Path t t) :
    ∃ ω : ℂ, ω ^ 5 = 1 ∧ ∀ ξ, Follows γ ξ → ξ 1 = ω * ξ 0 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (t : ℂ) (n := 5) (by norm_num)
  obtain ⟨η, hη, -⟩ := exists_follow γ hx
  have e0 : η 0 ^ 5 = t := by simpa using hη 0
  have e1 : η 1 ^ 5 = t := by simpa using hη 1
  have n0 : η 0 ≠ 0 := fun h => t.2 (by rw [← e0, h]; norm_num)
  have n1 : η 1 ≠ 0 := fun h => t.2 (by rw [← e1, h]; norm_num)
  refine ⟨η 1 / η 0, by rw [div_pow, e0, e1, div_self t.2], fun ξ hξ => ?_⟩
  have := quotient γ hξ hη
  field_simp at this ⊢
  linear_combination this

/-- Two turns commute, so a commutator of loops moves no root. -/
theorem commutator {t : Punctured} (α β : Path t t) (ξ : C(I, ℂ))
    (hξ : Follows (NoFormula.comm α β) ξ) : ξ 1 = ξ 0 := by
  obtain ⟨a, ha, hα⟩ := turn α
  obtain ⟨b, hb, hβ⟩ := turn β
  have a0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have b0 : b ≠ 0 := by rintro rfl; norm_num at hb
  -- where a root goes along `α` and `β`, forwards and backwards
  have mα (x : ℂ) (hx : x ^ 5 = t) : ∃ δ : Path x (a * x), ∀ s, δ s ^ 5 = α s := by
    obtain ⟨η, h, h0⟩ := exists_follow α hx
    exact ⟨⟨η, h0, by rw [← h0]; exact hα η h⟩, h⟩
  have mβ (x : ℂ) (hx : x ^ 5 = t) : ∃ δ : Path x (b * x), ∀ s, δ s ^ 5 = β s := by
    obtain ⟨η, h, h0⟩ := exists_follow β hx
    exact ⟨⟨η, h0, by rw [← h0]; exact hβ η h⟩, h⟩
  have h0 : ξ 0 ^ 5 = t := by simpa using hξ 0
  generalize hx : ξ 0 = x at h0
  -- the way of the root `x`: `x, a x, b a x`, then back along `α` from `b a x = a b x` to `b x`
  obtain ⟨δ₁, h₁⟩ := mα x h0
  obtain ⟨δ₂, h₂⟩ := mβ (a * x) (by rw [mul_pow, ha, h0, one_mul])
  obtain ⟨δ₃, h₃⟩ := mα (b * x) (by rw [mul_pow, hb, h0, one_mul])
  obtain ⟨δ₄, h₄⟩ := mβ x h0
  have hc : b * (a * x) = a * (b * x) := by ring
  let δ : Path x x := ((δ₁.trans δ₂).trans (δ₃.symm.cast hc rfl)).trans δ₄.symm
  have hδ : Follows (NoFormula.comm α β) δ.toContinuousMap := fun s => by
    change δ s ^ 5 = _
    simp only [δ, NoFormula.comm, Path.trans_apply, Path.symm_apply, Path.cast_coe]
    split_ifs
    exacts [h₁ _, h₂ _, h₃ _, h₄ _]
  have := quotient _ hξ hδ
  have x0 : x ≠ 0 := fun h => t.2 (by rw [← h0, h]; norm_num)
  have e0 : δ.toContinuousMap 0 = x := δ.source
  have e1 : δ.toContinuousMap 1 = x := δ.target
  rw [e0, e1, hx, div_left_inj₀ x0] at this
  exact this

/-- The loops do not give all permutations of the five roots. -/
theorem not_all (t : Punctured) : ∃ π : Equiv.Perm {x : ℂ // x ^ 5 = t},
    ¬ ∃ γ : Path t t, ∀ x : {x : ℂ // x ^ 5 = t}, ∃ ξ, Follows γ ξ ∧ ξ 0 = x ∧ ξ 1 = π x := by
  classical
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (t : ℂ) (n := 5) (by norm_num)
  have x0 : x ≠ 0 := fun h => t.2 (by rw [← hx, h]; norm_num)
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z 5 := ⟨_, Complex.isPrimitiveRoot_exp 5 (by norm_num)⟩
  have pw (k : ℕ) : (z ^ k * x) ^ 5 = t := by
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, hz.pow_eq_one, one_pow, one_mul, hx]
  have ne {i j : ℕ} (hi : i < 5) (hj : j < 5) (hij : i ≠ j) :
      (⟨z ^ i * x, pw i⟩ : {x : ℂ // x ^ 5 = t}) ≠ ⟨z ^ j * x, pw j⟩ := fun h =>
    hij (hz.pow_inj hi hj (mul_right_cancel₀ x0 (congrArg Subtype.val h)))
  -- exchange two roots and keep a third
  refine ⟨Equiv.swap ⟨z ^ 0 * x, pw 0⟩ ⟨z ^ 1 * x, pw 1⟩, ?_⟩
  rintro ⟨γ, hγ⟩
  obtain ⟨ω, -, hω⟩ := turn γ
  obtain ⟨ξ, h1, h2, h3⟩ := hγ ⟨z ^ 2 * x, pw 2⟩
  rw [Equiv.swap_apply_of_ne_of_ne (ne (by norm_num) (by norm_num) (by norm_num))
    (ne (by norm_num) (by norm_num) (by norm_num)), hω ξ h1, h2] at h3
  have w1 : ω = 1 := by
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 (hz.ne_zero (by norm_num))) x0) ?_
    rw [one_mul]; exact h3
  obtain ⟨η, k1, k2, k3⟩ := hγ ⟨z ^ 0 * x, pw 0⟩
  rw [Equiv.swap_apply_left, hω η k1, k2, w1, one_mul] at k3
  exact ne (by norm_num) (by norm_num) (by norm_num : 0 ≠ 1) (Subtype.ext k3)

/-- `x.fld.parameter.two-theorems.solution`. Let `f_t = x⁵ - 5x + t`.
(a) For real `t > 4` there is exactly one real root `s(t)`, and `s` is continuous on the half line.
(b) On the plane without `4, 4i, -4, -4i` no continuous function gives a root of `f_t` for every `t`;
but along each path in the half line that returns to its beginning the root `s(t)` returns as well.
(c) For `x⁵ - t` with `t ≠ 0` each root can be followed along each loop. A loop multiplies all roots
by the same fifth root of `1`, a commutator of loops moves no root, and the loops do not give all
permutations of the roots. -/
theorem main :
    (∃ s : ℝ → ℝ, ContinuousOn s (Ioi 4) ∧
      (∀ t > 4, ∀ x : ℝ, x ^ 5 - 5 * x + t = 0 ↔ x = s t) ∧
      ∀ γ : C(I, ℝ), (∀ u, 4 < γ u) → γ 0 = γ 1 → ∀ ξ : C(I, ℂ), ξ 0 = s (γ 0) →
        (∀ u, ξ u ^ 5 - 5 * ξ u + (γ u : ℂ) = 0) → ξ 1 = ξ 0) ∧
    (¬ ∃ g : C(Plane, ℂ), ∀ t, g t ^ 5 - 5 * g t + (t : ℂ) = 0) ∧
    ∀ t : Punctured,
      (∀ (γ : Path t t) (x : ℂ), x ^ 5 = t → ∃ ξ, Follows γ ξ ∧ ξ 0 = x) ∧
      (∀ γ : Path t t, ∃ ω : ℂ, ω ^ 5 = 1 ∧ ∀ ξ, Follows γ ξ → ξ 1 = ω * ξ 0) ∧
      (∀ (α β : Path t t) (ξ : C(I, ℂ)), Follows (NoFormula.comm α β) ξ → ξ 1 = ξ 0) ∧
      ∃ π : Equiv.Perm {x : ℂ // x ^ 5 = t}, ¬ ∃ γ : Path t t,
        ∀ x : {x : ℂ // x ^ 5 = t}, ∃ ξ, Follows γ ξ ∧ ξ 0 = x ∧ ξ 1 = π x := by
  obtain ⟨s, hs, hr⟩ := half_line
  exact ⟨⟨s, hs, hr, returns hs hr⟩, no_choice, fun t =>
    ⟨fun γ x hx => exists_follow γ hx, turn, commutator, not_all t⟩⟩

end Arche.Lessons.Next.N3Radicals.TwoTheorems
