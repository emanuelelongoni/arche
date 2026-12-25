import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearPMap

set_option autoImplicit false

namespace Arche.Developments.StickInTheDark.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.operators.dual-norm.stick-in-the-dark`, the exercise
"One more direction".

The proof is the one of the page: the triangle inequality, a least upper bound, and finitely many
steps. The theorem of Hahn and Banach is neither imported nor used.
-/

open Submodule

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `c` lies between all the numbers `g u - ‖u - y‖` and all the numbers `‖v + y‖ - g v`. -/
def Between (U : Submodule ℝ V) (g : U →ₗ[ℝ] ℝ) (y : V) (c : ℝ) : Prop :=
  ∀ u v : U, g u - ‖(u : V) - y‖ ≤ c ∧ c ≤ ‖(v : V) + y‖ - g v

/-- Part 2 of the exercise: only the triangle inequality is used. -/
theorem left_le_right {U : Submodule ℝ V} {g : U →ₗ[ℝ] ℝ} (hg : ∀ u, g u ≤ ‖(u : V)‖) (y : V)
    (u v : U) : g u - ‖(u : V) - y‖ ≤ ‖(v : V) + y‖ - g v := by
  have h1 : g u + g v ≤ ‖(u : V) + v‖ := by simpa using hg (u + v)
  have h2 : ‖(u : V) + v‖ ≤ ‖(u : V) - y‖ + ‖(v : V) + y‖ := by
    rw [show (u : V) + v = (u - y) + (v + y) by abel]
    exact norm_add_le _ _
  linarith

/-- Part 3 of the exercise: `c` is the least upper bound of the numbers on the left. -/
theorem exists_between {U : Submodule ℝ V} {g : U →ₗ[ℝ] ℝ} (hg : ∀ u, g u ≤ ‖(u : V)‖) (y : V) :
    ∃ c, Between U g y c := by
  have bdd : BddAbove (Set.range fun u : U => g u - ‖(u : V) - y‖) :=
    ⟨‖((0 : U) : V) + y‖ - g 0, by rintro _ ⟨u, rfl⟩; exact left_le_right hg y u 0⟩
  exact ⟨⨆ u : U, (g u - ‖(u : V) - y‖), fun u v =>
    ⟨le_ciSup bdd u, ciSup_le fun w => left_le_right hg y w v⟩⟩

/-- Part 1 of the exercise: the cases `t > 0` and `t < 0`, after division by `|t|`. -/
theorem value_le {U : Submodule ℝ V} {g : U →ₗ[ℝ] ℝ} (hg : ∀ u, g u ≤ ‖(u : V)‖) {y : V} {c : ℝ}
    (hc : Between U g y c) (u : U) (t : ℝ) : g u + t * c ≤ ‖(u : V) + t • y‖ := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have pos : 0 < -t := neg_pos.2 ht
    have h := mul_le_mul_of_nonneg_left (hc ((-t)⁻¹ • u) 0).1 pos.le
    have e : -t * ‖(((-t)⁻¹ • u : U) : V) - y‖ = ‖(u : V) + t • y‖ := by
      rw [← abs_of_pos pos, ← Real.norm_eq_abs, ← norm_smul, Real.norm_eq_abs, abs_of_pos pos,
        smul_sub, coe_smul, smul_inv_smul₀ pos.ne', neg_smul, sub_neg_eq_add]
    rw [mul_sub, e, map_smul, smul_eq_mul, mul_inv_cancel_left₀ pos.ne'] at h
    linarith
  · simpa using hg u
  · have h := mul_le_mul_of_nonneg_left (hc 0 (t⁻¹ • u)).2 ht.le
    have e : t * ‖((t⁻¹ • u : U) : V) + y‖ = ‖(u : V) + t • y‖ := by
      rw [← abs_of_pos ht, ← Real.norm_eq_abs, ← norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        smul_add, coe_smul, smul_inv_smul₀ ht.ne']
    rw [mul_sub, e, map_smul, smul_eq_mul, mul_inv_cancel_left₀ ht.ne'] at h
    linarith

/-- For each such `c` there is exactly one extension with the value `c` at `y`. It is linear on the
sum of `U` and the line of `y`, and never shows more than the length. -/
theorem extend {U : Submodule ℝ V} {g : U →ₗ[ℝ] ℝ} (hg : ∀ u, g u ≤ ‖(u : V)‖) {y : V}
    (hy : y ∉ U) {c : ℝ} (hc : Between U g y c) :
    ∃! G : (U ⊔ span ℝ {y} : Submodule ℝ V) →ₗ[ℝ] ℝ,
      (∀ (u : U) (t : ℝ) (h : (u : V) + t • y ∈ U ⊔ span ℝ {y}),
        G ⟨(u : V) + t • y, h⟩ = g u + t * c) ∧
      ∀ z, |G z| ≤ ‖(z : V)‖ := by
  have form (z : (U ⊔ span ℝ {y} : Submodule ℝ V)) : ∃ (u : U) (t : ℝ), (u : V) + t • y = z := by
    obtain ⟨u, hu, w, hw, e⟩ := mem_sup.1 z.2
    obtain ⟨t, rfl⟩ := mem_span_singleton.1 hw
    exact ⟨⟨u, hu⟩, t, e⟩
  let p : V →ₗ.[ℝ] ℝ := ⟨U, g⟩
  let G : (U ⊔ span ℝ {y} : Submodule ℝ V) →ₗ[ℝ] ℝ := (p.supSpanSingleton y c hy).toFun
  have hG (u : U) (t : ℝ) (h : (u : V) + t • y ∈ U ⊔ span ℝ {y}) :
      G ⟨(u : V) + t • y, h⟩ = g u + t * c :=
    p.supSpanSingleton_apply_mk y c hy u u.2 t
  have le (z) : G z ≤ ‖(z : V)‖ := by
    obtain ⟨u, t, e⟩ := form z
    obtain ⟨z, hz⟩ := z
    subst e
    rw [hG]
    exact value_le hg hc u t
  refine ⟨G, ⟨hG, fun z => abs_le.2 ⟨?_, le z⟩⟩, fun G' ⟨hG', _⟩ => LinearMap.ext fun z => ?_⟩
  · have := le (-z)
    rw [map_neg, NegMemClass.coe_neg, norm_neg] at this
    linarith
  · obtain ⟨u, t, e⟩ := form z
    obtain ⟨z, hz⟩ := z
    subst e
    rw [hG, hG']

/-- Part 4 of the exercise, by induction on the number `n` of the directions that are missing. -/
theorem extend_all [FiniteDimensional ℝ V] (n : ℕ) :
    ∀ (U : Submodule ℝ V) (g : U →ₗ[ℝ] ℝ), (∀ u, g u ≤ ‖(u : V)‖) →
      Module.finrank ℝ V ≤ Module.finrank ℝ U + n →
      ∃ F : V →ₗ[ℝ] ℝ, (∀ u : U, F u = g u) ∧ ∀ x, |F x| ≤ ‖x‖ := by
  induction n with
  | zero =>
    intro U g hg hn
    have top : U = ⊤ := eq_top_of_finrank_eq (le_antisymm U.finrank_le hn)
    have all (x : V) : x ∈ U := top ▸ mem_top
    refine ⟨g ∘ₗ LinearMap.id.codRestrict U all, fun u => rfl, fun x => abs_le.2 ⟨?_, ?_⟩⟩
    · have := hg (-⟨x, all x⟩)
      rw [map_neg, NegMemClass.coe_neg, norm_neg] at this
      change -‖x‖ ≤ g ⟨x, all x⟩
      linarith
    · exact hg ⟨x, all x⟩
  | succ n ih =>
    intro U g hg hn
    by_cases top : U = ⊤
    · exact ih U g hg (by rw [top, finrank_top]; omega)
    obtain ⟨y, hy⟩ : ∃ y, y ∉ U := by
      by_contra h
      push Not at h
      exact top (eq_top_iff'.2 h)
    obtain ⟨c, hc⟩ := exists_between hg y
    obtain ⟨G, ⟨hG, bG⟩, -⟩ := extend hg hy hc
    have more : U < U ⊔ span ℝ {y} :=
      lt_of_le_of_ne le_sup_left fun e => hy (e ▸ mem_sup_right (mem_span_singleton_self y))
    have := Submodule.finrank_lt_finrank_of_lt more
    obtain ⟨F, hF, bF⟩ := ih _ G (fun z => (le_abs_self _).trans (bG z)) (by omega)
    refine ⟨F, fun u => ?_, bF⟩
    have mem : (u : V) + (0 : ℝ) • y ∈ U ⊔ span ℝ {y} := by simpa using mem_sup_left u.2
    have e := (hF ⟨_, mem⟩).trans (hG u 0 mem)
    simpa using e

/-- The claim `m4`. `U` is any subspace of the real normed space `V`. -/
theorem certificate (U : Submodule ℝ V) (g : U →ₗ[ℝ] ℝ) (hg : ∀ u, g u ≤ ‖(u : V)‖) :
    (∀ y ∉ U,
      -- every number on the left is at most as large as every number on the right
      (∀ u v : U, g u - ‖(u : V) - y‖ ≤ ‖(v : V) + y‖ - g v) ∧
      -- so some `c` lies between all of them
      (∃ c, Between U g y c) ∧
      -- and for each such `c` the rule `u + t y ↦ g u + t c` is a linear map on the sum of `U` and
      -- the line of `y`, with values of at most the length
      ∀ c, Between U g y c →
        ∃! G : (U ⊔ span ℝ {y} : Submodule ℝ V) →ₗ[ℝ] ℝ,
          (∀ (u : U) (t : ℝ) (h : (u : V) + t • y ∈ U ⊔ span ℝ {y}),
            G ⟨(u : V) + t • y, h⟩ = g u + t * c) ∧
          ∀ z, |G z| ≤ ‖(z : V)‖) ∧
    -- with a finite basis `g` extends to the whole space
    (FiniteDimensional ℝ V → ∃ F : V →ₗ[ℝ] ℝ, (∀ u : U, F u = g u) ∧ ∀ x, |F x| ≤ ‖x‖) :=
  ⟨fun y hy => ⟨left_le_right hg y, exists_between hg y, fun _ hc => extend hg hy hc⟩,
    fun _ => extend_all _ U g hg (Nat.le_add_left _ _)⟩

end Arche.Developments.StickInTheDark.Claim4
