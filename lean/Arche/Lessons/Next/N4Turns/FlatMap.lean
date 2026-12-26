import Arche.Lessons.Loops.BorsukUlam
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit false

/-! `top.turns.flat-map`: there is no flat picture of the sphere, or of an open piece of a space of
at least three dimensions. The theorem on opposite points is `Loops.BorsukUlam.antipodes`. -/

noncomputable section

namespace Arche.Lessons.Next.N4Turns.FlatMap

open Metric Set
open Arche.Lessons.Loops

/-- `ℝⁿ` with its usual length. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unit sphere in `ℝ³`. -/
abbrev S2 := sphere (0 : E 3) 1

/-- The unit sphere in `ℂ × ℝ`, for which the theorem on opposite points is stated, is mapped to
the unit sphere in `ℝ³`. -/
def turn (p : BorsukUlam.S) : S2 :=
  ⟨WithLp.toLp 2 ![p.1.1.re, p.1.1.im, p.1.2], by
    have h := p.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simp only [Real.norm_eq_abs, sq_abs]
    simpa [pow_two] using h⟩

theorem continuous_turn : Continuous turn := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- `top.loops.borsuk-ulam` for the sphere in `ℝ³` and maps to `ℝ²`. -/
theorem opposite (f : S2 → E 2) (hf : Continuous f) : ∃ x : S2, f x = f (-x) := by
  let u (p : BorsukUlam.S) : ℂ := ⟨f (turn p) 0, f (turn p) 1⟩
  have hc := hf.comp continuous_turn
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hc
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hc
  have hu : Continuous u := Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1)
  obtain ⟨p, hp⟩ := BorsukUlam.antipodes u hu
  have ho : turn (BorsukUlam.opp p) = -turn p := by
    ext i
    fin_cases i <;> simp [turn, BorsukUlam.opp]
  refine ⟨turn p, ?_⟩
  rw [← ho]
  ext i
  fin_cases i
  · exact congrArg Complex.re hp
  · exact congrArg Complex.im hp

/-- Step 1. -/
theorem partA (f : S2 → E 2) (hf : Continuous f) : ¬ Function.Injective f := by
  intro inj
  obtain ⟨x, hx⟩ := opposite f hf
  exact ne_neg_of_mem_unit_sphere ℝ x (inj hx)

variable {n : ℕ}

/-- The first three coordinates of `ℝⁿ`: the map `x ↦ (x₁,x₂,x₃,0,…,0)`. -/
def pad (n : ℕ) (x : E 3) : E n :=
  WithLp.toLp 2 fun i => if h : i.val < 3 then x ⟨i.val, h⟩ else 0

theorem continuous_pad : Continuous (pad n) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : i.val < 3
  · simpa [h] using (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val, h⟩ : Fin 3)).continuous
  · simpa [h] using continuous_const

theorem pad_injective (hn : 3 ≤ n) : Function.Injective (pad n) := by
  intro x y h
  ext i
  have := congrArg (fun z : E n => z ⟨i.val, i.2.trans_le hn⟩) h
  simpa [pad] using this

theorem norm_pad (hn : 3 ≤ n) (x : E 3) : ‖pad n x‖ = ‖x‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_add]
  simp [pad]

/-- Step 2: a small sphere around `u` lies in `U`. -/
theorem partB (hn : 3 ≤ n) (U : Set (E n)) (hU : IsOpen U) (ne : U.Nonempty)
    (f : U → E 2) (hf : Continuous f) : ¬ Function.Injective f := by
  intro inj
  obtain ⟨u, hu⟩ := ne
  obtain ⟨ε, he, hε⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hu)
  let j (x : S2) : U := ⟨u + ε • pad n x, hε (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_pad hn,
      mem_sphere_zero_iff_norm.1 x.2, mul_one, Real.norm_of_nonneg he.le])⟩
  have cj : Continuous j := Continuous.subtype_mk
    (continuous_const.add ((continuous_pad.comp continuous_subtypeVal).const_smul ε)) _
  have ij : Function.Injective j := by
    intro x y h
    have h := add_left_cancel (congrArg Subtype.val h)
    exact Subtype.ext (pad_injective hn (smul_right_injective _ he.ne' h))
  exact partA (f ∘ j) (hf.comp cj) (inj.comp ij)

/-- Certifies `top.turns.flat-map.proof`, parts (a) and (b) and the last sentence. -/
theorem flatMap :
    (¬ ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 2),
      Continuous f ∧ Function.Injective f) ∧
    (∀ n, 3 ≤ n → ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → U.Nonempty →
      ¬ ∃ f : U → EuclideanSpace ℝ (Fin 2), Continuous f ∧ Function.Injective f) ∧
    ∀ n, 3 ≤ n → IsEmpty (EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun ⟨f, hf, h⟩ => partA f hf h, fun _ hn U hU ne ⟨f, hf, h⟩ => partB hn U hU ne f hf h,
    fun _ hn => ⟨fun h => partB hn univ isOpen_univ univ_nonempty (fun x => h x)
      (h.continuous.comp continuous_subtypeVal) (h.injective.comp Subtype.val_injective)⟩⟩

end Arche.Lessons.Next.N4Turns.FlatMap

