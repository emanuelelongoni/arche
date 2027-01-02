import Arche.Lessons.Astra.NtClassOneTheLastOne1.ThreeCosets

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.ExampleOrder
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open Arche.Lessons.Astra.NtClassOneTheLastOne1.ThreeCosets

local notation "ω" => om 11

lemma coordinates : (ω).re = 1/2 ∧ (ω).im^2 = 11/4 := by
  norm_num [om,delta,Complex.div_ofNat_re,Complex.div_ofNat_im,div_pow,Real.sq_sqrt]

/-- Every point of the plane lies strictly less than one away from
an element of this order. The squared error is at most 1/4 + 11/16. -/
lemma nearest (z : ℂ) : ∃ q : ints 11, Complex.normSq (z-(q:ℂ)) < 1 := by
  let b := round (z.im/(ω).im)
  let a := round (z.re-b*(ω).re)
  have he (x : ℝ) : (x-round x)^2 ≤ 1/4 := by
    have := (abs_le.mp (abs_sub_round x))
    nlinarith
  have hre : (z.re - ((a:ℝ)+b*(ω).re))^2 ≤ 1/4 := by
    rw [add_comm,← sub_sub]
    exact he _
  have hn : (ω).im ≠ 0 := by
    intro hn
    have := coordinates.2
    rw [hn] at this
    norm_num at this
  have him : (z.im - b*(ω).im)^2 ≤ 11/16 := by
    rw [show z.im-b*(ω).im = (z.im/(ω).im - b)*(ω).im by rw [sub_mul,div_mul_cancel₀ _ hn], mul_pow, coordinates.2]
    have h : (z.im/(ω).im - b)^2 ≤ 1/4 := he _
    linarith
  refine ⟨⟨a + b*ω,(coeffs hp).mpr ⟨a,b,rfl⟩⟩,?_⟩
  change Complex.normSq (z-((a:ℂ)+b*ω)) < 1
  simp [Complex.normSq_apply]
  nlinarith

lemma integral_norm (z : ints 11) : ∃ n : ℕ, Complex.normSq z = n := by
  obtain ⟨a,b,he⟩ := (coeffs hp).mp z.property
  let k := a^2 + a*b + 3*b^2
  have hk : Complex.normSq z = (k:ℝ) := by
    rw [he]
    simp [Complex.normSq_apply,coordinates.1,k]
    linear_combination (b:ℝ)^2 * coordinates.2
  have h : 0 ≤ k := by exact_mod_cast (hk ▸ Complex.normSq_nonneg (z:ℂ) : 0 ≤ (k:ℝ))
  exact ⟨k.toNat,by rw [hk,← Int.cast_natCast,Int.toNat_of_nonneg h]⟩

/-- Test the class-number hypothesis on the example itself. -/
theorem principal : IsPrincipalIdealRing (ints 11) := by
  classical
  choose n hn using integral_norm
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; infer_instance
  let T := {z : ints 11 | z ∈ I ∧ z ≠ 0}
  have ht : T.Nonempty := by
    obtain ⟨x,hx,h⟩ := (Submodule.ne_bot_iff I).mp hI
    exact ⟨x,hx,h⟩
  obtain ⟨x,⟨hx,h⟩,hm⟩ := (measure n).wf.has_min T ht
  have hx0 : (x:ℂ) ≠ 0 := fun e => h (Subtype.ext e)
  refine ⟨x,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hx)⟩
  intro y hy
  obtain ⟨q,hq⟩ := nearest ((y:ℂ)/x)
  have hyq := I.sub_mem hy (I.mul_mem_left q hx)
  suffices hh : y-q*x = 0 by
    exact Ideal.mem_span_singleton.mpr ⟨q, (sub_eq_zero.mp hh).trans (mul_comm q x)⟩
  by_contra he
  apply hm (y-q*x) ⟨hyq,he⟩
  change n (y-q*x) < n x
  suffices Complex.normSq ((y-q*x : ints 11) : ℂ) < Complex.normSq x by
    rw [hn,hn] at this
    exact_mod_cast this
  change Complex.normSq ((y:ℂ)-q*x) < Complex.normSq x
  rw [show (y:ℂ)-q*x = ((y:ℂ)/x-q)*x by rw [sub_mul,div_mul_cancel₀ _ hx0],
    Complex.normSq_mul]
  exact mul_lt_of_lt_one_left (Complex.normSq_pos.mpr hx0) hq
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.ExampleOrder

