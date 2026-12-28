import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Obstruction

/-! The three radical constructions are given on actual open discs.
The negative choice allows even arbitrary entire functions. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Equations

open Set Filter Topology
open Shared

lemma seventh (Φ : Set Fn) : Solves Φ (fun t x => x ^ 7 + t = 0) := by
  have neg : Built Φ 1 (fun t => 0 - t) := (Built.const 0).sub Built.var
  obtain ⟨x, b, e, _⟩ := neg.takeRoot 7 (by decide) (by norm_num)
  apply b.solves
  filter_upwards [e] with t h
  simp [h]

lemma sixth (Φ : Set Fn) : Solves Φ (fun t x => x ^ 6 + x ^ 3 + t = 0) := by
  have disc : Built Φ (-2) (fun t => 1 - 4 * t) :=
    (Built.const 1).sub ((Built.const 4).mul Built.var)
  obtain ⟨d, b, hd, _⟩ := disc.takeRoot 2 (by decide) (by norm_num)
  have by' := (b.sub (Built.const 1)).div (Built.const 2) (by norm_num)
  have nz : (d (-2) - 1) / 2 ≠ 0 := by
    intro e
    have h : d (-2) = 1 := sub_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right (by norm_num))
    have bad := hd.self_of_nhds
    rw [h] at bad
    norm_num at bad
  obtain ⟨x, bx, hx, _⟩ := by'.takeRoot 3 (by decide) nz
  apply bx.solves
  filter_upwards [hd, hx] with t d2 x3
  rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, x3]
  linear_combination d2 / 4

/-- Cardano's substitution for the resolvent y³ − 4y = t². -/
lemma resolvent {t d u : ℂ} (hd : d ^ 2 = t ^ 4 / 4 - 64/27)
    (hu : u ^ 3 = t ^ 2 / 2 + d) (nz : u ≠ 0) :
    (u + 4/3 / u) ^ 3 - 4 * (u + 4/3 / u) - t ^ 2 = 0 := by
  let v := 4/3 / u
  have pair : u * v = 4/3 := mul_div_cancel₀ _ nz
  have hv : v ^ 3 = t ^ 2 / 2 - d := by
    apply mul_left_cancel₀ (pow_ne_zero 3 nz)
    rw [← mul_pow, pair, hu]
    linear_combination hd
  change (u + v) ^ 3 - 4 * (u + v) - t ^ 2 = 0
  linear_combination hu + hv + 3 * (u + v) * pair

/-- With s² = y the two quadratic factors, scaled by 2s, have
product 4s² times the quartic. We solve the first of them. -/
lemma ferrari {t s w : ℂ} (hs : (s ^ 2) ^ 3 - 4 * s ^ 2 - t ^ 2 = 0)
    (nz : s ≠ 0) (hw : w ^ 2 = 2 * t / s - s ^ 2) :
    ((w - s) / 2) ^ 4 + t * ((w - s) / 2) + 1 = 0 := by
  let x := (w - s) / 2
  have clear : (w ^ 2 + s ^ 2) * s = 2 * t := (eq_div_iff nz).mp (eq_sub_iff_add_eq.mp hw)
  have q : 2 * s * x ^ 2 + 2 * s ^ 2 * x + s ^ 3 - t = 0 := by
    unfold x
    linear_combination clear / 2
  change x ^ 4 + t * x + 1 = 0
  apply mul_left_cancel₀ (show (4 : ℂ) * s ^ 2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ nz))
  linear_combination (2 * s * x ^ 2 - 2 * s ^ 2 * x + s ^ 3 + t) * q - hs

lemma discr_ne {s : ℂ} (nz : s ≠ 0) (hs : (s ^ 2) ^ 3 - 4 * s ^ 2 - 1 ^ 2 = 0) :
    2 * 1 / s - s ^ 2 ≠ 0 := by
  intro e
  have c : s ^ 3 = 2 := by linear_combination - (div_eq_iff nz).mp (sub_eq_zero.mp e)
  have b : s ^ 2 = 3/4 := by linear_combination ((s ^ 3 + 2) / 4) * c - hs / 4
  have impossible : ((3/4 : ℂ) ^ 3) = 2 ^ 2 := by rw [← b, ← c]; ring
  norm_num at impossible

/-- Work near t = 1. All the intermediate signs are regular there for
either value of the first square root and every choice of cube root. -/
lemma fourth (Φ : Set Fn) : Solves Φ (fun t x => x ^ 4 + t * x + 1 = 0) := by
  have letter : Built Φ 1 id := .var
  have disc : Built Φ 1 (fun t => t ^ 4 / 4 - 64/27) :=
    ((letter.pow 4).div (.const 4) (by norm_num)).sub (.const _)
  obtain ⟨d, bd, hd, _⟩ := disc.takeRoot 2 (by decide) (by norm_num)
  have rhs : Built Φ 1 (fun t => t ^ 2 / 2 + d t) :=
    ((letter.pow 2).div (.const 2) (by norm_num)).add bd
  have nz : (1 : ℂ) ^ 2 / 2 + d 1 ≠ 0 := by
    intro e
    have h := hd.self_of_nhds
    rw [eq_neg_of_add_eq_zero_right e] at h
    norm_num at h
  obtain ⟨u, bu, hu, nu⟩ := rhs.takeRoot 3 (by decide) nz
  let y := fun t => u t + 4/3 / u t
  have by' : Built Φ 1 y := bu.add ((Built.const (4/3)).div bu nu)
  have hy : ∀ᶠ t in 𝓝 (1 : ℂ), y t ^ 3 - 4 * y t - t ^ 2 = 0 := by
    filter_upwards [hd, hu, bu.hol.continuousAt.eventually_ne nu] with t h k n
    exact resolvent h k n
  have ny : y 1 ≠ 0 := by
    intro e
    have bad := hy.self_of_nhds
    rw [e] at bad
    norm_num at bad
  obtain ⟨s, bs, hs, ns⟩ := by'.takeRoot 2 (by decide) ny
  have eq : ∀ᶠ t in 𝓝 (1 : ℂ), (s t ^ 2) ^ 3 - 4 * s t ^ 2 - t ^ 2 = 0 := by
    filter_upwards [hy, hs] with t h k
    rwa [k]
  have delta : Built Φ 1 (fun t => 2 * t / s t - s t ^ 2) :=
    (((Built.const 2).mul letter).div bs ns).sub (bs.pow 2)
  obtain ⟨w, bw, hw, _⟩ := delta.takeRoot 2 (by decide) (discr_ne ns eq.self_of_nhds)
  apply ((bw.sub bs).div (.const 2) (by norm_num)).solves
  filter_upwards [eq, bs.hol.continuousAt.eventually_ne ns, hw] with t h n k
  exact ferrari h n k

/-- Exactly the first, third and fourth equations have a formula. -/
theorem whichHaveAFormula :
    Solves calculator (fun t x => x ^ 7 + t = 0) ∧
    ¬ Solves calculator (fun t x => x ^ 7 - 7 * x + t = 0) ∧
    Solves calculator (fun t x => x ^ 4 + t * x + 1 = 0) ∧
    Solves calculator (fun t x => x ^ 6 + x ^ 3 + t = 0) :=
  ⟨seventh _, by simpa using Obstruction.impossible (n := 7) (by decide) calculator,
    fourth _, sixth _⟩

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Equations
