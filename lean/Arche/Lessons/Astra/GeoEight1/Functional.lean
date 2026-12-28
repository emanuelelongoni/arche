import Arche.Lessons.Astra.GeoEight1.Arc
import Arche.Lessons.Astra.GeoEight1.Gaussian
import Arche.Lessons.Astra.GeoEight1.Estimates

open Complex MeasureTheory Set
namespace Arche.Lessons.Astra.GeoEight1.Functional
open Shared Paths
variable {ε : ℂ} {ρ : ℂ → ℂ} {C : ℝ}

private lemma combine (a b c d : E 8 → ℂ)
    (ha : Integrable a) (hb : Integrable b) (hc : Integrable c) (hd : Integrable d)
    (y : E 8) :
    transform (fun x => I * (a x + b x - 2 * c x + 2 * d x)) y =
      I * (transform a y + transform b y - 2 * transform c y + 2 * transform d y) := by
  let L := Gaussian.osc y
  have int (g : E 8 → ℂ) (h : Integrable g) : Integrable (fun x => L x * g x) := by
    have hl : Continuous L := by unfold L Gaussian.osc; fun_prop
    apply h.norm.mono' (hl.aestronglyMeasurable.mul h.aestronglyMeasurable)
    filter_upwards with x
    simp [L,Gaussian.osc_norm]
  have aa := int a ha
  have bb := int b hb
  have cc := (int c hc).const_mul 2
  have dd := (int d hd).const_mul 2
  change (∫ x, L x * (I * (a x + b x - 2 * c x + 2 * d x))) = _
  have aux (x) : L x * (I * (a x + b x - 2 * c x + 2 * d x)) =
      I * (L x * a x + L x * b x - 2 * (L x * c x) + 2 * (L x * d x)) := by ring
  simp_rw [aux]
  have ab : Integrable (fun x => L x * a x + L x * b x) := aa.add bb
  have abc : Integrable (fun x => L x * a x + L x * b x - 2 * (L x * c x)) := ab.sub cc
  rw [integral_const_mul, integral_add abc dd, integral_sub ab cc,
    integral_add aa bb, integral_const_mul, integral_const_mul]
  rfl

theorem certificate (d : Data ε ρ C) :
    (∀ x : E 8, (∀ b : ℝ, |b| ≤ 1 →
      IntegrableOn (fun t => weight ε ρ b t * ker (Paths.sq x) (seg b t)) U) ∧
      IntegrableOn (fun t => tail ρ t * ker (Paths.sq x) (ray t)) T) ∧
    Continuous (function ε ρ) ∧
    (∃ D : ℝ, ∀ x, ‖function ε ρ x‖ ≤ D * Real.exp (-Real.sqrt 2 * Real.pi * ‖x‖)) ∧
    ∀ y, transform (function ε ρ) y = ε * function ε ρ y := by
  obtain ⟨parts,rest,cont,dec⟩ := Estimates.certificate d
  refine ⟨fun x => ⟨fun b hb => (parts b hb).2.2 x,rest.2.2 x⟩,cont,dec,fun y => ?_⟩
  have edge (b : ℝ) (hb : |b| ≤ 1) := Gaussian.swap U (seg b) (weight ε ρ b)
    measurableSet_Ioc (by unfold seg; fun_prop) (parts b hb).1
    (fun t ht => by rw [Estimates.seg_im]; exact ht.1) (parts b hb).2.1 y
  have a := edge (-1) (by norm_num)
  have b := edge 1 (by norm_num)
  have c := edge 0 (by norm_num)
  have e := Gaussian.swap T ray (tail ρ) measurableSet_Ioi (by unfold ray; fun_prop)
    rest.1 (fun t ht => by rw [Estimates.ray_im]; exact zero_lt_one.trans ht) rest.2.1 y
  have arc (b : ℝ) (hb : b = -1 ∨ b = 1) := Arc.deform d hb (‖y‖^2) (sq_nonneg _)
  have am := arc (-1) (Or.inl rfl)
  have ap := arc 1 (Or.inr rfl)
  simp only [ofReal_pow,neg_neg] at am ap
  obtain ⟨i0,i1⟩ := Invert.axis d (Paths.sq y)
  unfold function h piece last
  rw [combine _ _ _ _ a.1 b.1 c.1 e.1, a.2, b.2, c.2, e.2, i0, i1]
  unfold Paths.sq
  rw [am,ap]
  unfold piece last
  ring

end Arche.Lessons.Astra.GeoEight1.Functional
