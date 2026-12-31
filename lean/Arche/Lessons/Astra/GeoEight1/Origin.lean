import Arche.Lessons.Astra.GeoEight1.Laplace
import Arche.Lessons.Astra.GeoEight1.Plus
import Arche.Lessons.Astra.GeoEight1.Minus
import Arche.Lessons.Astra.GeoEight1.Double

noncomputable section
open Complex Set MeasureTheory
open scoped Real
namespace Arche.Lessons.Astra.GeoEight1.Origin
open Paths
open Level (phi psi)
local notation "c" => (36 / π^2 : ℝ)
local notation "a₀" => (8640 / π : ℝ)

variable {ε : ℂ} {ρ : ℂ → ℂ} {C : ℝ}

lemma atZero (d : Data ε ρ C) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    ‖Phi ε ρ (ray t)‖ ≤ 4*C := by
  have hc : ray t ∈ Deform.cap 0 := by
    simpa [seg, ray] using Deform.segment 0 (by norm_num) (show t ∈ U from ⟨ht, ht'⟩)
  simpa [Deform.integrand, ker] using Deform.small d 0 0 le_rfl _ hc

lemma cont (d : Data ε ρ C) : ContinuousOn (fun t => Phi ε ρ (ray t)) (Ioi 0) := by
  have hc := (Deform.analytic d 0 0).continuousOn.comp
    (show ContinuousOn ray (Ioi 0) by unfold ray; fun_prop)
    (show MapsTo ray (Ioi 0) H by intro t ht; simpa [H,ray] using ht)
  simpa [Function.comp_def, Deform.integrand, ker] using hc

lemma globalBound (d : Data ε ρ C) (f : ℝ → ℂ) (hf : Continuous f) {M : ℝ}
    (hb : ∀ t : ℝ, 1 ≤ t → ‖Phi ε ρ (ray t) - f t‖ ≤ M) :
    ∃ B : ℝ, ∀ t : ℝ, 0 < t → ‖Phi ε ρ (ray t) - f t‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max M (4*C+B),fun t ht => ?_⟩
  rcases le_total 1 t with h | h
  · exact le_max_of_le_left (hb t h)
  · exact le_max_of_le_right ((norm_sub_le _ _).trans
      (add_le_add (atZero d t ht h) (hB t ⟨ht.le,h⟩)))

lemma results : h (-1) psi 0 = 0 ∧ h 1 phi 0 = ↑a₀ ∧
    ∀ s : ℝ, 0 < s → h 1 phi s + (c:ℂ)*h (-1) psi s = 4 * sin (π*(s:ℂ)/2)^2 *
      ∫ t in Ioi (0:ℝ), (Phi 1 phi (ray t) + (c:ℂ)*Phi (-1) psi (ray t)) *
        cexp (-(π:ℂ)*s*t) := by
  obtain ⟨⟨C,d⟩,⟨D,g⟩,⟨M,m⟩⟩ := Minus.solution
  obtain ⟨⟨C',d'⟩,⟨D',g'⟩,⟨M',m'⟩⟩ := Plus.solution
  obtain ⟨B,hB⟩ := globalBound d (fun t => (Real.exp (2*π*t) : ℂ)) (by fun_prop) m
  obtain ⟨B',hB'⟩ := globalBound d'
    (fun t => ↑(a₀*t : ℝ) - ↑(c * Real.exp (2*π*t) : ℝ)) (by fun_prop)
    (M := M') (fun t ht => by rw [sub_sub_eq_add_sub]; exact m' t ht)
  obtain ⟨hd,_,ed⟩ := Double.certificate d
  obtain ⟨hd',_,ed'⟩ := Double.certificate d'
  have hm := (Laplace.extend (h (-1) psi) hd 0 1 (fun t => Phi (-1) psi (ray t))
    (cont d) ⟨B,fun t ht => by simpa using hB t ht⟩ (fun s hs => (ed D g s hs).2)).1
  rw [ofReal_zero] at hm
  let F (t : ℝ) := Phi 1 phi (ray t) + (c:ℂ)*Phi (-1) psi (ray t)
  let Hs (s : ℂ) := h 1 phi s + (c:ℂ)*h (-1) psi s
  have hc : ContinuousOn F (Ioi 0) := (cont d').add ((cont d).const_mul _)
  have he (s : ℝ) (hs : 2 < s) : Hs s =
      4 * sin (π*(s:ℂ)/2)^2 * ∫ t in Ioi (0:ℝ), F t * cexp (-(π:ℂ)*s*t) := by
    obtain ⟨i,e⟩ := ed D g s hs
    obtain ⟨i',e'⟩ := ed' D' g' s hs
    have eq (t : ℝ) : F t * cexp (-(π:ℂ)*s*t) =
        Double.L 1 phi s t + (c:ℂ) * Double.L (-1) psi s t := by
      unfold F Double.L
      ring
    unfold Hs
    simp_rw [eq]
    rw [integral_add i' (i.const_mul (c:ℂ)), integral_const_mul, e, e']
    ring
  have hb : ∃ K : ℝ, ∀ t : ℝ, 0 < t →
      ‖F t - ↑(a₀*t + 0*Real.exp (2*π*t) : ℝ)‖ ≤ K := by
    refine ⟨B'+‖(c:ℂ)‖*B,fun t ht => ?_⟩
    rw [zero_mul,add_zero]
    have eq : F t - ↑(a₀*t : ℝ) =
        (Phi 1 phi (ray t) - (↑(a₀*t : ℝ) - ↑(c*Real.exp (2*π*t) : ℝ))) +
        (c:ℂ) * (Phi (-1) psi (ray t) - (Real.exp (2*π*t) : ℂ)) := by
      unfold F
      rw [ofReal_mul c]
      ring
    rw [eq]
    refine (norm_add_le _ _).trans (add_le_add (hB' t ht) ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB t ht) (norm_nonneg _)
  obtain ⟨h0,ext⟩ := Laplace.extend Hs (hd'.add (hd.const_mul _)) a₀ 0 F hc hb he
  exact ⟨hm, by simpa [Hs,hm] using h0, ext rfl⟩

end Arche.Lessons.Astra.GeoEight1.Origin
