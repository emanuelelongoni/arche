import Arche.Lessons.FourierSeries.Isoperimetric

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove2.Reach
open Arche.Lessons.FourierSeries.Smooth Arche.Lessons.FourierSeries.Wirtinger
open Arche.Lessons.FourierSeries.Isoperimetric
open Real ComplexConjugate
noncomputable section

def Equal (f g : F) (l : ℝ) : Prop := l^2 = 4 * π * area f g

lemma criterion {f g : F} {l : ℝ} (hd : D f g) (hs : ∀ t, ‖g t‖ = l) :
    Equal f g l ↔ ∃ c r : ℂ, f = c • e 0 + r • e 1 := by
  by_cases hl : l = 0
  · subst l
    have hg : g = 0 := by ext1 t; exact norm_eq_zero.mp (hs t)
    have hm : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → a f n = 0 := by
      intro n hn _
      have h := parts hd n
      have hw : w ≠ 0 := by simp [w,Real.pi_ne_zero,Complex.I_ne_zero]
      have h' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hz : a g n = 0 := by simp [hg,a,AddCircle.fourierCoeff]
      exact (mul_eq_zero.mp (h.symm.trans hz)).resolve_left (mul_ne_zero hw h')
    exact iff_of_true (by simp [Equal,area,hg]) ((modes f 0 1 (by decide)).mp hm)
  · have hp : 0 < l := lt_of_le_of_ne ((hs 0) ▸ norm_nonneg (g 0)) (Ne.symm hl)
    rw [Equal,eq_comm,(isoperimetric hd hs).2 hp]
    exact ⟨fun ⟨c,r,h,_⟩ => ⟨c,r,h⟩,fun ⟨c,r,h⟩ => ⟨c,r,h,radius hd hs c r h⟩⟩

lemma wrong {f g : F} {l : ℝ} (hd : D f g) (hs : ∀ t, ‖g t‖ = l)
    (n : ℤ) (hn : n ≠ 0) (hn' : n ≠ 1) (c r : ℂ) (hr : r ≠ 0)
    (h : f = c • e 0 + r • e n) : ¬Equal f g l := by
  intro he
  have z := (modes f 0 1 (by decide)).mpr ((criterion hd hs).mp he) n hn hn'
  rw [h] at z
  change AddCircle.fourierCoeff ((fun x => c * e 0 x) + (fun x => r * e n x)) n = 0 at z
  rw [AddCircle.fourierCoeff_add (f := fun x => c * e 0 x) (g := fun x => r * e n x)
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))] at z
  simp only [Pi.add_apply,AddCircle.fourierCoeff_const_mul,e,AddCircle.fourierCoeff_fourier,Pi.single_apply] at z
  simp [hn,hr] at z

/-- The four endpoints of two unequal semiaxes. No condition on the
parameter times, the position or the orientation of the axes is needed. -/
def axes (f : F) : Prop := ∃ c u v : ℂ, ‖u‖ ≠ ‖v‖ ∧
  (c+u ∈ Set.range f ∧ c-u ∈ Set.range f) ∧ (c+v ∈ Set.range f ∧ c-v ∈ Set.range f)

lemma ellipse {f g : F} {l : ℝ} (hd : D f g) (hs : ∀ t, ‖g t‖ = l)
    (ha : axes f) : ¬Equal f g l := by
  intro he
  obtain ⟨a,r,hr⟩ := (criterion hd hs).mp he
  obtain ⟨c,u,v,huv,hu,hv⟩ := ha
  have dist (p : ℂ) (hp : p ∈ Set.range f) : ‖p-a‖ = ‖r‖ := by
    obtain ⟨t,rfl⟩ := hp
    rw [hr]
    simp [e,AddCircle.fourier_apply,Circle.norm_coe]
  have axis (x : ℂ) (hx : c+x ∈ Set.range f ∧ c-x ∈ Set.range f) :
      ‖r‖^2 + ‖r‖^2 = 2 * (‖c-a‖^2 + ‖x‖^2) := by
    have h := parallelogram_law_with_norm ℂ (c-a) x
    rwa [show c-a+x = c+x-a by ring, show c-a-x = c-x-a by ring,
      dist _ hx.1, dist _ hx.2] at h
  exact huv (by nlinarith [axis u hu, axis v hv,norm_nonneg u,norm_nonneg v])

theorem certificate (f g : F) (l : ℝ) (hd : D f g) (hs : ∀ t, ‖g t‖ = l) :
    (∀ r : ℂ, r ≠ 0 → f = (5+Complex.I) • e 0 + r • e 1 → Equal f g l) ∧
    (∀ c r : ℂ, r ≠ 0 → f = c • e 0 + r • e (-1) → ¬Equal f g l) ∧
    (∀ c r : ℂ, r ≠ 0 → f = c • e 0 + r • e 2 → ¬Equal f g l) ∧
    (∀ c : ℂ, f = c • e 0 → Equal f g l) ∧
    (axes f → ¬Equal f g l) := by
  refine ⟨fun r _ h => (criterion hd hs).mpr ⟨_,r,h⟩,
    wrong hd hs (-1) (by decide) (by decide), wrong hd hs 2 (by decide) (by decide),
    fun c h => (criterion hd hs).mpr ⟨c,(0 : ℂ),by rw [h]; ext1 x; simp⟩,ellipse hd hs⟩
end
end Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove2.Reach

