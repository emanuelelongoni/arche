import Arche.Lessons.Astra.GeoCurvesCurves1.Jump
import Arche.Lessons.Astra.GeoCurvesCurves1.Area
import Arche.Lessons.Astra.GeoCurvesCurves1.Divide

namespace Arche.Lessons.Astra.GeoCurvesCurves1.Inside
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves1.Shared
open Arche.Lessons.EntirePaths.ResiduePaths
open Arche.Lessons.SecondProofs.Curves hiding side

variable {γ : ℝ → ℂ} {a b τ : ℝ} {w z : ℂ}

variable {U V J : Set ℂ}

lemma cover (cs : components Jᶜ = {U,V}) (off : w ∉ J) : w ∈ U ∨ w ∈ V := by
  have m : connectedComponentIn Jᶜ w ∈ components Jᶜ := ⟨w,off,rfl⟩
  rw [cs, mem_insert_iff, mem_singleton_iff] at m
  have h := mem_connectedComponentIn (show w ∈ Jᶜ from off)
  rcases m with e|e
  · exact .inl (e ▸ h)
  · exact .inr (e ▸ h)

lemma orientation (p : Closed γ a b) (inj : InjOn γ (Ico a b))
    (cs : components (trace γ a b)ᶜ = {U,V})
    {c : ℂ} (inside : ∀ w ∈ U, wind γ a b w = c) (outside : ∀ w ∈ V, wind γ a b w = 0)
    (reg : RegularAt γ a b τ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (c = 1 ∧ side γ τ h ∈ U ∧ side γ τ (-h) ∈ V) ∨
      (c = -1 ∧ side γ τ h ∈ V ∧ side γ τ (-h) ∈ U) := by
  filter_upwards [Jump.crossing p inj reg] with h ⟨off1,off2,gap⟩
  rcases cover cs off1 with plus | plus <;> rcases cover cs off2 with minus | minus
  · rw [inside _ plus, inside _ minus, sub_self] at gap
    exact (zero_ne_one gap).elim
  · rw [inside _ plus, outside _ minus, sub_zero] at gap
    exact .inl ⟨gap,plus,minus⟩
  · rw [outside _ plus, inside _ minus, zero_sub] at gap
    exact .inr ⟨neg_eq_iff_eq_neg.mp gap,plus,minus⟩
  · rw [outside _ plus, outside _ minus, sub_self] at gap
    exact (zero_ne_one gap).elim

lemma area (p : Closed γ a b) (cs : components (trace γ a b)ᶜ = {U,V})
    (o : IsOpen U) {ε : ℝ} (sign : ε = 1 ∨ ε = -1)
    (inside : ∀ w ∈ U, wind γ a b w = ε) (outside : ∀ w ∈ V, wind γ a b w = 0) :
    volume.real U = ε * xdy γ a b ∧ volume.real U = |xdy γ a b| := by
  obtain ⟨nul,_,_,_,_,_,eq⟩ := Area.signed p
  have ae : ∀ᵐ w ∂volume, w ∉ trace γ a b := by
    rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using nul
  have e : xdy γ a b = volume.real U * ε := by
    rw [eq, ← smul_eq_mul, ← integral_indicator_const ε o.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [ae] with w hw
    by_cases h : w ∈ U
    · rw [indicator_of_mem h, inside w h, ofReal_re]
    · rw [indicator_of_notMem h, outside w ((cover cs hw).resolve_left h), zero_re]
  rw [e, abs_mul, abs_of_nonneg measureReal_nonneg]
  rcases sign with rfl|rfl <;> simp

/-- Parts (b)–(d) under the additional strict endpoint inequality. The two
components here are those of the complement of the full trace. -/
theorem simple (p : Closed γ a b) (ab : a < b) (inj : InjOn γ (Ico a b)) :
    (∃ τ, RegularAt γ a b τ) ∧
    ∃ U V : Set ℂ, U ≠ V ∧ components (trace γ a b)ᶜ = {U,V} ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧
      (∀ w ∈ V, wind γ a b w = 0) ∧
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ w ∈ U, wind γ a b w = ε) ∧
      (∀ τ, RegularAt γ a b τ → ∀ᶠ h : ℝ in 𝓝[>] 0,
        (ε = 1 ∧ side γ τ h ∈ U ∧ side γ τ (-h) ∈ V) ∨
        (ε = -1 ∧ side γ τ h ∈ V ∧ side γ τ (-h) ∈ U)) ∧
      volume.real U = ε * xdy γ a b ∧ volume.real U = |xdy γ a b| := by
  obtain ⟨U,V,ne,cs,bd,unb,_,_⟩ := Divide.jordan p ab inj
  have mu : U ∈ components (trace γ a b)ᶜ := by rw [cs]; simp
  have mv : V ∈ components (trace γ a b)ᶜ := by rw [cs]; simp
  have uoff := disjoint_left.mpr (fun z hz => (component_subset mu hz : z ∉ trace γ a b))
  have voff := disjoint_left.mpr (fun z hz => (component_subset mv hz : z ∉ trace γ a b))
  have zero (w) (hw : w ∈ V) := Trace.exterior p (component_preconnected mv) voff unb hw
  obtain ⟨w, hw⟩ := component_nonempty mu
  let c := wind γ a b w
  have inside (z) (hz : z ∈ U) : wind γ a b z = c :=
    fixed p (component_preconnected mu) uoff hz hw
  obtain ⟨n,t,mono,ha,hb,d⟩ := p.pieces
  obtain ⟨_,_,τ,_,reg⟩ := Divide.existsOn ab inj n t mono ha hb d
  have sign : c = 1 ∨ c = -1 := by
    obtain ⟨h,hh⟩ := (orientation p inj cs inside zero reg).exists
    exact hh.imp And.left And.left
  have s : c.re = 1 ∨ c.re = -1 := by rcases sign with e|e <;> simp [e]
  have e : (c.re : ℂ) = c := by rcases sign with e|e <;> simp [e]
  have value (z) (hz : z ∈ U) : wind γ a b z = c.re := (inside z hz).trans e.symm
  have op := component_open (isCompact_Icc.image_of_continuousOn p.cont).isClosed mu
  refine ⟨⟨τ,reg⟩,U,V,ne,cs,bd,unb,zero,c.re,s,value,?_,area p cs op s value zero⟩
  intro t ht
  filter_upwards [orientation p inj cs inside zero ht] with h hh
  rcases hh with ⟨hc, hp, hm⟩|⟨hc,hp,hm⟩
  · exact .inl ⟨by rw [hc,one_re],hp,hm⟩
  · exact .inr ⟨by rw [hc,neg_re,one_re],hp,hm⟩

/-- geo.curves.inside-once.proof. Signed area holds for every closed
piecewise C¹ path. Only the assertions about an inside and an outside
need a nondegenerate interval and simplicity. The orientation works for
all regular parameters at once, with a possibly different radius at each. -/
theorem certificate (p : Closed γ a b) :
    volume (trace γ a b) = 0 ∧
    (∃ R : ℝ, 0 < R ∧ ∀ z, R ≤ ‖z‖ → wind γ a b z = 0) ∧
    Integrable (wind γ a b) ∧
    xdy γ a b = -ydx γ a b ∧ xdy γ a b = (1/2) * detInt γ a b ∧
    (xdy γ a b : ℂ) = ∫ w, wind γ a b w ∧
    xdy γ a b = (∫ w, (wind γ a b w).re) ∧
    (a < b → InjOn γ (Ico a b) →
      (∃ τ, RegularAt γ a b τ) ∧
      (∀ (n : ℕ) (t : ℕ → ℝ), Monotone t → t 0 = a → t n = b →
        (∀ i < n, ContDiffOn ℝ 1 γ (Icc (t i) (t (i+1)))) →
        ∃ i < n, ∃ τ ∈ Ioo (t i) (t (i+1)), RegularAt γ a b τ) ∧
      (∀ τ, RegularAt γ a b τ → ∀ᶠ h : ℝ in 𝓝[>] 0,
        side γ τ h ∉ trace γ a b ∧ side γ τ (-h) ∉ trace γ a b ∧
        wind γ a b (side γ τ h) - wind γ a b (side γ τ (-h)) = 1) ∧
      ∃ U V : Set ℂ, U ≠ V ∧ components (trace γ a b)ᶜ = {U,V} ∧
        Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧
        (∀ w ∈ V, wind γ a b w = 0) ∧
        ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ w ∈ U, wind γ a b w = ε) ∧
          (∀ τ, RegularAt γ a b τ → ∀ᶠ h : ℝ in 𝓝[>] 0,
            (ε = 1 ∧ side γ τ h ∈ U ∧ side γ τ (-h) ∈ V) ∨
            (ε = -1 ∧ side γ τ h ∈ V ∧ side γ τ (-h) ∈ U)) ∧
          volume.real U = ε * xdy γ a b ∧ volume.real U = |xdy γ a b| ∧
          (∀ τ, RegularAt γ a b τ → (∀ᶠ h : ℝ in 𝓝[>] 0, side γ τ h ∈ U) →
            volume.real U = xdy γ a b)) := by
  obtain ⟨nul, far, integ, xy, det, comp, real⟩ := Area.signed p
  refine ⟨nul, far, integ, xy, det, comp, real, ?_⟩
  intro ab inj
  obtain ⟨reg, U, V, ne, cs, bd, unb, out, ε, sign, val, sides, signed, unsigned⟩ :=
    simple p ab inj
  refine ⟨reg, Divide.existsOn ab inj, fun _ => Jump.crossing p inj, U, V, ne, cs,
    bd, unb, out, ε, sign, val, sides, signed, unsigned, ?_⟩
  intro τ hτ left
  obtain ⟨h, hleft, hs⟩ := (left.and (sides τ hτ)).exists
  rcases hs with ⟨pos, _⟩ | ⟨_, hv, _⟩
  · simpa only [pos, one_mul] using signed
  · have mu : U ∈ components (trace γ a b)ᶜ := by rw [cs]; simp
    have mv : V ∈ components (trace γ a b)ᶜ := by rw [cs]; simp
    exact (ne (component_unique mu mv hleft hv)).elim

/-- Without the strict endpoint inequality a singleton trace has no inside. -/
theorem noInside : ¬ Divides (trace (fun _ => 0) 0 0) := by
  have eq : (trace (fun _ => 0) 0 0)ᶜ = {z : ℂ | 0 < ‖z‖} := by
    ext z; simp [trace]
  have pc : IsPreconnected (trace (fun _ => 0) 0 0)ᶜ := by
    rw [eq]; exact outside_preconnected 0 le_rfl
  rintro ⟨U,V,ne,cs,_⟩
  have mu : U ∈ components (trace (fun _ => 0) 0 0)ᶜ := by rw [cs]; simp
  have mv : V ∈ components (trace (fun _ => 0) 0 0)ᶜ := by rw [cs]; simp
  obtain ⟨u,hu⟩ := component_nonempty mu
  exact ne (component_unique mu mv
    hu
    (by
      obtain ⟨v,hv⟩ := component_nonempty mv
      exact subset_component mv pc Subset.rfl (component_subset mv hv) hv (component_subset mu hu)))

end
end Arche.Lessons.Astra.GeoCurvesCurves1.Inside

