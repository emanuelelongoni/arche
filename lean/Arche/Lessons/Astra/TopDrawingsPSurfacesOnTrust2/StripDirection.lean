import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Shared

/-! The two sides of an edge. A tangent and any vector to its left point into the strip to first order. The sign of a change of parameter then follows from disjointness. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripDirection

open Set Metric Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Arche.Lessons.VectorFields.Rotation Arche.Lessons.VectorFields.RotationSum
open Winds Shared
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000


open Band

lemma rightward {f : ℝ → ℝ} {a x : ℝ} (h : HasDerivAt f a x) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] x, f x < f t := by
  filter_upwards [((hasDerivAt_iff_tendsto_slope_left_right.mp h).2.eventually
    (lt_mem_nhds ha)),self_mem_nhdsWithin] with t hp ht
  change 0 < slope f x t at hp
  rw [slope_def_field] at hp
  rw [lt_div_iff₀ (sub_pos.mpr (show x < t from ht)),zero_mul] at hp
  exact sub_pos.mp hp

lemma plus {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0) (ha : 0 < a) (hf : f 0 = 0) :
    ∀ᶠ t in 𝓝[>] 0, 0 < f t := by simpa only [hf] using rightward h ha

lemma parts {γ : ℝ → ℂ} {n : ℂ} (h : HasDerivAt γ n 0) :
    HasDerivAt (fun t => (γ t).re) n.re 0 ∧ HasDerivAt (fun t => (γ t).im) n.im 0 :=
  ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h,Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ h⟩

lemma components {f g : ℝ → ℝ} {x a b : ℝ} (h : HasDerivAt f a x) (k : HasDerivAt g b x) :
    HasDerivAt (fun t => (⟨f t,g t⟩ : ℂ)) (⟨a,b⟩ : ℂ) x := by
  simp_rw [Complex.mk_eq_add_mul_I]
  exact h.ofReal_comp.add (k.ofReal_comp.mul_const _)

def Left (s : Band) (z τ : ℂ) :=
  ∀ (γ : ℝ → ℂ) (n : ℂ), γ 0 = z → HasDerivAt γ n 0 → 0 < area τ n →
    ∀ᶠ t in 𝓝[>] 0, γ t ∈ s.inside

variable (s : Band)

/-- A vertical side, including a one-sided neighbourhood of its abscissa.
Only continuity of the graphs at the endpoints is used. -/
lemma vertical {γ : ℝ → ℂ} (cg : ContinuousAt γ 0)
    (hx : (γ 0).re ∈ Icc s.a s.b) (hy : (γ 0).im ∈ Ioo (s.l (γ 0).re) (s.u (γ 0).re))
    (near : ∀ᶠ t in 𝓝[>] 0, (γ t).re ∈ Ioo s.a s.b) :
    ∀ᶠ t in 𝓝[>] 0, γ t ∈ s.inside := by
  have tx : Tendsto (fun t => (γ t).re) (𝓝[>] 0) (𝓝[Icc s.a s.b] (γ 0).re) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_re.continuousAt.comp cg).continuousWithinAt,
      near.mono fun _ h => Ioo_subset_Icc_self h⟩
  have ty : Tendsto (fun t => (γ t).im) (𝓝[>] 0) (𝓝 (γ 0).im) :=
    (Complex.continuous_im.continuousAt.comp cg).continuousWithinAt
  have tl := (s.cl _ hx).tendsto.comp tx
  have tu := (s.cu _ hx).tendsto.comp tx
  filter_upwards [near,tl.eventually_lt ty hy.1,ty.eventually_lt tu hy.2] with t e h k
  exact ⟨e,h,k⟩

lemma left_side (j : Fin 4) (t : ℝ) (ht : t ∈ Ioo (s.lo j) (s.hi j)) :
    ∃ τ n, HasDerivAt (s.pt j) τ t ∧ 0 < area τ n ∧ Left s (s.pt j t) τ := by
  fin_cases j
  · have m : t ∈ Ioo s.a s.b := ht
    have d := ((s.lower t m).differentiableAt (by simp)).hasDerivAt
    refine ⟨⟨1,deriv s.l t⟩,Complex.I,components (hasDerivAt_id' t) d,by simp [area],?_⟩
    intro γ n eq h pos
    change γ 0 = (⟨t,s.l t⟩ : ℂ) at eq
    obtain ⟨x,y⟩ := parts h
    have dl : HasDerivAt s.l (deriv s.l t) (γ 0).re := by rw [eq]; exact d
    have dn := y.sub (dl.comp 0 x)
    have up : ContinuousAt (fun u => s.u (γ u).re) 0 :=
      (show ContinuousAt s.u (γ 0).re by rw [eq]; exact (s.upper t m).continuousAt).comp (f := fun t => (γ t).re) x.continuousAt
    have mid : (γ 0).re ∈ Ioo s.a s.b := by rw [eq]; exact m
    have below : (γ 0).im < s.u (γ 0).re := by rw [eq]; exact s.gap t m
    filter_upwards [plus dn (by simpa [area] using pos) (by simp [eq]),
      (x.continuousAt.eventually (isOpen_Ioo.mem_nhds mid)).filter_mono nhdsWithin_le_nhds,
      (y.continuousAt.eventually_lt up below).filter_mono nhdsWithin_le_nhds] with u hu hx hy
    exact ⟨hx,sub_pos.mp hu,hy⟩
  · refine ⟨⟨0,1⟩,-1,components (hasDerivAt_const _ _) (hasDerivAt_id' _),by simp [area],?_⟩
    intro γ n eq h pos
    change γ 0 = (⟨s.b,t⟩ : ℂ) at eq
    refine vertical s h.continuousAt (by rw [eq]; exact s.right) (by rw [eq]; exact ht) ?_
    have x := (parts h).1
    have mid : s.a < (γ 0).re := by rw [eq]; exact s.ab
    filter_upwards [rightward x.neg (by simpa [area] using pos),
      (x.continuousAt.eventually (lt_mem_nhds mid)).filter_mono nhdsWithin_le_nhds] with u hu hx
    exact ⟨hx,by simpa [eq] using hu⟩
  · have m : -t ∈ Ioo s.a s.b := ⟨lt_neg.mp ht.2,neg_lt.mp ht.1⟩
    have d := ((s.upper (-t) m).differentiableAt (by simp)).hasDerivAt
    have dd := (hasDerivAt_id' t).neg
    refine ⟨⟨-1,deriv s.u (-t) * -1⟩,-Complex.I,components dd (d.comp t dd),
      by simp [area],?_⟩
    intro γ n eq h pos
    change γ 0 = (⟨-t,s.u (-t)⟩ : ℂ) at eq
    obtain ⟨x,y⟩ := parts h
    have du : HasDerivAt s.u (deriv s.u (-t)) (γ 0).re := by rw [eq]; exact d
    have dn := (du.comp 0 x).sub y
    have low : ContinuousAt (fun u => s.l (γ u).re) 0 :=
      (show ContinuousAt s.l (γ 0).re by rw [eq]; exact (s.lower _ m).continuousAt).comp (f := fun t => (γ t).re) x.continuousAt
    have mid : (γ 0).re ∈ Ioo s.a s.b := by rw [eq]; exact m
    have above : s.l (γ 0).re < (γ 0).im := by rw [eq]; exact s.gap _ m
    filter_upwards [plus dn (by simp [area] at pos; linarith) (by simp [eq]),
      (x.continuousAt.eventually (isOpen_Ioo.mem_nhds mid)).filter_mono nhdsWithin_le_nhds,
      (low.eventually_lt y.continuousAt above).filter_mono nhdsWithin_le_nhds] with u hu hx hy
    exact ⟨hx,hy,sub_pos.mp hu⟩
  · refine ⟨⟨0,-1⟩,1,components (hasDerivAt_const _ _) (hasDerivAt_id' _).neg,by simp [area],?_⟩
    intro γ n eq h pos
    change γ 0 = (⟨s.a,-t⟩ : ℂ) at eq
    refine vertical s h.continuousAt (by rw [eq]; exact s.left)
      (by rw [eq]; exact ⟨lt_neg.mp ht.2,neg_lt.mp ht.1⟩) ?_
    have x := (parts h).1
    have mid : (γ 0).re < s.b := by rw [eq]; exact s.ab
    filter_upwards [rightward x (by simpa [area] using pos),
      (x.continuousAt.eventually (gt_mem_nhds mid)).filter_mono nhdsWithin_le_nhds] with u hu hx
    exact ⟨by simpa [eq] using hu,hx⟩


section Direction
variable {s r : Band} (p : s.Segment) (q : r.Segment)

/-- At an interior point, comparison of the two left half planes gives the
sign of the derivative of the change of parameter. -/
theorem point {f : ℂ → ℂ} {φ : ℝ → ℝ} {D : ℂ →L[ℝ] ℂ} {A : Winds.M}
    {x : ℝ} (hx : x ∈ Ioo p.a p.b) (hy : φ x ∈ Ioo q.a q.b)
    (idn : ∀ t ∈ p.dom, f (p.line t) = q.line (φ t))
    (df : HasFDerivAt f D (p.line x)) (mat : ∀ v, D v = act A v) (unit : A.det ≠ 0)
    (apart : ∀ᶠ z in 𝓝 (p.line x), z ∈ s.inside → f z ∉ r.inside) :
    deriv φ x * A.det < 0 := by
  obtain ⟨τ,n,hτ,hn,L⟩ := left_side s p.side x (p.regular hx)
  obtain ⟨υ,_,hυ,_,R⟩ := left_side r q.side (φ x) (q.regular hy)
  have openx : p.dom ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have E : f ∘ p.line =ᶠ[𝓝 x] q.line ∘ φ := eventually_of_mem openx idn
  have hf : HasDerivAt (f ∘ p.line) (D τ) x := df.comp_hasDerivAt x hτ
  have hφ : DifferentiableAt ℝ φ x :=
    ((Band.linear q.side _).comp x hf.differentiableAt).congr_of_eventuallyEq (by
      filter_upwards [E] with t ht
      rw [Function.comp_apply,ht]
      exact (q.read (φ t)).symm)
  have tangent : act A τ = (↑(deriv φ x : ℝ) : ℂ) * υ := by
    rw [← mat,← Complex.real_smul]
    exact hf.unique ((hυ.scomp x hφ.hasDerivAt).congr_of_eventuallyEq E)
  let γ := fun t : ℝ => p.line x + t • n
  have initial : γ 0 = p.line x := by simp [γ]
  have velocity : HasDerivAt γ n 0 := by
    simpa [γ] using ((hasDerivAt_id' (0:ℝ)).smul_const n).const_add (p.line x)
  have outside : area υ (act A n) ≤ 0 := by
    by_contra! h
    have first := L γ n initial velocity hn
    have second := R (f ∘ γ) (act A n) (by
      rw [Function.comp_apply,initial,idn x (Ioo_subset_Icc_self hx)]; rfl)
      (by rw [← mat]; exact df.comp_hasDerivAt_of_eq _ velocity initial.symm) h
    have near : Tendsto γ (𝓝[>] 0) (𝓝 (p.line x)) :=
      (show Tendsto γ (𝓝 0) (𝓝 (p.line x)) by
        simpa [ContinuousAt,initial] using velocity.continuousAt).mono_left nhdsWithin_le_nhds
    obtain ⟨_,u,v,w⟩ := (first.and (second.and (near.eventually apart))).exists
    exact w u v
  exact (orientation unit tangent hn outside).2

lemma sign {d : ℝ → ℝ} (c : ContinuousOn d p.dom) (h : ∀ t ∈ p.dom, d t ≠ 0)
    {x : ℝ} (hx : x ∈ p.dom) :
    (0 < d x → ∀ t ∈ p.dom, 0 < d t) ∧ (d x < 0 → ∀ t ∈ p.dom, d t < 0) := by
  constructor
  · intro hn t ht
    by_contra! e
    obtain ⟨y,hy,ey⟩ := isPreconnected_Icc.intermediate_value ht hx c ⟨e,hn.le⟩
    exact h y hy ey
  · intro hn t ht
    by_contra! e
    obtain ⟨y,hy,ey⟩ := isPreconnected_Icc.intermediate_value hx ht c ⟨hn.le,e⟩
    exact h y hy ey

theorem direction {f : ℂ → ℂ} {φ : ℝ → ℝ} {A : ℝ → Winds.M}
    (c : ContinuousOn φ p.dom) (b : BijOn φ p.dom q.dom)
    (idn : ∀ t ∈ p.dom, f (p.line t) = q.line (φ t))
    (df : ∀ t ∈ p.dom, ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt f D (p.line t) ∧ ∀ v, D v = act (A t) v)
    (ca : ContinuousOn (fun t => (A t).det) p.dom) (unit : ∀ t ∈ p.dom, (A t).det ≠ 0)
    (apart : ∀ t ∈ p.dom, ∀ᶠ z in 𝓝 (p.line t), z ∈ s.inside → f z ∉ r.inside) :
    ((∀ t ∈ p.dom, 0 < (A t).det) ∧ φ p.a = q.b ∧ φ p.b = q.a) ∨
    ((∀ t ∈ p.dom, (A t).det < 0) ∧ φ p.a = q.a ∧ φ p.b = q.b) := by
  obtain ⟨x,xa,xb⟩ := exists_between p.ab
  have hx : x ∈ p.dom := ⟨xa.le,xb.le⟩
  have ha : p.a ∈ p.dom := left_mem_Icc.mpr p.ab.le
  have hb : p.b ∈ p.dom := right_mem_Icc.mpr p.ab.le
  obtain ⟨u,hu,eu⟩ := b.surjOn (left_mem_Icc.mpr q.ab.le)
  obtain ⟨v,hv,ev⟩ := b.surjOn (right_mem_Icc.mpr q.ab.le)
  obtain ⟨D,d,m⟩ := df x hx
  have hsign := sign p ca unit hx
  have localSign := point p q (φ := φ) ⟨xa,xb⟩
    (idn := idn) (df := d) (mat := m) (unit := unit _ hx) (apart := apart _ hx)
  have within : derivWithin φ p.dom x = deriv φ x :=
    derivWithin_of_mem_nhds (Icc_mem_nhds xa xb)
  rcases c.strictMonoOn_of_injOn_Icc' p.ab.le b.injOn with h|h
  · have hy : φ x ∈ Ioo q.a q.b :=
      ⟨(b.mapsTo ha).1.trans_lt (h ha hx xa),(h hx hb xb).trans_le (b.mapsTo hb).2⟩
    have nonneg := h.monotoneOn.derivWithin_nonneg (x := x)
    change 0 ≤ derivWithin φ p.dom x at nonneg
    rw [within] at nonneg
    refine .inr ⟨hsign.2 (neg_of_mul_neg_right (localSign hy) nonneg),?_,?_⟩
    · exact le_antisymm ((h.monotoneOn ha hu hu.1).trans_eq eu) (b.mapsTo ha).1
    · exact le_antisymm (b.mapsTo hb).2 (ev.symm.trans_le (h.monotoneOn hv hb hv.2))
  · have hy : φ x ∈ Ioo q.a q.b :=
      ⟨(b.mapsTo hb).1.trans_lt (h hx hb xb),(h ha hx xa).trans_le (b.mapsTo ha).2⟩
    have nonpos := h.antitoneOn.derivWithin_nonpos (x := x)
    change derivWithin φ p.dom x ≤ 0 at nonpos
    rw [within] at nonpos
    refine .inl ⟨hsign.1 (pos_of_mul_neg_right (localSign hy) nonpos),?_,?_⟩
    · exact le_antisymm (b.mapsTo ha).2 (ev.symm.trans_le (h.antitoneOn ha hv hv.1))
    · exact le_antisymm ((h.antitoneOn hu hb hu.2).trans_eq eu) (b.mapsTo hb).1
end Direction

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripDirection
