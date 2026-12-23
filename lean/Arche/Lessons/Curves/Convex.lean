import Mathlib
import Arche.Lessons.Curves.RotationIndex

open Set Real Filter Topology
namespace Arche.Lessons.Curves.Convex

variable {L : ℝ} {f v θ κ : ℝ → ℝ}

lemma atTopPoint (hl : 0 < L) (df : ∀ t ∈ Icc 0 L, HasDerivAt f (v t) t)
    (pf : f 0 = f L) (pv : v 0 = v L) {x : ℝ} (hx : x ∈ Icc 0 L)
    (mx : IsMaxOn f (Icc 0 L) x) : v x = 0 := by
  have seam (h : f x = f 0) : v 0 = 0 := by
    have m : IsMaxOn f (Icc 0 L) 0 := fun _ hy => (mx hy).trans h.le
    have n : IsMaxOn f (Icc 0 L) L := fun _ hy => (m hy).trans pf.le
    have a := m.isLocalMaxOn.hasFDerivWithinAt_nonpos
      (df 0 ⟨le_rfl,hl.le⟩).hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc hl.le]))
    have b := n.isLocalMaxOn.hasFDerivWithinAt_nonpos
      (df L ⟨hl.le,le_rfl⟩).hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm,segment_eq_Icc hl.le]))
    change (L-0) * v 0 ≤ 0 at a
    change (0-L) * v L ≤ 0 at b
    rw [← pv] at b
    exact (mul_eq_zero.mp (show L * v 0 = 0 by linarith)).resolve_left hl.ne'
  rcases hx.1.eq_or_lt with e|h
  · rw [← e]; exact seam (congrArg f e.symm)
  rcases hx.2.eq_or_lt with e|k
  · rw [e,← pv]; exact seam ((congrArg f e).trans pf.symm)
  exact (mx.isLocalMax (Icc_mem_nhds h k)).hasDerivAt_eq_zero (df x hx)

lemma flat {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) (ab : a ≤ b)
    (df : ∀ t ∈ Icc 0 L, HasDerivAt f (sin (θ t)) t)
    (mono : MonotoneOn θ (Icc 0 L)) (e : θ a = θ b) (z : sin (θ a) = 0) :
    f a = f b := by
  rcases ab.eq_or_lt with rfl|h
  · rfl
  have sub := Icc_subset_Icc ha.1 hb.2
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope f (fun t => sin (θ t)) h
    (fun t ht => (df t (sub ht)).continuousAt.continuousWithinAt)
    (fun t ht => df t (sub (Ioo_subset_Icc_self ht)))
  have cc := sub (Ioo_subset_Icc_self hc)
  have ec := (mono ha cc hc.1.le).antisymm ((mono cc hb hc.2.le).trans e.ge)
  rw [← ec,z,eq_div_iff (sub_pos.mpr h).ne',zero_mul] at eq
  linarith

-- Parallel critical tangents with different heights must face opposite ways.
lemma adjacent (hl : 0 < L) (df : ∀ t ∈ Icc 0 L, HasDerivAt f (sin (θ t)) t)
    (pf : f 0 = f L) (mono : MonotoneOn θ (Icc 0 L)) (span : θ L - θ 0 = 2*π)
    {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) (ab : a ≤ b)
    {i j : ℤ} (ei : (i:ℝ)*π = θ a) (ej : (j:ℝ)*π = θ b) (ne : f a ≠ f b) :
    j = i + 1 := by
  have l := left_mem_Icc.mpr hl.le
  have r := right_mem_Icc.mpr hl.le
  have x := mono l ha ha.1
  have y := mono hb r hb.2
  have z := sin_eq_zero_iff.mpr ⟨i,ei⟩
  have lt := (mono ha hb ab).lt_of_ne (fun e => ne (flat ha hb ab df mono e z))
  have small : θ b - θ a < 2*π := by
    by_contra! h
    have u : θ 0 = θ a := by linarith
    have w : θ b = θ L := by linarith
    have first := flat l ha ha.1 df mono u (u.symm ▸ z)
    have last := flat hb r hb.2 df mono w (sin_eq_zero_iff.mpr ⟨j,ej⟩)
    exact ne (first.symm.trans (pf.trans last.symm))
  have one : (i:ℝ) < j := lt_of_mul_lt_mul_right (by linarith : (i:ℝ)*π < j*π) pi_pos.le
  have two : (j:ℝ) < i + 2 := lt_of_mul_lt_mul_right
    (by linarith : (j:ℝ)*π < (i+2:ℝ)*π) pi_pos.le
  have : i < j := by exact_mod_cast one
  have : j < i + 2 := by exact_mod_cast two
  omega

lemma oneSide (hl : 0 < L) (df : ∀ t ∈ Icc 0 L, HasDerivAt f (sin (θ t)) t)
    (pf : f 0 = f L) (mono : MonotoneOn θ (Icc 0 L)) (span : θ L - θ 0 = 2*π)
    {s : ℝ} (hs : s ∈ Icc 0 L) (fs : f s = 0) (ts : θ s = 0) :
    (∀ t ∈ Icc 0 L, 0 ≤ f t) ∨ (∀ t ∈ Icc 0 L, f t ≤ 0) := by
  by_contra! bad
  obtain ⟨⟨a,ha,na⟩,b,hb,pb⟩ := bad
  have cf : ContinuousOn f (Icc 0 L) := fun t h => (df t h).continuousAt.continuousWithinAt
  have pv : sin (θ 0) = sin (θ L) := by rw [show θ L = θ 0 + 2*π by linarith,sin_add_two_pi]
  obtain ⟨x,hx,mx⟩ := isCompact_Icc.exists_isMaxOn ⟨b,hb⟩ cf
  obtain ⟨y,hy,my⟩ := isCompact_Icc.exists_isMinOn ⟨a,ha⟩ cf
  have dx := atTopPoint hl df pf pv hx mx
  have dy := atTopPoint (f := fun t => -f t) (v := fun t => -sin (θ t)) hl
    (fun t ht => (df t ht).neg) (by rw [pf]) (by rw [pv]) hy
    (by intro t ht; exact neg_le_neg (show f y ≤ f t from my ht))
  obtain ⟨i,ei⟩ := sin_eq_zero_iff.mp dx
  obtain ⟨j,ej⟩ := sin_eq_zero_iff.mp (neg_eq_zero.mp dy)
  have diff {u w : ℝ} (hu : u ∈ Icc 0 L) (hw : w ∈ Icc 0 L) {k m : ℤ}
      (ek : (k:ℝ)*π = θ u) (em : (m:ℝ)*π = θ w) (ne : f u ≠ f w) :
      m = k+1 ∨ k = m+1 := by
    rcases le_total u w with h|h
    · exact .inl (adjacent hl df pf mono span hu hw h ek em ne)
    · exact .inr (adjacent hl df pf mono span hw hu h em ek ne.symm)
  have px := pb.trans_le (mx hb)
  have ny := lt_of_le_of_lt (my ha) na
  have e : ((0:ℤ):ℝ)*π = θ s := by simp [ts]
  have := diff hs hx e ei (by linarith)
  have := diff hs hy e ej (by linarith)
  have := diff hx hy ei ej (by linarith)
  omega

-- The quadratic coefficient at a supporting tangent has the sign of
-- the height. Derive the order-two Taylor formula by Rolle twice.
lemma quadratic {s : ℝ} (hs : s ∈ Ioo 0 L) {w : ℝ → ℝ}
    (df : ∀ t ∈ Icc 0 L, HasDerivAt f (v t) t)
    (dv : ∀ t ∈ Icc 0 L, HasDerivAt v (w t) t)
    (cw : ContinuousOn w (Icc 0 L)) (z : v s = 0)
    (mn : IsMinOn f (Icc 0 L) s) : 0 ≤ w s := by
  by_contra! h
  have neg := (cw.continuousAt (Icc_mem_nhds hs.1 hs.2)).eventually (gt_mem_nhds h)
  obtain ⟨_,_,hb',hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhds hs.1 hs.2) neg)
  obtain ⟨t,st,tu⟩ := exists_between hb'.2
  have sub : Icc s t ⊆ Icc 0 L := fun x hx => Ioo_subset_Icc_self
    (hb ⟨hb'.1.trans_le hx.1,hx.2.trans_lt tu⟩).1
  let a := (f t - f s) / (t-s)^2
  have pos : 0 < (t-s)^2 := by exact pow_pos (sub_pos.mpr st) _
  have nonneg : 0 ≤ a := div_nonneg (sub_nonneg.mpr (mn (sub (right_mem_Icc.mpr st.le)))) pos.le
  let g := fun x => f x - a*(x-s)^2
  let u := fun x => v x - a*(2*(x-s))
  have dg (x) (hx : x ∈ Icc s t) : HasDerivAt g (u x) x := by
    simpa [g,u,Pi.sub_def] using (df x (sub hx)).sub ((((hasDerivAt_id' x).sub_const s).pow 2).const_mul a)
  have du (x) (hx : x ∈ Icc s t) : HasDerivAt u (w x - a*2) x := by
    simpa [u,Pi.sub_def] using (dv x (sub hx)).sub ((((hasDerivAt_id' x).sub_const s).const_mul 2).const_mul a)
  have eq : g s = g t := by simp [g,a,div_mul_cancel₀ _ pos.ne']
  obtain ⟨p,hp,e⟩ := exists_hasDerivAt_eq_zero st
    (fun x hx => (dg x hx).continuousAt.continuousWithinAt) eq
    (fun x hx => dg x (Ioo_subset_Icc_self hx))
  have sp := Icc_subset_Icc (le_refl s) hp.2.le
  obtain ⟨q,hq,eq'⟩ := exists_hasDerivAt_eq_zero hp.1
    (fun x hx => (du x (sp hx)).continuousAt.continuousWithinAt)
    (show u s = u p by rw [e]; simp [u,z])
    (fun x hx => du x (sp (Ioo_subset_Icc_self hx)))
  have nq : w q < 0 := (hb ⟨hb'.1.trans hq.1,hq.2.trans (hp.2.trans tu)⟩).2
  linarith

noncomputable def height (γ : ℝ → ℂ) (θ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  cos (θ s) * ((γ t).im - (γ s).im) - sin (θ s) * ((γ t).re - (γ s).re)

def Supports (γ : ℝ → ℂ) (θ : ℝ → ℝ) (L : ℝ) :=
  ∀ s ∈ Icc 0 L, (∀ t ∈ Icc 0 L, 0 ≤ height γ θ s t) ∨
    (∀ t ∈ Icc 0 L, height γ θ s t ≤ 0)

noncomputable def tangent (θ : ℝ → ℝ) (t : ℝ) := Complex.exp (θ t * Complex.I)

lemma heightDeriv {γ : ℝ → ℂ} {s t : ℝ} (d : HasDerivAt γ (tangent θ t) t) :
    HasDerivAt (height γ θ s) (sin (θ t - θ s)) t := by
  have im : HasDerivAt (fun x => (γ x).im) (sin (θ t)) t := by
    rw [← Complex.exp_ofReal_mul_I_im]; exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t d
  have re : HasDerivAt (fun x => (γ x).re) (cos (θ t)) t := by
    rw [← Complex.exp_ofReal_mul_I_re]; exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t d
  rw [sin_sub,mul_comm (sin (θ t)),mul_comm (cos (θ t))]
  exact ((im.sub_const _).const_mul _).sub ((re.sub_const _).const_mul _)

lemma uniformSide {γ : ℝ → ℂ} (cg : ContinuousOn γ (Icc 0 L)) (ct : ContinuousOn θ (Icc 0 L))
    (h : Supports γ θ L)
    (nonflat : ∀ s ∈ Icc 0 L, ¬∀ t ∈ Icc 0 L, height γ θ s t = 0) :
    (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, 0 ≤ height γ θ s t) ∨
    (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, height γ θ s t ≤ 0) := by
  let P := {s : Icc 0 L | ∀ t ∈ Icc 0 L, 0 ≤ height γ θ s t}
  let N := {s : Icc 0 L | ∀ t ∈ Icc 0 L, height γ θ s t ≤ 0}
  have c (t) : Continuous (fun s : Icc 0 L => height γ θ s t) := by
    have a : Continuous (fun s : Icc 0 L => γ s) := continuousOn_iff_continuous_domRestrict.mp cg
    have b : Continuous (fun s : Icc 0 L => θ s) := continuousOn_iff_continuous_domRestrict.mp ct
    unfold height
    exact ((continuous_cos.comp b).mul (continuous_const.sub a.im)).sub ((continuous_sin.comp b).mul (continuous_const.sub a.re))
  have cp : IsClosed P := by
    simp only [P,ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le continuous_const (c t)
  have cn : IsClosed N := by
    simp only [N,ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le (c t) continuous_const
  by_contra! bad
  obtain ⟨⟨a,ha,b,hb,e⟩,x,hx,y,hy,g⟩ := bad
  let _ : PreconnectedSpace (Icc 0 L) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨s,_,p,n⟩ := isPreconnected_closed_iff.mp isPreconnected_univ P N cp cn
    (fun s _ => h s s.property)
    ⟨⟨x,hx⟩,mem_univ _,(h x hx).resolve_right (fun k => g.not_ge (k y hy))⟩
    ⟨⟨a,ha⟩,mem_univ _,(h a ha).resolve_left (fun k => e.not_ge (k b hb))⟩
  exact nonflat s s.property fun t ht => (n t ht).antisymm (p t ht)

lemma fullTurn {γ : ℝ → ℂ} (hl : 0 < L)
    (d : ∀ t ∈ Icc 0 L, HasDerivAt γ (tangent θ t) t)
    (ct : ContinuousOn θ (Icc 0 L)) (closed : γ 0 = γ L)
    (loop : tangent θ 0 = tangent θ L) (inj : InjOn γ (Ico 0 L)) :
    θ L - θ 0 = 2*π ∨ θ L - θ 0 = -(2*π) :=
  RotationIndex.rotation hl (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (by unfold tangent; fun_prop) (fun t ht => d t (Ioo_subset_Icc_self ht))
    closed loop inj (fun t _ => by simp [tangent,Complex.norm_exp]) ct (fun _ _ => rfl)

/-- geo.curves.convex.proof. Signed curvature is the derivative of
the tangent angle, with the plane represented by complex coordinates. -/
theorem convexCurve {γ : ℝ → ℂ} (hl : 0 < L)
    (d : ∀ t ∈ Icc 0 L, HasDerivAt γ (tangent θ t) t)
    (dt : ∀ t ∈ Icc 0 L, HasDerivAt θ (κ t) t) (ck : ContinuousOn κ (Icc 0 L))
    (closed : γ 0 = γ L) (loop : tangent θ 0 = tangent θ L) (inj : InjOn γ (Ico 0 L)) :
    ((∀ t ∈ Icc 0 L, 0 ≤ κ t) ∨ (∀ t ∈ Icc 0 L, κ t ≤ 0)) ↔ Supports γ θ L := by
  have ct : ContinuousOn θ (Icc 0 L) := fun t ht => (dt t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn γ (Icc 0 L) := fun t ht => (d t ht).continuousAt.continuousWithinAt
  have turn := fullTurn hl d ct closed loop inj
  have l := left_mem_Icc.mpr hl.le
  have r := right_mem_Icc.mpr hl.le
  have df (s) (t) (ht : t ∈ Icc 0 L) := heightDeriv (s := s) (d t ht)
  have pf (s) : height γ θ s 0 = height γ θ s L := by simp only [height,closed]
  have z (s) : height γ θ s s = 0 := by simp [height]
  constructor
  · intro sign s hs
    have mono {g v : ℝ → ℝ} (dg : ∀ t ∈ Icc 0 L, HasDerivAt g (v t) t)
        (pos : ∀ t ∈ Icc 0 L, 0 ≤ v t) : MonotoneOn g (Icc 0 L) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun t ht => (dg t ht).continuousAt.continuousWithinAt)
        (fun t ht => (dg t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => pos t (interior_subset ht))
    rcases sign with pos|neg
    · have m := mono dt pos
      exact oneSide (θ := fun t => θ t - θ s) hl (df s) (pf s)
        (fun _ ha _ hb h => sub_le_sub (m ha hb h) le_rfl)
        (by rcases turn with e|e <;> linarith [m l r hl.le,pi_pos]) hs (z s) (sub_self _)
    · have m := mono (g := fun t => -θ t) (v := fun t => -κ t)
        (fun t ht => (dt t ht).neg) (fun t ht => neg_nonneg.mpr (neg t ht))
      have e := m l r hl.le
      have h := oneSide (θ := fun t => -(θ t - θ s)) (f := fun t => -height γ θ s t)
        hl (fun t ht => by rw [sin_neg]; exact (df s t ht).neg)
        (by rw [pf]) (fun a ha b hb h => by have := m ha hb h; linarith)
        (by rcases turn with u|u <;> linarith [pi_pos]) hs (by simp [z]) (by simp)
      simpa [or_comm] using h
  · intro support
    have nf (s) (_ : s ∈ Icc 0 L) (flat : ∀ t ∈ Icc 0 L, height γ θ s t = 0) : False := by
      have pv : sin (θ 0 - θ s) = sin (θ L - θ s) := by
        rcases turn with e|e
        · rw [show θ L - θ s = θ 0 - θ s + 2*π by linarith,sin_add_two_pi]
        · rw [show θ 0 - θ s = θ L - θ s + 2*π by linarith,sin_add_two_pi]
      have zero (t) (ht : t ∈ Icc 0 L) := atTopPoint hl (df s) (pf s) pv ht
        (by intro x hx; exact (flat x hx).le.trans (flat t ht).ge)
      have b := RotationIndex.trap (f := fun t => θ t - θ 0) hl (ct.sub continuousOn_const)
        (sub_self _) (fun t ht => by
          rw [show θ t - θ 0 = (θ t - θ s) - (θ 0 - θ s) by ring,sin_sub,zero t ht,zero 0 l]
          simp)
      rcases turn with e|e <;> linarith [b.1,b.2,pi_pos]
    have dv (s t) (ht : t ∈ Icc 0 L) := ((dt t ht).sub_const (θ s)).sin
    have cw (s) : ContinuousOn (fun t => cos (θ t - θ s) * κ t) (Icc 0 L) :=
      (continuous_cos.comp_continuousOn (ct.sub continuousOn_const)).mul ck
    rcases uniformSide cg ct support nf with pos|neg
    · left
      have h (s) (hs : s ∈ Ioo 0 L) : 0 ≤ κ s := by
        have q := quadratic hs (df s) (dv s) (cw s) (by simp)
          (by intro x hx; rw [z]; exact pos s (Ioo_subset_Icc_self hs) x hx)
        simpa using q
      have e := le_on_closure h continuousOn_const (by rw [closure_Ioo hl.ne]; exact ck)
      rwa [closure_Ioo hl.ne] at e
    · right
      have h (s) (hs : s ∈ Ioo 0 L) : κ s ≤ 0 := by
        have q := quadratic (f := fun t => -height γ θ s t) (v := fun t => -sin (θ t - θ s))
          (w := fun t => -(cos (θ t - θ s) * κ t)) hs
          (fun t ht => (df s t ht).neg) (fun t ht => (dv s t ht).neg) (cw s).neg (by simp)
          (by intro x hx; exact neg_le_neg ((neg s (Ioo_subset_Icc_self hs) x hx).trans (z s).ge))
        simpa using q
      have e := le_on_closure h (by rw [closure_Ioo hl.ne]; exact ck) continuousOn_const
      rwa [closure_Ioo hl.ne] at e

end Arche.Lessons.Curves.Convex
