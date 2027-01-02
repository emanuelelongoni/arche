import Arche.Lessons.Contractions.Volterra
open Filter Topology
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Forward
open Set MeasureTheory Arche.Lessons.Contractions.Volterra
noncomputable section

def prim (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t
lemma pd {f : ℝ → ℝ} (h : Continuous f) (x : ℝ) :
    HasDerivAt (prim f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt
lemma pc {f : ℝ → ℝ} (h : Continuous f) : Continuous (prim f) :=
  continuous_iff_continuousAt.mpr fun x => (pd h x).continuousAt

lemma forward {r q f : ℝ → ℝ} (hr : Continuous r) (hq : Continuous q) (hf : Continuous f)
    {d : ℝ} (hd : 0 < d) (A B : ℝ) :
    ∃ u v : ℝ → ℝ, u 0 = A ∧ v 0 = B ∧ ∀ x ∈ Icc 0 d,
      HasDerivAt u (r x * v x) x ∧ HasDerivAt v (q x * u x - f x) x := by
  let F := fun x => r x * (B - prim f x)
  have cf : Continuous F := hr.mul (continuous_const.sub (pc hf))
  let g : C(Icc 0 d,ℝ) := ⟨fun x => A + prim F x,continuous_const.add ((pc cf).comp continuous_subtypeVal)⟩
  let K := fun p : ℝ × ℝ => (prim r p.1 - prim r p.2) * q p.2
  have ck : Continuous K := ((pc hr |>.comp continuous_fst).sub
    ((pc hr).comp continuous_snd)).mul (hq.comp continuous_snd)
  obtain ⟨w,hw,_⟩ := volterra hd g ck.continuousOn
  let h := fun t => q t * w (projIcc 0 d hd.le t)
  have ch : Continuous h := hq.mul (w.continuous.comp continuous_projIcc)
  let j := fun t => prim r t * h t
  have cj : Continuous j := (pc hr).mul ch
  let u := fun x => A + prim F x + (prim r x * prim h x - prim j x)
  let v := fun x => B - prim f x + prim h x
  have same (x) (hx : x ∈ Icc 0 d) : u x = w (projIcc 0 d hd.le x) := by
    have e := hw ⟨x,hx⟩
    rw [show projIcc 0 d hd.le x = ⟨x,hx⟩ from projIcc_of_mem _ hx,e]
    change A + prim F x + _ = A + prim F x + _
    congr 1
    calc
      _ = ∫ s in (0:ℝ)..x, prim r x * h s - j s := by
        rw [intervalIntegral.integral_sub (f := fun s => prim r x * h s) ((continuous_const.mul ch).intervalIntegrable _ _)
          (cj.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
        rfl
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro t _
        simp only [j,h,K]
        ring
  refine ⟨u,v,by simp [u,prim],by simp [v,prim],?_⟩
  intro x hx
  constructor
  · convert ((pd cf x).const_add A).add (((pd hr x).mul (pd ch x)).sub (pd cj x)) using 1
    dsimp [F,v,j]
    ring
  · rw [same x hx]
    convert ((pd hf x).const_sub B).add (pd ch x) using 1
    dsimp [h]
    ring

def join (c : ℝ) (l r : ℝ → ℝ) (x : ℝ) := if x ≤ c then l x else r x

lemma glue {l r : ℝ → ℝ} {c x v : ℝ} (e : l c = r c)
    (dl : x ≤ c → HasDerivAt l v x) (dr : c ≤ x → HasDerivAt r v x) :
    HasDerivAt (join c l r) v x := by
  rcases lt_trichotomy x c with h|rfl|h
  · exact (dl h.le).congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds h] with t ht; exact ite_eq_left (le_of_lt ht))
  · rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a := x)]
    apply HasDerivWithinAt.union
    · apply (dl le_rfl).hasDerivWithinAt.congr
      · intro t ht; simp [join,show t ≤ x from ht]
      · simp [join]
    · apply (dr le_rfl).hasDerivWithinAt.congr
      · intro t ht
        rcases (show x ≤ t from ht).eq_or_lt with rfl|hh
        · simp [join,e]
        · simp [join,hh.not_ge]
      · simp [join,e]
  · exact (dr h.le).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds h] with t ht; exact ite_eq_right (not_le.mpr ht))

lemma both {a b c : ℝ} (ab : a < b) (hc : c ∈ Icc a b)
    {r q f : ℝ → ℝ} (hr : ContinuousOn r (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (A B : ℝ) :
    ∃ u v : ℝ → ℝ, u c = A ∧ v c = B ∧ ∀ x ∈ Icc a b,
      HasDerivAt u (r x * v x) x ∧ HasDerivAt v (q x * u x - f x) x := by
  let t := fun x => (projIcc a b ab.le x).val
  have ct : Continuous t := continuous_subtypeVal.comp continuous_projIcc
  have mt : ∀ x, t x ∈ Icc a b := fun x => (projIcc a b ab.le x).property
  have side (s : ℝ) (hs : s*s = 1) :
      ∃ u v : ℝ → ℝ, u c = A ∧ v c = B ∧ ∀ x ∈ Icc a b, s*(x-c) ∈ Icc 0 (b-a) →
        HasDerivAt u (r x * v x) x ∧ HasDerivAt v (q x * u x - f x) x := by
    let g := fun z => c + s*z
    have cg : Continuous g := by unfold g; fun_prop
    have cn (j : ℝ → ℝ) (hj : ContinuousOn j (Icc a b)) :
        Continuous (fun z => s*j (t (g z))) :=
      continuous_const.mul ((hj.comp_continuous ct mt).comp cg)
    obtain ⟨u,v,hu,hv,h⟩ := forward (cn _ hr) (cn _ hq) (cn _ hf) (sub_pos.mpr ab) A B
    let j := fun x => s*(x-c)
    refine ⟨u ∘ j,v ∘ j,by simpa [j],by simpa [j],?_⟩
    intro x hx hx'
    have e : t (g (j x)) = x := by
      rw [show g (j x) = x by dsimp [g,j]; rw [← mul_assoc,hs];ring]
      exact congrArg Subtype.val (projIcc_of_mem ab.le hx)
    have dj : HasDerivAt j s x := by
      simpa [j] using ((hasDerivAt_id' x).sub_const c).const_mul s
    obtain ⟨d1,d2⟩ := h (j x) hx'
    rw [e] at d1 d2
    constructor
    · convert d1.comp x dj using 1
      dsimp; linear_combination -(r x * v (j x)) * hs
    · convert d2.comp x dj using 1
      dsimp; linear_combination -(q x * u (j x) - f x) * hs
  obtain ⟨l,k,hl,hk,dl⟩ := side (-1) (by norm_num)
  obtain ⟨u,v,hu,hv,du⟩ := side 1 (by norm_num)
  refine ⟨join c l u,join c k v,by simp [join,hl],by simp [join,hk],?_⟩
  intro x hx
  have h1 (h : x ≤ c) := dl x hx (by constructor <;> linarith [hx.1,hc.2])
  have h2 (h : c ≤ x) := du x hx (by constructor <;> linarith [hx.2,hc.1])
  have er (h : c ≤ x) : join c l u x = u x ∧ join c k v x = v x := by
    rcases h.eq_or_lt with rfl|hh
    · simp [join,hl,hu,hk,hv]
    · simp [join,hh.not_ge]
  constructor
  · apply glue (hl.trans hu.symm)
    · intro h; simpa [join,h] using (h1 h).1
    · intro h; rw [(er h).2]; exact (h2 h).1
  · apply glue (hk.trans hv.symm)
    · intro h; simpa [join,h] using (h1 h).2
    · intro h; rw [(er h).1]; exact (h2 h).2
end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.Forward
