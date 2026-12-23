import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic
import Arche.Lessons.Degree.BorsukUlam

noncomputable section
namespace Arche.Lessons.Degree.Essential
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every continuation of the field `h` from the sphere to the closed ball has a zero. -/
def IsEssential (c : E) (r : ℝ) (h : E → E) :=
  ∀ F : E → E, ContinuousOn F (closedBall c r) → EqOn F h (sphere c r) →
    ∃ x ∈ closedBall c r, F x = 0

omit [NormedSpace ℝ E] in
lemma glue {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsClosed s)
    {d : X → ℝ} (hd : Continuous d) {a : ℝ} {f g : X → E}
    (hf : ContinuousOn f (s ∩ {x | d x ≤ a}))
    (hg : ContinuousOn g (s ∩ {x | a ≤ d x}))
    (eq : ∀ x ∈ s, d x = a → f x = g x) :
    ContinuousOn (fun x => if d x ≤ a then f x else g x) s := by
  have h := hf.congr (g := fun x => if d x ≤ a then f x else g x)
    (fun x hx => ite_eq_left hx.2)
  have k := hg.congr (g := fun x => if d x ≤ a then f x else g x) (by
    intro x hx
    dsimp
    split
    · exact eq x hx.1 (le_antisymm ‹_› hx.2)
    · rfl)
  apply (h.union_of_isClosed k (hs.inter (isClosed_le hd continuous_const))
    (hs.inter (isClosed_le continuous_const hd))).mono
  intro x hx
  exact (le_total (d x) a).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)

/-- top.degree.essential.proof (a), doubling inside and running H backwards outside. -/
theorem homotopy {c : E} {r : ℝ} (hr : 0 < r) (H : ℝ × E → E)
    (hc : ContinuousOn H (Icc 0 1 ×ˢ sphere c r))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ sphere c r, H (t,x) ≠ 0)
    (h : IsEssential c r (fun x => H (0,x))) :
    IsEssential c r (fun x => H (1,x)) := by
  intro F hF he
  let d := fun x => ‖x - c‖
  let u := fun x => (2:ℝ) • (x-c) + c
  let v := fun x => (2 - 2*d x/r, (r/d x) • (x-c) + c)
  have hu (x) : dist (u x) c = 2*d x := by
    simp [u,dist_eq_norm,norm_smul,d]
  have hv (x) (hx : x ∈ closedBall c r) (hl : r/2 ≤ d x) :
      v x ∈ Icc (0:ℝ) 1 ×ˢ sphere c r := by
    rw [mem_closedBall,dist_eq_norm] at hx
    change d x ≤ r at hx
    have hp : 0 < d x := by linarith
    refine ⟨⟨sub_nonneg.mpr ((div_le_iff₀ hr).2 (by linarith)), ?_⟩, ?_⟩
    · change 2 - 2*d x/r ≤ 1
      linarith [(le_div_iff₀ hr).2 (show 1*r ≤ 2*d x by linarith)]
    · simp only [v,mem_sphere,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (div_pos hr hp)]
      exact div_mul_cancel₀ _ hp.ne'
  have cont : ContinuousOn (fun x => if d x ≤ r/2 then F (u x) else H (v x))
      (closedBall c r) := by
    apply glue isClosed_closedBall (show Continuous d by unfold d; fun_prop)
    · apply hF.comp (show Continuous u by unfold u; fun_prop).continuousOn
      intro x hx
      rw [mem_closedBall,hu]
      linarith [show d x ≤ r/2 from hx.2]
    · refine hc.comp (f := v) ?_ (fun x hx => hv x hx.1 hx.2)
      have hd : Continuous d := by unfold d; fun_prop
      have nz : ∀ x ∈ closedBall c r ∩ {x | r/2 ≤ d x}, d x ≠ 0 := by
        intro x hx
        linarith [show r/2 ≤ d x from hx.2]
      exact ((continuousOn_const.sub ((continuousOn_const.mul hd.continuousOn).div_const r)).prodMk
        (((continuousOn_const.div hd.continuousOn nz).smul
          (continuousOn_id.sub continuousOn_const)).add continuousOn_const))
    · intro x _ hx
      rw [he (show u x ∈ sphere c r by rw [mem_sphere,hu,hx]; ring)]
      simp only [v,hx,u,show r/(r/2) = 2 by field_simp,show 2-2*(r/2)/r = 1 by field_simp; ring]
  obtain ⟨x,hx,hz⟩ := h _ cont (by
    intro x hx
    have eq : d x = r := by simpa [d,dist_eq_norm] using mem_sphere.mp hx
    simp [v,eq,show ¬r ≤ r/2 by linarith,hr.ne',mul_div_cancel_right₀ _ hr.ne'])
  split at hz
  · exact ⟨u x,by rw [mem_closedBall,hu]; linarith,hz⟩
  · have m := hv x hx (by linarith)
    exact (hn _ m.1 _ m.2 hz).elim

/-- top.degree.essential.proof (b), gluing opposite hemispheres. -/
theorem odd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} (hr : 0 < r) {h : E → E}
    (ho : ∀ x ∈ sphere (0:E) r, h (-x) = -h x) : IsEssential 0 r h := by
  intro F hf he
  let S : Set (E × ℝ) := {p | ‖p.1‖^2 + p.2^2 = r^2}
  have bound (p : E × ℝ) (hp : p ∈ S) : ‖p.1‖ ≤ r := by
    change ‖p.1‖^2 + p.2^2 = r^2 at hp
    nlinarith [sq_nonneg p.2]
  have seam (p : E × ℝ) (hp : p ∈ S) (hz : p.2 = 0) : -F (-p.1) = F p.1 := by
    change ‖p.1‖^2 + p.2^2 = r^2 at hp
    rw [hz] at hp
    have m : p.1 ∈ sphere (0:E) r := by
      rw [mem_sphere,dist_zero_right]; nlinarith [norm_nonneg p.1]
    rw [he (show -p.1 ∈ sphere (0:E) r by simpa using m),he m,ho _ m,neg_neg]
  let G := fun p : E × ℝ => if p.2 ≤ 0 then -F (-p.1) else F p.1
  have cg : ContinuousOn G S := by
    apply glue (isClosed_eq (by fun_prop) continuous_const) continuous_snd _ _ seam
    · exact (hf.comp continuous_fst.neg.continuousOn
        (fun p hp => by simpa using bound p hp.1)).neg
    · exact hf.comp continuous_fst.continuousOn (fun p hp => by simpa using bound p hp.1)
  obtain ⟨p,hp,e⟩ := BorsukUlam.borsuk_ulam hr G cg
  have a : -p.1 ∈ closedBall (0:E) r := by simpa using bound p hp
  have b : p.1 ∈ closedBall (0:E) r := by simpa using bound p hp
  simp only [G,Prod.fst_neg,Prod.snd_neg,neg_neg] at e
  have zero {w : E} (e : -w = w) : w = 0 := by
    have z : (2:ℝ) • w = 0 := by rw [two_smul]; nth_rw 1 [← e]; simp
    exact (smul_eq_zero.mp z).resolve_left (by norm_num)
  rcases lt_trichotomy p.2 0 with l|l|l
  · rw [ite_eq_left l.le,ite_eq_right (by linarith)] at e
    exact ⟨_,a,zero e⟩
  · rw [ite_eq_left l.le,ite_eq_left (by linarith),seam p hp l] at e
    exact ⟨_,b,zero e.symm⟩
  · rw [ite_eq_right l.not_ge,ite_eq_left (by linarith)] at e
    exact ⟨_,b,zero e.symm⟩

/-- top.degree.essential.proof. Both parts, for a field without zeros on the sphere with the
centre `c` and the radius `r`. -/
theorem essential (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) :
    (∀ (c : E) (H : ℝ × E → E), ContinuousOn H (Icc 0 1 ×ˢ sphere c r) →
      (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ sphere c r, H (t,x) ≠ 0) →
      IsEssential c r (fun x => H (0,x)) → IsEssential c r (fun x => H (1,x))) ∧
    ∀ h : E → E, ContinuousOn h (sphere 0 r) → (∀ x ∈ sphere (0:E) r, h x ≠ 0) →
      (∀ x ∈ sphere (0:E) r, h (-x) = -h x) → IsEssential 0 r h :=
  ⟨fun _ H hc hn h => homotopy hr H hc hn h, fun _ _ _ ho => odd hr ho⟩

end Arche.Lessons.Degree.Essential
