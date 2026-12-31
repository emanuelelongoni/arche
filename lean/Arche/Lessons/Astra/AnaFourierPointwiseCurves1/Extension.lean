import Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Shared

/-! # Removing one jump and filling the gap linearly -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Extension

open Set Filter Topology _root_.MeasureTheory
open scoped Real
open Arche.Lessons.FourierPointwise Arche.Lessons.FourierPointwise.Shared Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Shared

variable {f g : Fn} {a b d L : ℝ}

lemma glue (ab : a ≤ b) (bd : b ≤ d) (p : Lip f (Icc a b) L)
    (q : Lip f (Icc b d) L) : Lip f (Icc a d) L := by
  have ord (x y : ℝ) (hx : a ≤ x) (h : x ≤ y) (hy : y ≤ d) :
      ‖f x - f y‖ ≤ L * |x-y| := by
    rcases le_total y b with l|l
    · exact p x ⟨hx,h.trans l⟩ y ⟨hx.trans h,l⟩
    rcases le_total b x with r|r
    · exact q x ⟨r,h.trans hy⟩ y ⟨l,hy⟩
    have e : |x-y| = |x-b| + |b-y| := by
      rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr r),
        abs_of_nonpos (sub_nonpos.mpr l)]
      ring
    rw [e,mul_add]
    exact (norm_sub_le_norm_sub_add_norm_sub (f x) (f b) (f y)).trans
      (add_le_add (p x ⟨hx,r⟩ b ⟨ab,le_rfl⟩) (q b ⟨le_rfl,bd⟩ y ⟨l,hy⟩))
  intro x hx y hy
  rcases le_total x y with h|h
  · exact ord x y hx.1 h hy.2
  rw [norm_sub_rev,abs_sub_comm]
  exact ord y x hy.1 h hx.2

def splice (f g : Fn) (b x : ℝ) : ℂ := if x ≤ b then f x else g x

lemma left {x : ℝ} (h : x ≤ b) : splice f g b x = f x := by simp [splice,h]

lemma right {x : ℝ} (e : f b = g b) (h : b ≤ x) : splice f g b x = g x := by
  rcases h.eq_or_lt with rfl|u
  · simp [splice,e]
  simp [splice,u.not_ge]

lemma combine (ab : a ≤ b) (bd : b ≤ d) (p : Lip f (Icc a b) L)
    (q : Lip g (Icc b d) L) (e : f b = g b) :
    Lip (splice f g b) (Icc a d) L :=
  glue ab bd (p.change (fun _ hx ↦ (left hx.2).symm)) (q.change (fun _ hx ↦ (right e hx.1).symm))

lemma affine {p z : ℂ} {s : Set ℝ} (h : Lip f s L) :
    Lip (fun x ↦ f x + z * ((x:ℂ)+p)) s (L+‖z‖) := by
  intro x hx y hy
  rw [show f x + z * ((x:ℂ)+p) - (f y + z * ((y:ℂ)+p)) =
    (f x-f y)+z*↑(x-y) by push_cast; ring,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h x hx y hy)
    (by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]))


def wrap (a : ℝ) (f : Fn) (x : ℝ) := f (a + Int.fract (x-a))

lemma periodic (a : ℝ) (f : Fn) : Function.Periodic (wrap a f) 1 := fun x ↦ by
  rw [wrap,wrap,show x+1-a = x-a+1 by ring,Int.fract_add_one]

lemma wrapped (a : ℝ) (f : Fn) : EqOn (wrap a f) f (Ico a (a+1)) := by
  intro x hx
  rw [wrap,Int.fract_eq_self.mpr ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩,add_sub_cancel]

lemma wrap_lip (p : Lip f (Icc a (a+1)) L) (q : 0 ≤ L) (e : f (a+1) = f a) :
    Lip (wrap a f) univ L := by
  have inside (x : ℝ) : a + Int.fract (x-a) ∈ Icc a (a+1) :=
    ⟨le_add_of_nonneg_right (Int.fract_nonneg _), add_le_add_right (Int.fract_lt_one _).le _⟩
  have ord (x y : ℝ) (u : x ≤ y) : ‖wrap a f x - wrap a f y‖ ≤ L * |x-y| := by
    unfold wrap
    rcases (Int.floor_mono (show x-a ≤ y-a by linarith)).eq_or_lt with h|h
    · have eq : a + Int.fract (x-a) - (a + Int.fract (y-a)) = x - y := by
        unfold Int.fract
        rw [h]
        ring
      exact (p _ (inside x) _ (inside y)).trans (by rw [eq])
    have m : (⌊x-a⌋:ℝ) + 1 ≤ ⌊y-a⌋ := by exact_mod_cast h
    have r := p _ (inside x) (a+1) ⟨le_add_of_nonneg_right zero_le_one,le_rfl⟩
    have s := p a ⟨le_rfl,le_add_of_nonneg_right zero_le_one⟩ _ (inside y)
    rw [e] at r
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f a) _).trans ((add_le_add r s).trans ?_)
    rw [← mul_add, abs_of_nonpos (sub_nonpos.mpr (inside x).2),
      abs_of_nonpos (sub_nonpos.mpr (inside y).1),abs_of_nonpos (sub_nonpos.mpr u)]
    apply mul_le_mul_of_nonneg_left _ q
    unfold Int.fract
    linarith
  intro x _ y _
  rcases le_total x y with h|h
  · exact ord x y h
  rw [norm_sub_rev, abs_sub_comm]
  exact ord y x h

/-- Fill the nonempty complement in a period by the straight line joining the endpoint values. -/
lemma bridge (ab : a < b) (ba : b < a+1) (p : Lip f (Icc a b) L) (q : 0 ≤ L) :
    ∃ h M, Function.Periodic h 1 ∧ 0 < M ∧ Lip h univ M ∧ EqOn h f (Icc a b) := by
  let z := (f a - f b) / ↑(a+1-b)
  let t : Fn := fun x ↦ f b + z * ((x:ℂ) + -(b:ℂ))
  have start : f b = t b := by simp [t]
  have finish : t (a+1) = f a := by
    have u : (↑(a+1-b):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr ba).ne'
    rw [show t (a+1) = f b + z * ↑(a+1-b) by simp [t,sub_eq_add_neg],show z = _ from rfl,
      div_mul_cancel₀ _ u,add_sub_cancel]
  have c : Lip (fun _ ↦ f b) (Icc b (a+1)) 0 := by intro x _ y _; simp
  have l : Lip t (Icc b (a+1)) ‖z‖ := by
    simpa only [zero_add] using affine (p := -(b:ℂ)) (z := z) c
  let M := max (L+1) ‖z‖
  have pos : 0 < M := lt_max_of_lt_left (by linarith)
  have both : Lip (splice f t b) (Icc a (a+1)) M :=
    combine ab.le ba.le (p.bigger ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)))
      (l.bigger (le_max_right _ _)) start
  have same : splice f t b (a+1) = splice f t b a := by
    rw [right start ba.le,finish,left ab.le]
  refine ⟨_,M,periodic a _,pos,wrap_lip both pos.le same,fun x hx ↦ ?_⟩
  rw [wrapped a _ (show x ∈ Ico a (a+1) from ⟨hx.1,hx.2.trans_lt ba⟩),left hx.2]


/-- Step 1. The extension avoids all endpoint values of f. -/
theorem remove_jump {δ c : ℝ} (p : 0 < δ) (q : δ < 1/2) (u : 0 ≤ L)
    (h : Sides f c δ L) :
    ∃ (l r : ℂ) (g : Fn) (M : ℝ), Tendsto f (𝓝[<] c) (𝓝 l) ∧
      Tendsto f (𝓝[>] c) (𝓝 r) ∧ Function.Periodic g 1 ∧ 0 < M ∧ Lip g univ M ∧
      g c = middle l r ∧ ∀ x, 0 < |x-c| → |x-c| < δ → g x = f x - (r-l)*saw c x := by
  have a : c-δ < c := by linarith
  have b : c < c+δ := by linarith
  obtain ⟨l,hl,el,_,tl⟩ := closedPiece a u h.1
  obtain ⟨r,hr,er,tr,_⟩ := closedPiece b u h.2
  let J := r c - l c
  let U : Fn := fun x ↦ l x + J*((x:ℂ)+(1/2-c))
  let V : Fn := fun x ↦ r x + J*((x:ℂ)+(-1/2-c))
  have eq : U c = V c := by unfold U V J; ring
  have lip : Lip (splice U V c) (Icc (c-δ) (c+δ)) (L+‖J‖) :=
    combine a.le b.le (affine hl) (affine hr) eq
  obtain ⟨g,M,per,pos,lg,s⟩ := bridge (a.trans b) (by linarith) lip (by positivity)
  refine ⟨l c,r c,g,M,tl,tr,per,pos,lg,?_,?_⟩
  · rw [s (show c ∈ Icc (c-δ) (c+δ) from ⟨a.le,b.le⟩),left le_rfl]
    unfold U J middle
    ring
  intro x hx xd
  obtain ⟨v,w⟩ := abs_lt.mp xd
  rw [s (show x ∈ Icc (c-δ) (c+δ) from ⟨by linarith,by linarith⟩)]
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hx)) with y|y
  · have ix : x ∈ Ioo (c-δ) c := ⟨by linarith,y⟩
    rw [left y.le, el ix,saw,← Gibbs.w_per (x-c),Gibbs.w_in (by linarith) (by linarith)]
    unfold U J
    push_cast
    ring
  have ix : x ∈ Ioo c (c+δ) := ⟨y,by linarith⟩
  rw [right eq y.le,er ix,saw,Gibbs.w_in (by linarith) (by linarith)]
  unfold V J
  push_cast
  ring

end Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Extension
