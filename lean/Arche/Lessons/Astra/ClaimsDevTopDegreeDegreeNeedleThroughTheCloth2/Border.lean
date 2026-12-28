import Arche.Lessons.Degree.Degree

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth2.Border
open Set Metric Arche.Lessons.Degree.Degree
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def count (f : E → E) (p : E) := {x ∈ closedBall (0:E) 1 | f x = p}.ncard

def Regular (f : E → E) (p : E) : Prop :=
  ∀ x ∈ closedBall (0:E) 1, f x = p → (fderiv ℝ f x).det ≠ 0

def Agree (f g : E → E) (p : E) : Prop :=
  ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ EqOn f g (sphere 0 1) ∧
  (∀ x ∈ sphere (0:E) 1, f x ≠ p) ∧ Regular f p ∧ Regular g p

private lemma signs {α : Type*} (s : Finset α) (d : α → ℝ) (hd : ∀ x ∈ s, d x ≠ 0) :
    (∑ x ∈ s, (SignType.sign (d x) : ℤ)) % 2 = (s.card : ℤ) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have prev := ih fun y hy => hd y (Finset.mem_insert_of_mem hy)
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    rcases lt_or_gt_of_ne (hd x (Finset.mem_insert_self _ _)) with h | h
    · simp only [sign_neg h, SignType.coe_neg, SignType.coe_one]
      omega
    · simp only [sign_pos h, SignType.coe_one]
      omega

private lemma parity [MeasurableSpace E] [BorelSpace E] {f : E → E} {p : E}
    (hf : ContDiff ℝ ∞ f) (av : ∀ x ∈ sphere (0:E) 1, f x ≠ p) (reg : Regular f p) :
    deg f (ball 0 1) p % 2 = (count f p : ℤ) % 2 := by
  have good : Good f (ball 0 1) p :=
    ⟨isOpen_ball,isBounded_ball,hf.continuous.continuousOn,
      fun x hx => av x (frontier_ball_subset_sphere hx)⟩
  obtain ⟨fin,h⟩ := regular hf good fun x hx => reg x (ball_subset_closedBall hx)
  have eq : {x ∈ closedBall (0:E) 1 | f x = p} = {x ∈ ball (0:E) 1 | f x = p} := by
    ext x
    exact ⟨fun hx => ⟨lt_of_le_of_ne (mem_closedBall.mp hx.1)
      (fun e => av x (mem_sphere.mpr e) hx.2),hx.2⟩,fun hx => ⟨ball_subset_closedBall hx.1,hx.2⟩⟩
  rw [h, finsum_mem_eq_finite_toFinset_sum _ fin, count, eq, ncard_eq_toFinset_card _ fin]
  apply signs _ (fun x => (fderiv ℝ f x).det)
  intro x hx
  have h := fin.mem_toFinset.mp hx
  exact reg x (ball_subset_closedBall h.1) h.2

private lemma fold :
    ∃ f g : ℝ → ℝ, ∃ p, Agree f g p ∧ count f p ≠ count g p ∧
      f '' closedBall 0 1 ≠ g '' closedBall 0 1 := by
  let f : ℝ → ℝ := fun x => x ^ 2
  let g : ℝ → ℝ := fun _ => 1
  have border (x : ℝ) (hx : x ∈ sphere (0:ℝ) 1) : f x = 1 := by
    rw [mem_sphere, dist_zero_right, Real.norm_eq_abs] at hx
    exact (sq_abs x).symm.trans (by rw [hx,one_pow])
  refine ⟨f,g,1/4,⟨contDiff_id.pow 2,contDiff_const,fun x hx => border x hx,
    fun x hx => by rw [border x hx]; norm_num,?_,?_⟩,?_,?_⟩
  · intro x _ hx
    have d : HasDerivAt f (2 * x) x := by simpa [f] using (hasDerivAt_id' x).fun_pow 2
    rw [d.hasFDerivAt.fderiv,ContinuousLinearMap.det_toSpanSingleton]
    change x^2 = 1/4 at hx
    intro e
    nlinarith
  · intro x _ hx
    norm_num [g] at hx
  · have a : {x ∈ closedBall (0:ℝ) 1 | f x = 1/4} = {1/2,-1/2} := by
      ext x
      simp only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff,f]
      constructor
      · intro hx
        have e : (x-1/2)*(x- -1/2) = 0 := by nlinarith [hx.2]
        exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp
      · rintro (rfl|rfl) <;> norm_num [mem_closedBall, Real.dist_eq]
    have b : {x ∈ closedBall (0:ℝ) 1 | g x = 1/4} = ∅ := by ext; norm_num [g]
    rw [count,count,a,b,ncard_pair (by norm_num),ncard_empty]
    decide
  · intro eq
    have h : (0:ℝ) ∈ f '' closedBall 0 1 := ⟨0,mem_closedBall_self zero_le_one,by simp [f]⟩
    rw [eq] at h
    obtain ⟨_,_,e⟩ := h
    norm_num [g] at e

theorem certificate [MeasurableSpace E] [BorelSpace E] :
    (∀ (f g : E → E) (p : E), Agree f g p →
      deg f (ball 0 1) p = deg g (ball 0 1) p ∧ count f p % 2 = count g p % 2) ∧
    ∃ f g : ℝ → ℝ, ∃ p, Agree f g p ∧ count f p ≠ count g p ∧
      f '' closedBall 0 1 ≠ g '' closedBall 0 1 := by
  refine ⟨?_,fold⟩
  rintro f g p ⟨hf,hg,e,av,rf,rg⟩
  have good : Good f (ball 0 1) p :=
    ⟨isOpen_ball,isBounded_ball,hf.continuous.continuousOn,
      fun x hx => av x (frontier_ball_subset_sphere hx)⟩
  have h := boundary good hg.continuous.continuousOn (e.mono frontier_ball_subset_sphere)
  have a := parity hf av rf
  have b := parity hg (fun x hx => by rw [← e hx]; exact av x hx) rg
  exact ⟨h,by omega⟩

end Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth2.Border
