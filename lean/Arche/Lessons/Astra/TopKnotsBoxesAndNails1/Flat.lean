import Mathlib

noncomputable section
open Set Topology Filter
open scoped unitInterval
namespace Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Flat

abbrev Space := ℂ × ℝ
def circle (a : ℂ) (R : ℝ) := {x | ‖x-a‖ = R}
lemma closed (a : ℂ) (R : ℝ) : IsClosed (circle a R) :=
  isClosed_eq (by fun_prop : Continuous fun x => ‖x-a‖) continuous_const

def ringAt (a : ℂ) (R : ℝ) (f : ℂ → ℝ) : Set Space :=
  {x | x.1 ∈ circle a R ∧ x.2 = f x.1}

lemma extend {S : Set ℂ} (hs : IsClosed S) {f : ℂ → ℝ} (hf : ContinuousOn f S)
    {t : Set ℝ} [OrdConnected t] (ht : ∀ x ∈ S, f x ∈ t) (hne : t.Nonempty) :
    ∃ g : ℂ → ℝ, Continuous g ∧ (∀ x, g x ∈ t) ∧ EqOn g f S := by
  let F : C(S,ℝ) := ⟨_,hf.domRestrict⟩
  obtain ⟨g,hg,e⟩ := F.exists_restrict_eq_forall_mem_of_closed
    (t := t) (fun x => ht x x.2) hne hs
  exact ⟨g,g.continuous,hg,fun x hx => DFunLike.congr_fun e (⟨x,hx⟩ : S)⟩

structure Levels (A B : Set ℂ) (f g : ℂ → ℝ) where
  lo : ℂ → ℝ
  gap : ℂ → ℝ
  cl : Continuous lo
  cg : Continuous gap
  pos : ∀ x, 0 < gap x
  topEq : ∀ x ∈ A, f x = lo x + gap x
  botEq : ∀ x ∈ B, g x = lo x

variable {A B : Set ℂ} {f g : ℂ → ℝ}

lemma levels (ha : IsClosed A) (hb : IsClosed B) (hf : ContinuousOn f A)
    (hg : ContinuousOn g B) (h : ∀ x ∈ A, x ∈ B → g x < f x) :
    Nonempty (Levels A B f g) := by
  classical
  obtain ⟨d,cd,dp,hd⟩ := extend (ha.inter hb)
    ((hf.mono inter_subset_left).sub (hg.mono inter_subset_right))
    (t := Ioi 0) (fun x hx => sub_pos.mpr (h x hx.1 hx.2)) ⟨1,show (0:ℝ) < 1 by norm_num⟩
  let l := fun x => if x ∈ B then g x else f x - d x
  have e : EqOn l (fun x => f x - d x) A := by
    intro x hx
    unfold l
    split
    · next hy =>
        have he : d x = f x - g x := hd ⟨hx,hy⟩
        dsimp only; rw [he]; ring
    · rfl
  have j : EqOn l g B := fun x hx => by simp [l,hx]
  have hl : ContinuousOn l (A ∪ B) :=
    ((hf.sub cd.continuousOn).congr e).union_of_isClosed (hg.congr j) ha hb
  obtain ⟨u,cu,_,hu⟩ := extend (ha.union hb) hl (t := univ)
    (fun _ _ => trivial) univ_nonempty
  refine ⟨u,d,cu,cd,dp,fun x hx => ?_,fun x hx => ?_⟩
  · rw [hu (Or.inl hx), e hx, sub_add_cancel]
  · exact ((hu (Or.inr hx)).trans (j hx)).symm


variable (l : Levels A B f g)
def den (t : I) (p : ℂ) := 1 - (t:ℝ) + (t:ℝ) * l.gap p / 2
def mid (t : I) (p : ℂ) := (t:ℝ) * (l.lo p + l.gap p / 2)
lemma den_pos (t : I) (p : ℂ) : 0 < den l t p := by
  unfold den
  rcases t.2.1.eq_or_lt with h|h
  · rw [← h]; norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.2.2)
      (div_pos (mul_pos h (l.pos p)) (by norm_num))

lemma den_cont : Continuous (fun y : I × ℂ => den l y.1 y.2) := by
  have := l.cg
  unfold den
  fun_prop
lemma mid_cont : Continuous (fun y : I × ℂ => mid l y.1 y.2) := by
  have hg := l.cg
  have hl := l.cl
  unfold mid
  fun_prop

def motion (t : I) : Space ≃ₜ Space where
  toFun x := (x.1,(x.2 - mid l t x.1) / den l t x.1)
  invFun x := (x.1,x.2 * den l t x.1 + mid l t x.1)
  left_inv x := by simp [div_mul_cancel₀ _ (den_pos l t x.1).ne']
  right_inv x := by simp [mul_div_cancel_right₀ _ (den_pos l t x.1).ne']
  continuous_toFun := continuous_fst.prodMk ((continuous_snd.sub
    ((mid_cont l).comp (continuous_const.prodMk continuous_fst))).div
    ((den_cont l).comp (continuous_const.prodMk continuous_fst)) (fun x => (den_pos l t x.1).ne'))
  continuous_invFun := continuous_fst.prodMk ((continuous_snd.mul
    ((den_cont l).comp (continuous_const.prodMk continuous_fst))).add
    ((mid_cont l).comp (continuous_const.prodMk continuous_fst)))

def Motion (m : I → Space ≃ₜ Space) : Prop :=
  (∀ x, m 0 x = x) ∧ Continuous (fun q : I × Space => m q.1 q.2)

lemma moves : Motion (motion l) := by
  refine ⟨fun x => by simp [motion,mid,den], ?_⟩
  have cp : Continuous (fun y : I × Space => (y.1,y.2.1)) := by fun_prop
  exact (continuous_fst.comp continuous_snd).prodMk
    (((continuous_snd.comp continuous_snd).sub ((mid_cont l).comp cp)).div
      ((den_cont l).comp cp) (fun y => (den_pos l y.1 y.2.1).ne'))


lemma top (x : Space) (hx : x.1 ∈ A) :
    ((motion l 1 x).2 = 1 ↔ x.2 = f x.1) ∧
    (1 < (motion l 1 x).2 ↔ f x.1 < x.2) := by
  change ((x.2 - mid l 1 x.1) / den l 1 x.1 = _ ↔ _) ∧ (1 < (x.2 - mid l 1 x.1) / den l 1 x.1 ↔ _)
  rw [div_eq_iff (den_pos l 1 x.1).ne',lt_div_iff₀ (den_pos l 1 x.1)]
  simp [den,mid,l.topEq _ hx]
  constructor <;> constructor <;> intro <;> linarith

lemma bot (x : Space) (hx : x.1 ∈ B) :
    ((motion l 1 x).2 = -1 ↔ x.2 = g x.1) ∧
    ((motion l 1 x).2 < -1 ↔ x.2 < g x.1) := by
  change ((x.2 - mid l 1 x.1) / den l 1 x.1 = _ ↔ _) ∧ ((x.2 - mid l 1 x.1) / den l 1 x.1 < -1 ↔ _)
  rw [div_eq_iff (den_pos l 1 x.1).ne',div_lt_iff₀ (den_pos l 1 x.1)]
  simp [den,mid,l.botEq _ hx]
  constructor <;> constructor <;> intro <;> linarith
end Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Flat

