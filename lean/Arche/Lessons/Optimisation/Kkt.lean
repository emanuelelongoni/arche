import Mathlib
import Arche.Lessons.Optimisation.Bounds
namespace Arche.Lessons.Optimisation.Kkt
open Arche.Lessons.Optimisation.Bounds
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → ℝ} {G : E → E} {L m : ℝ}

variable {r : ℕ} {g : Fin r → E → ℝ} {D : Fin r → E → E} {a : E}

def lag (f : E → ℝ) (g : Fin r → E → ℝ) (w : Fin r → ℝ) (x : E) :=
  f x + ∑ i, w i * g i x

lemma lagLines (h : COne f G) (d : ∀ i, COne (g i) (D i)) (w : Fin r → ℝ) :
    Lines (lag f g w) (fun x => G x + ∑ i, w i • D i x) := by
  intro x v
  simp only [inner_add_left, sum_inner, real_inner_smul_left]
  exact (linesOf h x v).add (HasDerivAt.fun_sum fun i _ =>
    (linesOf (d i) x v).const_mul (w i))

/-- ana.optimisation.kkt.proof (a), minimize the convex Lagrangian. -/
theorem sufficient (h : COne f G) (d : ∀ i, COne (g i) (D i))
    (hf : Conv f) (hg : ∀ i, Conv (g i)) (w : Fin r → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : G a + ∑ i, w i • D i a = 0)
    (hc : ∀ i, w i * g i a = 0) (x : E) (hx : ∀ i, g i x ≤ 0) :
    f a ≤ f x := by
  have cv : Conv (lag f g w) := by
    intro u v t ht hu
    have e := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hg i u v t ht hu) (hw i)
    simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (w _) (1-t),
      mul_left_comm (w _) t, ← Finset.mul_sum] at e
    unfold lag
    linarith [hf u v t ht hu]
  have b := (tangent (lagLines h d w)).mp cv a x
  simp only [hs, inner_zero_left, add_zero, lag, hc, Finset.sum_const_zero] at b
  exact b.trans (add_le_of_nonpos_right (Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hw i) (hx i)))

omit [FiniteDimensional ℝ E] in
lemma separate {I : Type} [Fintype I] [DecidableEq I] (v : E → I → ℝ)
    (cv : ∀ i, Conv (fun x => v x i)) (dis : ¬ ∃ x, ∀ i, v x i < 0) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧ ∀ x, 0 ≤ ∑ i, w i*v x i := by
  let C := {z : I → ℝ | ∃ x, ∀ i, v x i < z i}
  have co : Convex ℝ C := by
    rintro u ⟨x,hx⟩ z ⟨y,hy⟩ b c hb hc e
    have eb : b = 1-c := by linarith
    refine ⟨(1-c) • x+c • y, fun i => ?_⟩
    change _ < b*u i + c*z i
    have j := cv i x y c hc (by linarith)
    rw [← eb] at j ⊢
    apply j.trans_lt
    rcases hb.eq_or_lt with h0|hp
    · have h1 : c = 1 := by linarith
      simp [← h0,h1,hy i]
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i) hp)
        (mul_le_mul_of_nonneg_left (hy i).le hc)
  have op : IsOpen C := by
    change IsOpen {z : I → ℝ | ∃ x, ∀ i, v x i < z i}
    simp only [ofPred_exists, ofPred_forall]
    exact isOpen_iUnion fun x => isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_apply i)
  obtain ⟨l,hl⟩ := geometric_hahn_banach_point_open co op (show (0 : I → ℝ) ∉ C from dis)
  rw [map_zero] at hl
  let w := fun i => l (Pi.single i 1)
  have repr (z : I → ℝ) : l z = ∑ i, w i*z i := by
    have split : z = ∑ i, z i • (Pi.single i 1 : I → ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv => lhs; rw [split, map_sum]
    simp [map_smul, w, mul_comm]
  let z := fun i => v 0 i + 1
  have hz := hl z ⟨0,fun i => by dsimp [z]; linarith⟩
  have pos (i : I) : 0 ≤ w i := by
    by_contra! hn
    let t := l z / (-w i)
    have ht : 0 < t := div_pos hz (neg_pos.mpr hn)
    have p := hl (z+t • Pi.single i 1) ⟨0,fun j => by
      simp [z,Pi.single_apply]
      split <;> linarith⟩
    rw [map_add,map_smul,smul_eq_mul] at p
    have eq : t * (-w i) = l z := div_mul_cancel₀ _ (by linarith)
    change 0 < l z + t*w i at p
    linarith
  refine ⟨w,pos,?_,fun x => ?_⟩
  · by_contra! hn
    rw [repr] at hz
    simp [show ∀ i, w i = 0 from fun i => le_antisymm (hn i) (pos i)] at hz
  · rw [← repr]
    have lim : Continuous (fun t : ℝ => l (fun i => v x i+t)) := by fun_prop
    have lt := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (lim.tendsto 0)
    simp only [add_zero] at lt
    apply ge_of_tendsto lt
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hl _ ⟨x, fun i => lt_add_of_pos_right _ ht⟩).le

/-- ana.optimisation.kkt.proof (b), strict feasibility forces a positive objective multiplier. -/
theorem necessary (h : COne f G) (d : ∀ i, COne (g i) (D i))
    (hf : Conv f) (hg : ∀ i, Conv (g i)) (ha : ∀ i, g i a ≤ 0)
    (x₀ : E) (sl : ∀ i, g i x₀ < 0)
    (opt : ∀ x, (∀ i, g i x ≤ 0) → f a ≤ f x) :
    ∃ w : Fin r → ℝ, (∀ i, 0 ≤ w i) ∧ G a + ∑ i, w i • D i a = 0 ∧
      ∀ i, w i*g i a = 0 := by
  let v : E → Option (Fin r) → ℝ := fun x i => i.elim (f x-f a) (fun j => g j x)
  have cv : ∀ i, Conv (fun x => v x i) := by
    rintro (_|i)
    · intro x y t ht hu
      simp [v]
      linarith [hf x y t ht hu]
    · exact hg i
  have dis : ¬ ∃ x, ∀ i, v x i < 0 := by
    rintro ⟨x,hx⟩
    exact (sub_nonneg.mpr (opt x (fun i => (hx (some i)).le))).not_gt (hx none)
  obtain ⟨u,nn,ne,b⟩ := separate v cv dis
  simp only [Fintype.sum_option, v, Option.elim_none, Option.elim_some] at b
  have mu : 0 < u none := by
    by_contra! hn
    have e := le_antisymm hn (nn none)
    obtain ⟨_|i,hi⟩ := ne
    · exact hn.not_gt hi
    have neg := Finset.sum_neg' (s := Finset.univ) (fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (nn (some j)) (sl j).le)
      ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg hi (sl i)⟩
    have p := b x₀
    rw [e,zero_mul,zero_add] at p
    exact neg.not_ge p
  let w := fun i => u (some i)/u none
  have hw (i) : 0 ≤ w i := div_nonneg (nn _) mu.le
  have bound (x) : f a ≤ lag f g w x := by
    simp only [lag,w,div_mul_eq_mul_div,← Finset.sum_div]
    rw [← sub_le_iff_le_add',le_div_iff₀ mu]
    linarith [b x]
  have e : ∑ i, w i*g i a = 0 := by
    have p := bound a
    unfold lag at p
    exact le_antisymm (Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hw i) (ha i)) (by linarith)
  have cs := (Finset.sum_eq_zero_iff_of_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hw i) (ha i)).mp e
  refine ⟨w,hw,stationary (lagLines h d w) (fun x => ?_), fun i => cs i (Finset.mem_univ _)⟩
  simpa only [lag,e,add_zero] using bound x

/-- ana.optimisation.kkt.proof, all conclusions. -/
theorem conditions (h : COne f G) (d : ∀ i, COne (g i) (D i))
    (hf : Conv f) (hg : ∀ i, Conv (g i)) (ha : ∀ i, g i a ≤ 0) :
    let cond := ∃ w : Fin r → ℝ, (∀ i, 0 ≤ w i) ∧ G a + ∑ i, w i • D i a = 0 ∧
      ∀ i, w i*g i a = 0
    let opt := ∀ x, (∀ i, g i x ≤ 0) → f a ≤ f x
    (cond → opt) ∧ ((∃ z, ∀ i, g i z < 0) → opt → cond) := by
  constructor
  · rintro ⟨w,hw,hs,hc⟩
    exact sufficient h d hf hg w hw hs hc
  · rintro ⟨z,hz⟩
    exact necessary h d hf hg ha z hz

end
end Arche.Lessons.Optimisation.Kkt
