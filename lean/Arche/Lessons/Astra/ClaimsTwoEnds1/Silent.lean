import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsTwoEnds1.Silent
noncomputable section

open Set

abbrev I := Icc (0:ℝ) 1
abbrev F := ℝ → ℝ
def nonzero (u : F) := ∃ x ∈ I, u x ≠ 0

def solves (p w : F) (l : ℝ) (u : F) :=
  ∃ v : F, ∀ x ∈ I, HasDerivWithinAt u (v x / p x) I x ∧
    HasDerivWithinAt v (-l * w x * u x) I x

def tone (p w : F) (l : ℝ) := ∃ u, solves p w l u ∧ nonzero u ∧ u 0 = 0 ∧ u 1 = 0

/-- Two homogeneous solutions continued across s, glued with unit drop of flux. -/
def push (p w : F) (l s : ℝ) (u : F) :=
  ∃ a b : F, solves p w l a ∧ solves p w l b ∧ a 0 = 0 ∧ b 1 = 0 ∧
    (∀ t ∈ Icc 0 s, u t = a t) ∧ (∀ t ∈ Icc s 1, u t = b t) ∧
    p s * (deriv a s - deriv b s) = 1

variable {p w u a b : F} {l s x : ℝ}

lemma lin (ha : solves p w l a) (hb : solves p w l b) (c d : ℝ) :
    solves p w l (fun t => c*a t - d*b t) := by
  obtain ⟨v,hv⟩ := ha
  obtain ⟨z,hz⟩ := hb
  refine ⟨fun t => c*v t - d*z t, fun t ht => ⟨?_, ?_⟩⟩
  · convert! ((hv t ht).1.const_mul c).sub ((hz t ht).1.const_mul d) using 1
    ring
  · convert! ((hv t ht).2.const_mul c).sub ((hz t ht).2.const_mul d) using 1
    ring

lemma zero (h : ¬tone p w l) (ha : solves p w l a) (a0 : a 0 = 0) (a1 : a 1 = 0)
    (hx : x ∈ I) : a x = 0 := by
  by_contra e
  exact h ⟨a,ha,⟨x,hx,e⟩,a0,a1⟩

private lemma mono {f g : F} (h : ∀ t ∈ I, HasDerivWithinAt f (g t) I t)
    (pos : ∀ t ∈ I, 0 ≤ g t) : MonotoneOn f I := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (fun t ht => (h t ht).continuousWithinAt)
  · exact fun t ht => ((h t (interior_subset ht)).mono interior_subset).differentiableWithinAt
  intro t ht
  rw [((h t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
  exact pos t (interior_subset ht)

lemma commonZero (cp : ContinuousOn p I) (cw : ContinuousOn w I)
    (pp : ∀ t ∈ I, 0 < p t) (hu : solves p w l u) (ha : solves p w l a)
    (si : s ∈ I) (us : u s = 0) (as' : a s = 0) (u0 : u 0 = 0) (a0 : a 0 ≠ 0)
    (xi : x ∈ I) : u x = 0 := by
  obtain ⟨v,hv⟩ := hu
  obtain ⟨b,hb⟩ := ha
  let W := fun t => v t*a t - u t*b t
  have D (t) (ht : t ∈ I) : HasDerivWithinAt W 0 I t := by
    convert! (((hv t ht).2.mul (hb t ht).1).sub ((hv t ht).1.mul (hb t ht).2)) using 1
    ring
  have z : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have A := mono D (by simp) z si si.1
  have B := mono (fun t ht => (D t ht).neg) (by simp) z si si.1
  have v0 : v 0 = 0 := by
    have e : W 0 = W s := le_antisymm A (neg_le_neg_iff.mp B)
    simpa [W,u0,us,as',a0] using e
  let c := fun t => 1 / p t - l * w t
  have cc : ContinuousOn c I := (continuousOn_const.div cp (fun t ht =>
    (pp t ht).ne')).sub (continuousOn_const.mul cw)
  obtain ⟨C,B⟩ := isCompact_Icc.exists_bound_of_continuousOn cc
  let E := fun t => u t ^ 2 + v t ^ 2
  have DE (t) (ht : t ∈ I) : HasDerivWithinAt E (c t * (2 * u t * v t)) I t := by
    convert (((hv t ht).1).pow 2).add (((hv t ht).2).pow 2) using 1
    simp [c, div_eq_mul_inv]
    ring
  have bound (t) (ht : t ∈ I) : |c t * (2 * u t * v t)| ≤ C * E t := by
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) ((abs_nonneg (c t)).trans ?_)
    · simpa only [Real.norm_eq_abs] using B t ht
    · exact abs_le.mpr ⟨by unfold E; nlinarith [sq_nonneg (u t + v t)],
        by unfold E; nlinarith [sq_nonneg (u t - v t)]⟩
    · simpa only [Real.norm_eq_abs] using B t ht
  have right := mono (fun t ht =>
    ((((hasDerivAt_id' t).const_mul (-C)).exp.hasDerivWithinAt.mul (DE t ht))).neg) (by
      intro t ht
      convert mul_nonneg (Real.exp_pos (-C*t)).le (sub_nonneg.mpr (abs_le.mp (bound t ht)).2)
        using 1; ring)
  have e := right z xi xi.1
  simp [E,u0,v0] at e
  have m := nonpos_of_mul_nonpos_right e (Real.exp_pos _)
  nlinarith [sq_nonneg (v x)]

theorem certificate (cp : ContinuousOn p I) (cw : ContinuousOn w I)
    (pp : ∀ t ∈ I, 0 < p t)  (h : ¬tone p w l) (hx : 0 < x) (hxs : x < s) (hs : s < 1)
    (hu : push p w l s u) :
    u x = 0 ↔ (∃ v, solves p w l v ∧ nonzero v ∧ v 0 = 0 ∧ v x = 0) ∨
      ∃ v, solves p w l v ∧ nonzero v ∧ v s = 0 ∧ v 1 = 0 := by
  obtain ⟨a,b,ha,hb,a0,b1,left,right,jump⟩ := hu
  have xi : x ∈ I := ⟨hx.le,(hxs.trans hs).le⟩
  have si : s ∈ I := ⟨(hx.trans hxs).le,hs.le⟩
  have eq : a s = b s :=
    (left s ⟨si.1,le_rfl⟩).symm.trans (right s ⟨le_rfl,si.2⟩)
  rw [left x ⟨hx.le,hxs.le⟩]
  constructor
  · intro ax
    by_cases ne : nonzero a
    · exact Or.inl ⟨a,ha,ne,a0,ax⟩
    unfold nonzero at ne
    push Not at ne
    refine Or.inr ⟨b,hb,?_,eq.symm.trans (ne s si),b1⟩
    by_contra nb
    unfold nonzero at nb
    push Not at nb
    have d : a =ᶠ[nhds s] b := by
      filter_upwards [Icc_mem_nhds (hx.trans hxs) hs] with t ht
      exact (ne t ht).trans (nb t ht).symm
    rw [d.deriv_eq, sub_self,mul_zero] at jump
    exact zero_ne_one jump
  · rintro (⟨v,hv,nv,v0,vx⟩ | ⟨v,hv,nv,vs,v1⟩)
    · have ne : v 1 ≠ 0 := fun e => h ⟨v,hv,nv,v0,e⟩
      have e := zero h (lin ha hv (v 1) (a 1)) (by simp [v0,a0]) (by ring) xi
      simpa [vx,ne] using e
    · have ne : v 0 ≠ 0 := fun e => h ⟨v,hv,nv,e,v1⟩
      have e := zero h (lin hb hv (v 0) (b 0)) (by ring) (by simp [v1,b1]) si
      have bs : b s = 0 := by simpa [vs,ne] using e
      have az := eq.trans bs
      exact commonZero cp cw pp ha hv si az vs a0 ne xi

end
end Arche.Lessons.Astra.ClaimsTwoEnds1.Silent
