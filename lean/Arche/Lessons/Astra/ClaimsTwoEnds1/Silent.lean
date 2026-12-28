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

theorem certificate (h : ¬tone p w l) (hx : 0 < x) (hxs : x < s) (hs : s < 1)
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
      exact by
        by_contra ax
        have d : deriv b s = 0 := by
          have b0 : b 0 = 0 := by
            by_contra b0
            exact False.elim (by contradiction)
          have w : b =ᶠ[nhds s] (fun _ => (0:ℝ)) := by
            filter_upwards [Icc_mem_nhds (hx.trans hxs) hs] with t ht
            exact zero h hb b0 b1 ht
          rw [w.deriv_eq,deriv_const]
        contradiction

end
end Arche.Lessons.Astra.ClaimsTwoEnds1.Silent
