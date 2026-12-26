import Arche.Lessons.Next.N1Circle.Ideals
import Arche.Drills.Items.ThreeWays

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints1.Square

open Arche.Lessons.Next.N1Circle Arche.Lessons.Next.N1Circle.Degree
open Arche.Drills.Items.ThreeWays
open scoped ComplexConjugate
open LaurentPolynomial (C)

noncomputable section

def P : Ideal Trig := RingHom.ker ((Pi.evalRingHom _ (0 : ℝ)).comp fn.toRingHom)
abbrev S : Trig := sin 1
abbrev B : Trig := 1 - cos 1
def J : Ideal Trig := Ideal.span {S,B}

lemma mem (z : Trig) : z ∈ P ↔ fn z 0 = 0 := Iff.rfl
lemma fs : fn S = Real.sin := by ext t; simp [S,isRing.2.2.1]
lemma fc : fn (cos 1) = Real.cos := by ext t; simp [isRing.2.1]
lemma fb : fn B = fun t => 1 - Real.cos t := by ext t; simp [B,fc]
lemma hs : S ∈ P := by simp [mem,fs]
lemma hb : B ∈ P := by simp [mem,fb]

lemma polynomial (z : Trig) :
    z - algebraMap ℝ Trig (fn z 0) ∈ J ∧ DifferentiableAt ℝ (fn z) 0 := by
  have hz : z ∈ Algebra.adjoin ℝ {cos 1,sin 1} := by rw [adjoin_eq_top]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [fc, Real.cos_zero, map_one]
      exact ⟨by rw [← neg_sub]; exact J.neg_mem (Ideal.subset_span (by simp [B])),
        Real.differentiableAt_cos⟩
    · change S - algebraMap ℝ Trig (fn S 0) ∈ J ∧ DifferentiableAt ℝ (fn S) 0
      rw [fs,Real.sin_zero,map_zero,sub_zero]
      exact ⟨Ideal.subset_span (by simp), Real.differentiableAt_sin⟩
  | algebraMap r =>
    have e : fn (algebraMap ℝ Trig r) = fun _ => r := fn.commutes r
    rw [e,sub_self]
    exact ⟨J.zero_mem,differentiableAt_const _⟩
  | add x y _ _ hx hy =>
    rw [map_add,Pi.add_apply,map_add,add_sub_add_comm]
    exact ⟨J.add_mem hx.1 hy.1,hx.2.add hy.2⟩
  | mul x y _ _ hx hy =>
    rw [map_mul,Pi.mul_apply,map_mul]
    refine ⟨?_,hx.2.mul hy.2⟩
    convert J.add_mem (J.mul_mem_right y hx.1)
      (J.mul_mem_left (algebraMap ℝ Trig (fn x 0)) hy.1) using 1
    ring

lemma generators : P = J := by
  apply le_antisymm
  · intro z hz
    simpa [(mem z).mp hz] using (polynomial z).1
  · apply Ideal.span_le.mpr
    rintro z (rfl | h)
    · exact hs
    · rw [Set.mem_singleton_iff.mp h]
      exact hb

lemma square : P^2 = Ideal.span {B} := by
  rw [sq]
  apply le_antisymm
  · apply Ideal.mul_le.mpr
    intro x hx y hy
    rw [generators] at hx hy
    obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hx
    obtain ⟨c,d,rfl⟩ := Ideal.mem_span_pair.mp hy
    refine Ideal.mem_span_singleton.mpr ⟨a*c*(1+cos 1) + (a*d+b*c)*S + b*d*B, ?_⟩
    unfold B S
    linear_combination a*c*circle
  · apply Ideal.span_le.mpr
    rintro z (rfl : z = B)
    have h := (P * P).add_mem (Ideal.mul_mem_mul hs hs) (Ideal.mul_mem_mul hb hb)
    have e : algebraMap ℝ Trig (1/2) * (S*S + B*B) = B := by
      apply isRing.1
      ext t
      simp [fs,fb]
      nlinarith [Real.sin_sq_add_cos_sq t]
    exact e ▸ (P*P).mul_mem_left _ h

lemma diff (x y : Trig) : HasDerivAt (fn (x*S+y*B)) (fn x 0) 0 := by
  rw [map_add,map_mul,map_mul,fs,fb]
  have h := ((polynomial x).2.hasDerivAt.mul (Real.hasDerivAt_sin 0)).add
    ((polynomial y).2.hasDerivAt.mul ((Real.hasDerivAt_cos 0).const_sub 1))
  simpa using! h

theorem m6 :
    (∀ z : Trig, z ∈ P ↔ fn z 0 = 0) ∧
    P = Ideal.span {sin 1, 1 - cos 1} ∧ P^2 = Ideal.span {1 - cos 1} ∧
    ∀ z : Trig, z ∈ P^2 ↔ fn z 0 = 0 ∧ deriv (fn z) 0 = 0 := by
  refine ⟨mem,generators,square,fun z => ⟨?_,?_⟩⟩
  · rw [square,Ideal.mem_span_singleton']
    rintro ⟨y,rfl⟩
    exact ⟨(mem _).mp (P.mul_mem_left y hb),by simpa using (diff 0 y).deriv⟩
  · rintro ⟨hz,hd⟩
    have hz' := (mem z).mpr hz
    rw [generators] at hz'
    obtain ⟨x,y,rfl⟩ := Ideal.mem_span_pair.mp hz'
    have hx : x ∈ P := (mem x).mpr ((diff x y).deriv.symm.trans hd)
    apply Ideal.add_mem
    · rw [sq]
      exact Ideal.mul_mem_mul hx hs
    · rw [square]
      exact Ideal.mem_span_singleton'.mpr ⟨y,rfl⟩

end

end Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints1.Square
