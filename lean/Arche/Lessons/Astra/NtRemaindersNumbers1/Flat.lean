import Arche.Lessons.Astra.NtRemaindersNumbers1.Factor
import Arche.Lessons.Astra.NtRemaindersNumbers1.Triangle

namespace Arche.Lessons.Astra.NtRemaindersNumbers1.Flat
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtRemaindersNumbers1.Shared
open Finset
open Arche.Lessons.Astra.NtRemaindersNumbers1 Arche.Lessons.Astra.NtRemaindersNumbers1.Rows
open Arche.Lessons.Astra.NtRemaindersNumbers1.Region
open Arche.Lessons.Astra.NtRemaindersNumbers1.Average


open Arche.Lessons.Astra.NtRemaindersNumbers1.Triangle
variable {P : Form} {g : Numbering}


theorem estimates (h : Fits P g) {k u v : ℕ}
    (a : P.a=k*(u:ℝ)^2) (b : P.b=k*(u:ℝ)*v) (c : P.c=k*(v:ℝ)^2) :
    ∃ C D : ℕ, ∀ t : ℕ, 1 ≤ t → ∀ z ∈ R g (t^2),
      k*(u*z.1+v*z.2)^2 ≤ 2*t^2+C*t ∧ u*z.1+v*z.2 ≤ D*t := by
  obtain ⟨M,hm⟩ := Positive.bound h
  obtain ⟨L,hl⟩ := exists_nat_gt (max (-2*P.d) (-2*P.e))
  refine ⟨L*M,(u+v)*M,?_⟩
  rintro t ht ⟨x,y⟩ hz
  have high := Region.mem.mp hz
  have low := hm t x y ht high
  simp only
  constructor
  · have eq : k*((u:ℝ)*x+v*y)^2 = 2*P.Q x y := by
      unfold Form.Q
      rw [a,b,c]
      ring
    obtain ⟨hd,he⟩ := max_lt_iff.mp hl
    have dx := mul_le_mul_of_nonneg_right hd.le (by positivity : 0 ≤ (x:ℝ))
    have ey := mul_le_mul_of_nonneg_right he.le (by positivity : 0 ≤ (y:ℝ))
    have ip : P.val x y ≤ (t:ℝ)^2 := by rw [← h x y]; exact_mod_cast high
    have l : (x:ℝ)+y ≤ M*(t:ℝ) := by exact_mod_cast low
    have l' := mul_le_mul_of_nonneg_left l (show 0 ≤ (L:ℝ) by positivity)
    have z : (k:ℝ)*((u:ℝ)*x+v*y)^2 ≤ 2*(t:ℝ)^2+L*M*(t:ℝ) := by
      unfold Form.val Form.L at ip
      linarith only [ip,h.nonneg,dx,ey,l',eq]
    exact_mod_cast z
  · nlinarith only [Nat.mul_le_mul_left (u+v) low, Nat.zero_le (u*y), Nat.zero_le (v*x)]

/-- Only the upper triangle estimate is needed. The leading coefficient
is a positive integer, so an upper bound of one already gives equality. -/
theorem volume (h : Fits P g) {k u v : ℕ}
    (a : P.a=k*(u:ℝ)^2) (b : P.b=k*(u:ℝ)*v) (c : P.c=k*(v:ℝ)^2) :
    k*u*v ≤ 1 := by
  obtain ⟨C,D,hB⟩ := estimates h a b c
  let B := C + k*((2*(u+v)+3)*D + (u+v+1)*(u+v+2))
  have top : 2*(k*u*v) ≤ 2 := by
    apply leading (k := B)
    intro t ht
    let A := R g (t^2)
    have ne : A.Nonempty := Finset.card_pos.mp (by unfold A;rw [Region.card];omega)
    obtain ⟨z,hz,max⟩ := A.exists_max_image (fun z => u*z.1+v*z.2) ne
    let m := u*z.1+v*z.2
    have area := weighted A u v m max
    unfold A at area
    rw [Region.card] at area
    obtain ⟨sq,lin⟩ := hB t ht z hz
    change k*m^2 ≤ 2*t^2+C*t at sq
    change m ≤ D*t at lin
    have err := Nat.mul_le_mul_left (k*(2*(u+v)+3)) lin
    have cst := Nat.mul_le_mul_left (k*((u+v+1)*(u+v+2))) ht
    unfold B
    linarith only [Nat.mul_le_mul_left k area,sq,err,cst]
  omega

theorem flat (h : Fits P g) : P.a = 1 ∧ P.b = 1 ∧ P.c = 1 := by
  obtain ⟨k,u,v,pk,pu,pv,a,b,c⟩ := Factor.weights h
  have le := volume h a b c
  have lk := Nat.le_mul_of_pos_right k pu
  have lu := Nat.le_mul_of_pos_left u pk
  have w := Nat.le_mul_of_pos_right (k*u) pv
  have lv := Nat.le_mul_of_pos_left v (Nat.mul_pos pk pu)
  rw [a,b,c,show k=1 by omega,show u=1 by omega,show v=1 by omega]
  norm_num
end
end Arche.Lessons.Astra.NtRemaindersNumbers1.Flat

