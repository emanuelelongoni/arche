import Arche.Lessons.Astra.NtRemaindersNumbers1.Central

namespace Arche.Lessons.Astra.NtRemaindersNumbers1.Factor
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtRemaindersNumbers1.Shared
open Finset
open Arche.Lessons.Astra.NtRemaindersNumbers1 Arche.Lessons.Astra.NtRemaindersNumbers1.Rows
open Arche.Lessons.Astra.NtRemaindersNumbers1.Region
open Arche.Lessons.Astra.NtRemaindersNumbers1.Average


/-- Reduce a:b to coprime weights. From a*c=b² the remaining common
multiplier of a and b must itself be divisible by the first weight. -/
theorem rank_one (a b c : ℕ) (pa : 0 < a) (pb : 0 < b) (eq : b^2 = a*c) :
    ∃ k u v : ℕ, 0 < k ∧ 0 < u ∧ 0 < v ∧ a=k*u^2 ∧ b=k*u*v ∧ c=k*v^2 := by
  let d := a.gcd b
  let u := a / d
  let v := b / d
  have pd : 0 < d := Nat.gcd_pos_of_pos_left _ pa
  have e1 : d*u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have e2 : d*v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have pu : 0 < u := Nat.pos_of_ne_zero fun eq => pa.ne (by rw [← e1,eq,mul_zero])
  have pv : 0 < v := Nat.pos_of_ne_zero fun eq => pb.ne (by rw [← e2,eq,mul_zero])
  have cop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd pd
  have e : d*v^2 = u*c := by
    apply Nat.eq_of_mul_eq_mul_left pd
    calc d*(d*v^2) = (d*v)^2 := by ring
      _ = d*(u*c) := by rw [e2,eq,← mul_assoc,e1]
  obtain ⟨k,hk⟩ := (cop.pow_right 2).dvd_of_dvd_mul_right (show u ∣ d*v^2 by rw [e]; exact dvd_mul_right _ _)
  refine ⟨k,u,v, Nat.pos_of_ne_zero (fun eq => pd.ne (by rw [hk,eq,mul_zero])),pu,pv,?_,?_,?_⟩
  · rw [← e1,hk]
    ring
  · rw [← e2,hk]
    ring
  · apply Nat.eq_of_mul_eq_mul_left pu
    rw [← e,hk,mul_assoc]

variable {P : Form} {g : Numbering}

/-- The only possible negative slope would give an integral point of
the quadrant at which Q vanishes. -/
theorem weights (h : Fits P g) :
    ∃ k u v : ℕ, 0 < k ∧ 0 < u ∧ 0 < v ∧
      P.a=k*(u:ℝ)^2 ∧ P.b=k*(u:ℝ)*v ∧ P.c=k*(v:ℝ)^2 := by
  let s := h.data
  have eq := Central.disc h
  have pos := Positive.positive h
  have pa := pos.a
  have pc := pos.c
  have pb : 0 < P.b := by
    by_contra! le
    have q := pos P.c (-P.b) pc.le (by linarith) (by linarith)
    unfold Form.Q at q
    linarith only [q,congrArg (fun x => x*P.c) eq]
  have lift (z : ℤ) (x : ℝ) (e : (z : ℝ) = x) (t : 0 < x) :
      ∃ n : ℕ, 0 < n ∧ x = (n:ℝ) := by
    have hn : 0 < z := by exact_mod_cast (show (0:ℝ) < z by rwa [e])
    exact ⟨z.toNat,by omega,e.symm.trans (by exact_mod_cast (Int.toNat_of_nonneg hn.le).symm)⟩
  obtain ⟨a,ha,ea⟩ := lift _ _ s.a pa
  obtain ⟨b,hb,eb⟩ := lift _ _ s.b pb
  obtain ⟨c,_,ec⟩ := lift _ _ s.c pc
  rw [ea,eb,ec] at eq
  obtain ⟨k,u,v,pk,pu,pv,r,s,t⟩ := rank_one a b c ha hb (by exact_mod_cast eq)
  exact ⟨k,u,v,pk,pu,pv,ea.trans (by exact_mod_cast r),
    eb.trans (by exact_mod_cast s),ec.trans (by exact_mod_cast t)⟩
end
end Arche.Lessons.Astra.NtRemaindersNumbers1.Factor

