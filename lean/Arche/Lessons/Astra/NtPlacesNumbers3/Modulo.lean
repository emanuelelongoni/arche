import Arche.Lessons.Astra.NtPlacesNumbers3.Congruence
import Arche.Lessons.Astra.NtPlacesNumbers3.UnitClasses

namespace Arche.Lessons.Astra.NtPlacesNumbers3.Modulo
noncomputable section
open Arche.Lessons.Astra.NtPlacesNumbers3 Shared
open Arche.Lessons.Astra.NtPlacesNumbers3.Order Arche.Lessons.Astra.NtPlacesNumbers3.Congruence
open Arche.Lessons.Astra.NtPlacesNumbers3.UnitClasses

abbrev q := Ideal.Quotient.mk (principal (3:E))

lemma coeff (x y : E) : q x = q y ↔
    3 ∣ x.a-y.a ∧ 3 ∣ x.b-y.b ∧ 3 ∣ x.c-y.c := by
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
  have e (w : E) : (3:E)*w = sc 3 w := scalar 3 w
  constructor
  · rintro ⟨w,hw⟩
    rw [e,sub_eq_add_neg,plus,opp] at hw
    have a := congrArg E.a hw
    have b := congrArg E.b hw
    have c := congrArg E.c hw
    simp only [Shared.add,sc] at a b c
    exact ⟨⟨w.a,by omega⟩,⟨w.b,by omega⟩,⟨w.c,by omega⟩⟩
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
  refine ⟨⟨a,b,c⟩,?_⟩
  rw [e,sub_eq_add_neg,plus,opp]
  ext <;> simp only [Shared.add,sc] <;> omega

lemma cube_mod (w : E) : q (w^3) = q (w.a:E) := by
  have t : ∀ a : ZMod 3, a^3-a = 0 := by decide
  have da : (3:ℤ) ∣ w.a^3-w.a := by
    change ((3:ℕ):ℤ) ∣ w.a^3-w.a
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_sub,Int.cast_pow]
    exact t w.a
  obtain ⟨k,hk⟩ := da
  rw [coeff,pow_succ,sq,times,times]
  change 3 ∣ (Shared.mul (Shared.mul w w) w).a-w.a ∧
    3 ∣ (Shared.mul (Shared.mul w w) w).b-0 ∧ 3 ∣ (Shared.mul (Shared.mul w w) w).c-0
  simp only [Shared.mul]
  refine ⟨⟨k+2*w.b^3+12*w.c^3+12*w.a*w.b*w.c,?_⟩,
    ⟨w.a^2*w.b+6*w.b^2*w.c+6*w.a*w.c^2,?_⟩,⟨w.a^2*w.c+6*w.b*w.c^2+w.a*w.b^2,?_⟩⟩
  · linear_combination hk
  · ring
  ring

lemma eps_mod : q V = 1 := by
  rw [← map_one q,coeff,one]
  decide

lemma pair : (2-θ)*(θ-1) = (⟨-2,3,-1⟩ : E) := by
  ext <;> decide

/-- Step 4. In the quotient by three the cube and ε are scalars.
The missing quadratic coefficient forces the scalar to vanish, and
then the constant and linear coefficients give a common divisor. -/
theorem impossible {X Y : ℤ} (co : IsCoprime X Y) (i : ℕ) (β : E)
    (e : (⟨X,Y,0⟩ : E) = V^i*(2-θ)*(θ-1)*β^3) : False := by
  have eq : q ⟨X,Y,0⟩ = q (⟨β.a,0,-β.a⟩ : E) := by
    rw [e,mul_assoc (V^i),pair,map_mul,map_mul,map_pow,eps_mod,one_pow,one_mul,
      cube_mod,← map_mul,coeff]
    change 3 ∣ (Shared.mul ⟨-2,3,-1⟩ ⟨β.a,0,0⟩).a-β.a ∧
      3 ∣ (Shared.mul ⟨-2,3,-1⟩ ⟨β.a,0,0⟩).b-0 ∧
      3 ∣ (Shared.mul ⟨-2,3,-1⟩ ⟨β.a,0,0⟩).c- -β.a
    simp only [Shared.mul]
    omega
  rw [coeff] at eq
  dsimp only at eq
  have ha : 3 ∣ β.a := by omega
  have hx : 3 ∣ X := by omega
  have hy : 3 ∣ Y := by omega
  obtain ⟨a,b,h⟩ := co
  have d : (3:ℤ) ∣ 1 := h ▸ dvd_add (dvd_mul_of_dvd_right hx a) (dvd_mul_of_dvd_right hy b)
  norm_num at d

end
end Arche.Lessons.Astra.NtPlacesNumbers3.Modulo
