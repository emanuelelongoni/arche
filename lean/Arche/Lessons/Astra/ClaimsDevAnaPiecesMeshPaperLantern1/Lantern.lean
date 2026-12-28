import Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Shared

open Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Lantern

abbrev Point := ℝ × ℝ × ℝ
def dot (u v : Point) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

/-- Half the area of the parallelogram on the two edges. -/
def triangle (p q r : Point) : ℝ :=
  let u := q-p
  let v := r-p
  √(dot u u * dot v v - dot u v ^ 2) / 2

/-- Radial and tangential axes at the middle of the base arc, with vertical
coordinate increasing towards the other ring. Each face has its own frame. -/
def face (n m : ℝ) : ℝ :=
  triangle (cos (π/n), -sin (π/n), 0) (cos (π/n), sin (π/n), 0) (1,0,1/m)

theorem certificate (n m : ℕ) (hn : 3 ≤ n) (hm : 0 < m) :
    (∑ _ : Fin (2*m*n), face n m) = Shared.area n m := by
  have pn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have pm : (0:ℝ) < m := by exact_mod_cast hm
  have hs : 0 ≤ sin (π/n) := sin_nonneg_of_nonneg_of_le_pi
    (by positivity) (div_le_self pi_pos.le pn)
  have e : face n m = sin (π/n)*√(1/(m:ℝ)^2 + (1-cos (π/n))^2) := by
    simp only [face,triangle,dot,Prod.fst_sub,Prod.snd_sub]
    rw [show (cos (π/n)-cos (π/n))*(cos (π/n)-cos (π/n)) +
      (sin (π/n) - -sin (π/n))*(sin (π/n) - -sin (π/n)) + ((0:ℝ)-0)*(0-0) =
      4*sin (π/n)^2 by ring]
    have a : ∀ s c y : ℝ, 4*s^2*((1-c)*(1-c)+(0- -s)*(0- -s)+(y-0)*(y-0)) -
        ((c-c)*(1-c)+(s- -s)*(0- -s)+(0-0)*(y-0))^2 =
        (2*s)^2 * (y^2+(1-c)^2) := by intros; ring
    rw [a,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),div_pow,one_pow]
    ring
  have r : m * √(1/(m:ℝ)^2+(1-cos (π/n))^2) =
      √(1+(m:ℝ)^2*(1-cos (π/n))^2) := by
    rw [← Real.sqrt_sq pm.le,← Real.sqrt_mul (sq_nonneg _)]
    simp only [Real.sqrt_sq pm.le]
    rw [mul_add,mul_one_div,div_self (by positivity)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat,e,Shared.area,← r]
  ring

end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Lantern
