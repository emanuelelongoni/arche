import Arche.Lessons.Astra.AbelianDivisible1.Shared

noncomputable section
namespace Arche.Lessons.Astra.AbelianDivisible2.Rational
open Arche.Lessons.Astra.AbelianDivisible1.Shared Function
universe u v
variable {E : Type u} [AddCommGroup E] {F : Type v} [AddCommGroup F]

def Free (E : Type*) [AddCommGroup E] := ∀ x : E, ∀ n : ℕ, 0 < n → n • x = 0 → x = 0

lemma cancel (t : Free E) {n : ℕ} (hn : 0 < n) {x y : E} (h : n • x = n • y) : x = y :=
  sub_eq_zero.mp (t _ n hn (by rw [smul_sub,h,sub_self]))

lemma division (t : Free E) (d : Divisible E) (x : E) (n : ℕ) (hn : 0 < n) :
    ∃! y : E, n • y = x := by
  obtain ⟨y,hy⟩ := d n hn x
  exact ⟨y,hy,fun z hz => cancel t hn (hz.trans hy.symm)⟩

def scale (d : Divisible E) (r : ℚ) (x : E) : E :=
  (d r.den r.den_pos (r.num • x)).choose

lemma clearDen (t : Free E) (d : Divisible E) (r : ℚ) (x : E) (a : ℤ) (b : ℕ)
    (hb : 0 < b) (h : (a : ℚ) / b = r) : b • scale d r x = a • x := by
  have e : a * r.den = r.num * (b : ℤ) := by
    have z := (div_eq_div_iff (by positivity : (b : ℚ) ≠ 0)
      (by exact_mod_cast r.den_pos.ne' : (r.den : ℚ) ≠ 0)).mp (h.trans r.num_div_den.symm)
    exact_mod_cast z
  have eq : r.den • scale d r x = r.num • x := (d _ r.den_pos _).choose_spec
  apply cancel t r.den_pos
  rw [smul_comm r.den b,eq,smul_comm b r.num,smul_comm r.den a,
    ← natCast_zsmul,← natCast_zsmul,← mul_smul,← mul_smul,e]

@[instance_reducible] def module (t : Free E) (d : Divisible E) : Module ℚ E where
  smul := scale d
  one_smul x := by
    change scale d 1 x = x
    simpa using clearDen t d 1 x 1 1 one_pos (by norm_num)
  zero_smul x := by
    change scale d 0 x = 0
    simpa using clearDen t d 0 x 0 1 one_pos (by norm_num)
  smul_zero r := by
    change scale d r 0 = 0
    apply cancel t r.den_pos
    rw [clearDen t d r _ _ _ r.den_pos r.num_div_den,smul_zero,smul_zero]
  smul_add r x y := by
    change scale d r (x+y) = scale d r x + scale d r y
    apply cancel t r.den_pos
    rw [smul_add r.den]
    simp only [clearDen t d r _ _ _ r.den_pos r.num_div_den,smul_add]
  add_smul r s x := by
    change scale d (r+s) x = scale d r x + scale d s x
    have hr := r.den_pos
    have hs := s.den_pos
    apply cancel t (Nat.mul_pos hr hs)
    have h : ((↑(r.num*s.den + s.num*r.den : ℤ) : ℚ) / (↑(r.den*s.den : ℕ) : ℚ)) = r+s := by
      push_cast
      simpa [mul_comm] using (div_add_div (r.num : ℚ) (s.num : ℚ)
        (by positivity : (r.den : ℚ) ≠ 0) (by positivity : (s.den : ℚ) ≠ 0)).symm.trans
        (congrArg₂ (· + ·) r.num_div_den s.num_div_den)
    rw [clearDen t d _ _ _ _ (Nat.mul_pos hr hs) h,smul_add,mul_comm r.den s.den,mul_smul s.den r.den,
      mul_comm s.den r.den,mul_smul r.den s.den,clearDen t d s _ _ _ hs s.num_div_den,
      clearDen t d r _ _ _ hr r.num_div_den,add_smul,mul_smul,mul_smul,
      natCast_zsmul,natCast_zsmul,smul_comm s.den r.num,smul_comm r.den s.num]
  mul_smul r s x := by
    change scale d (r*s) x = scale d r (scale d s x)
    have hr := r.den_pos
    have hs := s.den_pos
    apply cancel t (Nat.mul_pos hr hs)
    have h : (↑(r.num*s.num : ℤ) : ℚ) / (↑(r.den*s.den : ℕ) : ℚ) = r*s := by
      push_cast
      rw [← div_mul_div_comm,r.num_div_den,s.num_div_den]
    rw [clearDen t d _ _ _ _ (Nat.mul_pos hr hs) h,mul_comm r.den s.den,mul_smul s.den r.den,
      clearDen t d r _ _ _ hr r.num_div_den,smul_comm s.den r.num,
      clearDen t d s _ _ _ hs s.num_div_den,mul_smul]

end Arche.Lessons.Astra.AbelianDivisible2.Rational
