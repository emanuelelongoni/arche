import Mathlib

namespace Arche.Lessons.Astra.ClaimsRingResiduesClasses1.Rules

def Respects (m n : ℤ) (f : ℤ → ℤ) : Prop :=
  ∀ a b, a ≡ b [ZMOD m] → f a ≡ f b [ZMOD n]

theorem which_rules :
    Respects 12 4 id ∧ ¬ Respects 4 12 id ∧ Respects 4 12 (fun x => 3*x) ∧
    Respects 4 8 (fun x => x^2) ∧ ¬ Respects 5 5 abs ∧
    (0 : ℤ) ≡ 4 [ZMOD 4] ∧ ¬ (0 : ℤ) ≡ 4 [ZMOD 12] ∧
    (-1 : ℤ) ≡ 4 [ZMOD 5] ∧ ¬ |(-1 : ℤ)| ≡ |4| [ZMOD 5] ∧
    ∀ a k : ℤ, 3*(a+4*k) = 3*a+12*k ∧ (a+4*k)^2 = a^2+8*a*k+16*k^2 := by
  refine ⟨fun _ _ h => h.of_dvd (by decide), ?_, ?_, ?_, ?_, by decide, by decide,
    by decide, by decide, fun a k => ⟨by ring, by ring⟩⟩
  · intro h
    exact absurd (h 0 4 (by decide)) (by decide)
  · intro a b h
    obtain ⟨k,rfl⟩ := Int.modEq_iff_add_fac.mp h
    exact Int.modEq_iff_add_fac.mpr ⟨k,by ring⟩
  · intro a b h
    obtain ⟨k,rfl⟩ := Int.modEq_iff_add_fac.mp h
    exact Int.modEq_iff_add_fac.mpr ⟨a*k + 2*k^2,by ring⟩
  · intro h
    exact absurd (h (-1) 4 (by decide)) (by decide)

def residue (n : ℤ) : AddCon ℤ where
  r := Int.ModEq n
  iseqv := ⟨Int.ModEq.refl,Int.ModEq.symm,Int.ModEq.trans⟩
  add' := fun h k => h.add k

def Forced (a b n : ℤ) : Prop :=
  0 < n ∧ IsLeast {c : AddCon ℤ | c a 0 ∧ c b 0} (residue n) ∧
  ∀ x y, residue n x y ↔ n ∣ y - x

-- Every additive congruence killing a and b kills the displayed Bézout
-- combination and all its integer multiples. Translation gives every pair.
lemma forced (a b n u v : ℤ) (pos : 0 < n) (ha : n ∣ a) (hb : n ∣ b)
    (e : u*a + v*b = n) : Forced a b n := by
  refine ⟨pos, ⟨⟨ha.modEq_zero_int,hb.modEq_zero_int⟩,?_⟩,fun _ _ => Int.modEq_iff_dvd⟩
  intro c hc
  have hn : c n 0 := by
    simpa only [zsmul_eq_mul,Int.cast_id,mul_zero,add_zero,e] using c.add (c.zsmul u hc.1) (c.zsmul v hc.2)
  intro x y h
  obtain ⟨k,rfl⟩ := Int.modEq_iff_add_fac.mp h
  have hk : c 0 (n*k) := by simpa [zsmul_eq_mul,mul_comm] using c.symm (c.zsmul k hn)
  simpa only [add_zero] using c.add (c.refl x) hk

theorem forced_modulus :
    Forced 12 18 6 ∧ Forced 10 21 1 ∧ Forced 8 (-20) 4 ∧
    (6:ℤ) = 18-12 ∧ (1:ℤ) = 21-2*10 ∧ (4:ℤ) = 3*8+(-20) :=
  ⟨forced _ _ _ (-1) 1 (by decide) (by decide) (by decide) (by decide),
   forced _ _ _ (-2) 1 (by decide) (by decide) (by decide) (by decide),
   forced _ _ _ 3 1 (by decide) (by decide) (by decide) (by decide),
   by decide,by decide,by decide⟩

def sameSquare (a b : ℤ) := a^2 ≡ b^2 [ZMOD 7]

theorem last_digit_of_square :
    Equivalence sameSquare ∧
    ¬ (∀ a b c d, sameSquare a b → sameSquare c d → sameSquare (a+c) (b+d)) ∧
    sameSquare 1 6 ∧ ¬ sameSquare (1+1) (1+6) ∧
    (6:ℤ)^2 = 5*7+1 ∧ (2:ℤ)^2 % 7 = 4 ∧ (7:ℤ)^2 % 7 = 0 ∧
    ∀ a b c d, sameSquare a b → sameSquare c d → sameSquare (a*c) (b*d) := by
  unfold sameSquare
  refine ⟨⟨fun _ => .rfl, fun h => h.symm, fun h k => h.trans k⟩, ?_, by decide,
    by decide, by decide, by decide, by decide, ?_⟩
  · exact fun h => absurd (h 1 1 1 6 .rfl (by decide)) (by decide)
  · intro a b c d h k
    rw [mul_pow,mul_pow]
    exact h.mul k

end Arche.Lessons.Astra.ClaimsRingResiduesClasses1.Rules
