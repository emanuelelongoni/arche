import Mathlib

namespace Arche.Lessons.Astra.ClaimsRingResiduesClasses2.Fractions

noncomputable section
variable {n : ℕ} {x y : ℚ} {u v : ZMod n}

/-- The two coordinates share a numerator and an admissible denominator. -/
def Graph (n : ℕ) (x : ℚ) (u : ZMod n) : Prop :=
  ∃ a b : ℤ, b ≠ 0 ∧ IsCoprime b (n : ℤ) ∧ x * b = a ∧ u * b = a

lemma unique (h : Graph n x u) (h' : Graph n x v) : u = v := by
  obtain ⟨a,b,_,hb,hx,hu⟩ := h
  obtain ⟨c,d,_,hd,hy,hv⟩ := h'
  have e : a*d = c*b := by
    have t : (a:ℚ)*d = c*(b:ℚ) := by rw [← hx,← hy]; ring
    exact_mod_cast t
  have hbd := (ZMod.isUnit_intCast_iff_isCoprime (b*d) n).mpr (hb.mul_left hd).symm
  apply hbd.mul_left_inj.mp
  rw [Int.cast_mul,← mul_assoc,hu,mul_comm (b : ZMod n),← mul_assoc,hv]
  exact_mod_cast congrArg (fun z : ℤ => (z : ZMod n)) e

lemma plus (h : Graph n x u) (h' : Graph n y v) : Graph n (x+y) (u+v) := by
  obtain ⟨a,b,hb,hc,hx,hu⟩ := h
  obtain ⟨c,d,hd,he,hy,hv⟩ := h'
  refine ⟨a*d+c*b,b*d,mul_ne_zero hb hd,hc.mul_left he,?_,?_⟩
  · push_cast
    rw [← hx,← hy]
    ring
  · push_cast
    rw [← hu,← hv]
    ring

lemma times (h : Graph n x u) (h' : Graph n y v) : Graph n (x*y) (u*v) := by
  obtain ⟨a,b,hb,hc,hx,hu⟩ := h
  obtain ⟨c,d,hd,he,hy,hv⟩ := h'
  refine ⟨a*c,b*d,mul_ne_zero hb hd,hc.mul_left he,?_,?_⟩
  · push_cast
    rw [← hx,← hy]
    ring
  · push_cast
    rw [← hu,← hv]
    ring

lemma integer (n : ℕ) (a : ℤ) : Graph n a a :=
  ⟨a,1,one_ne_zero,isCoprime_one_left,by simp,by simp⟩

lemma quotient (n : ℕ) (a b : ℤ) (hb : b ≠ 0) (hc : IsCoprime b (n : ℤ)) :
    Graph n ((a : ℚ)/b) ((a : ZMod n)*(b : ZMod n)⁻¹) := by
  refine ⟨a,b,hb,hc,div_mul_cancel₀ _ (by exact_mod_cast hb),?_⟩
  rw [mul_assoc,ZMod.inv_mul_of_unit _ ((ZMod.isUnit_intCast_iff_isCoprime b n).mpr hc.symm),mul_one]

def domain (n : ℕ) : Subring ℚ where
  carrier := {x | ∃ u, Graph n x u}
  zero_mem' := ⟨0, by simpa using integer n 0⟩
  one_mem' := ⟨1, by simpa using integer n 1⟩
  add_mem' := by rintro _ _ ⟨u,h⟩ ⟨v,g⟩; exact ⟨_,plus h g⟩
  mul_mem' := by rintro _ _ ⟨u,h⟩ ⟨v,g⟩; exact ⟨_,times h g⟩
  neg_mem' := by
    rintro _ ⟨u,a,b,hb,hc,hx,hu⟩
    exact ⟨-u,-a,b,hb,hc,by rw [neg_mul,hx,Int.cast_neg],by rw [neg_mul,hu,Int.cast_neg]⟩

def reduce (n : ℕ) : domain n →+* ZMod n where
  toFun x := Classical.choose x.property
  map_zero' := unique (Classical.choose_spec (0 : domain n).property) (by simpa using integer n 0)
  map_one' := unique (Classical.choose_spec (1 : domain n).property) (by simpa using integer n 1)
  map_add' x y := unique (Classical.choose_spec (x+y).property)
    (plus (Classical.choose_spec x.property) (Classical.choose_spec y.property))
  map_mul' x y := unique (Classical.choose_spec (x*y).property)
    (times (Classical.choose_spec x.property) (Classical.choose_spec y.property))

theorem fractions (n : ℕ) (_hn : 1 ≤ n) :
    (∀ x : ℚ, x ∈ domain n ↔ ∃ a b : ℤ, b ≠ 0 ∧ IsCoprime b (n : ℤ) ∧ x = (a:ℚ)/b) ∧
    (∀ x : domain n, ∀ a b : ℤ, b ≠ 0 → IsCoprime b (n : ℤ) → x.val = (a:ℚ)/b →
      reduce n x = (a : ZMod n) * (b : ZMod n)⁻¹) ∧
    (∃ x y z : domain 1000, x.val = 1/7 ∧ y.val = 1/3 ∧ z.val = 10/21 ∧
      x+y = z ∧ reduce 1000 x = 143 ∧ reduce 1000 y = 667 ∧ reduce 1000 z = 810) := by
  refine ⟨fun x => ⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨_,a,b,hb,hc,h,_⟩
    exact ⟨a,b,hb,hc,(eq_div_iff (by exact_mod_cast hb)).mpr h⟩
  · rintro ⟨a,b,hb,hc,rfl⟩
    exact ⟨_,quotient n a b hb hc⟩
  · intro x a b hb hc he
    exact unique (Classical.choose_spec x.property) (he.symm ▸ quotient n a b hb hc)
  · have h : Graph 1000 (1/7) 143 := ⟨1,7,by decide,
      (ZMod.isUnit_intCast_iff_isCoprime _ _).mp (by exact ⟨⟨7,143,by decide,by decide⟩,by decide⟩) |>.symm,
      by norm_num,by decide⟩
    have k : Graph 1000 (1/3) 667 := ⟨1,3,by decide,
      (ZMod.isUnit_intCast_iff_isCoprime _ _).mp (by exact ⟨⟨3,667,by decide,by decide⟩,by decide⟩) |>.symm,
      by norm_num,by decide⟩
    let x : domain 1000 := ⟨_,143,h⟩
    let y : domain 1000 := ⟨_,667,k⟩
    have hx : reduce 1000 x = 143 := unique (Classical.choose_spec x.property) h
    have hy : reduce 1000 y = 667 := unique (Classical.choose_spec y.property) k
    refine ⟨x,y,x+y,rfl,rfl,?_,rfl,hx,hy,?_⟩
    · change (1:ℚ)/7 + 1/3 = 10/21
      norm_num
    · rw [map_add,hx,hy]
      decide

end
end Arche.Lessons.Astra.ClaimsRingResiduesClasses2.Fractions
