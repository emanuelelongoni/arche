import Mathlib
import Arche.Lessons.Rings.ZeroDivisors

namespace Arche.MixedTriangles
open ZeroDivisors

@[ext] structure T where
  a : ℤ
  u : ZMod 2
  b : ℤ
  deriving DecidableEq

instance : Add T := ⟨fun x y => ⟨x.a + y.a, x.u + y.u, x.b + y.b⟩⟩
instance : Neg T := ⟨fun x => ⟨-x.a, -x.u, -x.b⟩⟩
instance : Zero T := ⟨⟨0,0,0⟩⟩
instance : One T := ⟨⟨1,0,1⟩⟩
instance : Mul T := ⟨fun x y => ⟨x.a * y.a, x.a * y.u + x.u * y.b, x.b * y.b⟩⟩

private theorem sum (x y : T) : x + y = ⟨x.a+y.a, x.u+y.u, x.b+y.b⟩ := rfl
private theorem neg (x : T) : -x = ⟨-x.a,-x.u,-x.b⟩ := rfl
private theorem zero : (0 : T) = ⟨0,0,0⟩ := rfl
private theorem one : (1 : T) = ⟨1,0,1⟩ := rfl
private theorem prod (x y : T) : x * y = ⟨x.a*y.a,x.a*y.u+x.u*y.b,x.b*y.b⟩ := rfl

theorem addition (x y : T) : x + y = y + x := by
  ext <;> simp only [sum] <;> ring

instance mixedRing : Ring T := by
  apply Ring.ofMinimalAxioms
  all_goals
    intros
    ext <;> simp only [sum,neg,zero,one,prod,Int.cast_add,Int.cast_mul,Int.cast_one] <;> ring

theorem laws (x y z : T) :
    x + y = y + x ∧ x + y + z = x + (y + z) ∧ x + 0 = x ∧ x + -x = 0 ∧
    x * y * z = x * (y * z) ∧ 1 * x = x ∧ x * 1 = x ∧
    x * (y + z) = x * y + x * z ∧ (x + y) * z = x * z + y * z :=
  ⟨addition x y, add_assoc .., add_zero _, add_neg_cancel _, mul_assoc .., one_mul _, mul_one _,
    mul_add .., add_mul ..⟩

private theorem parity (a : ℤ) : (a : ZMod 2) = 0 ↔ 2 ∣ a := by
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd a 2

private theorem odd (a : ℤ) (h : ¬2 ∣ a) : (a : ZMod 2) = 1 :=
  (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ (mt (parity a).mp h)

private theorem twice : ∀ x : ZMod 2, x + x = 0 := by decide

theorem left (x : T) (hx : x ≠ 0) : romanLeft x ↔ 2 ∣ x.a ∨ x.b = 0 := by
  constructor
  · rintro ⟨_,y,hy,h⟩
    by_contra! hbad
    have ha := odd x.a hbad.1
    have hn : x.a ≠ 0 := fun e => hbad.1 (e ▸ dvd_zero _)
    have h1 : x.a * y.a = 0 := congrArg T.a h
    have h2 : (x.a : ZMod 2) * y.u + x.u * y.b = 0 := congrArg T.u h
    have h3 : x.b * y.b = 0 := congrArg T.b h
    have ya := (mul_eq_zero.mp h1).resolve_left hn
    have yb := (mul_eq_zero.mp h3).resolve_left hbad.2
    apply hy
    exact T.ext ya (by change y.u = 0; simpa [ha,yb] using h2) yb
  · intro h
    refine ⟨hx,?_⟩
    by_cases ha : 2 ∣ x.a
    · refine ⟨⟨0,1,0⟩,by decide,?_⟩
      ext <;> simp [prod,zero,(parity x.a).mpr ha]
    · refine ⟨⟨0,x.u,1⟩,fun e => one_ne_zero (show (1 : ℤ) = 0 from congrArg T.b e),?_⟩
      ext <;> simp [prod,zero,odd x.a ha,h.resolve_left ha,twice]

theorem right (x : T) (hx : x ≠ 0) : romanRight x ↔ 2 ∣ x.b ∨ x.a = 0 := by
  constructor
  · rintro ⟨_,y,hy,h⟩
    by_contra! hbad
    have hb := odd x.b hbad.1
    have hn : x.b ≠ 0 := fun e => hbad.1 (e ▸ dvd_zero _)
    have h1 : y.a * x.a = 0 := congrArg T.a h
    have h2 : (y.a : ZMod 2) * x.u + y.u * x.b = 0 := congrArg T.u h
    have h3 : y.b * x.b = 0 := congrArg T.b h
    have ya := (mul_eq_zero.mp h1).resolve_right hbad.2
    have yb := (mul_eq_zero.mp h3).resolve_right hn
    apply hy
    exact T.ext ya (by change y.u = 0; simpa [hb,ya] using h2) yb
  · intro h
    refine ⟨hx,?_⟩
    by_cases hb : 2 ∣ x.b
    · refine ⟨⟨0,1,0⟩,by decide,?_⟩
      ext <;> simp [prod,zero,(parity x.b).mpr hb]
    · refine ⟨⟨1,x.u,0⟩,fun e => one_ne_zero (show (1 : ℤ) = 0 from congrArg T.a e),?_⟩
      ext <;> simp [prod,zero,odd x.b hb,h.resolve_left hb,twice]

theorem classify (x : T) (hx : x ≠ 0) :
    (romanLeft x ↔ 2 ∣ x.a ∨ x.b = 0) ∧
    (romanRight x ↔ 2 ∣ x.b ∨ x.a = 0) ∧
    (romanLeft x ∧ romanRight x ↔ x.a * x.b = 0 ∨ (2 ∣ x.a ∧ 2 ∣ x.b)) := by
  refine ⟨left x hx,right x hx,?_⟩
  rw [left x hx, right x hx, mul_eq_zero]
  have h1 : x.a = 0 → 2 ∣ x.a := by rintro h; rw [h]; exact dvd_zero _
  have h2 : x.b = 0 → 2 ∣ x.b := by rintro h; rw [h]; exact dvd_zero _
  tauto

theorem exception :
    (2 ∣ (0 : T).a ∧ 2 ∣ (0 : T).b) ∧ (0 : T).a = 0 ∧ (0 : T).b = 0 ∧ (0 : T).a*(0 : T).b = 0 ∧ ¬ romanLeft (0 : T) ∧ ¬ romanRight (0 : T) :=
  ⟨⟨dvd_zero _,dvd_zero _⟩,rfl,rfl,rfl,fun h => h.1 rfl,fun h => h.1 rfl⟩

theorem answer (x : T) :
    (x = 0 → ¬ romanLeft x ∧ ¬ romanRight x) ∧
    (x ≠ 0 → (romanLeft x ↔ 2 ∣ x.a ∨ x.b = 0) ∧
      (romanRight x ↔ 2 ∣ x.b ∨ x.a = 0) ∧
      (romanLeft x ∧ romanRight x ↔ x.a * x.b = 0 ∨ (2 ∣ x.a ∧ 2 ∣ x.b))) := by
  refine ⟨?_,classify x⟩
  rintro rfl
  exact exception.2.2.2.2

theorem examples :
    (⟨2,1,3⟩ : T) * ⟨0,1,0⟩ = 0 ∧
    (⟨0,1,0⟩ : T) * ⟨2,1,3⟩ = ⟨0,1,0⟩ ∧
    (⟨1,1,0⟩ : T) * ⟨0,1,1⟩ = 0 ∧
    (⟨0,1,0⟩ : T) * ⟨1,1,0⟩ = 0 ∧
    romanLeft (⟨2,1,3⟩ : T) ∧ ¬ romanRight (⟨2,1,3⟩ : T) ∧
    romanLeft (⟨1,1,0⟩ : T) ∧ romanRight (⟨1,1,0⟩ : T) := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩
  · exact (left _ (by decide)).mpr (by decide)
  · exact mt (right _ (by decide)).mp (by decide)
  · exact (left _ (by decide)).mpr (by decide)
  · exact (right _ (by decide)).mpr (by decide)

end Arche.MixedTriangles
