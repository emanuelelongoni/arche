import Mathlib

namespace Arche.Lessons.Astra.NtPlacesNumbers3.Shared
noncomputable section

/-- Coordinates on the integral span of 1, θ, θ² with θ³ = 6. -/
@[ext] structure E where
  a : ℤ
  b : ℤ
  c : ℤ

def mul (u v : E) : E :=
  ⟨u.a*v.a + 6*(u.b*v.c+u.c*v.b),u.b*v.a + u.a*v.b + 6*u.c*v.c,
    u.c*v.a + u.b*v.b + u.a*v.c⟩
def sc (d : ℤ) (u : E) : E := ⟨d*u.a,d*u.b,d*u.c⟩
def add (u v : E) : E := ⟨u.a+v.a,u.b+v.b,u.c+v.c⟩
def N (u : E) : ℤ := u.a^3+6*u.b^3+36*u.c^3-18*u.a*u.b*u.c
def ev (u : E) (r : ℤ) := u.a+u.b*r+u.c*r^2

def adj (u : E) : E := ⟨u.a^2-6*u.b*u.c,6*u.c^2-u.a*u.b,u.b^2-u.a*u.c⟩

lemma N_mul (u v : E) : N (mul u v) = N u * N v := by
  simp only [N,mul]
  ring

lemma N_sc (d : ℤ) (v : E) : N (sc d v) = d^3*N v := by
  simp only [N,sc]
  ring

lemma asso (v w q : E) : mul v (mul w q) = mul (mul v w) q := by
  ext <;> simp only [mul] <;> ring

lemma distrib (v w q : E) : mul v (add w q) = add (mul v w) (mul v q) := by
  ext <;> simp only [mul,add] <;> ring

lemma sc_right (n : ℤ) (v w : E) : mul v (sc n w) = sc n (mul v w) := by
  ext <;> simp only [mul,sc] <;> ring

lemma sc_sc (m n : ℤ) (v : E) : sc m (sc n v) = sc n (sc m v) := by
  ext <;> simp only [sc] <;> ring

lemma sc_sum (n : ℤ) (v w : E) : add (sc n v) (sc n w) = sc n (add v w) := by
  ext <;> simp only [sc,add] <;> ring

example : N ⟨-2,3,-1⟩ = 10 := by decide

end
end Arche.Lessons.Astra.NtPlacesNumbers3.Shared
