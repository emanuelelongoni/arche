import Mathlib

namespace Arche.Lessons.Astra.ClaimsRank1.Bilinear
noncomputable section

structure Term (K : Type) where
  u : K
  v : K
  s : K
  t : K
  p : K
  q : K

def Term.apply {K : Type} [Field K] (T : Term K) (a b c d : K) : K × K :=
  let m := (T.u*a+T.v*b)*(T.s*c+T.t*d)
  (T.p*m,T.q*m)

def Two {K : Type} [Field K] (F : K → K → K → K → K × K) :=
  ∃ P Q : Term K, ∀ a b c d, F a b c d = P.apply a b c d + Q.apply a b c d

def pair (r : ℝ) (a b c d : ℝ) := (a*c+r*(b*d),a*d+b*c)

/-- Kill one factor. The two remaining output vectors are proportional. -/
lemma kill {r : ℝ} (hr : r ≤ 0) (P Q : Term ℝ)
    (h : ∀ a b c d, pair r a b c d = P.apply a b c d + Q.apply a b c d) :
    P.v = 0 := by
  let x := P.v
  let y := -P.u
  have e : P.u*x + P.v*y = 0 := by dsimp [x,y];ring
  have h1 := h x y 1 0
  have h2 := h x y 0 1
  simp [pair,Term.apply,e,Prod.ext_iff] at h1 h2
  have det : x*x = r*y*y := by
    calc
      x*x = (Q.p * ((Q.u*x+Q.v*y)*Q.s)) * (Q.q * ((Q.u*x+Q.v*y)*Q.t)) :=
        congrArg₂ (· * ·) h1.1 h2.2
      _ = (Q.p * ((Q.u*x+Q.v*y)*Q.t)) * (Q.q * ((Q.u*x+Q.v*y)*Q.s)) := by ring
      _ = r*y*y := congrArg₂ (· * ·) h2.1.symm h1.2.symm
  change x = 0
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hr (sq_nonneg y)]

lemma lower {r : ℝ} (hr : r ≤ 0) : ¬ Two (pair r) := by
  rintro ⟨P,Q,h⟩
  have hp := kill hr P Q h
  have hq := kill hr Q P (fun a b c d => (h a b c d).trans (add_comm _ _))
  simpa [pair,Term.apply,hp,hq] using h 0 1 1 0

theorem complexThree :
    (∃ P Q U : Term ℝ, ∀ a b c d : ℝ, (a*c-b*d,a*d+b*c) =
      P.apply a b c d + Q.apply a b c d + U.apply a b c d) ∧
    ¬ Two (fun a b c d : ℝ => (a*c-b*d,a*d+b*c)) ∧
    Two (fun a b c d : ℂ => (a*c-b*d,a*d+b*c)) := by
  refine ⟨⟨⟨1,0,1,0,1,-1⟩,⟨0,1,0,1,-1,-1⟩,⟨1,1,1,1,0,1⟩,?_⟩,?_,?_⟩
  · intro a b c d
    ext <;> simp [Term.apply] <;> ring
  · simpa [Two,pair,sub_eq_add_neg] using lower (r := -1) (by norm_num)
  refine ⟨⟨1,Complex.I,1,Complex.I,1/2,-Complex.I/2⟩,
    ⟨1,-Complex.I,1,-Complex.I,1/2,Complex.I/2⟩,?_⟩
  intro a b c d
  apply Prod.ext <;> simp [Term.apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem limitTwo :
    (¬ Two (fun a b c d : ℝ => (a*c,a*d+b*c))) ∧
    ∀ t : ℝ, t ≠ 0 → Two (fun a b c d : ℝ => (a*c,a*d+b*c+t*b*d)) := by
  refine ⟨by simpa [Two,pair] using lower (r := 0) le_rfl,?_⟩
  intro t ht
  refine ⟨⟨1,0,1,0,1,-1/t⟩,⟨1,t,1,t,0,1/t⟩,?_⟩
  intro a b c d
  apply Prod.ext <;> simp [Term.apply] <;> field_simp <;> ring
end
end Arche.Lessons.Astra.ClaimsRank1.Bilinear
