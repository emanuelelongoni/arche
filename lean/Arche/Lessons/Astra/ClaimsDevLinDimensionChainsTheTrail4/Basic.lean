import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail4.Basic

def act (a b c d : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (a*p.1+b*p.2,c*p.1+d*p.2)

theorem basic (a b c d : ℤ) :
    let f := act a b c d
    let n := a*d-b*c
    (∀ y, f (f y) - (a+d) • f y + n • y = 0) ∧
    (∀ y, n • y ∈ Set.range f) ∧
    (Function.Injective f ↔ n ≠ 0) ∧
    (Function.Bijective f ↔ n = 1 ∨ n = -1) := by
  intro f n
  let g := act d (-b) (-c) a
  have fg (y : ℤ × ℤ) : f (g y) = n • y := by
    ext <;> simp [f,g,n,act] <;> ring
  have gf (y : ℤ × ℤ) : g (f y) = n • y := by
    ext <;> simp [f,g,n,act] <;> ring
  have inj : Function.Injective f ↔ n ≠ 0 := by
    constructor
    · intro i hn
      have zero (y) : g y = 0 := i (by rw [fg,hn,zero_smul]; simp [f,act]; rfl)
      have h₁ := zero (1,0)
      have h₂ := zero (0,1)
      simp [g,act] at h₁ h₂
      have e := i (show f (1,0) = f 0 by simp [f,act,h₁.2,h₂.2])
      simp at e
    · intro hn x y e
      have h := congrArg g e
      rw [gf,gf] at h
      exact smul_right_injective _ hn h
  refine ⟨?_,fun y => ⟨g y,fg y⟩,inj,?_⟩
  · intro y
    ext <;> simp [f,n,act] <;> ring
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.2 (1,0)
    obtain ⟨y,hy⟩ := h.2 (0,1)
    have dvd : n ∣ 1 := by
      refine ⟨x.1*y.2-x.2*y.1,?_⟩
      calc
        (1 : ℤ) = (f x).1 * (f y).2 - (f x).2 * (f y).1 := by simp [hx,hy]
        _ = _ := by simp [n,f,act]; ring
    exact Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr dvd)
  · intro hn
    refine ⟨inj.mpr (by omega), fun y => ?_⟩
    rcases hn with hp|hm
    · exact ⟨g y,by rw [fg,hp,one_smul]⟩
    · exact ⟨g (-y), by rw [fg,hm,neg_one_smul,neg_neg]⟩

end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail4.Basic
