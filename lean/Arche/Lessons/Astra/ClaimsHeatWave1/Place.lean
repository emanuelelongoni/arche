import Mathlib
namespace Arche.Lessons.Astra.ClaimsHeatWave1.Place
open MeasureTheory Set Real Filter Topology
noncomputable section

open Function

def periods (F : ℝ → ℝ) : AddSubgroup ℝ where
  carrier := {x | Periodic F x}
  zero_mem' := by show Periodic F 0; intro; simp
  add_mem' := fun ha hb => Periodic.add_period ha hb
  neg_mem' := fun ha => Periodic.neg ha

theorem certificate (x : ℝ) (F : ℝ → ℝ) (hc : Continuous F)
    (ho : ∀ s, F (-s) = -F s) (hp : Periodic F 2) :
    (Irrational x → (∀ t, F (x+t) + F (x-t) = 0) → F = 0) ∧
    (∀ p q : ℕ, 0 < q → p.Coprime q → x = p/q →
      ((∀ t, F (x+t) + F (x-t) = 0) ↔ Periodic F (2/q))) := by
  have shift : (∀ t, F (x+t) + F (x-t) = 0) ↔ Periodic F (2*x) := by
    constructor
    · intro h s
      have e := h (s+x)
      rw [show x-(s+x) = -s by ring, ho, show x+(s+x) = s+2*x by ring] at e
      linarith
    · intro h t
      rw [show x+t = (t-x)+2*x by ring, h, show x-t = -(t-x) by ring, ho, add_neg_cancel]
  rw [shift]
  constructor
  · intro irr h
    have dense : Dense (periods F : Set ℝ) := by
      have h' : Irrational (2*x/2) := by rwa [show 2*x/2 = x by ring]
      apply (dense_addSubgroupClosure_pair_iff.mpr h').mono
      rw [SetLike.coe_subset_coe, AddSubgroup.closure_le, pair_subset_iff]
      exact ⟨h,hp⟩
    have f0 := ho 0
    rw [neg_zero] at f0
    have sub : (periods F : Set ℝ) ⊆ {y | F y = 0} := by
      intro y hy
      have e := (show Periodic F y from hy) 0
      rw [zero_add] at e
      show F y = 0
      linarith
    exact funext fun y => closure_minimal sub (isClosed_eq hc continuous_const) (dense y)
  intro p q hq cop hx
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  subst x
  constructor
  · intro h
    obtain ⟨a,b,e⟩ := Nat.isCoprime_iff_coprime.mpr cop
    have ec : (a:ℝ)*p + b*q = 1 := by exact_mod_cast e
    have w := (h.zsmul a).add_period (hp.zsmul b)
    rw [zsmul_eq_mul, zsmul_eq_mul, show (a:ℝ)*(2*(p/(q:ℝ)))+b*2 = 2/q by
      field_simp
      linarith [ec]] at w
    exact w
  · intro h
    convert h.nsmul p using 1
    rw [nsmul_eq_mul]
    ring

end
end Arche.Lessons.Astra.ClaimsHeatWave1.Place
