import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup2.Geometry

open Equiv Complex
open scoped RealInnerProductSpace Real
noncomputable section

/-- Mirror in the real line through the origin spanned by u. -/
def mirror (u : ℂ) : Perm ℂ := (Submodule.span ℝ ({u} : Set ℂ)).reflection.toEquiv

def turn (a : ℂ) : Perm ℂ where
  toFun z := a + I * (z-a)
  invFun z := a - I * (z-a)
  left_inv z := by ring_nf; simp [I_sq]
  right_inv z := by ring_nf; simp [I_sq]

lemma half (a z : ℂ) : (turn a ^ 2) z = 2*a-z := by
  rw [sq,Perm.mul_apply]
  change a + I*(a + I*(z-a)-a) = _
  rw [add_sub_cancel_left,← mul_assoc,I_mul_I]
  ring

lemma order (a : ℂ) : orderOf (turn a) = 4 := by
  apply orderOf_eq_prime_pow (p:=2) (n:=1)
  · change turn a ^ 2 ≠ 1
    intro eq
    have := half a (a+1)
    rw [eq,Perm.one_apply] at this
    have h := congrArg Complex.re this
    simp at h
    linarith
  · change turn a ^ (2*2) = 1
    rw [pow_mul,sq]
    apply Perm.ext
    intro z
    rw [Perm.mul_apply,half,half,Perm.one_apply]
    ring

lemma comp : mirror (1+I) * mirror 1 = turn 0 := by
  apply Perm.ext
  intro z
  have hn : ‖(1+I : ℂ)‖^2 = 2 := by rw [← normSq_eq_norm_sq,normSq_apply]; simp; norm_num
  change (Submodule.span ℝ ({1+I} : Set ℂ)).reflection
    ((Submodule.span ℝ ({1} : Set ℂ)).reflection z) = 0 + I*(z-0)
  rw [Submodule.reflection_singleton_apply,Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq,hn,Complex.inner,two_smul]
  apply Complex.ext <;> simp

theorem two_mirrors :
    (1+I : ℂ) ≠ 0 ∧ (1 : ℂ) ≠ 0 ∧
    (∀ u : ℂ, (mirror u)⁻¹ = mirror u) ∧
    mirror (1+I) * mirror 1 = turn 0 ∧
    (∀ z : ℂ, turn 0 z = exp (π / 2 * I) * z) ∧ (turn 0)⁻¹ ≠ turn 0 := by
  refine ⟨?_,one_ne_zero,fun _ => rfl,comp,?_,?_⟩
  · intro h
    have := congrArg Complex.re h
    simp at this
  · intro z
    change 0+I*(z-0) = _
    simp [exp_pi_div_two_mul_I]
  · intro h
    have e : turn 0 ^ 2 = 1 := by rw [sq]; simpa only [h] using inv_mul_cancel (turn 0)
    have := orderOf_dvd_of_pow_eq_one e
    rw [order] at this
    contradiction

private lemma evens (x : ℤ) : x ∈ AddSubgroup.closure ({6,10} : Set ℤ) ↔ Even x := by
  let K := AddSubgroup.closure ({6,10} : Set ℤ)
  constructor
  · intro h
    have le : K ≤ AddSubgroup.zmultiples (2 : ℤ) := by
      rw [show K = _ from rfl,AddSubgroup.closure_le]
      rintro y (rfl|hy)
      · exact ⟨3,rfl⟩
      · change y = 10 at hy
        subst y
        exact ⟨5,rfl⟩
    obtain ⟨k,hk⟩ := le h
    exact ⟨k,by rw [← hk]; simp;ring⟩
  · rintro ⟨k,rfl⟩
    have six : (6 : ℤ) ∈ K := AddSubgroup.subset_closure (by simp)
    have ten : (10 : ℤ) ∈ K := AddSubgroup.subset_closure (by simp)
    have two : (2 : ℤ) ∈ K := K.sub_mem (K.add_mem six six) ten
    rw [show k+k = k • (2 : ℤ) by simp;ring]
    exact K.zsmul_mem two k

def adjacent (n : ℕ) : Set (Perm (Fin n)) :=
  {σ | ∃ i j : Fin n, j.val = i.val + 1 ∧ σ = swap i j}

lemma neighbors (n : ℕ) : Subgroup.closure (adjacent n) = ⊤ := by
  cases n with
  | zero =>
    apply top_unique
    intro σ _
    rw [Subsingleton.elim σ 1]
    exact one_mem _
  | succ n =>
    have h := Subgroup.closure_eq_top_of_mclosure_eq_top (Perm.mclosure_swap_castSucc_succ n)
    apply top_unique
    rw [← h]
    apply Subgroup.closure_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castSucc,i.succ,rfl,rfl⟩

theorem table :
    (∀ x : ℤ, x ∈ AddSubgroup.closure ({6,10} : Set ℤ) ↔ Even x) ∧
    (∀ n : ℕ, Subgroup.closure (adjacent n) = ⊤) ∧
    (∀ a : ℂ, (∀ z, turn a z = a + exp (π/2*I)*(z-a)) ∧
      Nat.card (Subgroup.closure {turn a}) = 4) ∧
    (∀ (G : Type*) [Group G], Subgroup.closure (∅ : Set G) = ⊥) := by
  refine ⟨evens,neighbors,fun a => ⟨?_,?_⟩,fun _ _ => Subgroup.closure_empty⟩
  · intro z
    rw [exp_pi_div_two_mul_I]
    rfl
  · rw [← Subgroup.zpowers_eq_closure,Nat.card_zpowers,order]

end
end Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup2.Geometry
