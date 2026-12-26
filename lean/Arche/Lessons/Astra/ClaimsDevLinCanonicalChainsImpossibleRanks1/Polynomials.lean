import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks1.Polynomials

open MvPolynomial Module LinearMap
noncomputable section

abbrev P := MvPolynomial (Fin 2) ℝ
abbrev V := restrictTotalDegree (Fin 2) ℝ 2
abbrev x : P := X 0
abbrev y : P := X 1

def q (a b c d e f : ℝ) : P :=
  C a + C b*x + C c*y + C d*x^2 + C e*(x*y) + C f*y^2

lemma q_mem (a b c d e f : ℝ) : q a b c d e f ∈ V := by
  rw [V, mem_restrictTotalDegree, q]
  repeat' first | apply (totalDegree_add _ _).trans; apply max_le
                | apply (totalDegree_mul _ _).trans; simp [x,y]
                | simp

lemma expand_q (p : P) (hp : p ∈ V) :
    ∃ a b c d e f, p = q a b c d e f := by
  rw [V, mem_restrictTotalDegree] at hp
  rw [p.as_sum]
  apply Finset.sum_induction _ (fun z : P => ∃ a b c d e f, z = q a b c d e f)
  · rintro _ _ ⟨a,b,c,d,e,f,rfl⟩ ⟨i,j,k,l,m,n,rfl⟩
    exact ⟨a+i,b+j,c+k,d+l,e+m,f+n,by simp [q]; ring⟩
  · exact ⟨0,0,0,0,0,0,by simp [q]⟩
  · intro s hs
    have h := (le_totalDegree hs).trans hp
    rw [s.sum_fintype _ (by simp), Fin.sum_univ_two] at h
    rw [monomial_eq, s.prod_fintype _ (by simp), Fin.prod_univ_two]
    generalize p.coeff s = t
    have h₀ : s 0 ≤ 2 := by omega
    have h₁ : s 1 ≤ 2 := by omega
    interval_cases h0 : s 0 <;> interval_cases h1 : s 1 <;> try omega
    · exact ⟨t,0,0,0,0,0,by simp [q]⟩
    · exact ⟨0,0,t,0,0,0,by simp [q,y]⟩
    · exact ⟨0,0,0,0,0,t,by simp [q,y]⟩
    · exact ⟨0,t,0,0,0,0,by simp [q,x]⟩
    · exact ⟨0,0,0,0,t,0,by simp [q,x,y]⟩
    · exact ⟨0,0,0,t,0,0,by simp [q,x]⟩

def D (t : ℝ) : Module.End ℝ P :=
  (pderiv 0).toLinearMap + t • (pderiv 1).toLinearMap

lemma D_q (t a b c d e f : ℝ) :
    D t (q a b c d e f) = q (b+t*c) (2*d+t*e) (e+2*t*f) 0 0 0 := by
  change pderiv 0 (q a b c d e f) + t • pderiv 1 (q a b c d e f) = _
  simp [q, x, y, pderiv_X, map_ofNat,
    Algebra.smul_def, algebraMap_eq]
  ring

def aff : (ℝ × ℝ × ℝ) →ₗ[ℝ] P where
  toFun v := q v.1 v.2.1 v.2.2 0 0 0
  map_add' := by intro v w; simp [q]; ring
  map_smul' := by intro r v; simp [q, smul_eq_C_mul]; ring

lemma aff_inj : Function.Injective aff := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a,b,c⟩ h
  change q a b c 0 0 0 = 0 at h
  have h₀ := congrArg (MvPolynomial.eval ![(0:ℝ),0]) h
  have h₁ := congrArg (MvPolynomial.eval ![(1:ℝ),0]) h
  have h₂ := congrArg (MvPolynomial.eval ![(0:ℝ),1]) h
  simp [q,x,y] at h₀ h₁ h₂
  simp [h₀, show b = 0 by linarith, show c = 0 by linarith]

def consts : ℝ →ₗ[ℝ] P := Algebra.linearMap ℝ P

theorem ranks (t : ℝ) :
    (∀ p ∈ V, D t p ∈ V) ∧
    finrank ℝ (LinearMap.range ((D t).domRestrict V)) = 3 ∧
    finrank ℝ (LinearMap.range ((D t ^ 2).domRestrict V)) = 1 ∧
    (D t ^ 3).domRestrict V = 0 := by
  have h₁ : LinearMap.range ((D t).domRestrict V) = LinearMap.range aff := by
    apply le_antisymm
    · rintro _ ⟨⟨p,hp⟩,rfl⟩
      obtain ⟨a,b,c,d,e,f,rfl⟩ := expand_q p hp
      exact ⟨(b+t*c,2*d+t*e,e+2*t*f), (D_q _ _ _ _ _ _ _).symm⟩
    · rintro _ ⟨⟨a,b,c⟩,rfl⟩
      refine ⟨⟨q 0 a 0 ((b-t*c)/2) c 0, q_mem ..⟩, ?_⟩
      change D t (q ..) = q a b c 0 0 0
      rw [D_q]
      congr 1 <;> ring
  have h₂ : LinearMap.range ((D t ^ 2).domRestrict V) = LinearMap.range consts := by
    apply le_antisymm
    · rintro _ ⟨⟨p,hp⟩,rfl⟩
      obtain ⟨a,b,c,d,e,f,rfl⟩ := expand_q p hp
      refine ⟨2*d+t*e+t*(e+2*t*f), ?_⟩
      change C _ = D t (D t (q a b c d e f))
      rw [D_q, D_q]
      simp [q]
    · rintro _ ⟨a,rfl⟩
      refine ⟨⟨q 0 0 0 (a/2) 0 0, q_mem ..⟩, ?_⟩
      change D t (D t (q 0 0 0 (a/2) 0 0)) = C a
      rw [D_q,D_q]
      simp [show 2 * (a/2) = a by ring,q]
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨a,b,c,d,e,f,rfl⟩ := expand_q p hp
    rw [D_q]
    exact q_mem ..
  · rw [h₁, finrank_range_of_inj aff_inj]
    simp
  · have hc : Function.Injective consts := C_injective _ _
    rw [h₂, finrank_range_of_inj hc, finrank_self]
  · apply LinearMap.ext
    rintro ⟨p,hp⟩
    obtain ⟨a,b,c,d,e,f,rfl⟩ := expand_q p hp
    change D t (D t (D t (q a b c d e f))) = 0
    rw [D_q,D_q,D_q]
    simp [q]

/-- Substitute y+s*x for the second variable. -/
def shear (s : ℝ) : P →ₐ[ℝ] P := aeval ![x, y+C s*x]

lemma shear_q (s a b c d e f : ℝ) :
    shear s (q a b c d e f) = q a (b+c*s) c (d+e*s+f*s^2) (e+2*f*s) f := by
  simp [shear, q, x, y, algebraMap_eq, map_ofNat]
  ring

theorem change_variables :
    shear (-1) x = x ∧ shear (-1) y = y-x ∧
    (∀ s p, p ∈ V → shear s p ∈ V ∧ shear (-s) (shear s p) = p) ∧
    (∀ p ∈ V, pderiv 0 (shear (-1) p) + pderiv 1 (shear (-1) p) =
      shear (-1) (pderiv 0 p)) := by
  refine ⟨by simp [shear,x], by simp [shear,x,y,sub_eq_add_neg], ?_, ?_⟩
  · intro s p hp
    obtain ⟨a,b,c,d,e,f,rfl⟩ := expand_q p hp
    rw [shear_q, shear_q]
    exact ⟨q_mem .., by congr 1 <;> ring⟩
  · intro p hp
    obtain ⟨a,b,c,d,e,f,rfl⟩ := expand_q p hp
    simp [shear,q,x,y,algebraMap_eq,pderiv_X]
    ring

theorem operators (p : P) :
    D 0 p = pderiv 0 p ∧ D 1 p = pderiv 0 p + pderiv 1 p := by
  simp [D]

theorem certificate :
    (∀ t : ℝ, (∀ p ∈ V, D t p ∈ V) ∧
      finrank ℝ (LinearMap.range ((D t).domRestrict V)) = 3 ∧
      finrank ℝ (LinearMap.range ((D t ^ 2).domRestrict V)) = 1 ∧
      (D t ^ 3).domRestrict V = 0) ∧
    (∀ p, D 0 p = pderiv 0 p ∧ D 1 p = pderiv 0 p + pderiv 1 p) ∧
    shear (-1) x = x ∧ shear (-1) y = y-x ∧
    (∀ s p, p ∈ V → shear s p ∈ V ∧ shear (-s) (shear s p) = p) ∧
    (∀ p ∈ V, pderiv 0 (shear (-1) p) + pderiv 1 (shear (-1) p) =
      shear (-1) (pderiv 0 p)) :=
  ⟨ranks, operators, change_variables⟩

end
end Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks1.Polynomials
