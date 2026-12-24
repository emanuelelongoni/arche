import Mathlib
namespace Arche.Lessons.Invariants.Separate
noncomputable section
open MvPolynomial Finset
variable {K σ G : Type*} [Field K] [Fintype σ] [Group G]
local notation "V" => σ → K
local notation "R" => MvPolynomial σ K

lemma interpolate (S T : Finset (V)) (hd : ∀ a ∈ S, a ∉ T) :
    ∃ p : R, (∀ a ∈ S, eval a p = 1) ∧ (∀ b ∈ T, eval b p = 0) := by
  classical
  let E := S ∪ T
  have pair (a b : V) : ∃ q : R, b ≠ a → eval a q = 1 ∧ eval b q = 0 := by
    by_cases h : b = a
    · exact ⟨0, fun hn => False.elim (hn h)⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm h)
    exact ⟨(X i - C (b i)) * C (a i - b i)⁻¹, fun _ => by simp [sub_ne_zero.mpr hi]⟩
  choose q hq using pair
  let d := fun a => ∏ b ∈ E.erase a, q a b
  have diag (a : V) : eval a (d a) = 1 := by
    unfold d
    rw [map_prod]
    exact prod_eq_one fun b hb => (hq a b (mem_erase.mp hb).1).1
  have off (a b : V) (hb : b ∈ E) (hn : b ≠ a) : eval b (d a) = 0 := by
    unfold d
    rw [map_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨hn,hb⟩) (hq a b hn).2
  refine ⟨∑ a ∈ S, d a, ?_, ?_⟩
  · intro a ha
    rw [map_sum, sum_eq_single_of_mem a ha, diag]
    exact fun b _ hn => off b a (mem_union_left _ ha) hn.symm
  · intro b hb
    rw [map_sum]
    exact sum_eq_zero fun a ha => off a b (mem_union_right _ hb)
      (fun e => hd a ha (e ▸ hb))

variable (ρ : G →* ((σ → K) ≃ₗ[K] (σ → K)))

def M (g : G) : Matrix σ σ K := by
  classical
  exact LinearMap.toMatrix' (ρ g⁻¹).toLinearMap

def act (g : G) : R →ₐ[K] R :=
  aeval fun i => ∑ j, C (M ρ g i j) * X j

lemma atPoint (g : G) (v : V) (p : R) :
    eval v (act ρ g p) = eval (ρ g⁻¹ v) p := by
  classical
  have e : (aeval v).comp (act ρ g) = aeval (ρ g⁻¹ v) := by
    ext i
    simp only [act, AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply]
    exact congrFun (LinearMap.toMatrix'_mulVec (ρ g⁻¹).toLinearMap v) i
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using DFunLike.congr_fun e p

lemma compose (h g : G) : (act ρ h).comp (act ρ g) = act ρ (h*g) := by
  classical
  have e : M ρ (h*g) = M ρ g * M ρ h := by
    unfold M
    rw [mul_inv_rev, map_mul]
    exact LinearMap.toMatrix'_comp _ _
  ext i
  simp only [AlgHom.comp_apply, act, aeval_X, map_sum, map_mul, aeval_C,
    algebraMap_eq, e, Matrix.mul_apply, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- ring.invariants.separate.proof. Interpolate on the disjoint orbits
and multiply all formal translates, in arbitrary characteristic. -/
theorem separate [Fintype G] (v w : V) (hne : ∀ g, ρ g v ≠ w) :
    ∃ F : R, (∀ h, act ρ h F = F) ∧ eval v F = 1 ∧ eval w F = 0 := by
  classical
  let S := fun x => univ.image fun g => ρ g x
  have hd : ∀ a ∈ S v, a ∉ S w := by
    intro a ha hb
    obtain ⟨g,_,rfl⟩ := mem_image.mp ha
    obtain ⟨h,_,he⟩ := mem_image.mp hb
    apply hne (h⁻¹*g)
    rw [map_mul, mul_apply_eq_comp, ← he, ← mul_apply_eq_comp, ← map_mul]
    simp
  obtain ⟨p,hv,hw⟩ := interpolate _ _ hd
  refine ⟨∏ g, act ρ g p, ?_, ?_, ?_⟩
  · intro h
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g =>
      DFunLike.congr_fun (compose ρ h g) p
  · rw [map_prod]
    exact prod_eq_one fun g _ => (atPoint ρ g v p).trans
      (hv _ (mem_image.mpr ⟨g⁻¹,mem_univ _,rfl⟩))
  · rw [map_prod]
    exact prod_eq_zero (mem_univ (1 : G)) ((atPoint ρ 1 w p).trans
      (hw _ (mem_image.mpr ⟨1⁻¹,mem_univ _,rfl⟩)))
end
end Arche.Lessons.Invariants.Separate
