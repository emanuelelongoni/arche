import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Finset.Card

namespace Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check06
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

open QuotientGroup
variable {G : Type*} [Group G] (N M : Subgroup G) [N.Normal] [M.Normal]

local instance imageNormal : (M.map (mk' N)).Normal :=
  Subgroup.Normal.map inferInstance _ (mk'_surjective N)

def ψ := (mk' (M.map (mk' N))).comp (mk' N)

lemma onto : Function.Surjective (ψ N M) :=
  (mk'_surjective _).comp (mk'_surjective N)

lemma kernel (h : N ≤ M) : (ψ N M).ker = M := by
  ext a
  change ((mk' N a : (G ⧸ N) ⧸ M.map (mk' N)) = 1) ↔ a ∈ M
  rw [eq_one_iff]
  constructor
  · rintro ⟨m,hm,e⟩
    have d : m⁻¹*a ∈ N := QuotientGroup.eq.mp e
    simpa using M.mul_mem hm (h d)
  · exact fun ha => ⟨a,ha,rfl⟩

-- In ℤ with N = 30ℤ and M = 6ℤ the first quotient has 30 residues,
-- its subgroup has five and reduction modulo 6 has six.
def residues (d : ℕ) := (Finset.range 30).image (· % d)
def middle := (Finset.range 30).filter (fun x => 6 ∣ x)

theorem certificate (h : N ≤ M) :
    (∀ a, ψ N M a = 1 ↔ mk' N a ∈ M.map (mk' N)) ∧
    (∀ m ∈ M, ∀ n ∈ N, m*n ∈ M) ∧ (ψ N M).ker = M ∧
    Nonempty (G ⧸ M ≃* (G ⧸ N) ⧸ M.map (mk' N)) ∧
    (1 ∈ residues 30 ∧ 1 ∉ middle ∧ 6 ∈ middle ∧ 6 % 30 ≠ 0 ∧
      (residues 30).card = 30 ∧ middle.card = 5 ∧ (residues 6).card = 6 ∧
      (∀ a : ℤ, (6 : ℤ) ∣ a % 30 ↔ 6 ∣ a) ∧
      -- C₆, m = 0, N = {0,3}, M = {0,2,4}. Both are normal by commutativity.
      (0+3)%6 ∉ ({0,2,4} : Finset ℕ)) := by
  refine ⟨fun a => eq_one_iff _, fun _ hm _ hn => M.mul_mem hm (h hn), kernel N M h,
    ⟨(quotientMulEquivOfEq (kernel N M h).symm).trans
      (quotientKerEquivOfSurjective (ψ N M) (onto N M))⟩, ?_⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
  intro a
  omega
#print axioms certificate
end Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check06
