import Arche.Lessons.Astra.ProbSharingHardQuestions1.Sampling

/-! The construction of prob.sharing.every-rule. -/

namespace Arche.Lessons.Astra.ProbSharingHardQuestions1.EveryRule

open Arche.Lessons.FiniteChance Space Entropy Finset Gain Shared Sampling
open scoped Classical
noncomputable section

variable {P Ω G : Type} [Fintype P] [DecidableEq P] [Fintype Ω] [AddCommGroup G] [Fintype G]

variable (Γ : Rule P) (p : Law Ω) (S : Ω → G)

theorem prescribed (B : Finset P) (hB : ¬ Γ.allowed B) (s : G) (y : Lists Γ G) :
    jointMass (extension Γ p S) s (visible B y) = mass p S s *
      ∏ A : GroupIndex Γ, ((Fintype.card G : ℝ) ^ (A.val ∩ B).card)⁻¹ := by
  rw [conditional Γ p S _ rfl]
  congr 1
  refine prod_congr rfl fun A _ => ?_
  obtain ⟨q,hq⟩ := Groups.missing A B hB
  have h := Rows.uniform s q (B.subtype (· ∈ A.val)) (by simpa using hq) (y A)
  unfold visible
  simpa only [mem_subtype,card_subtype,filter_mem_eq_inter,inter_comm B] using h

omit [Fintype Ω] [Fintype G] in
/-- Agreement of every share in B is exactly agreement on A ∩ B in each row. -/
theorem same_view (B : Finset P) (u v : Outcome Γ S) :
    view (shares Γ S) B u = view (shares Γ S) B v ↔
      ∀ A : GroupIndex Γ, visible B (fun C => (v.2 C).val) A (u.2 A).val := by
  rw [view_eq]
  constructor
  · intro h A i hi
    exact congrFun (h i.val hi) ⟨A,i.property⟩
  · intro h i hi
    funext A
    exact h A.val ⟨i,A.property⟩ hi

/-- Independence for all view values, including those outside the range. -/
theorem privacy (B : Finset P) (hB : ¬ Γ.allowed B) (s : G) (x : ∀ i : P, Option (Share Γ G i)) :
    mass (extension Γ p S) (pair (secret Γ S) (view (shares Γ S) B)) (s,x) =
      mass (extension Γ p S) (secret Γ S) s * mass (extension Γ p S) (view (shares Γ S) B) x := by
  by_cases hx : ∃ z, view (shares Γ S) B z = x
  · obtain ⟨z,rfl⟩ := hx
    let K := ∏ A : GroupIndex Γ, ((Fintype.card G : ℝ) ^ (A.val ∩ B).card)⁻¹
    have he (g : G) : mass (extension Γ p S) (pair (secret Γ S) (view (shares Γ S) B))
        (g, view (shares Γ S) B z) = mass p S g * K := by
      simpa only [mass,pair, Prod.mk.injEq, same_view, jointMass, K] using
        prescribed Γ p S B hB g (fun A => (z.2 A).val)
    rw [he, marginal, ← sum_joint (extension Γ p S) (secret Γ S) (view (shares Γ S) B)]
    simp_rw [he]
    rw [← sum_mul,show ∑ g, mass p S g = 1 from (Entropy.law p S).total,one_mul]
  · push Not at hx
    simp [mass,pair,hx]

/-- Each minimal group has its own uniform list of summands, independent given the
secret. The fixed share type records exactly one element per incident list. -/
theorem certificate (Γ : Rule P) (p : Law Ω) (S : Ω → G)
    (hS : ∃ u v, 0 < p.w u ∧ 0 < p.w v ∧ S u ≠ S v) :
    ∃ M : Method Γ (Share Γ G) (Outcome Γ S) G,
      M.secret = secret Γ S ∧ M.share = shares Γ S ∧
      M.law.w = sampleWeight Γ p S ∧
      (∀ s, mass M.law M.secret s = mass p S s) ∧
      (∀ z : Outcome Γ S, ∀ A : GroupIndex Γ,
        (∑ i : ↥A.val, M.share i.val z ⟨A,i.property⟩) = M.secret z) ∧
      (∀ (s : G) (D : Tests Γ G),
        jointMass M.law s D = mass p S s * ∏ A : GroupIndex Γ, rowMass s (D A)) ∧
      (∀ B, ¬ Γ.allowed B → ∀ (s : G) (y : Lists Γ G),
        jointMass M.law s (visible B y) = mass p S s *
          ∏ A : GroupIndex Γ, ((Fintype.card G : ℝ) ^ (A.val ∩ B).card)⁻¹) ∧
      (∀ i : P, Fintype.card (At Γ i) ≤
        (Fintype.card P - 1).choose ((Fintype.card P - 1) / 2)) := by
  let M : Method Γ (Share Γ G) (Outcome Γ S) G :=
    { law := extension Γ p S
      secret := secret Γ S
      share := shares Γ S
      nontrivial := by
        obtain ⟨u,v,hu,hv,hh⟩ := hS
        obtain ⟨a,ha,ea⟩ := lift_pos Γ p S u hu
        obtain ⟨b,hb,eb⟩ := lift_pos Γ p S v hv
        exact ⟨a,b,ha,hb,by rwa [ea,eb]⟩
      recovery := Groups.recovery _
      privacy := privacy Γ p S }
  exact ⟨M,rfl,rfl,rfl,marginal Γ p S,fun z A => Groups.add_back z A,
    conditional Γ p S _ rfl,prescribed Γ p S,Groups.bound Γ⟩

end

end Arche.Lessons.Astra.ProbSharingHardQuestions1.EveryRule
