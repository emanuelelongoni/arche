import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAlgClosurePolInvAReasonForEveryNo1.Windows
open Filter Topology
variable {A : Type*}
def Preserves {k : ℕ} (g : A → A) (R : Set (Fin k → A)) :=
  ∀ x ∈ R, g ∘ x ∈ R

theorem windows [TopologicalSpace A] {M : Set (A → A)} {f : A → A}
    (h : ∀ s : Finset A, ∃ g ∈ M, ∀ a ∈ s, g a = f a) : f ∈ closure M := by
  classical
  choose g hg agrees using h
  have conv : Tendsto g atTop (𝓝 f) := by
    rw [tendsto_pi_nhds]
    intro a
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({a} : Finset A)] with s hs
    exact (agrees s a (hs (by simp))).symm
  exact mem_closure_of_tendsto conv (Eventually.of_forall hg)

theorem certificate (A : Type*) [TopologicalSpace A] [DiscreteTopology A]
    (M : Submonoid (Function.End A)) (f : A → A) :
    ((∀ (k : ℕ) (R : Set (Fin k → A)), (∀ g ∈ M, Preserves g R) → Preserves f R) ↔
      f ∈ closure {g : A → A | g ∈ M}) ∧
    Nat.succ ∈ closure {g : ℕ → ℕ | {a | g a ≠ a}.Finite} := by
  classical
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h
    apply windows
    intro s
    let e := Fintype.equivFin s
    let x : Fin (Fintype.card s) → A := fun i => (e.symm i).val
    let R := {y | ∃ g ∈ M, g ∘ x = y}
    have stable : ∀ g ∈ M, Preserves g R := by
      rintro g hg _ ⟨u,hu,rfl⟩
      exact ⟨g*u,M.mul_mem hg hu,rfl⟩
    obtain ⟨g,hg,eq⟩ := h _ R stable x ⟨1,M.one_mem,rfl⟩
    refine ⟨g,hg,fun a ha => ?_⟩
    have w : g (x (e ⟨a,ha⟩)) = f (x (e ⟨a,ha⟩)) := congrFun eq _
    simpa [x] using w
  · intro hf k R h x hx
    have c : Continuous (fun g : A → A => g ∘ x) :=
      continuous_pi fun i => continuous_apply (x i)
    exact closure_minimal (s := {g : A → A | g ∈ M}) (fun g hg => h g hg x hx)
      ((isClosed_discrete R).preimage c) hf
  · apply windows
    intro s
    refine ⟨fun a => if a ∈ s then a+1 else a,?_,fun a ha => ite_eq_left ha⟩
    exact s.finite_toSet.subset fun a ha => by
      by_contra h
      exact ha (ite_eq_right h)
end Arche.Lessons.Astra.ClaimsDevAlgClosurePolInvAReasonForEveryNo1.Windows
