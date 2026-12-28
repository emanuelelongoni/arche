import Mathlib

namespace Arche.Lessons.Astra.ClaimsToAlgebra1.Deaf
open Filter
open scoped Topology
noncomputable section

def V : Submodule ℝ (ℤ → ℝ) where
  carrier := {u | ∃ a : ℝ, Tendsto u atBot (𝓝 a)}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  add_mem' := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a+b, ha.add hb⟩
  smul_mem' := by
    rintro c u ⟨a, ha⟩
    exact ⟨c*a, ha.const_mul c⟩

def constant (a : ℝ) : V := ⟨fun _ => a, a, tendsto_const_nhds⟩

def past (u : V) : ℝ := Classical.choose u.property

lemma tends (u : V) : Tendsto u.val atBot (𝓝 (past u)) :=
  Classical.choose_spec u.property

def shift (k : ℤ) (u : V) : V := by
  have hk : Tendsto (fun n : ℤ => n-k) atBot atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [eventually_le_atBot (b+k)] with n hn
    omega
  exact ⟨fun n => u.val (n-k), past u, (tends u).comp hk⟩

def M : V →ₗ[ℝ] V where
  toFun u := constant (past u)
  map_add' u v := by
    have he : past (u+v) = past u + past v :=
      tendsto_nhds_unique (tends (u+v)) ((tends u).add (tends v))
    rw [he]
    rfl
  map_smul' c u := by
    have he : past (c • u) = c * past u :=
      tendsto_nhds_unique (tends (c • u)) ((tends u).const_mul c)
    rw [he]
    rfl

lemma answer (u : V) {a : ℝ} (ha : Tendsto u.val atBot (𝓝 a)) :
    M u = constant a := congrArg constant (tendsto_nhds_unique (tends u) ha)

theorem certificate :
    (∀ (u : V) (a : ℝ), Tendsto u.val atBot (𝓝 a) → M u = constant a) ∧
    (∀ (k : ℤ) (u : V), M (shift k u) = shift k (M u)) ∧
    (∀ (u : V) (b : ℤ), (∀ n < b, u.val n = 0) → M u = 0) ∧
    M (constant 1) = constant 1 ∧ M ≠ 0 := by
  have one : M (constant 1) = constant 1 := answer _ tendsto_const_nhds
  refine ⟨fun u _ ha => answer u ha, ?_, ?_, one, ?_⟩
  · intro k u
    change M (shift k u) = constant (past u)
    apply answer
    apply (tends u).comp (f := fun n : ℤ => n-k)
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [eventually_le_atBot (b+k)] with n hn
    omega
  · intro u b h
    change M u = constant 0
    apply answer
    exact tendsto_const_nhds.congr' ((eventually_lt_atBot b).mono fun n hn => (h n hn).symm)
  · intro he
    rw [he] at one
    have h := congrArg (fun u : V => u.val 0) one
    exact zero_ne_one (α := ℝ) h

end
end Arche.Lessons.Astra.ClaimsToAlgebra1.Deaf
