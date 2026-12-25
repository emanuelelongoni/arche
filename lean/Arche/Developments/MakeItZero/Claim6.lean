import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.MakeItZero.Claim6

/-!
Certificate for the claim `m6` of `dev.lin.spaces.quotient.make-it-zero`:
a complement is a copy of the quotient.

`IsCompl W C` says that `W` and `C` have only 0 in common and that every vector is a sum of a
vector of `W` and a vector of `C`, that is, that `V` is their direct sum.
-/

/-- The coset `v + W`, as a set of vectors. -/
def coset {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) (v : V) :
    Set V := {x | ∃ w ∈ W, x = v + w}

/-- The line of all multiples of `(1, 1, 1)`. -/
def diagonal : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {![1, 1, 1]}

/-- The plane `z = 0`. -/
def ground : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {v | v 2 = 0}
  add_mem' {u v} hu hv := by
    change u 2 + v 2 = 0
    rw [show u 2 = 0 from hu, show v 2 = 0 from hv, add_zero]
  zero_mem' := rfl
  smul_mem' r v hv := by
    change r * v 2 = 0
    rw [show v 2 = 0 from hv, mul_zero]

/-- The plane `x + y + z = 0`. -/
def tilted : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {v | v 0 + v 1 + v 2 = 0}
  add_mem' {u v} hu hv := by
    have hu' : u 0 + u 1 + u 2 = 0 := hu
    have hv' : v 0 + v 1 + v 2 = 0 := hv
    change (u 0 + v 0) + (u 1 + v 1) + (u 2 + v 2) = 0
    linear_combination hu' + hv'
  zero_mem' := by simp
  smul_mem' r v hv := by
    have hv' : v 0 + v 1 + v 2 = 0 := hv
    change r * v 0 + r * v 1 + r * v 2 = 0
    linear_combination r * hv'

theorem mem_diagonal {v : Fin 3 → ℝ} : v ∈ diagonal ↔ ∃ t : ℝ, t • ![1, 1, 1] = v :=
  Submodule.mem_span_singleton

theorem finrank_diagonal : Module.finrank ℝ diagonal = 1 :=
  finrank_span_singleton fun h => by simpa using congrFun h 0

/-- A subspace that does not contain `(1, 1, 1)` has only 0 in common with the line. -/
theorem disjoint_of_notMem {P : Submodule ℝ (Fin 3 → ℝ)} (h : ![1, 1, 1] ∉ P) :
    Disjoint diagonal P := by
  rw [Submodule.disjoint_def]
  intro v hv hP
  obtain ⟨t, rfl⟩ := mem_diagonal.1 hv
  by_cases ht : t = 0
  · rw [ht, zero_smul]
  · exact absurd ((P.smul_mem_iff ht).1 hP) h

theorem isCompl_ground : IsCompl diagonal ground := by
  refine ⟨disjoint_of_notMem fun h => one_ne_zero (show (1 : ℝ) = 0 from h), ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  intro v _
  refine Submodule.mem_sup.2 ⟨v 2 • ![1, 1, 1], mem_diagonal.2 ⟨_, rfl⟩,
    v - v 2 • ![1, 1, 1], ?_, add_sub_cancel _ _⟩
  change v 2 - v 2 * 1 = 0
  ring

theorem isCompl_tilted : IsCompl diagonal tilted := by
  refine ⟨disjoint_of_notMem fun h => ?_, ?_⟩
  · have h' : (1 : ℝ) + 1 + 1 = 0 := h
    norm_num at h'
  rw [codisjoint_iff, eq_top_iff]
  intro v _
  refine Submodule.mem_sup.2 ⟨((v 0 + v 1 + v 2) / 3) • ![1, 1, 1], mem_diagonal.2 ⟨_, rfl⟩,
    v - ((v 0 + v 1 + v 2) / 3) • ![1, 1, 1], ?_, add_sub_cancel _ _⟩
  change (v 0 - (v 0 + v 1 + v 2) / 3 * 1) + (v 1 - (v 0 + v 1 + v 2) / 3 * 1) +
    (v 2 - (v 0 + v 1 + v 2) / 3 * 1) = 0
  ring

theorem finrank_of_isCompl {P : Submodule ℝ (Fin 3 → ℝ)} (h : IsCompl diagonal P) :
    Module.finrank ℝ P = 2 := by
  have h1 := Submodule.finrank_add_eq_of_isCompl h
  rw [finrank_diagonal, Module.finrank_fin_fun] at h1
  omega

/-- The claim `m6`. -/
theorem certificate :
    -- let `V` be the direct sum of `W` and `C`
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (W C : Submodule K V), IsCompl W C →
      -- every coset of `W` meets `C` in exactly one point
      (∀ v : V, ∃! c, c ∈ coset W v ∩ C) ∧
      -- and `c ↦ c + W` is an isomorphism from `C` to the quotient
      ∃ e : C ≃ₗ[K] V ⧸ W, ∀ c : C, e c = Submodule.Quotient.mk (c : V)) ∧
    -- the planes `z = 0` and `x + y + z = 0` are complements of the line
    (Module.finrank ℝ ground = 2 ∧ IsCompl diagonal ground) ∧
    (Module.finrank ℝ tilted = 2 ∧ IsCompl diagonal tilted) ∧
    -- a plane is a complement of the line exactly when it does not contain `(1, 1, 1)`
    (∀ P : Submodule ℝ (Fin 3 → ℝ), Module.finrank ℝ P = 2 →
      (IsCompl diagonal P ↔ ![1, 1, 1] ∉ P)) := by
  refine ⟨?_, ⟨finrank_of_isCompl isCompl_ground, isCompl_ground⟩,
    ⟨finrank_of_isCompl isCompl_tilted, isCompl_tilted⟩, fun P hP =>
      ⟨fun h hmem => ?_, fun h => ?_⟩⟩
  · intro K V _ _ _ W C h
    refine ⟨fun v => ?_, (Submodule.quotientEquivOfIsCompl W C h).symm, fun c => rfl⟩
    have hv : v ∈ W ⊔ C := by rw [h.sup_eq_top]; trivial
    obtain ⟨w, hw, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
    refine ⟨c, ⟨⟨-w, W.neg_mem hw, by abel⟩, hc⟩, ?_⟩
    rintro c' ⟨⟨w', hw', h1⟩, hc'⟩
    have h2 : c' - c ∈ W := by
      rw [show c' - c = w + w' by rw [h1]; abel]
      exact W.add_mem hw hw'
    exact sub_eq_zero.1 (Submodule.disjoint_def.1 h.disjoint _ h2 (C.sub_mem hc' hc))
  · have h0 := Submodule.disjoint_def.1 h.disjoint _ (mem_diagonal.2 ⟨1, one_smul _ _⟩) hmem
    simpa using congrFun h0 0
  · refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 (disjoint_of_notMem h)
    rw [finrank_diagonal, hP, Module.finrank_fin_fun]

end Arche.Developments.MakeItZero.Claim6
