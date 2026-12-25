import Mathlib.Data.Set.Finite.Range
import Arche.Lessons.First.W2Closure.PolInv
import Arche.Developments.ReasonForEveryNo.Claim1

set_option autoImplicit false

namespace Arche.Developments.ReasonForEveryNo.Claim3
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Clone
open Arche.Lessons.First.W2Closure.PolInv
open Arche.Developments.ReasonForEveryNo.Claim1

/-!
Certificate for the claim `m3` of `dev.alg.closure.pol-inv.a-reason-for-every-no`, stated in the section
"On an infinite set one can be deceived".

`M` is the set of the maps `g : ℕ → ℕ` with `g a ≠ a` for only finitely many `a`, and `succOp` is the
map `a ↦ a + 1` as an operation with one place.
-/

/-- `ℕ` with all maps in `M` as given operations with one place. -/
def finMoves : Alg ⟨M, fun _ => 1⟩ := ⟨ℕ, fun g (a : Fin 1 → ℕ) => g.1 (a 0)⟩

/-- For finitely many numbers `a₁, …, aₖ` and any map `h` some map in `M` sends each `aᵢ` to `h(aᵢ)`:
it leaves all other numbers where they are. -/
theorem window (h : ℕ → ℕ) {k : ℕ} (r : Fin k → ℕ) : ∃ g ∈ M, ∀ j, g (r j) = h (r j) := by
  classical
  refine ⟨fun a => if a ∈ Set.range r then h a else a, ?_, fun j => ite_eq_left ⟨j, rfl⟩⟩
  exact (Set.finite_range r).subset fun a ha => by
    by_contra hn
    exact ha (ite_eq_right hn)

/-- What is composed from maps in `M` and projections is one map in `M`, applied to one of the places. -/
theorem composed_moving {n : ℕ} : ∀ f ∈ termOps finMoves n, f ∈ moving n :=
  termOps_subset (A := finMoves) isClone_moving
    ⟨fun g _ => ⟨(0 : Fin 1), g.1, g.2, rfl⟩, fun _ h => absurd h Nat.one_ne_zero⟩ n

/-- The claim `m3`. -/
theorem certificate :
    -- compositions of maps in `M` lie in `M`, the identity too, and `a ↦ a + 1` does not: it moves all
    ((∀ g ∈ M, ∀ h ∈ M, (fun a => g (h a)) ∈ M) ∧ (fun a => a) ∈ M ∧ (fun a => a + 1) ∉ M ∧
      ∀ a : ℕ, a + 1 ≠ a) ∧
    -- so it cannot be composed from the maps in `M` and projections
    succOp ∉ termOps finMoves 1 ∧
    -- for each `k`, every relation with `k` places that all of `M` preserve is preserved by it
    (∀ (k : ℕ) (ρ : Set (Fin k → ℕ)), (∀ g ∈ M, ∀ r ∈ ρ, (fun j => g (r j)) ∈ ρ) →
      ∀ r ∈ ρ, (fun j => r j + 1) ∈ ρ) ∧
    -- the same in the words of the definition
    (∀ (k : ℕ) (ρ : Set (Fin k → ℕ)), (∀ g, Preserves (finMoves.op g) ρ) → Preserves succOp ρ) ∧
    -- the reason: on any finitely many numbers it agrees with a map in `M`
    ∀ (k : ℕ) (r : Fin k → ℕ), ∃ g ∈ M, ∀ j, g (r j) = r j + 1 := by
  have key : ∀ (k : ℕ) (ρ : Set (Fin k → ℕ)), (∀ g ∈ M, ∀ r ∈ ρ, (fun j => g (r j)) ∈ ρ) →
      ∀ r ∈ ρ, (fun j => r j + 1) ∈ ρ := fun k ρ hρ r hr => by
    obtain ⟨g, hg, e⟩ := window (· + 1) r
    simpa only [e] using hρ g hg r hr
  have hs : (fun a => a + 1) ∉ M := fun h => succOp_not_mem ⟨0, _, h, rfl⟩
  exact ⟨⟨fun g hg h hh => comp_mem_M hg hh, by simp [M], hs, Nat.succ_ne_self⟩,
    fun h => succOp_not_mem (composed_moving _ h), key,
    fun k ρ hρ r hr => key k ρ (fun g hg q hq => hρ ⟨g, hg⟩ (fun _ => q) fun _ => hq) _ (hr 0),
    fun k => window (· + 1)⟩

end Arche.Developments.ReasonForEveryNo.Claim3
