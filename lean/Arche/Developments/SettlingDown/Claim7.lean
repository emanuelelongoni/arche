import Arche.Lessons.First.W4Topology.SumOfFactorials

set_option autoImplicit false

namespace Arche.Developments.SettlingDown.Claim7

/-!
Certificate for the claim `m7` of `dev.top.filters.extend.settling-down`: the problem "The sum of all
factorials", with the footnote on convergence in the opening. `s n = 1! + 2! + … + n!`.
-/

open Set Topology Arche.Lessons.First.W4Topology
open Uniformities Entourages SumOfFactorials

/-- For each `k ≥ 1` all members from some place on differ from `a` by a multiple of `k`. -/
def ConvergesTo (x : ℕ → ℤ) (a : ℤ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N, ∀ n ≥ N, (k : ℤ) ∣ x n - a

/-- This is convergence in the topology of `k`-closeness. -/
theorem convergesTo_iff (x : ℕ → ℤ) (a : ℤ) : ConvergesTo x a ↔ SeqTo divisibility.top x a := by
  constructor
  · intro h U hU ha
    obtain ⟨F, hF, hFU⟩ := hU a ha
    obtain ⟨k, hk, hkF⟩ := (mem_divisibility F).1 hF
    obtain ⟨N, hN⟩ := h k.toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at hN
    exact ⟨N, fun n hn => hFU (hkF (hN n hn))⟩
  · intro h k hk
    obtain ⟨N, hN⟩ := h _ (isBase.1 _ ⟨a, k, by exact_mod_cast hk, rfl⟩)
      (Progressions.self_mem a k)
    exact ⟨N, fun n hn => Progressions.mem_P.1 (hN n hn)⟩

/-- The claim `m7`. -/
theorem certificate :
    (∀ k : ℕ, 3 ≤ k → 0 < s (k - 1) ∧
      s (k - 1) ≤ (k.factorial : ℤ) - ((k - 1).factorial : ℤ)) ∧
    -- no integer is the limit
    (¬ ∃ a : ℤ, ∀ k : ℕ, 1 ≤ k → ∃ N, ∀ n ≥ N, (k : ℤ) ∣ s n - a) ∧
    -- the footnote: this is convergence in the topology in which an open set contains with each of
    -- its points a whole progression around it
    (∀ U, IsOpen[divisibility.top] U ↔
      ∀ a ∈ U, ∃ k : ℤ, 1 ≤ k ∧ {x : ℤ | ∃ j : ℤ, x = a + j * k} ⊆ U) ∧
    (∀ (x : ℕ → ℤ) (a : ℤ), (∀ k : ℕ, 1 ≤ k → ∃ N, ∀ n ≥ N, (k : ℤ) ∣ x n - a) ↔
      ∀ U, IsOpen[divisibility.top] U → a ∈ U → ∃ N, ∀ n ≥ N, x n ∈ U) := by
  refine ⟨fun k hk => ?_, fun ⟨a, ha⟩ => no_limit a ((convergesTo_iff s a).1 ha), fun U => ?_,
    convergesTo_iff⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
    exact ⟨s_pos j, (s_le (j + 1)).trans (mul_fact (j + 1)).le⟩
  · refine forall₂_congr fun a _ => ⟨?_, ?_⟩
    · rintro ⟨F, hF, h⟩
      obtain ⟨k, hk, hkF⟩ := (mem_divisibility F).1 hF
      exact ⟨k, hk, fun x hx => h (hkF (Progressions.mem_P.1 hx))⟩
    · rintro ⟨k, hk, h⟩
      exact ⟨E k, (mem_divisibility _).2 ⟨k, hk, Subset.rfl⟩, (at_E k a).le.trans h⟩

end Arche.Developments.SettlingDown.Claim7
