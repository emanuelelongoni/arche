import Mathlib

namespace Arche.Lessons.GroebnerBases.DicksonSequences

private lemma thin (u : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Monotone (u ∘ φ) := by
  have pick (k : ℕ) : ∃ i ≥ k, ∀ j ≥ k, u i ≤ u j := by
    obtain ⟨i, hi, he⟩ := Nat.sInf_mem (s := u '' Set.Ici k) ⟨_, k, Set.self_mem_Ici, rfl⟩
    exact ⟨i, hi, fun j hj => he.trans_le (Nat.sInf_le (s := u '' Set.Ici k) ⟨j, hj, rfl⟩)⟩
  choose p hp hmin using pick
  let start : ℕ → ℕ := Nat.rec 0 (fun _ k => p k + 1)
  have next (i : ℕ) : start (i+1) = p (start i) + 1 := rfl
  refine ⟨p ∘ start, strictMono_nat_of_lt_succ fun i => ?_,
    monotone_nat_of_le_succ fun i => hmin _ _ ?_⟩
  · exact (show p (start i) < start (i+1) from Nat.lt_succ_self _).trans_le (hp _)
  · exact (hp (start i)).trans ((Nat.le_succ _).trans (hp (start (i+1))))

variable {n : ℕ}

private lemma pair (b : ℕ → Fin n → ℕ) : ∃ i j, i < j ∧ b i ≤ b j := by
  have refineCoords (S : Finset (Fin n)) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k ∈ S, Monotone (fun i => b (φ i) k) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | @insert k S _ ih =>
      obtain ⟨φ, hφ, h⟩ := ih
      obtain ⟨ψ, hψ, hnew⟩ := thin (fun i => b (φ i) k)
      refine ⟨φ ∘ ψ, hφ.comp hψ, fun l hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hnew
      · exact (h l hl).comp hψ.monotone
  obtain ⟨φ,hφ,h⟩ := refineCoords Finset.univ
  exact ⟨_, _, hφ (show 0 < 1 by decide), fun k => h k (Finset.mem_univ _) (Nat.zero_le 1)⟩

/-- ring.groebner.dickson.proof-by-sequences -/
theorem certify (M : Set (Fin n → ℕ)) :
    ∃ F : Set (Fin n → ℕ), F ⊆ M ∧ F.Finite ∧ ∀ b ∈ M, ∃ a ∈ F, a ≤ b := by
  let F := {a | Minimal (· ∈ M) a}
  have cover (b) (hb : b ∈ M) : ∃ a ∈ F, a ≤ b := by
    obtain ⟨a, ha, h⟩ := ((Set.finite_Iic b).inter_of_right M).exists_minimal
      ⟨b, hb, Set.self_mem_Iic⟩
    exact ⟨a, ⟨ha.1, fun _ hc hca => h ⟨hc, hca.trans ha.2⟩ hca⟩, ha.2⟩
  refine ⟨F, fun _ ha => ha.1, ?_, cover⟩
  by_contra hinf
  let e := Set.Infinite.natEmbedding F hinf
  obtain ⟨i,j,hij,h⟩ := pair fun i => (e i).val
  exact hij.ne (e.injective (Subtype.ext (le_antisymm h ((e j).property.2 (e i).property.1 h))))

end Arche.Lessons.GroebnerBases.DicksonSequences
