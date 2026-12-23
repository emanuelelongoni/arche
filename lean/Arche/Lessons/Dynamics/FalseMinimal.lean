import Mathlib

open Set Filter Topology Metric TopologicalSpace
namespace Arche.Lessons.Dynamics.FalseMinimal

/-- top.dynamics.false-minimal.witness. The positive tail misses its starting point. -/
theorem translation :
    ∃ T : ℝ ≃ₜ ℝ, (∀ x, T x = x + 1) ∧
      ∀ M : Set ℝ, M.Nonempty → IsClosed M → MapsTo T M M →
        ∃ A : Set ℝ, A.Nonempty ∧ IsClosed A ∧ MapsTo T A A ∧ A ⊂ M := by
  refine ⟨Homeomorph.addRight 1, fun _ => rfl, ?_⟩
  intro M ne _ inv
  obtain ⟨x, hx⟩ := ne
  let A := range fun n : ℕ => (n : ℝ) + (x + 1)
  have closed : IsClosed A :=
    ((Homeomorph.addRight (x+1)).isClosedEmbedding.comp
      Nat.isClosedEmbedding_coe_real).isClosed_range
  have stable : MapsTo (Homeomorph.addRight 1) A A := by
    rintro _ ⟨n, rfl⟩
    refine ⟨n+1, ?_⟩
    change ((n+1 : ℕ) : ℝ) + (x+1) = n + (x+1) + 1
    push_cast
    ring
  have sub : A ⊆ M := by
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => simpa using (show x+1 ∈ M from inv hx)
    | succ n ih =>
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show (n : ℝ)+1+(x+1) = n+(x+1)+1 by ring]
      exact inv ih
  refine ⟨A, range_nonempty _, closed, stable, sub, fun h => ?_⟩
  obtain ⟨n, hn⟩ := h hx
  linarith [Nat.cast_nonneg (α := ℝ) n]

variable {X : Type*} [TopologicalSpace X] {T : X → X}

def Good (T : X → X) (M : Set X) :=
  M.Nonempty ∧ IsClosed M ∧ MapsTo T M M

/-- top.dynamics.minimal.proof-by-zorn (a). -/
lemma existence [CompactSpace X] [Nonempty X] (T : X → X) :
    ∃ M, Minimal (Good T) M := by
  have bound : ∀ c ⊆ {M | Good T M}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ b ∈ {M | Good T M}, ∀ s ∈ c, b ⊆ s := by
    intro c sub chain ne
    have H : ∀ s ∈ c, Good T s := fun _ h => sub h
    let : Nonempty c := ne.to_subtype
    have common := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (show IsChain (fun a b : Set X => b ⊆ a) c from chain.symm).directedOn (fun s h => (H s h).1)
      (fun s h => (H s h).2.1.isCompact) (fun s h => (H s h).2.1)
    refine ⟨⋂₀ c, ⟨common, isClosed_sInter (fun s h => (H s h).2.1), ?_⟩,
      fun _ h => sInter_subset_of_mem h⟩
    exact fun _ hx => mem_sInter.mpr fun s hs => (H s hs).2.2 (mem_sInter.mp hx s hs)
  obtain ⟨M, _, h⟩ := zorn_superset_nonempty _ bound univ
    ⟨univ_nonempty, isClosed_univ, mapsTo_univ _ _⟩
  exact ⟨M, h⟩

/-- top.dynamics.false-minimal.witness. The compact invariant subset correction. -/
theorem compactCore [T2Space X] (_hT : Continuous T) {K : Set X} (ne : K.Nonempty)
    (hc : IsCompact K) (inv : MapsTo T K K) : ∃ M ⊆ K, Minimal (Good T) M := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let : Nonempty K := ne.to_subtype
  let t : K → K := fun x => ⟨T x.val, inv x.property⟩
  obtain ⟨M, hm⟩ := existence t
  let A := Subtype.val '' M
  have sub : A ⊆ K := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have good : Good T A := by
    refine ⟨hm.1.1.image _, (hm.1.2.1.isCompact.image continuous_subtypeVal).isClosed, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨t x, hm.1.2.2 hx, rfl⟩
  refine ⟨A, sub, good, ?_⟩
  intro B hb hba
  let D := (Subtype.val : K → X) ⁻¹' B
  have small : D ⊆ M := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := hba hx
    exact (Subtype.ext eq : y = x) ▸ hy
  obtain ⟨z,hz⟩ := hb.1
  have gd : Good t D := ⟨⟨⟨z,sub (hba hz)⟩,hz⟩, hb.2.1.preimage continuous_subtypeVal,
    fun _ hx => hb.2.2 hx⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hm.2 gd small hx

end Arche.Lessons.Dynamics.FalseMinimal
