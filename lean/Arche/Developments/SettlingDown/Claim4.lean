import Arche.Developments.SettlingDown.Claim2

set_option autoImplicit false

namespace Arche.Developments.SettlingDown.Claim4

/-!
Certificate for the claim `m4` of `dev.top.filters.extend.settling-down`: the section "To settle
down" with its pause.

The definitions are those of `Entourages.lean`: `CauchySequence`, `CauchyFilter` (proper, and for each
entourage `E` it has a member in which any two points are `E`-close), `Complete`, `FilterTo` and
`SeqTo` (convergence of filters and of sequences), and `restrict 𝒰 A`, the closeness of `𝒰` on a
subset `A`. `Fn` is the set of all functions from the real numbers to `{0,1}`, the pictures, and
`agree` is its uniformity.
-/

open Set Arche.Lessons.First.W4Topology
open Neighbourhoods Uniformities Entourages MetricTopology CauchySequences

/-- The pictures with countably many lamps on. -/
def fewOn : Set Fn := {x | {t | x t = true}.Countable}

/-- A proper filter that converges is a Cauchy filter. -/
theorem cauchy_of_converges {X : Type*} (𝒰 : Uniformity X) {𝓕 : Filter X} (hp : ∅ ∉ 𝓕) {x : X}
    (hx : FilterTo 𝒰.top 𝓕 x) : CauchyFilter 𝒰 𝓕 := by
  refine ⟨hp, fun E hE => ?_⟩
  obtain ⟨D, hD, hsymm, hDE⟩ := 𝒰.symm_half hE
  obtain ⟨U, hU, hxU, hUD⟩ := isNbhd_at 𝒰 hD x
  refine ⟨at' D x, Filter.mem_of_superset (hx U hU hxU) hUD, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  exact hDE a x b (hsymm _ _ ha) hb

/-- If a countable family of entourages has a member inside every entourage, Cauchy sequences are
enough. The list `L 0, L 0 ∩ L 1, …` is decreasing. -/
theorem complete_of_countable {X : Type*} (𝒰 : Uniformity X) {𝓛 : Set (Set (X × X))}
    (hc : 𝓛.Countable) (hL : ∀ L ∈ 𝓛, L ∈ 𝒰.ent) (hb : ∀ E ∈ 𝒰.ent, ∃ L ∈ 𝓛, L ⊆ E)
    (hs : SequencesConverge 𝒰) : Complete 𝒰 := by
  obtain ⟨L₀, hL₀, -⟩ := hb univ Filter.univ_mem
  obtain ⟨L, rfl⟩ := hc.exists_eq_range ⟨L₀, hL₀⟩
  refine complete_of_list 𝒰 (fun n => ⋂ i ∈ Finset.range (n + 1), L i)
    (fun n => (Filter.biInter_finset_mem _).2 fun i _ => hL _ ⟨i, rfl⟩) (fun m n h => ?_)
    (fun E hE => ?_) hs
  · exact biInter_subset_biInter_left fun i hi =>
      Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le (Nat.succ_le_succ h))
  · obtain ⟨_, ⟨n, rfl⟩, h⟩ := hb E hE
    exact ⟨n, (biInter_subset_of_mem (Finset.self_mem_range_succ n)).trans h⟩

/-- For a distance Cauchy sequences are enough. -/
theorem complete_of_distance {X : Type*} {d : X → X → ℝ} (hd : IsMetric d)
    (hs : SequencesConverge (Claim2.ofDistance d hd)) : Complete (Claim2.ofDistance d hd) := by
  refine complete_of_countable _ (countable_range fun n : ℕ => near d (1 / ((n : ℝ) + 1))) ?_ ?_ hs
  · rintro _ ⟨n, rfl⟩
    exact (Claim2.mem_ofDistance hd _).2 ⟨_, by positivity, Subset.rfl⟩
  · intro E hE
    obtain ⟨r, hr, h⟩ := (Claim2.mem_ofDistance hd E).1 hE
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    exact ⟨_, ⟨n, rfl⟩, fun p hp => h (lt_trans hp hn)⟩

/-- The claim `m4`. -/
theorem certificate :
    -- a proper filter that converges is a Cauchy filter
    (∀ (X : Type*) (𝒰 : Uniformity X) (𝓕 : Filter X), ∅ ∉ 𝓕 → (∃ x, FilterTo 𝒰.top 𝓕 x) →
      CauchyFilter 𝒰 𝓕) ∧
    -- the closeness of pictures: to agree on a finite set
    (∀ E, E ∈ (restrict agree fewOn).ent ↔
      ∃ T : Finset ℝ, {p : fewOn × fewOn | ∀ t ∈ T, p.1.1 t = p.2.1 t} ⊆ E) ∧
    -- in a Cauchy sequence of pictures each lamp finally stays on or finally stays off
    (∀ a : ℕ → fewOn, CauchySequence (restrict agree fewOn) a →
      ∀ t, ∃ b, ∃ N, ∀ n ≥ N, (a n).1 t = b) ∧
    -- every Cauchy sequence in the set converges in the set
    (∀ a : ℕ → fewOn, CauchySequence (restrict agree fewOn) a →
      ∃ x, SeqTo (restrict agree fewOn).top a x) ∧
    -- the filter of the sets of pictures in which the lamps of `T` are on
    (∃ 𝓕 : Filter fewOn, (∀ S, S ∈ 𝓕 ↔ ∃ T : Finset ℝ, {x : fewOn | ∀ t ∈ T, x.1 t = true} ⊆ S) ∧
      CauchyFilter (restrict agree fewOn) 𝓕 ∧
      ¬ ∃ x, FilterTo (restrict agree fewOn).top 𝓕 x) ∧
    ¬ Complete (restrict agree fewOn) ∧
    -- with a countable family inside all entourages Cauchy sequences are enough
    (∀ (X : Type*) (𝒰 : Uniformity X) (𝓛 : Set (Set (X × X))), 𝓛.Countable →
      (∀ L ∈ 𝓛, L ∈ 𝒰.ent) → (∀ E ∈ 𝒰.ent, ∃ L ∈ 𝓛, L ⊆ E) →
      (∀ a, CauchySequence 𝒰 a → ∃ x, SeqTo 𝒰.top a x) → Complete 𝒰) ∧
    -- a distance has such a family
    (∀ (X : Type*) (d : X → X → ℝ) (hd : IsMetric d), ∃ 𝓛 : Set (Set (X × X)), 𝓛.Countable ∧
      (∀ L ∈ 𝓛, L ∈ (Claim2.ofDistance d hd).ent) ∧
      ∀ E ∈ (Claim2.ofDistance d hd).ent, ∃ L ∈ 𝓛, L ⊆ E) := by
  have hmem : ∀ E, E ∈ (restrict agree fewOn).ent ↔
      ∃ T : Finset ℝ, {p : fewOn × fewOn | ∀ t ∈ T, p.1.1 t = p.2.1 t} ⊆ E := by
    intro E
    constructor
    · rintro ⟨F, hF, rfl⟩
      obtain ⟨T, hT⟩ := (mem_agree F).1 hF
      exact ⟨T, fun p hp => hT hp⟩
    · rintro ⟨T, hT⟩
      exact Filter.mem_of_superset
        (show trace fewOn (CauchySequences.E T) ∈ (restrict agree fewOn).ent from
          ⟨_, (mem_agree _).2 ⟨T, Subset.rfl⟩, rfl⟩) hT
  refine ⟨fun X 𝒰 𝓕 hp ⟨x, hx⟩ => cauchy_of_converges 𝒰 hp hx, hmem, fun a ha t => ?_,
    sequences_converge, ⟨Uniformities.generated nearU isFilterBase_nearU, fun S => ?_,
      cauchyFilter_nearU, fun ⟨x, hx⟩ => not_filterTo x hx⟩, not_complete,
    fun X 𝒰 𝓛 => complete_of_countable 𝒰, fun X d hd =>
      ⟨_, countable_range fun n : ℕ => near d (1 / ((n : ℝ) + 1)), ?_, fun E hE => ?_⟩⟩
  · obtain ⟨N, hN⟩ := ha _ ((hmem _).2 ⟨{t}, Subset.rfl⟩)
    exact ⟨(a N).1 t, N, fun n hn => hN n hn N le_rfl t (Finset.mem_singleton_self t)⟩
  · have key : ∀ T : Finset ℝ, {x : fewOn | (u, x.1) ∈ CauchySequences.E T} =
        {x : fewOn | ∀ t ∈ T, x.1 t = true} := fun T =>
      Set.ext fun x => forall₂_congr fun _ _ => eq_comm
    constructor
    · rintro ⟨_, ⟨T, rfl⟩, h⟩
      exact ⟨T, (key T).ge.trans h⟩
    · rintro ⟨T, h⟩
      exact ⟨_, ⟨T, rfl⟩, (key T).le.trans h⟩
  · rintro _ ⟨n, rfl⟩
    exact (Claim2.mem_ofDistance hd _).2 ⟨_, by positivity, Subset.rfl⟩
  · obtain ⟨r, hr, h⟩ := (Claim2.mem_ofDistance hd E).1 hE
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    exact ⟨_, ⟨n, rfl⟩, fun p hp => h (lt_trans hp hn)⟩

end Arche.Developments.SettlingDown.Claim4
