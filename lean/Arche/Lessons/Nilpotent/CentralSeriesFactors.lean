import Arche.Lessons.Nilpotent.CentralModuloN
import Arche.Lessons.Nilpotent.ClosureOfNilpotency
import Arche.Lessons.Nilpotent.CommutatorSubgroupBasics
import Mathlib.Tactic

/-!
# The terms of a central series are normal, and its factors are central

`CentralSeries G n S` says `1 = S 0 ≤ S 1 ≤ ⋯ ≤ S n = G` and `[S (i+1), G] ≤ S i` for `i < n`.
-/

namespace Arche.Lessons.Nilpotent.CentralSeriesFactors

open Subgroup ClosureOfNilpotency CommutatorSubgroupBasics

variable {G : Type*} [Group G]

/-- `K` is normal in `G`, and the image `H/K` of `H` in `G/K` lies in the centre of `G/K`. -/
def CentralFactor (H K : Subgroup G) : Prop :=
  ∃ _ : K.Normal, H.map (QuotientGroup.mk' K) ≤ center (G ⧸ K)

/-- For normal `K ≤ H`, the factor `H/K` is central exactly when `[H, G] ≤ K`. -/
theorem centralFactor_iff {H K : Subgroup G} (hK : K.Normal) (h : K ≤ H) :
    CentralFactor H K ↔ ⁅H, (⊤ : Subgroup G)⁆ ≤ K :=
  ⟨fun ⟨_, hc⟩ => (((CentralModuloN.centralModuloN K).2 H).2 h).1 hc,
    fun hc => ⟨hK, (((CentralModuloN.centralModuloN K).2 H).2 h).2 hc⟩⟩

/-- `x ^ g = x [x, g]`, and the commutator lies in the term below. -/
theorem term_normal {n : ℕ} {S : ℕ → Subgroup G} (h : CentralSeries G n S) :
    ∀ i ≤ n, (S i).Normal := by
  intro i hi
  cases i with
  | zero => rw [h.bottom]; infer_instance
  | succ i =>
    have conj (x g : G) (hx : x ∈ S (i + 1)) : cj x g ∈ S (i + 1) := by
      rw [cj_eq]
      exact mul_mem hx (h.mono i hi (h.central i hi (comm_mem hx (mem_top g))))
    exact ⟨fun x hx g => by simpa [cj] using conj x g⁻¹ hx⟩

/-- Certifies `grp.nilpotent.central-series-definition.proof-conjugate-by-commutators`. -/
theorem conjugate_by_commutators (G : Type*) [Group G] (n : ℕ) (S : ℕ → Subgroup G) :
    -- the terms of a central series are normal
    (CentralSeries G n S → ∀ i ≤ n, (S i).Normal) ∧
    -- for a chain of normal subgroups the two conditions agree, index by index
    ((∀ i ≤ n, (S i).Normal) → (∀ i < n, S i ≤ S (i + 1)) →
      (∀ i < n, CentralFactor (S (i + 1)) (S i) ↔ ⁅S (i + 1), (⊤ : Subgroup G)⁆ ≤ S i) ∧
      ((∀ i < n, ⁅S (i + 1), (⊤ : Subgroup G)⁆ ≤ S i) ↔
        ∀ i < n, CentralFactor (S (i + 1)) (S i))) ∧
    -- so a central series is a chain of normal subgroups from `1` to `G` with central factors
    (CentralSeries G n S ↔ S 0 = ⊥ ∧ S n = ⊤ ∧ (∀ i < n, S i ≤ S (i + 1)) ∧
      (∀ i ≤ n, (S i).Normal) ∧ ∀ i < n, CentralFactor (S (i + 1)) (S i)) ∧
    -- the factors of a central series are abelian
    (CentralSeries G n S → ∀ i < n, ∃ _ : (S i).Normal,
      ∀ a ∈ (S (i + 1)).map (QuotientGroup.mk' (S i)),
        ∀ b ∈ (S (i + 1)).map (QuotientGroup.mk' (S i)), a * b = b * a) := by
  have each (hN : ∀ i ≤ n, (S i).Normal) (hm : ∀ i < n, S i ≤ S (i + 1)) (i : ℕ) (hi : i < n) :
      CentralFactor (S (i + 1)) (S i) ↔ ⁅S (i + 1), (⊤ : Subgroup G)⁆ ≤ S i :=
    centralFactor_iff (hN i hi.le) (hm i hi)
  refine ⟨term_normal, fun hN hm => ⟨each hN hm, ?_⟩, ⟨fun h => ?_, ?_⟩, fun h i hi => ?_⟩
  · exact forall₂_congr fun i hi => (each hN hm i hi).symm
  · exact ⟨h.bottom, h.top, h.mono, term_normal h,
      fun i hi => (each (term_normal h) h.mono i hi).2 (h.central i hi)⟩
  · rintro ⟨h0, hn, hm, hN, hc⟩
    exact ⟨h0, hn, hm, fun i hi => (each hN hm i hi).1 (hc i hi)⟩
  · obtain ⟨hK, hc⟩ := (each (term_normal h) h.mono i hi).2 (h.central i hi)
    exact ⟨hK, fun a _ b hb => mem_center_iff.1 (hc hb) a⟩

end Arche.Lessons.Nilpotent.CentralSeriesFactors
