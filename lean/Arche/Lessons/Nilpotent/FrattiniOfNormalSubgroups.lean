import Mathlib.GroupTheory.Frattini
import Mathlib.Tactic

/-! The Frattini subgroup of a normal subgroup lies in the Frattini subgroup of the group. For a
subgroup `H` of `G`, the subgroup `Φ(H)` is seen in `G` as `(frattini H).map H.subtype`. -/

set_option autoImplicit false

namespace Arche.Lessons.Nilpotent.FrattiniOfNormalSubgroups

open Subgroup

variable {G : Type*} [Group G]

/-- A subgroup lies in `Φ(G)` if it lies in every maximal subgroup. -/
theorem le_frattini {K : Subgroup G} (h : ∀ M : Subgroup G, IsCoatom M → K ≤ M) :
    K ≤ frattini G := by
  intro x hx
  simp only [frattini, Order.radical, mem_iInf]
  exact fun M hM => h M hM hx

/-- Part 1, for an arbitrary group `G` and a finite subgroup `H`. -/
theorem le_frattini_of_le_frattini_subgroup (K H : Subgroup G) [K.Normal] [Finite H]
    (hK : K ≤ (frattini H).map H.subtype) : K ≤ frattini G := by
  -- suppose a maximal subgroup `M` does not contain `K`; then `G = KM`
  refine le_frattini fun M hM => ?_
  by_contra hKM
  have full : K ⊔ M = ⊤ := hM.2 _ (right_lt_sup.2 hKM)
  have hKH : K ≤ H := hK.trans (map_subtype_le _)
  -- Dedekind's law: `H = K(M ∩ H)`
  have dedekind : ∀ h ∈ H, ∃ k ∈ K, ∃ m ∈ M ⊓ H, k * m = h := by
    intro h hh
    obtain ⟨k, hk, m, hm, e⟩ := mem_sup_of_normal_left.1 (full ▸ mem_top h : h ∈ K ⊔ M)
    refine ⟨k, hk, m, ⟨hm, ?_⟩, e⟩
    rw [← inv_mul_eq_iff_eq_mul.2 e.symm]
    exact H.mul_mem (H.inv_mem (hKH hk)) hh
  -- hence `H = Φ(H)(H ∩ M)`
  have supplement : M.subgroupOf H ⊔ frattini H = ⊤ := by
    refine eq_top_iff.2 fun h _ => ?_
    obtain ⟨k, hk, m, hm, e⟩ := dedekind h h.2
    obtain ⟨k', hk', rfl⟩ := hK hk
    have : h = k' * ⟨m, hm.2⟩ := Subtype.ext e.symm
    rw [this]
    exact mul_mem (mem_sup_right hk') (mem_sup_left (mem_subgroupOf.2 hm.1))
  -- `Φ(H)` has no proper supplement, so `H ≤ M` and `K ≤ M`
  have : M.subgroupOf H = ⊤ := frattini_nongenerating supplement
  exact hKM (hKH.trans (subgroupOf_eq_top.1 this))

/-- Part 2, for an arbitrary group `G` and a finite normal subgroup `N`. -/
theorem frattini_normal_le (N : Subgroup G) [N.Normal] [Finite N] :
    (frattini N).map N.subtype ≤ frattini G :=
  -- `Φ(N)` is characteristic in `N`, hence normal in `G`
  le_frattini_of_le_frattini_subgroup _ N le_rfl

/-- grp.nilpotent.frattini-of-normal-subgroup.proof-dedekind-law-in-the-normal-subgroup.
The two parts for a finite group `G`, and the remark that part 1 needs only that `H` is finite. -/
theorem dedekindLawInTheNormalSubgroup :
    (∀ (G : Type*) [Group G] [Finite G],
      (∀ K H : Subgroup G, K.Normal → K ≤ (frattini H).map H.subtype → K ≤ frattini G) ∧
      ∀ N : Subgroup G, N.Normal → (frattini N).map N.subtype ≤ frattini G) ∧
    ∀ (G : Type*) [Group G] (K H : Subgroup G), Finite H → K.Normal →
      K ≤ (frattini H).map H.subtype → K ≤ frattini G :=
  ⟨fun _ _ _ => ⟨fun K H _ h => le_frattini_of_le_frattini_subgroup K H h,
    fun N _ => frattini_normal_le N⟩,
    fun _ _ K H _ _ h => le_frattini_of_le_frattini_subgroup K H h⟩

end Arche.Lessons.Nilpotent.FrattiniOfNormalSubgroups
