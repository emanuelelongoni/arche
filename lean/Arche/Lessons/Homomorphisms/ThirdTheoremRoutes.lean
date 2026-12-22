import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index

namespace Arche.Lessons.Homomorphisms.ThirdTheoremRoutes
open QuotientGroup
variable {G : Type*} [Group G] (N M : Subgroup G) [N.Normal] [M.Normal]

def Result : Prop :=
  ∃ _ : (M.map (mk' N)).Normal,
  ∃ φ : G ⧸ N →* G ⧸ M, Function.Surjective φ ∧ φ.ker = M.map (mk' N) ∧
  (∀ a, φ (mk' N a) = mk' M a) ∧
  (∀ χ : G ⧸ N → G ⧸ M, (∀ a, χ (mk' N a) = mk' M a) → χ = φ) ∧
  ∃ e : G ⧸ M ≃* (G ⧸ N) ⧸ M.map (mk' N),
    (∀ a, e (mk' M a) = mk' _ (mk' N a)) ∧
    (∀ a, e.symm (mk' _ (mk' N a)) = mk' M a) ∧
    Cardinal.mk (G ⧸ M) = Cardinal.mk ((G ⧸ N) ⧸ M.map (mk' N)) ∧
    (Finite G → M.index = Nat.card G / Nat.card M ∧
     (M.map (mk' N)).index = (Nat.card G / Nat.card N) / (Nat.card M / Nat.card N))

-- Composition s5 / induced s4. Keep cardinal equality before taking finite orders.
private theorem finish (h : N ≤ M) [n : (M.map (mk' N)).Normal]
    (φ : G ⧸ N →* G ⧸ M) (onto : Function.Surjective φ)
    (ker : φ.ker = M.map (mk' N)) (rule : ∀ a, φ (mk' N a) = mk' M a)
    (e : G ⧸ M ≃* (G ⧸ N) ⧸ M.map (mk' N))
    (act : ∀ a, e (mk' M a) = mk' _ (mk' N a)) : Result N M := by
  refine ⟨n,φ,onto,ker,rule,fun χ hχ => funext fun q => ?_,e,act,fun a => e.symm_apply_eq.mpr (act a).symm,
    Cardinal.mk_congr e.toEquiv, fun fin => ⟨M.index_eq_card_div,?_⟩⟩
  · -- Every coset has a representative, so the rule determines the map.
    obtain ⟨a,rfl⟩ := mk'_surjective N q
    exact (hχ a).trans (rule a).symm
  have count : Nat.card (M.map (mk' N)) = Nat.card M / Nat.card N := by
    rw [← Subgroup.relIndex_ker, ker_mk', Subgroup.relIndex, Subgroup.index_eq_card_div,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]
  rw [Subgroup.index_eq_card_div, count, ← N.index_eq_card, N.index_eq_card_div]

private theorem compose (h : N ≤ M) : Result N M := by
  -- s1
  let _ : (M.map (mk' N)).Normal := Subgroup.Normal.map inferInstance _ (mk'_surjective N)
  -- s2
  let ρ := mk' (M.map (mk' N))
  let ψ := ρ.comp (mk' N)
  have onto : Function.Surjective ψ := (mk'_surjective _).comp (mk'_surjective N)
  -- s3
  have ker : ψ.ker = M := by
    ext a
    change ((mk' N a : (G ⧸ N) ⧸ M.map (mk' N)) = 1) ↔ a ∈ M
    rw [eq_one_iff]
    constructor
    · rintro ⟨m,hm,eq⟩
      have d : m⁻¹*a ∈ N := QuotientGroup.eq.mp eq
      simpa using M.mul_mem hm (h d)
    · exact fun ha => ⟨a,ha,rfl⟩
  -- s4
  let e := (quotientMulEquivOfEq ker.symm).trans (quotientKerEquivOfSurjective ψ onto)
  have act (a : G) : e (mk' M a) = ρ (mk' N a) := by
    change e (a : G ⧸ M) = _
    simp only [e, MulEquiv.trans_apply, quotientMulEquivOfEq_mk]
    rfl
  apply finish N M h (e.symm.toMonoidHom.comp ρ) (e.symm.surjective.comp (mk'_surjective _))
    _ _ e act
  · rw [MonoidHom.ker_comp_of_injective _ _ e.symm.injective]
    exact ker_mk' _
  · intro a
    exact e.symm_apply_eq.mpr (act a).symm

private theorem induced (h : N ≤ M) : Result N M := by
  -- s1
  let φ := QuotientGroup.map N M (MonoidHom.id G) h
  have onto : Function.Surjective φ := by
    intro q
    obtain ⟨a,rfl⟩ := mk'_surjective M q
    exact ⟨mk' N a,rfl⟩
  have ker : φ.ker = M.map (mk' N) := QuotientGroup.ker_map N M (MonoidHom.id G) h
  -- s2
  let _ : (M.map (mk' N)).Normal := ker ▸ φ.normal_ker
  -- s3
  let f := (quotientMulEquivOfEq ker.symm).trans (quotientKerEquivOfSurjective φ onto)
  apply finish N M h φ onto ker (fun _ => rfl) f.symm
  intro a
  apply f.injective
  rw [MulEquiv.apply_symm_apply]
  change _ = f ((mk' N a : G ⧸ N) : (G ⧸ N) ⧸ M.map (mk' N))
  simp only [f, MulEquiv.trans_apply, quotientMulEquivOfEq_mk]
  rfl

-- s6. Repeat inside L with N and K viewed as subgroups of L.
theorem byComposition (h : N ≤ M) :
    Result N M ∧ ∀ K L : Subgroup G, N ≤ K → K ≤ L → ∀ [_inst : (K.subgroupOf L).Normal],
      Result (N.subgroupOf L) (K.subgroupOf L) := by
  refine ⟨compose N M h, ?_⟩
  intro K L nk _ inst
  exact compose _ _ (Subgroup.subgroupOf_mono L nk)

-- s5. Repeat inside L with N and K viewed as subgroups of L.
theorem byInducedMap (h : N ≤ M) :
    Result N M ∧ ∀ K L : Subgroup G, N ≤ K → K ≤ L → ∀ [_inst : (K.subgroupOf L).Normal],
      Result (N.subgroupOf L) (K.subgroupOf L) := by
  refine ⟨induced N M h, ?_⟩
  intro K L nk _ inst
  exact induced _ _ (Subgroup.subgroupOf_mono L nk)

end Arche.Lessons.Homomorphisms.ThirdTheoremRoutes
