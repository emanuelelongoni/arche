import Mathlib.GroupTheory.Solvable
import Arche.Lessons.GroupSeries.Tools

/-!
# Closure properties of supersolvable groups

Subgroups, images, finite direct products and extensions with a cyclic kernel, and
supersolvable groups are solvable: `grp.solvable.supersolvable-closure`.
-/

namespace Arche.Lessons.Solvable.SupersolvableClosure

open scoped commutatorElement
open Subgroup Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools

universe u v

variable {G : Type u} [Group G] {G' : Type v} [Group G']

/-- The factor `H / K` is cyclic, as in the definition of a supersolvable group. -/
abbrev CyclicFactor {G : Type u} [Group G] (H K : Subgroup G) : Prop :=
  FactorHas (fun Q _ => IsCyclic Q) H K

/-- If `φ : H → H'` has `φ⁻¹(K') = K`, then `H / K` is isomorphic to a subgroup of `H' / K'`, so it
is cyclic when `H' / K'` is. -/
theorem cyclicFactor_of_injective {H K : Subgroup G} {H' K' : Subgroup G'} (φ : H →* H')
    (hk : ∀ x : H, (x : G) ∈ K ↔ (φ x : G') ∈ K') (h : CyclicFactor H' K') : CyclicFactor H K := by
  obtain ⟨hn, hc⟩ := h
  let ψ : H →* Factor H' K' := (QuotientGroup.mk' _).comp φ
  have hψ : ψ.ker = K.subgroupOf H := by
    ext x
    exact (QuotientGroup.eq_one_iff (N := K'.subgroupOf H') (φ x)).trans (hk x).symm
  have hn' : (K.subgroupOf H).Normal := hψ ▸ ψ.normal_ker
  have hr : IsCyclic (H ⧸ ψ.ker) := isCyclic_of_injective _ (QuotientGroup.kerLift_injective ψ)
  exact ⟨hn', isCyclic_of_surjective _ (QuotientGroup.quotientMulEquivOfEq hψ).surjective⟩

/-- If `φ : H → H'` maps `K` into `K'` and is surjective modulo `K'`, then `H' / K'` is a quotient of
`H / K`, so it is cyclic when `H / K` is. -/
theorem cyclicFactor_of_surjective {H K : Subgroup G} {H' K' : Subgroup G'} (φ : H →* H')
    (hn' : (K'.subgroupOf H').Normal) (hk : ∀ x : H, (x : G) ∈ K → (φ x : G') ∈ K')
    (hs : ∀ y : H', ∃ x : H, (y : G')⁻¹ * φ x ∈ K') (h : CyclicFactor H K) :
    CyclicFactor H' K' := by
  obtain ⟨hn, hc⟩ := h
  refine ⟨hn', isCyclic_of_surjective
    (QuotientGroup.map (K.subgroupOf H) (K'.subgroupOf H') φ hk) fun y => ?_⟩
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨x, hx⟩ := hs y
  exact ⟨QuotientGroup.mk x, (QuotientGroup.eq.2 (mem_subgroupOf.2 hx)).symm⟩

theorem cyclicFactor_bot (N : Subgroup G) [IsCyclic N] : CyclicFactor N ⊥ := by
  obtain ⟨hn, ⟨e⟩⟩ := factor_bot_equiv N
  exact ⟨hn, isCyclic_of_surjective e.symm e.symm.surjective⟩

/-- A normal series with cyclic factors, given by the sequence of its terms. -/
theorem isSupersolvable_of_terms (n : ℕ) (f : ℕ → Subgroup G) (h0 : f 0 = ⊤) (hn : f n = ⊥)
    (hs : ∀ i < n, f (i + 1) ≤ f i) (hN : ∀ i, (f i).Normal)
    (hF : ∀ i < n, CyclicFactor (f i) (f (i + 1))) : IsSupersolvable G := by
  refine ⟨mkSeries n f h0 hn hs, fun i => hN i, factorsHave_iff.2 fun i (hi : i < n) => ?_⟩
  rw [show tm (mkSeries n f h0 hn hs) i = f i from tm_mkSeries hi.le,
    show tm (mkSeries n f h0 hn hs) (i + 1) = f (i + 1) from tm_mkSeries hi]
  exact hF i hi

/-- Part 1: the series `H ∩ Gᵢ`. -/
theorem isSupersolvable_subgroup (hG : IsSupersolvable G) (H : Subgroup G) :
    IsSupersolvable H := by
  obtain ⟨S, hS, hF⟩ := hG
  refine ⟨restrict S H, restrict_isNormal hS H, factorsHave_iff.2 fun i hi => ?_⟩
  rw [tm_restrict, tm_restrict]
  let φ : (tm S i).subgroupOf H →* tm S i :=
    (H.subtype.comp ((tm S i).subgroupOf H).subtype).codRestrict _ fun x => x.2
  exact cyclicFactor_of_injective φ (fun _ => Iff.rfl) (factorsHave_iff.1 hF i hi)

/-- Part 2 for a surjective homomorphism: the series `f(Gᵢ)`. -/
theorem isSupersolvable_of_surjective (hG : IsSupersolvable G) (f : G →* G')
    (hf : Function.Surjective f) : IsSupersolvable G' := by
  obtain ⟨S, hS, hF⟩ := hG
  have hN := image_isNormal hS hf
  refine ⟨image S f hf, hN, factorsHave_iff.2 fun i hi => ?_⟩
  have hn := isSubnormal_iff.1 (isSubnormal_of_isNormal hN) i hi
  rw [tm_image, tm_image] at hn ⊢
  refine cyclicFactor_of_surjective (f.subgroupMap (tm S i)) hn
    (fun x hx => mem_map_of_mem f hx) ?_ (factorsHave_iff.1 hF i hi)
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, by simp [one_mem]⟩

/-- Part 3 for two factors: the terms `Gᵢ × H`, and then the terms `1 × Hⱼ`. In the position `p`
stands `Gₚ × H_(p - n)`, where `Gₚ = 1` for `p ≥ n` and `p - n` is `0` for `p ≤ n`. -/
theorem isSupersolvable_prod {H : Type u} [Group H] (hG : IsSupersolvable G)
    (hH : IsSupersolvable H) : IsSupersolvable (G × H) := by
  obtain ⟨S, hS, hF⟩ := hG
  obtain ⟨T, hT, hF'⟩ := hH
  refine isSupersolvable_of_terms (S.length + T.length)
    (fun p => (tm S p).prod (tm T (p - S.length))) (by simp)
    (by simp [tm_of_le S (Nat.le_add_right _ _)])
    (fun p _ => prod_mono (tm_antitone S p.le_succ) (tm_antitone T (by omega)))
    (fun p => ?_) fun p hp => ?_
  · have := isNormal_iff.1 hS p
    have := isNormal_iff.1 hT (p - S.length)
    exact prod_normal _ _
  · rcases lt_or_ge p S.length with h | h
    · -- `(Gᵢ × H) / (Gᵢ₊₁ × H)` and `Gᵢ / Gᵢ₊₁`
      rw [Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le h, tm_zero]
      let φ : (tm S p).prod (⊤ : Subgroup H) →* tm S p :=
        ((MonoidHom.fst G H).comp (Subgroup.subtype _)).codRestrict _ fun x => x.2.1
      exact cyclicFactor_of_injective φ (fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, mem_top _⟩⟩)
        (factorsHave_iff.1 hF p h)
    · -- `(1 × Hⱼ) / (1 × Hⱼ₊₁)` and `Hⱼ / Hⱼ₊₁`
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show S.length + j + 1 - S.length = j + 1 by omega, Nat.add_sub_cancel_left,
        tm_of_le S h, tm_of_le S (h.trans (Nat.le_succ _))]
      let φ : (⊥ : Subgroup G).prod (tm T j) →* tm T j :=
        ((MonoidHom.snd G H).comp (Subgroup.subtype _)).codRestrict _ fun x => x.2.2
      exact cyclicFactor_of_injective φ (fun x => ⟨fun hx => hx.2, fun hx => ⟨x.2.1, hx⟩⟩)
        (factorsHave_iff.1 hF' j (by omega))

/-- The product of `m + 1` groups is the product of the first one and of the others. -/
def piSucc {m : ℕ} (A : Fin (m + 1) → Type u) [∀ i, Group (A i)] :
    A 0 × (∀ i : Fin m, A i.succ) ≃* ∀ i, A i where
  toFun x := Fin.cons x.1 x.2
  invFun y := (y 0, fun i => y i.succ)
  left_inv _ := rfl
  right_inv y := Fin.cons_self_tail y
  map_mul' x y := by
    funext i
    refine Fin.cases rfl (fun _ => rfl) i

/-- Part 3, by induction on the number of factors. -/
theorem isSupersolvable_pi : ∀ {m : ℕ} (A : Fin m → Type u) [∀ i, Group (A i)],
    (∀ i, IsSupersolvable (A i)) → IsSupersolvable (∀ i, A i)
  | 0, _, _, _ => ⟨trivialSeries _, fun _ => inferInstanceAs (⊤ : Subgroup _).Normal,
      fun i => i.elim0⟩
  | _ + 1, A, _, h => isSupersolvable_of_surjective
      (isSupersolvable_prod (h 0) (isSupersolvable_pi (fun i => A i.succ) fun i => h i.succ))
      (piSucc A).toMonoidHom (piSucc A).surjective

/-- Part 4: the inverse images in `G` of the terms of a series of `G / N`, and then `1`. -/
theorem isSupersolvable_of_cyclic_normal (N : Subgroup G) [N.Normal] (hN : IsCyclic N)
    (hQ : IsSupersolvable (G ⧸ N)) : IsSupersolvable G := by
  obtain ⟨S, hS, hF⟩ := hQ
  have hlast : (tm S S.length).comap (QuotientGroup.mk' N) = N := by
    rw [tm_length, MonoidHom.comap_bot, QuotientGroup.ker_mk']
  refine isSupersolvable_of_terms (S.length + 1)
    (fun i => if i ≤ S.length then (tm S i).comap (QuotientGroup.mk' N) else ⊥) (by simp) (by simp)
    (fun i hi => ?_) (fun i => ?_) fun i hi => ?_
  · split_ifs
    · exact comap_mono (tm_antitone S i.le_succ)
    · omega
    · exact bot_le
    · exact le_rfl
  · split_ifs
    · exact (isNormal_iff.1 hS i).comap _
    · infer_instance
  · rcases (Nat.le_of_lt_succ hi).lt_or_eq with h | rfl
    · rw [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)]
      exact cyclicFactor_of_injective ((QuotientGroup.mk' N).subgroupComap (tm S i))
        (fun _ => Iff.rfl) (factorsHave_iff.1 hF i h)
    · rw [ite_eq_left le_rfl, ite_eq_right (by omega), hlast]
      exact cyclicFactor_bot N

/-- Part 5: the factors are abelian, so `G⁽ⁱ⁾ ≤ Gᵢ` for every `i`. -/
theorem isSolvable_of_isSupersolvable (hG : IsSupersolvable G) : Group.IsSolvable G := by
  obtain ⟨S, _, hF⟩ := hG
  have key : ∀ i ≤ S.length, Subgroup.derivedSeries G i ≤ tm S i := by
    intro i
    induction i with
    | zero => intro _; rw [tm_zero]; exact le_top
    | succ i ih =>
      intro hi
      obtain ⟨hn, hc⟩ := factorsHave_iff.1 hF i hi
      rw [Subgroup.derivedSeries_succ, commutator_le]
      intro a ha b hb
      have ha := ih (by omega) ha
      have hb := ih (by omega) hb
      let π := QuotientGroup.mk' ((tm S (i + 1)).subgroupOf (tm S i))
      have h : π ⁅(⟨a, ha⟩ : tm S i), ⟨b, hb⟩⁆ = 1 := by
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact hc.commGroup.mul_comm _ _
      exact mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 h)
  exact ⟨S.length, le_bot_iff.1 ((key _ le_rfl).trans (tm_length S).le)⟩

/-- `grp.solvable.supersolvable-closure.proof-restrict-and-project-a-series`: the five parts of the
theorem, for groups that may be infinite. -/
theorem supersolvable_closure :
    (∀ (G : Type u) [Group G], IsSupersolvable G → ∀ H : Subgroup G, IsSupersolvable H) ∧
    (∀ (G : Type u) [Group G], IsSupersolvable G →
      (∀ (K : Type v) [Group K] (f : G →* K), IsSupersolvable f.range) ∧
      ∀ (N : Subgroup G) [N.Normal], IsSupersolvable (G ⧸ N)) ∧
    (∀ (m : ℕ) (A : Fin m → Type u) [∀ i, Group (A i)], (∀ i, IsSupersolvable (A i)) →
      IsSupersolvable (∀ i, A i)) ∧
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], IsCyclic N → IsSupersolvable (G ⧸ N) →
      IsSupersolvable G) ∧
    ∀ (G : Type u) [Group G], IsSupersolvable G → Group.IsSolvable G :=
  ⟨fun _ _ h => isSupersolvable_subgroup h,
    fun _ _ h => ⟨fun _ _ f => isSupersolvable_of_surjective h f.rangeRestrict
      f.rangeRestrict_surjective, fun N _ => isSupersolvable_of_surjective h _
      (QuotientGroup.mk'_surjective N)⟩,
    fun _ A _ h => isSupersolvable_pi A h,
    fun _ _ N _ hN h => isSupersolvable_of_cyclic_normal N hN h,
    fun _ _ h => isSolvable_of_isSupersolvable h⟩

end Arche.Lessons.Solvable.SupersolvableClosure
