import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Finite

namespace Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check04

open Subgroup

private theorem relative {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (H K : Subgroup G) (a : f.ker ≤ H) (b : H ≤ K) :
    H.relIndex K = (H.map f).relIndex (K.map f) ∧
    ((H.subgroupOf K).Normal ↔ ((H.map f).subgroupOf (K.map f)).Normal) := by
  rw [relIndex_map_map, sup_eq_left.mpr a, sup_eq_left.mpr (a.trans b),
    normal_subgroupOf_iff b, normal_subgroupOf_iff (map_mono b)]
  refine ⟨rfl, ?_, ?_⟩
  · rintro h _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, h x y hx hy, by simp⟩
  · intro h x y hx hy
    have t := h (f x) (f y) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    rw [← comap_map_eq_self a]
    simpa only [mem_comap, map_mul, map_inv] using t

private theorem cosets {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (H K : Subgroup G) (a : f.ker ≤ H) :
    Nonempty ((K ⧸ H.subgroupOf K) ≃
      ((K.map f) ⧸ (H.map f).subgroupOf (K.map f))) := by
  let q : K → K.map f := fun k => ⟨f k, k, k.property, rfl⟩
  have chain {x y : K} : (x : K ⧸ H.subgroupOf K) = y ↔
      (q x : (K.map f) ⧸ (H.map f).subgroupOf (K.map f)) = q y := by
    rw [QuotientGroup.eq, QuotientGroup.eq]
    change (x : G)⁻¹ * y.val ∈ H ↔ (f x.val)⁻¹ * f y.val ∈ H.map f
    rw [← map_inv, ← map_mul, ← Subgroup.mem_comap, comap_map_eq_self a]
  let F : K ⧸ H.subgroupOf K → (K.map f) ⧸ (H.map f).subgroupOf (K.map f) :=
    Quotient.lift (fun x => (q x : (K.map f) ⧸ (H.map f).subgroupOf (K.map f)))
      (fun _ _ h => chain.mp (Quotient.sound h))
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩⟩
  · exact fun x y => Quotient.inductionOn₂ x y (fun _ _ h => chain.mpr h)
  · intro z
    induction z using Quotient.inductionOn with
    | _ y =>
      obtain ⟨_, k, hk, rfl⟩ := y
      exact ⟨QuotientGroup.mk (⟨k, hk⟩ : K), rfl⟩

abbrev S := Equiv.Perm (Fin 3)
def T : Subgroup S where
  carrier := {g | g 2 = 2}
  one_mem' := rfl
  mul_mem' := by
    intro x y hx hy
    change x (y 2) = 2
    rw [show y 2 = 2 from hy]
    exact hx
  inv_mem' := by
    intro x hx
    change x.symm 2 = 2
    exact x.symm_apply_eq.mpr (Eq.symm hx)

private theorem bad : ¬ T.Normal := by
  intro h
  have t := h.conj_mem (Equiv.swap 0 1) (by change Equiv.swap (0 : Fin 3) 1 2 = 2; decide)
    (Equiv.swap 0 2)
  exact (by decide : ¬ ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 *
    (Equiv.swap 0 2)⁻¹ : S) 2 = 2)) t

open QuotientGroup

-- With N = 1 the stabilizer is normal in itself but not in S or its quotient.
-- With N = S even the trivial subgroup maps onto the entire quotient.
abbrev p := mk' (⊥ : Subgroup S)
abbrev u := mk' (⊤ : Subgroup S)

theorem certificate {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (H K : Subgroup G) (a : N ≤ H) (b : H ≤ K) :
    let f := mk' N
    (∀ A : Subgroup G, N ≤ A → (A.map f).comap f = A) ∧
    (∀ B : Subgroup (G ⧸ N), N ≤ B.comap f ∧ (B.comap f).map f = B ∧
      ∀ x : G, x ∈ B.comap f ↔ ∃ y : G, f y ∈ B ∧ ∃ n ∈ N, y * n = x) ∧
    Nonempty ((K ⧸ H.subgroupOf K) ≃
      ((K.map f) ⧸ (H.map f).subgroupOf (K.map f))) ∧
    ((H.subgroupOf K).Normal ↔ ((H.map f).subgroupOf (K.map f)).Normal) ∧
    ((⊥ : Subgroup S) ≠ ⊤ ∧ (⊥ : Subgroup S).map u = (⊤ : Subgroup S).map u) ∧
    (¬ T ≤ ⊥) ∧ ¬ T.Normal ∧ ¬ (T.map p).Normal ∧ (T.subgroupOf T).Normal ∧
    (∀ A : Subgroup S, (A.map p : Set (S ⧸ (⊥ : Subgroup S))) ≠ ∅) ∧
    (∃ x y : S, x ≠ y ∧ u x = u y) ∧ (∃ x y : S, p x ≠ p y) ∧
    (⊤ : Subgroup S).relIndex ⊤ ≠ (⊥ : Subgroup S).relIndex ⊤ ∧
    (⊥ : Subgroup S).relIndex ⊥ ≠ ((⊥ : Subgroup S).map p).index ∧
    (⊤ : Subgroup S).relIndex ⊤ ≠ ((⊤ : Subgroup S).map u).relIndex ((⊤ : Subgroup S).map u) * Nat.card (⊤ : Subgroup S) := by
  intro f
  have ker : f.ker = N := ker_mk' N
  have kp : p.ker = ⊥ := ker_mk' _
  have badp : ¬ (T.map p).Normal := by
    intro h
    have hc : ((T.map p).comap p).Normal := by infer_instance
    rw [comap_map_eq_self (show p.ker ≤ T by rw [kp]; exact bot_le)] at hc
    exact bad hc
  have uni (x : S) : u x = 1 := (eq_one_iff x).mpr trivial
  have sz : Fintype.card S = 6 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
  have ne : ¬ T ≤ ⊥ := fun h => bad (by rw [le_bot_iff.mp h]; infer_instance)
  have ex : ∃ x : S, p x ≠ 1 := by
    by_contra! h
    apply ne
    rw [← kp]
    exact fun x _ => h x
  obtain ⟨x, hx⟩ := ex
  have fa : f.ker ≤ H := ker.le.trans a
  refine ⟨fun A ha => comap_map_eq_self (ker.le.trans ha), ?_, cosets f H K fa,
    (relative f H K fa b).2, ⟨bot_ne_top, ?_⟩, ne, bad, badp, ?_, ?_,
    ⟨x, 1, fun h => hx (by rw [h, map_one]), (uni x).trans (uni 1).symm⟩,
    ⟨x, 1, by rwa [map_one]⟩, ?_, ?_, ?_⟩
  · intro B
    refine ⟨?_, map_comap_eq_self_of_surjective (mk'_surjective N) B, ?_⟩
    · intro x hx
      change f x ∈ B
      rw [show f x = 1 from (ker.symm ▸ hx : x ∈ f.ker)]
      exact B.one_mem
    · intro z
      constructor
      · exact fun hz => ⟨z, hz, 1, N.one_mem, mul_one z⟩
      · rintro ⟨y, hy, n, hn, rfl⟩
        change f (y * n) ∈ B
        rw [map_mul, show f n = 1 from (ker.symm ▸ hn : n ∈ f.ker), mul_one]
        exact hy
  · apply le_antisymm (map_mono bot_le)
    rintro _ ⟨y, _, rfl⟩
    rw [uni]
    exact one_mem _
  · rw [subgroupOf_self]
    infer_instance
  · intro A h
    have t : (1 : S ⧸ (⊥ : Subgroup S)) ∈ (A.map p : Set _) := one_mem _
    rw [h] at t
    exact t
  · simp [sz]
  · have eq : ((⊥ : Subgroup S).map p).index = (⊥ : Subgroup S).index := by
      rw [← index_comap_of_surjective _ (mk'_surjective (⊥ : Subgroup S))]
      change (((⊥ : Subgroup S).map p).comap p).index = _
      rw [comap_map_eq_self kp.le]
    rw [eq]
    simp [sz]
  · simp [sz]

#print axioms certificate

end Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check04
