import Arche.Lessons.GeneralMatchings.TutteGallai

/-! Petersen's theorem on cubic graphs without bridges, from Tutte's theorem by counting edges. -/

namespace Arche.Lessons.GeneralMatchings.Petersen
open SimpleGraph Shared

variable {V : Type*} [Finite V] {G : SimpleGraph V} {S K : Set V}

/-- The edges between `K` and `S`, for disjoint sets, written with the end in `K` first. -/
def between (G : SimpleGraph V) (K S : Set V) : Set (V × V) :=
  {p | p.1 ∈ K ∧ p.2 ∈ S ∧ G.Adj p.1 p.2}

/-- The sum of the degrees of the vertices of `A`. -/
lemma sum_degrees (h3 : ∀ x, (G.neighborSet x).ncard = 3) (A : Set V) :
    {p : V × V | p.1 ∈ A ∧ G.Adj p.1 p.2}.ncard = 3 * A.ncard := by
  classical
  have := Fintype.ofFinite V
  rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := A.toFinset) (by intro p hp; simp at hp ⊢; exact hp.1), Set.ncard_eq_toFinset_card' A,
    mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← h3 x, ← Set.ncard_image_of_injective _ (Prod.mk_right_injective x), ← Set.ncard_coe_finset]
  congr 1; ext ⟨a, b⟩
  simp only [Finset.coe_filter, Set.mem_toFinset, Set.mem_ofPred_eq, Set.mem_image,
    mem_neighborSet, Prod.mk.injEq] at hx ⊢
  constructor
  · rintro ⟨⟨-, h⟩, rfl⟩; exact ⟨b, h, rfl, rfl⟩
  · rintro ⟨b, h, rfl, rfl⟩; exact ⟨⟨hx, h⟩, rfl⟩

/-- An edge inside a set is counted twice. -/
lemma inside_even (H : SimpleGraph V) : Even {p : V × V | H.Adj p.1 p.2}.ncard := by
  classical
  have := Fintype.ofFinite V
  have h := H.dart_card_eq_twice_card_edges
  have e : {p : V × V | H.Adj p.1 p.2} = Set.range (fun d : H.Dart => d.toProd) := by
    ext p
    exact ⟨fun h => ⟨⟨p, h⟩, rfl⟩, by rintro ⟨d, rfl⟩; exact d.adj⟩
  rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ Dart.toProd_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, h]
  exact even_two_mul _

/-- Step 1. At least three edges join an odd component of `G - S` to `S`. -/
theorem three_edges (h3 : ∀ x, (G.neighborSet x).ncard = 3)
    (hb : ∀ x y, G.Adj x y → ¬ G.IsBridge s(x, y)) (hK : K ∈ oddPieces G Sᶜ) :
    3 ≤ (between G K S).ncard := by
  obtain ⟨hK, ho⟩ := hK
  -- An edge at a vertex of `K` lies in `K` or leads to `S`.
  have leave : ∀ {x y}, G.Adj x y → x ∈ K → y ∉ K → y ∈ S := fun h hx hy =>
    by_contra fun hyS => hy (hK.closed ⟨h, hK.subset hx, hyS⟩ hx)
  have h1 : 3 * K.ncard = {p : V × V | (on G K).Adj p.1 p.2}.ncard + (between G K S).ncard := by
    rw [← sum_degrees h3, ← Set.ncard_union_eq]
    · congr 1; ext ⟨x, y⟩
      simp only [between, Set.mem_ofPred_eq, Set.mem_union, on_adj]
      constructor
      · rintro ⟨hx, h⟩
        by_cases hy : y ∈ K
        exacts [.inl ⟨h, hx, hy⟩, .inr ⟨hx, leave h hx hy, h⟩]
      · rintro (h | h)
        exacts [⟨h.2.1, h.1⟩, ⟨h.1, h.2.2⟩]
    · rw [Set.disjoint_left]
      exact fun p h h' => hK.subset h.2.2 h'.2.1
  -- So their number is odd.
  have h2 : (between G K S).ncard % 2 = 1 := by
    have h4 := Nat.even_iff.1 (inside_even (on G K))
    rw [Nat.odd_iff] at ho
    omega
  -- If there were only one, it would be a bridge.
  have h5 : (between G K S).ncard ≠ 1 := by
    intro h
    obtain ⟨⟨x, y⟩, hxy⟩ := Set.ncard_eq_one.1 h
    have hm : (x, y) ∈ between G K S := hxy ▸ rfl
    refine hb x y hm.2.2 (isBridge_iff.2 fun hr => hK.subset ?_ hm.2.1)
    refine reachable_closed (K := K) (fun a b hab ha => ?_) hm.1 hr
    rw [deleteEdges_adj] at hab
    by_contra hbK
    have : (a, b) ∈ between G K S := ⟨ha, leave hab.1 ha hbK, hab.1⟩
    rw [hxy] at this
    cases this
    exact hab.2 rfl
  omega

/-- **Petersen's theorem**, `comb.matchings.petersen`, by the proof
`comb.matchings.petersen.proof`. -/
theorem petersen (h3 : ∀ x, (G.neighborSet x).ncard = 3)
    (hb : ∀ x y, G.Adj x y → ¬ G.IsBridge s(x, y)) : ∃ M, IsPerfect G M := by
  classical
  -- Step 2. Count the edges between `S` and the odd components of `G - S`.
  refine TutteGallai.tutte.2 fun S => ?_
  rw [oddComp_induce]
  have hS : {p : V × V | p.2 ∈ S ∧ G.Adj p.1 p.2}.ncard = 3 * S.ncard := by
    rw [← sum_degrees h3, ← Set.ncard_image_of_injective _ Prod.swap_injective]
    congr 1; ext ⟨x, y⟩
    simp [G.adj_comm]
  set P := (Set.toFinite (oddPieces G Sᶜ)).toFinset with hP
  have h1 : 3 * (oddPieces G Sᶜ).ncard ≤ ∑ K ∈ P, (between G K S).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), mul_comm, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun K hK => three_edges h3 hb (by simpa [hP] using hK)
  have h2 : ∑ K ∈ P, (between G K S).ncard ≤ 3 * S.ncard := by
    rw [← hS, Set.ncard_eq_toFinset_card _ (Set.toFinite _),
      Finset.sum_congr rfl fun K _ => Set.ncard_eq_toFinset_card (between G K S) (Set.toFinite _),
      ← Finset.card_biUnion]
    · refine Finset.card_le_card fun p hp => ?_
      simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset] at hp ⊢
      obtain ⟨K, -, h⟩ := hp
      exact h.2
    · intro K hK L hL hne
      refine Finset.disjoint_left.2 fun p hp hp' => hne ?_
      rw [Set.Finite.mem_toFinset] at hp hp'
      have hK : K ∈ oddPieces G Sᶜ := by simpa [hP] using hK
      have hL : L ∈ oddPieces G Sᶜ := by simpa [hP] using hL
      exact hK.1.eq_of_mem hL.1 hp.1 hp'.1
  omega

end Arche.Lessons.GeneralMatchings.Petersen
