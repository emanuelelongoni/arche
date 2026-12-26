import Arche.Lessons.Next.N9Lost.TwoNetworks

/-! # Two trees glued at some points, and two stars -/

namespace Arche.Lessons.Next.N9Lost.TwoTrees

open Finsupp Function Arche.Lessons.First.W2Sequences Arche.Lessons.Next.N9Lost.TwoNetworks

variable {V E : Type*} {s t : E → V} (k : Type*) [Field k]

/-- A tree: one component and no loop. -/
def IsTree (s t : E → V) : Prop := Nat.card (Graph.Comp s t) = 1 ∧ ¬∃ l, Graph.IsLoop s t l

/-- Vertices that are joined in a part are joined in the graph. -/
theorem joined (P : Part s t) {v w : P.verts}
    (h : Quotient.mk (Graph.comp P.src P.tgt) v = Quotient.mk (Graph.comp P.src P.tgt) w) :
    Quotient.mk (Graph.comp s t) (v : V) = Quotient.mk (Graph.comp s t) (w : V) := by
  rw [Quotient.eq] at h
  induction h with
  | rel v w h => obtain ⟨e, rfl, rfl⟩ := h; exact Quotient.sound (.rel _ _ ⟨e, rfl, rfl⟩)
  | refl v => rfl
  | symm v w _ ih => exact ih.symm
  | trans u v w _ _ ih ih' => exact ih.trans ih'

/-- A tree has `h = 0` and `c = 1`. -/
theorem tree_dims [Finite V] [Finite E] (P : Part s t) (h : IsTree P.src P.tgt) :
    Module.finrank k (P.H1 k) = 0 ∧ Module.finrank k (P.H0 k) = 1 := by
  have := Fintype.ofFinite P.verts
  have := Fintype.ofFinite P.edges
  obtain ⟨⟨-, -, c⟩, -, l⟩ := Graph.graph P.src P.tgt k
  exact ⟨by rw [show P.H1 k = ⊥ from l.2 h.2, finrank_bot], c.trans h.1⟩

/-- Without edges, `h = 0` and `c` is the number of vertices. -/
theorem points_dims [Finite V] [Finite E] (P : Part s t) (h : P.edges = ∅) :
    Module.finrank k (P.H1 k) = 0 ∧ Module.finrank k (P.H0 k) = P.verts.ncard := by
  have := Fintype.ofFinite P.verts
  have : IsEmpty P.edges := by rw [h]; infer_instance
  have r := LinearMap.finrank_range_add_finrank_ker (K := k) (P.d k)
  have q := Submodule.finrank_quotient_add_finrank (R := k) (LinearMap.range (P.d k))
  have z : Module.finrank k (P.edges →₀ k) = 0 := Module.finrank_zero_of_subsingleton
  have v : Module.finrank k (P.verts →₀ k) = P.verts.ncard := by
    rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [z] at r
  constructor
  · change Module.finrank k (LinearMap.ker (P.d k)) = 0
    omega
  · change Module.finrank k (_ ⧸ LinearMap.range (P.d k)) = _
    omega

/-- Step 1, the count: two trees with exactly `m ≥ 1` common vertices and no common edge have
`m - 1` independent loops together. -/
theorem trees [Finite V] [Finite E] (P Q : Part s t)
    (hV : ∀ v, v ∈ P.verts ∨ v ∈ Q.verts) (hE : ∀ e, e ∈ P.edges ∨ e ∈ Q.edges)
    (tP : IsTree P.src P.tgt) (tQ : IsTree Q.src Q.tgt) (m : ℕ) (hm : 1 ≤ m)
    (cV : (P.verts ∩ Q.verts).ncard = m) (cE : P.edges ∩ Q.edges = ∅) :
    Module.finrank k (Graph.H1 s t k) = m - 1 := by
  have b := (two_networks (k := k) P Q hV hE).2
  obtain ⟨p1, p0⟩ := tree_dims k P tP
  obtain ⟨q1, q0⟩ := tree_dims k Q tQ
  obtain ⟨i1, i0⟩ := points_dims k (P.inter Q) cE
  -- The union has one piece.
  have one : Module.finrank k (Graph.H0 s t k) = 1 := by
    have := Fintype.ofFinite V
    have := Fintype.ofFinite E
    rw [(Graph.graph s t k).1.2.2]
    obtain ⟨o, ho⟩ : (P.verts ∩ Q.verts).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    have sP := (Nat.card_eq_one_iff_unique.1 tP.1).1
    have sQ := (Nat.card_eq_one_iff_unique.1 tQ.1).1
    have to_o : ∀ v, Quotient.mk (Graph.comp s t) v = Quotient.mk (Graph.comp s t) o := by
      intro v
      rcases hV v with h | h
      · exact joined P (v := ⟨v, h⟩) (w := ⟨o, ho.1⟩) (sP.elim _ _)
      · exact joined Q (v := ⟨v, h⟩) (w := ⟨o, ho.2⟩) (sQ.elim _ _)
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => ?_⟩, ⟨Quotient.mk _ o⟩⟩
    induction x using Quotient.ind
    induction y using Quotient.ind
    exact (to_o _).trans (to_o _).symm
  rw [p1, p0, q1, q0, i1, i0, one] at b
  change (_ : ℤ) = 0 + 0 - 0 + ((P.verts ∩ Q.verts).ncard : ℤ) - _ - _ + _ at b
  omega

/-! The two stars. The vertices are the tips `inl 0, inl 1, inl 2` and the centres `inr false`,
`inr true`; the ray `(c, i)` leads from the centre `c` to the tip `i`. -/

/-- The centre of a ray. -/
def centre (e : Bool × Fin 3) : Fin 3 ⊕ Bool := .inr e.1
/-- The tip of a ray. -/
def tip (e : Bool × Fin 3) : Fin 3 ⊕ Bool := .inl e.2

/-- The star with the centre `c`: its vertices are the tips and `c`, its edges the rays from `c`. -/
def star (c : Bool) : Part centre tip where
  verts := {v | ∀ b, v = .inr b → b = c}
  edges := {e | e.1 = c}
  s_mem := by rintro e h b hb; cases hb; exact h
  t_mem := by rintro e h b hb; cases hb

/-- The vertex of a tip in the common part. -/
def common (i : Fin 3) : ((star false).inter (star true)).verts :=
  ⟨.inl i, by constructor <;> (intro _ h; cases h)⟩

theorem common_bijective : Bijective common := by
  constructor
  · intro i j h
    exact Sum.inl_injective (congrArg Subtype.val h)
  · rintro ⟨i | b, h1, h2⟩
    · exact ⟨i, rfl⟩
    · exact absurd ((h1 b rfl).symm.trans (h2 b rfl)) (by decide)

theorem no_common : (star false).edges ∩ (star true).edges = ∅ := by
  ext e
  simp only [star, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2⟩
  rw [h1] at h2
  cases h2

theorem star_tree (c : Bool) : IsTree (star c).src (star c).tgt := by
  constructor
  · let o : (star c).verts := ⟨.inr c, fun b h => by cases h; rfl⟩
    have to_o : ∀ v, Quotient.mk (Graph.comp (star c).src (star c).tgt) v = Quotient.mk _ o := by
      rintro ⟨i | b, h⟩
      · exact (Quotient.sound (Relation.EqvGen.rel _ _ ⟨⟨(c, i), rfl⟩, rfl, rfl⟩)).symm
      · cases h b rfl; rfl
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => ?_⟩, ⟨Quotient.mk _ o⟩⟩
    induction x using Quotient.ind
    induction y using Quotient.ind
    exact (to_o _).trans (to_o _).symm
  · have := Fintype.ofFinite (star c).verts
    have := Fintype.ofFinite (star c).edges
    refine (Graph.graph (star c).src (star c).tgt ℚ).2.2.1 ((Submodule.eq_bot_iff _).2 ?_)
    -- The boundary has the coefficient of a ray at its tip.
    intro x hx
    have key : ∀ (y : (star c).edges →₀ ℚ) (e : (star c).edges),
        Graph.d (star c).src (star c).tgt ℚ y ((star c).tgt e) = y e := by
      intro y e
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, add_apply, ha, hb, add_apply]
      | single f r =>
        have h1 : (star c).src f ≠ (star c).tgt e := fun h => by cases congrArg Subtype.val h
        have h2 : (star c).tgt f = (star c).tgt e ↔ f = e := by
          refine ⟨fun h => ?_, congrArg _⟩
          obtain ⟨⟨b, i⟩, hf⟩ := f
          obtain ⟨⟨b', j⟩, he⟩ := e
          have : i = j := Sum.inl_injective (congrArg Subtype.val h)
          have hb : b = b' := Eq.trans hf (Eq.symm he)
          subst this hb; rfl
        by_cases hf : f = e
        · subst hf; simp [h1]
        · simp [h1, hf, h2]
    ext e
    rw [← key x e, LinearMap.mem_ker.1 hx]; rfl

/-- In `P` from the tip `a` over the centre to the tip `b`, and in `Q` back from `b` to `a`. -/
def round (a b : Fin 3) : List ((Bool × Fin 3) × Bool) :=
  [((false, a), false), ((false, b), true), ((true, b), false), ((true, a), true)]

theorem round_walk (a b : Fin 3) : Graph.IsWalk centre tip (.inl a) (round a b) (.inl a) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Step 1 of `x.mod.lost.pieces.solution` for the two stars. -/
theorem stars :
    IsTree (star false).src (star false).tgt ∧ IsTree (star true).src (star true).tgt ∧
    Module.finrank k (Graph.H1 centre tip k) = 2 ∧
    -- the classes of the three tips are a basis
    (∃ B : Module.Basis (Fin 3) k (((star false).inter (star true)).H0 k),
      ∀ i, B i = ((star false).inter (star true)).proj (single (common i) 1)) ∧
    ∀ a b : Fin 3, a ≠ b → Graph.IsLoop centre tip (round a b) ∧
      ∃ h : Graph.walkSum k (round a b) ∈ Graph.H1 centre tip k,
        ∀ δ, Rule (star false) (star true) δ → δ ⟨_, h⟩ =
          ((star false).inter (star true)).proj (single (common b) 1 - single (common a) 1) := by
  have hV : ∀ v, v ∈ (star false).verts ∨ v ∈ (star true).verts := by
    rintro (i | c)
    · exact .inl fun _ h => by cases h
    · cases c
      · exact .inl fun _ h => by cases h; rfl
      · exact .inr fun _ h => by cases h; rfl
  have hE : ∀ e, e ∈ (star false).edges ∨ e ∈ (star true).edges := by
    rintro ⟨c, i⟩
    cases c
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨star_tree _, star_tree _, ?_, ?_, ?_⟩
  · refine trees k _ _ hV hE (star_tree _) (star_tree _) 3 (by norm_num) ?_ no_common
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.ofBijective _ common_bijective)).symm.trans (by simp)
  · have : IsEmpty ((star false).inter (star true)).edges :=
      Set.isEmpty_coe_sort.2 no_common
    have r : LinearMap.range (((star false).inter (star true)).d k) = ⊥ := by
      rw [LinearMap.range_eq_bot]
      ext e
      exact isEmptyElim e
    let B := (Finsupp.basisSingleOne (R := k)
      (ι := ((star false).inter (star true)).verts)).reindex
        (Equiv.ofBijective _ common_bijective).symm
    refine ⟨B.map (Submodule.quotEquivOfEqBot _ r).symm, fun i => ?_⟩
    simp [B]
  · intro a b hab
    have hd := Graph.d_walkSum k (round_walk a b)
    refine ⟨⟨by simp [round], ⟨_, round_walk a b⟩, by simp [round, hab, hab.symm]⟩,
      LinearMap.mem_ker.2 (hd.trans (sub_self _)), fun δ hδ => ?_⟩
    let e (c : Bool) (i : Fin 3) : (star c).edges := ⟨(c, i), rfl⟩
    obtain ⟨y, hy, h⟩ := hδ ⟨_, LinearMap.mem_ker.2 (hd.trans (sub_self _))⟩
      (single (e false b) 1 - single (e false a) 1) (single (e true a) 1 - single (e true b) 1) (by
        simp only [Graph.walkSum, round, emb, e, map_sub, lmapDomain_apply, mapDomain_single,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, single_neg, ite_true,
          Bool.false_eq_true, ite_false]
        abel)
    rw [h]
    congr 1
    apply emb_injective
    rw [hy]
    simp [emb, e, common, centre, tip, mapDomain_sub]

end Arche.Lessons.Next.N9Lost.TwoTrees
