import Arche.Lessons.GeneralMatchings.TutteSaturation
import Mathlib.Data.Rat.Cast.Order

/-! The formula of Tutte and Berge, by adding vertices that are joined to everything. -/

namespace Arche.Lessons.GeneralMatchings.Deficiency
open SimpleGraph Shared

variable {V : Type*} [Finite V] {G M : SimpleGraph V}

/-- Step 1. A matching misses at least `o(G - S) - |S|` vertices. -/
theorem lower (hM : IsMatching G M) (S : Set V) :
    (oddPieces G Sᶜ).ncard ≤ S.ncard + (missed M Set.univ).ncard := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Set.eq_empty_of_forall_notMem (s := oddPieces G Sᶜ) fun K hK => hV.elim hK.1.nonempty.choose]
    simp
  -- The odd components without a missed vertex have different partners in `S`.
  have h1 : {K ∈ oddPieces G Sᶜ | ∀ x ∈ K, Covers M x}.ncard ≤ S.ncard := by
    have h : ∀ K ∈ {K ∈ oddPieces G Sᶜ | ∀ x ∈ K, Covers M x}, ∃ y ∈ S, ∃ x ∈ K, M.Adj x y := by
      rintro K ⟨⟨hK, ho⟩, hc⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := exists_out hM ho hc
      exact ⟨y, by_contra fun h => hy (hK.closed ⟨hM.le hxy, hK.subset hx, h⟩ hx), x, hx, hxy⟩
    choose! f hf x hx hxf using h
    refine Set.ncard_le_ncard_of_injOn f hf fun K hK L hL e => ?_
    have : x K = x L := hM.unique (hxf K hK).symm (e ▸ (hxf L hL).symm)
    exact hK.1.1.eq_of_mem hL.1.1 (hx K hK) (this ▸ hx L hL)
  -- Each of the others contains a missed vertex.
  have h2 : {K ∈ oddPieces G Sᶜ | ¬ ∀ x ∈ K, Covers M x}.ncard ≤ (missed M Set.univ).ncard := by
    have h : ∀ K ∈ {K ∈ oddPieces G Sᶜ | ¬ ∀ x ∈ K, Covers M x},
        ∃ x ∈ missed M Set.univ, x ∈ K := by
      rintro K ⟨-, hc⟩
      push Not at hc
      obtain ⟨x, hx, h⟩ := hc
      exact ⟨x, ⟨trivial, h⟩, hx⟩
    choose! f hf hfK using h
    refine Set.ncard_le_ncard_of_injOn f hf fun K hK L hL e => ?_
    exact hK.1.1.eq_of_mem hL.1.1 (hfK K hK) (e ▸ hfK L hL)
  refine le_trans ?_ ((Set.ncard_union_le _ _).trans (add_le_add h1 h2))
  refine Set.ncard_le_ncard fun K hK => ?_
  by_cases h : ∀ x ∈ K, Covers M x
  exacts [.inl ⟨hK, h⟩, .inr ⟨hK, h⟩]

/-- The graph with `d` new vertices, each joined to all other vertices, old and new. -/
def larger (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj p q := p ≠ q ∧ ∀ x y, p = .inl x → q = .inl y → G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun x y hx hy => (h.2 y x hy hx).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Finite V] in
lemma larger_comap (d : ℕ) : (larger G d).comap Sum.inl = G := by
  ext x y
  simp only [larger, comap_adj, Sum.inl.injEq, ne_eq]
  exact ⟨fun h => h.2 x y rfl rfl, fun h => ⟨h.ne, by rintro _ _ rfl rfl; exact h⟩⟩

/-- Step 2. If `d` is the maximum of `o(G - S) - |S|`, the larger graph has a perfect matching. -/
lemma larger_perfect {d : ℕ} (hle : ∀ S : Set V, (oddPieces G Sᶜ).ncard ≤ S.ncard + d)
    (heq : ∃ S : Set V, (oddPieces G Sᶜ).ncard = S.ncard + d) :
    ∃ F, IsPerfect (larger G d) F := by
  refine TutteSaturation.tutte.2 fun T => ?_
  rw [oddComp_induce]
  by_cases hD : ∀ i, Sum.inr i ∈ T
  · -- `T` contains all new vertices.
    have e : Tᶜ = Sum.inl '' (Sum.inl ⁻¹' T : Set V)ᶜ := by
      ext p
      rcases p with x | i <;> simp [hD]
    have e' : T = Sum.inl '' (Sum.inl ⁻¹' T : Set V) ∪ Set.range Sum.inr := by
      ext p
      rcases p with x | i <;> simp [hD]
    have h1 : T.ncard = (Sum.inl ⁻¹' T : Set V).ncard + d := by
      conv_lhs => rw [e']
      rw [Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
        ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
        Nat.card_fin]
      rw [Set.disjoint_left]
      rintro _ ⟨x, -, rfl⟩ ⟨i, hi⟩
      cases hi
    rw [e, oddPieces_image Sum.inl_injective, larger_comap, h1]
    exact hle _
  · -- Some new vertex is left, and the rest is connected.
    push Not at hD
    obtain ⟨i, hi⟩ := hD
    have mem : ∀ K, IsPiece (larger G d) Tᶜ K → Sum.inr i ∈ K := by
      intro K hK
      obtain ⟨p, hp⟩ := hK.nonempty
      by_cases hpi : p = Sum.inr i
      · exact hpi ▸ hp
      · exact hK.closed ⟨⟨hpi, fun x y _ h => by cases h⟩, hK.subset hp, hi⟩ hp
    have h1 : (oddPieces (larger G d) Tᶜ).ncard ≤ 1 := by
      rw [Set.ncard_le_one (Set.toFinite _)]
      exact fun K hK L hL => hK.1.eq_of_mem hL.1 (mem K hK.1) (mem L hL.1)
    rcases T.eq_empty_or_nonempty with rfl | hT
    · -- For `T = ∅` the number `|V| + d` is even.
      obtain ⟨S, hS⟩ := heq
      have h2 := odd_parity G Sᶜ
      have h3 := Set.ncard_add_ncard_compl S
      have h4 := odd_parity (larger G d) (∅ᶜ : Set (V ⊕ Fin d))
      have h5 : (∅ᶜ : Set (V ⊕ Fin d)).ncard = Nat.card V + d := by
        rw [Set.compl_empty, Set.ncard_univ, Nat.card_sum, Nat.card_fin]
      rw [Set.ncard_empty]
      omega
    · exact h1.trans ((Set.ncard_pos (Set.toFinite _)).2 hT)

/-- Step 3. Without the new vertices at most `d` vertices are missed. -/
lemma upper {d : ℕ} (h : ∃ F, IsPerfect (larger G d) F) : deficiency G ≤ d := by
  obtain ⟨F, hF, hc⟩ := h
  have hM : IsMatching G (F.comap Sum.inl) := by
    have := matching_comap (f := (Sum.inl : V → V ⊕ Fin d)) Sum.inl_injective hF
    rwa [larger_comap] at this
  have h1 : (missed (F.comap Sum.inl) (Set.univ : Set V)).ncard ≤ d := by
    have partner : ∀ x ∈ missed (F.comap Sum.inl) (Set.univ : Set V),
        ∃ p ∈ Set.range (Sum.inr : Fin d → V ⊕ Fin d), F.Adj (.inl x) p := by
      intro x hx
      obtain ⟨p, hp⟩ := hc (.inl x)
      rcases p with y | i
      exacts [(hx.2 ⟨y, hp⟩).elim, ⟨_, ⟨i, rfl⟩, hp⟩]
    rcases isEmpty_or_nonempty (V ⊕ Fin d) with hV | hV
    · have : IsEmpty V := ⟨fun x => hV.elim (.inl x)⟩
      rw [Set.eq_empty_of_isEmpty (missed _ _)]; simp
    choose! f hf hxf using partner
    have := Set.ncard_le_ncard_of_injOn f hf fun x hx y hy e =>
      Sum.inl_injective (hF.unique (hxf x hx).symm (e ▸ (hxf y hy).symm))
    rwa [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
      Nat.card_fin] at this
  have h2 := missed_add (U := Set.univ) (M := F.comap Sum.inl) (G := G) (by rwa [on_univ])
  have h3 := size_le_nu hM
  rw [Set.ncard_univ] at h2
  unfold deficiency; omega

/-- **The formula of Tutte and Berge**, `comb.matchings.deficiency`, by the proof
`comb.matchings.deficiency.proof`: `def(G)` is the maximum of `o(G - S) - |S|`, and `ν(G)` is the
minimum of `(|V| + |S| - o(G - S)) / 2`. -/
theorem tutte_berge (G : SimpleGraph V) :
    IsGreatest (Set.range fun S : Set V => (oddComp (G.induce Sᶜ) : ℤ) - S.ncard) (deficiency G) ∧
    IsLeast (Set.range fun S : Set V =>
      ((Nat.card V : ℚ) + S.ncard - oddComp (G.induce Sᶜ)) / 2) (nu G) := by
  simp only [oddComp_induce]
  -- Let `d` be the maximum. The set `S = ∅` shows that it is not negative.
  obtain ⟨S₀, -, hmax⟩ := Set.exists_max_image (Set.univ : Set (Set V))
    (fun S => ((oddPieces G Sᶜ).ncard : ℤ) - S.ncard) (Set.toFinite _) ⟨∅, trivial⟩
  have h0 := hmax ∅ trivial
  rw [Set.ncard_empty] at h0
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (a := ((oddPieces G S₀ᶜ).ncard : ℤ) - S₀.ncard) (by omega)
  have h1 : deficiency G ≤ d := upper (larger_perfect
    (fun S => by have := hmax S trivial; omega) ⟨S₀, by omega⟩)
  obtain ⟨M, hM, -⟩ := exists_maximum G
  obtain ⟨h2, h3⟩ := missed_deficiency hM
  have low : ∀ S : Set V, (oddPieces G Sᶜ).ncard ≤ S.ncard + deficiency G :=
    fun S => h2 ▸ lower hM.1 S
  have h4 := low S₀
  have h3' : (deficiency G : ℚ) + 2 * nu G = Nat.card V := by exact_mod_cast h3
  refine ⟨⟨⟨S₀, by dsimp only; omega⟩, ?_⟩, ⟨S₀, ?_⟩, ?_⟩
  · rintro _ ⟨S, rfl⟩
    have := low S
    dsimp only; omega
  · have : ((oddPieces G S₀ᶜ).ncard : ℚ) = S₀.ncard + deficiency G := by
      exact_mod_cast (show (oddPieces G S₀ᶜ).ncard = S₀.ncard + deficiency G by omega)
    dsimp only
    linarith
  · rintro _ ⟨S, rfl⟩
    have : ((oddPieces G Sᶜ).ncard : ℚ) ≤ S.ncard + deficiency G := by exact_mod_cast low S
    dsimp only
    linarith

end Arche.Lessons.GeneralMatchings.Deficiency
