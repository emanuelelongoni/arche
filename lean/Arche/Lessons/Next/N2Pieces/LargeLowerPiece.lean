import Arche.Lessons.Next.N2Pieces.Factors
import Arche.Lessons.Products.InternalProductRecognition
import Arche.Lessons.GroupProofs.Homomorphisms.NormalSubgroupsAndAutomorphisms
import Arche.Lessons.SmallSimple.Alternating
import Arche.Lessons.Permutations.AutByThreeCycles
import Arche.Lessons.Next.N2Obey.Shadowless

/-! # When a large lower piece leaves only one way

Certificate for `grp.pieces.large-lower-piece.proof`. -/

namespace Arche.Lessons.Next.N2Pieces.LargeLowerPiece

open TauCeti Subgroup Factors
open scoped Pointwise

universe u v

variable {G : Type u} [Group G]

/-- Step 1. The centraliser of a normal subgroup that is simple and not abelian is normal and meets
it trivially. -/
theorem step1 (N : Subgroup G) [N.Normal] [IsSimpleGroup N] (nab : ¬ ∀ a b : N, a * b = b * a) :
    (centralizer (N : Set G)).Normal ∧ centralizer (N : Set G) ⊓ N = ⊥ := by
  have nor : (centralizer (N : Set G)).Normal := inferInstance
  refine ⟨nor, ?_⟩
  -- `C ∩ N` is the centre of `N`
  have centre : (centralizer (N : Set G)).subgroupOf N = center N := by
    ext x
    rw [mem_subgroupOf, mem_centralizer_iff, mem_center_iff]
    exact ⟨fun h y => Subtype.ext (h y y.2), fun h y hy => congrArg Subtype.val (h ⟨y, hy⟩)⟩
  have bot : center N = ⊥ := by
    refine ((inferInstance : (center N).Normal).eq_bot_or_eq_top).resolve_right fun top => ?_
    exact nab fun a b => (mem_center_iff.1 (top ▸ mem_top b) a)
  rw [← centre, subgroupOf_eq_bot] at bot
  exact bot.eq_bot

/-- Step 2, part (a). -/
theorem partA [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (nab : ¬ ∀ a b : N, a * b = b * a) [IsSimpleGroup (G ⧸ N)]
    (small : Nat.card (MulAut N) < Nat.card G) : Nonempty (G ≃* N × (G ⧸ N)) := by
  obtain ⟨nor, meet⟩ := step1 N nab
  let C := centralizer (N : Set G)
  -- the image of `C` in the simple group `G / N`
  have image : (C.map (QuotientGroup.mk' N)).Normal :=
    nor.map _ (QuotientGroup.mk'_surjective N)
  have full : C.map (QuotientGroup.mk' N) = ⊤ := by
    refine image.eq_bot_or_eq_top.resolve_left fun bot => ?_
    have le : C ≤ N := by
      rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at bot
    have triv : C = ⊥ := by rw [← meet]; exact (inf_eq_left.2 le).symm
    -- then `G` is isomorphic to a subgroup of `Aut N`
    obtain ⟨-, _, A, ⟨e⟩⟩ :=
      (GroupProofs.Homomorphisms.NormalSubgroupsAndAutomorphisms.n_over_c N).2.2.1 inferInstance
    have := Nat.card_congr e.toEquiv
    rw [← Subgroup.index_eq_card, show centralizer (N : Set G) = ⊥ from triv, index_bot] at this
    have := this ▸ Subgroup.card_le_card_group A
    omega
  have sup : N ⊔ C = ⊤ := by
    have := congrArg (Subgroup.comap (QuotientGroup.mk' N)) full
    rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', comap_top, sup_comm] at this
  -- `G` is the direct product of `N` and `C`
  obtain ⟨μ, -⟩ := Products.InternalProductRecognition.product_recognition.{u, u, u}.1 N C
    inferInstance nor (by rw [← mul_normal, sup]; rfl) (by rw [inf_comm]; exact meet)
  -- `C ≅ C N / N = G / N`
  let f : C →* G ⧸ N := (QuotientGroup.mk' N).comp C.subtype
  have bij : Function.Bijective f := by
    constructor
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      have hN : (x : G) ∈ N := (QuotientGroup.eq_one_iff (x : G)).1 hx
      exact Subtype.ext (mem_bot.1 (meet ▸ ⟨x.2, hN⟩ : (x : G) ∈ (⊥ : Subgroup G)))
    · rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, range_subtype, full]
  exact ⟨μ.symm.trans (MulEquiv.prodCongr (MulEquiv.refl N) (MulEquiv.ofBijective f bij))⟩

/-- An automorphism is determined by the images of two generators, and these are not both `e`. -/
theorem aut_lt {N : Type u} [Group N] [Finite N] [Nontrivial N] {x y : N}
    (gen : closure {x, y} = ⊤) : Nat.card (MulAut N) < Nat.card N * Nat.card N := by
  let F : MulAut N → N × N := fun a => (a x, a y)
  have inj : Function.Injective F := by
    intro a b h
    have : a.toMonoidHom = b.toMonoidHom := MonoidHom.eq_of_eqOn_dense gen (by
      rintro _ (rfl | rfl)
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h)
    exact MulEquiv.toMonoidHom_injective this
  have miss : (1, 1) ∉ Set.range F := by
    rintro ⟨a, h⟩
    have hx : x = 1 := (map_eq_one_iff a a.injective).1 (congrArg Prod.fst h)
    have hy : y = 1 := (map_eq_one_iff a a.injective).1 (congrArg Prod.snd h)
    refine bot_ne_top (α := Subgroup N) (gen ▸ ?_)
    rw [hx, hy, eq_comm, closure_eq_bot_iff]
    simp
  rw [← Nat.card_prod]
  have := Fintype.ofFinite N
  have := Fintype.ofFinite (MulAut N)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem F inj miss

/-- Step 3, part (b). -/
theorem partB (S : Type v) [Group S] [Finite S] [IsSimpleGroup S]
    (nab : ¬ ∀ a b : S, a * b = b * a) (gen : ∃ x y : S, closure {x, y} = ⊤)
    (G : Type u) [Group G] :
    HasPieces G (fun _ : Fin 2 => S) ↔ Nonempty (G ≃* S × S) := by
  have two : (Finset.univ.val.map fun _ : Fin 2 => IsoClass.mk S) =
      IsoClass.mk S ::ₘ {IsoClass.mk S} := by
    simp
  rw [hasPieces_iff, two]
  constructor
  · rintro ⟨fin, h⟩
    have : Nontrivial G := by
      by_contra triv
      rw [compositionFactors_eq_zero_iff.2 (not_nontrivial_iff_subsingleton.1 triv)] at h
      exact Multiset.cons_ne_zero h.symm
    -- a normal subgroup `N ≅ S` with `G / N ≅ S`
    obtain ⟨N, nor, simple, hN⟩ := second_term G
    rw [h] at hN
    have top : IsoClass.mk (G ⧸ N) = IsoClass.mk S := by
      have := hN ▸ Multiset.mem_cons_self (IsoClass.mk (G ⧸ N)) (compositionFactors N)
      simpa using this
    rw [top, Multiset.cons_inj_right] at hN
    have simpleN : IsSimpleGroup N := by
      rw [← compositionLength_eq_one_iff, ← card_compositionFactors, ← hN, Multiset.card_singleton]
    rw [compositionFactors_of_isSimpleGroup, Multiset.singleton_inj] at hN
    obtain ⟨e⟩ := IsoClass.mk_eq_mk_iff.1 hN
    obtain ⟨q⟩ := IsoClass.mk_eq_mk_iff.1 top
    -- `|Aut N| < |N|² = |G|`
    obtain ⟨x, y, hxy⟩ := gen
    have genN : closure {e x, e y} = ⊤ := by
      have := MonoidHom.map_closure e.toMonoidHom {x, y}
      rw [hxy, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 e.surjective,
        Set.image_pair] at this
      exact this.symm
    have card : Nat.card G = Nat.card N * Nat.card N := by
      rw [card_eq_card_quotient_mul_card_subgroup N, Nat.card_congr (q.trans e).toEquiv]
    obtain ⟨d⟩ := partA N (fun c => nab fun a b => e.injective (by rw [map_mul, map_mul, c]))
      (card ▸ aut_lt genN)
    exact ⟨d.trans (MulEquiv.prodCongr e.symm q)⟩
  · rintro ⟨e⟩
    have fin : Finite G := Finite.of_equiv _ e.symm.toEquiv
    refine ⟨fin, ?_⟩
    rw [compositionFactors_congr e, compositionFactors_prod, compositionFactors_of_isSimpleGroup]
    rfl

abbrev A5 := alternatingGroup (Fin 5)
abbrev S5 := Equiv.Perm (Fin 5)

theorem A5_nonabelian : ¬ ∀ a b : A5, a * b = b * a := fun h =>
  absurd (h N2Obey.Shadowless.three N2Obey.Shadowless.five) (by decide)

/-- Step 4: `A₅` is generated by an element of order three and one of order five. -/
theorem A5_generated : ∃ x y : A5, orderOf x = 3 ∧ orderOf y = 5 ∧ closure {x, y} = ⊤ := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact ⟨N2Obey.Shadowless.three, N2Obey.Shadowless.five,
    orderOf_eq_prime N2Obey.Shadowless.three_pow (by decide),
    orderOf_eq_prime N2Obey.Shadowless.five_pow (by decide),
    N2Obey.Shadowless.generate _ (subset_closure (by simp)) (subset_closure (by simp))⟩

/-- Step 4: in `S₅` with `N = A₅` both numbers are `120`, the quotient is simple with two elements,
and `S₅` is not `A₅ × C₂`. -/
theorem example_S5 : IsSimpleGroup A5 ∧ IsSimpleGroup (S5 ⧸ A5) ∧
    Nonempty (S5 ⧸ A5 ≃* Multiplicative (ZMod 2)) ∧
    Nat.card (MulAut A5) = 120 ∧ Nat.card S5 = 120 ∧
    ¬ Nonempty (S5 ≃* A5 × (S5 ⧸ A5)) ∧ ¬ Nonempty (S5 ≃* A5 × Multiplicative (ZMod 2)) := by
  have two : Nat.card (S5 ⧸ A5) = 2 := by
    rw [← Subgroup.index_eq_card, alternatingGroup.index_eq_two]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have q : S5 ⧸ A5 ≃* Multiplicative (ZMod 2) := mulEquivOfPrimeCardEq two (Nat.card_zmod 2)
  have no : ¬ Nonempty (S5 ≃* A5 × Multiplicative (ZMod 2)) := by
    rintro ⟨e⟩
    -- an element other than `e` that commutes with everything
    let z : A5 × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
    have central : e.symm z ∈ center S5 := mem_center_iff.2 fun g => by
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply]
      exact Prod.ext (by simp [z]) (mul_comm _ _)
    have triv : ∀ s : S5, (∀ g : S5, g * s = s * g) → s = 1 := by
      intro s hs
      by_contra ne
      obtain ⟨a, ha⟩ : ∃ a, s a ≠ a := by
        by_contra h
        push Not at h
        exact ne (Equiv.ext h)
      obtain ⟨c, hca, hcs⟩ : ∃ c, c ≠ a ∧ c ≠ s a := by
        revert ha; generalize s a = b; revert a b; decide
      -- the exchange of `s a` and `c` fixes `a`
      have := Equiv.congr_fun (hs (Equiv.swap (s a) c)) a
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne ha.symm hca.symm] at this
      exact hcs this
    have := triv _ (mem_center_iff.1 central)
    rw [map_eq_one_iff _ e.symm.injective] at this
    have := congrArg (fun w => Multiplicative.toAdd w.2) this
    exact absurd (show (1 : ZMod 2) = 0 from this) one_ne_zero
  refine ⟨SmallSimple.Alternating.alternating_simple le_rfl, isSimpleGroup_of_prime_card two,
    ⟨q⟩, ?_, ?_, ?_, no⟩
  · exact ((Permutations.AutByThreeCycles.alternatingByThreeCycles 5).2.2.1
      (by norm_num) (by norm_num)).2.1
  · rw [Nat.card_perm, Nat.card_fin]; rfl
  · exact fun ⟨e⟩ => no ⟨e.trans (MulEquiv.prodCongr (MulEquiv.refl _) q)⟩

/-- **`grp.pieces.large-lower-piece.proof`.** (a) If `N` is a normal subgroup of the finite group `G`,
simple and not abelian, with simple quotient, and `|Aut N| < |G|`, then `G ≅ N × G / N`. (b) For a
finite simple group `S`, not abelian and generated by two elements, the groups with the pieces `S, S`
are exactly those isomorphic to `S × S`. The group `A₅` is generated by two elements, and `A₅ × A₅` is
the only group with the pieces `A₅, A₅`. For `N = A₅` in `S₅` both numbers in (a) are `120`, and the
conclusion fails. -/
theorem large_lower_piece :
    (∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      IsSimpleGroup N → (¬ ∀ a b : N, a * b = b * a) → IsSimpleGroup (G ⧸ N) →
      Nat.card (MulAut N) < Nat.card G → Nonempty (G ≃* N × (G ⧸ N))) ∧
    (∀ (S : Type v) [Group S] [Finite S], IsSimpleGroup S → (¬ ∀ a b : S, a * b = b * a) →
      (∃ x y : S, closure {x, y} = ⊤) → ∀ (G : Type u) [Group G],
        HasPieces G (fun _ : Fin 2 => S) ↔ Nonempty (G ≃* S × S)) ∧
    (∀ (G : Type u) [Group G], HasPieces G (fun _ : Fin 2 => A5) ↔ Nonempty (G ≃* A5 × A5)) ∧
    (IsSimpleGroup A5 ∧ IsSimpleGroup (S5 ⧸ A5) ∧
      Nonempty (S5 ⧸ A5 ≃* Multiplicative (ZMod 2)) ∧
      Nat.card (MulAut A5) = 120 ∧ Nat.card S5 = 120 ∧
      ¬ Nonempty (S5 ≃* A5 × (S5 ⧸ A5)) ∧ ¬ Nonempty (S5 ≃* A5 × Multiplicative (ZMod 2))) := by
  refine ⟨fun G _ _ N _ _ nab _ small => partA N nab small,
    fun S _ _ _ nab gen G _ => partB S nab gen G, fun G _ => ?_, example_S5⟩
  have := example_S5.1
  obtain ⟨x, y, -, -, gen⟩ := A5_generated
  exact partB A5 A5_nonabelian ⟨x, y, gen⟩ G

end Arche.Lessons.Next.N2Pieces.LargeLowerPiece
