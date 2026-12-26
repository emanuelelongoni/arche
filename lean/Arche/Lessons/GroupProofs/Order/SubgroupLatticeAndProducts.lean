import Mathlib.GroupTheory.Goursat
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! # The complete lattice of subgroups, and direct products of coprime orders

Two proofs that the subgroups of a group form a complete lattice, one from intersections and one from
words, and two proofs that a subgroup of a product of finite groups of coprime orders is the product
of its projections, one with powers and one with Goursat's lemma. -/

namespace Arche.Lessons.GroupProofs.Order.SubgroupLatticeAndProducts

open Set

universe u v

/-! ## The complete lattice of subgroups -/

section Lattice

variable {G : Type u} [Group G]

/-- The theorem on the subgroup lattice. For a family `F` of subgroups: when the index set is
non-empty the intersection is a subgroup and is the infimum, among the subgroups and among all subsets;
for the empty family the infimum is `G`; the supremum is the generated subgroup `⟨⋃ F i⟩`, which is the
smallest subgroup containing every member, and is trivial for the empty family. Every set of subgroups
has an infimum and a supremum, and `{e}` and `G` are least and greatest. -/
def CompleteLatticeTheorem (G : Type u) [Group G] : Prop :=
  (∀ (ι : Type v) (F : ι → Subgroup G),
    (Nonempty ι → ∃ M : Subgroup G, (M : Set G) = ⋂ i, (F i : Set G) ∧ IsGLB (range F) M ∧
      IsGLB (range fun i => (F i : Set G)) (M : Set G)) ∧
    (IsEmpty ι → IsGLB (range F) ⊤ ∧
      IsGLB (range fun i => (F i : Set G)) ((⊤ : Subgroup G) : Set G)) ∧
    IsLUB (range F) (Subgroup.closure (⋃ i, (F i : Set G))) ∧
    (∀ L : Subgroup G, (∀ i, F i ≤ L) ↔ Subgroup.closure (⋃ i, (F i : Set G)) ≤ L) ∧
    (IsEmpty ι → Subgroup.closure (⋃ i, (F i : Set G)) = ⊥)) ∧
  (∀ S : Set (Subgroup G), (∃ M, IsGLB S M) ∧ ∃ J, IsLUB S J) ∧
  IsLeast (univ : Set (Subgroup G)) ⊥ ∧ IsGreatest (univ : Set (Subgroup G)) ⊤

/-- The intersection of a family of subgroups, as a subgroup (all of `G` for the empty family). -/
def inter {ι : Sort*} (F : ι → Subgroup G) : Subgroup G where
  carrier := {x | ∀ i, x ∈ F i}
  one_mem' i := (F i).one_mem
  mul_mem' hx hy i := (F i).mul_mem (hx i) (hy i)
  inv_mem' hx i := (F i).inv_mem (hx i)

theorem inter_coe {ι : Sort*} (F : ι → Subgroup G) : (inter F : Set G) = ⋂ i, (F i : Set G) := by
  ext x
  exact (mem_iInter).symm

theorem inter_isGLB {ι : Sort*} (F : ι → Subgroup G) : IsGLB (range F) (inter F) := by
  constructor
  · rintro _ ⟨i, rfl⟩ x hx
    exact hx i
  · intro L hL x hx i
    exact hL (mem_range_self i) hx

theorem inter_isGLB_sets {ι : Sort*} (F : ι → Subgroup G) :
    IsGLB (range fun i => (F i : Set G)) (inter F : Set G) := by
  constructor
  · rintro _ ⟨i, rfl⟩ x hx
    exact hx i
  · intro L hL x hx i
    exact hL (mem_range_self i) hx

theorem isGLB_empty {ι : Sort*} [IsEmpty ι] (F : ι → Subgroup G) : IsGLB (range F) ⊤ := by
  rw [range_eq_empty]
  exact ⟨fun _ h => h.elim, fun L _ x _ => Subgroup.mem_top x⟩

theorem isGLB_empty_sets {ι : Sort*} [IsEmpty ι] (F : ι → Subgroup G) :
    IsGLB (range fun i => (F i : Set G)) ((⊤ : Subgroup G) : Set G) := by
  rw [range_eq_empty]
  exact ⟨fun _ h => h.elim, fun L _ x _ => Subgroup.mem_top x⟩

/-- `grp.order.subgroup-lattice.proof-subgroups-are-intersection-closed`. Infima are intersections,
and the supremum of a family is the infimum, that is the intersection, of its upper bounds. The least
and greatest elements are read off the empty family. -/
theorem subgroups_are_intersection_closed (G : Type u) [Group G] :
    CompleteLatticeTheorem.{u, v} G := by
  -- every set of subgroups has an infimum
  have inf : ∀ S : Set (Subgroup G), IsGLB S (inter fun H : S => (H : Subgroup G)) := fun S => by
    have := inter_isGLB fun H : S => (H : Subgroup G)
    rwa [Subtype.range_coe] at this
  -- so the infimum of the upper bounds is a supremum
  have sup : ∀ S : Set (Subgroup G),
      IsLUB S (inter fun H : upperBounds S => (H : Subgroup G)) := fun S =>
    ⟨fun H hH => (inf (upperBounds S)).2 fun U hU => hU hH, (inf (upperBounds S)).1⟩
  -- the intersection of the subgroups containing the union is the generated subgroup
  have gen : ∀ {ι : Type v} (F : ι → Subgroup G),
      (inter fun H : upperBounds (range F) => (H : Subgroup G)) =
        Subgroup.closure (⋃ i, (F i : Set G)) := by
    intro ι F
    have contain : ∀ U : Subgroup G,
        U ∈ upperBounds (range F) ↔ (⋃ i, (F i : Set G)) ⊆ (U : Set G) := fun U => by
      rw [iUnion_subset_iff]
      exact ⟨fun h i => h (mem_range_self i), by rintro h _ ⟨i, rfl⟩; exact h i⟩
    ext x
    rw [Subgroup.mem_closure]
    exact ⟨fun h U hU => h ⟨U, (contain U).mpr hU⟩, fun h U => h U ((contain U).mp U.2)⟩
  have lub : ∀ {ι : Type v} (F : ι → Subgroup G),
      IsLUB (range F) (Subgroup.closure (⋃ i, (F i : Set G))) := fun F => gen F ▸ sup (range F)
  have trivial : ∀ {ι : Type v} [IsEmpty ι] (F : ι → Subgroup G),
      Subgroup.closure (⋃ i, (F i : Set G)) = ⊥ := fun F => by
    rw [iUnion_of_empty, Subgroup.closure_empty]
  let none : PEmpty.{v + 1} → Subgroup G := fun i => i.elim
  refine ⟨fun ι F => ⟨fun _ => ⟨inter F, inter_coe F, inter_isGLB F, inter_isGLB_sets F⟩,
    fun _ => ⟨isGLB_empty F, isGLB_empty_sets F⟩, lub F, fun L => ⟨fun h => (lub F).2 ?_, fun h i =>
      ((lub F).1 (mem_range_self i)).trans h⟩, fun _ => trivial F⟩,
    fun S => ⟨⟨_, inf S⟩, ⟨_, sup S⟩⟩, ⟨mem_univ _, ?_⟩, ⟨mem_univ _, ?_⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact h i
  · -- the supremum of the empty family lies below everything
    intro L _
    rw [← trivial none]
    exact (lub none).2 (by rintro _ ⟨i, -⟩; exact i.elim)
  · -- the infimum of the empty family lies above everything
    intro L _
    exact (isGLB_empty none).2 (by rintro _ ⟨i, -⟩; exact i.elim)

/-- The set `W` of all finite products of elements of `S`, for `S` closed under inverses. -/
def words (S : Set G) (hS : ∀ x ∈ S, x⁻¹ ∈ S) : Subgroup G where
  carrier := {x | ∃ l : List G, (∀ y ∈ l, y ∈ S) ∧ l.prod = x}
  one_mem' := ⟨[], by simp, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨l, hl, rfl⟩ ⟨m, hm, rfl⟩
    exact ⟨l ++ m, fun y hy => (List.mem_append.mp hy).elim (hl y) (hm y), List.prod_append⟩
  inv_mem' := by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨(l.map (·⁻¹)).reverse, fun y hy => ?_, (List.prod_inv_reverse l).symm⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    exact hS x (hl x hx)

/-- The union of a family of subgroups is closed under inverses. -/
theorem union_inv {ι : Sort*} (F : ι → Subgroup G) :
    ∀ x ∈ ⋃ i, (F i : Set G), x⁻¹ ∈ ⋃ i, (F i : Set G) := fun x hx => by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i, (F i).inv_mem hi⟩

/-- A subgroup contains `S` exactly when it contains every finite product of elements of `S`. -/
theorem subset_iff_words_le (S : Set G) (hS) (L : Subgroup G) : S ⊆ L ↔ words S hS ≤ L := by
  refine ⟨?_, fun h x hx => h ⟨[x], by simpa using hx, by simp⟩⟩
  rintro h _ ⟨l, hl, rfl⟩
  exact L.list_prod_mem fun y hy => h (hl y hy)

theorem words_eq_closure (S : Set G) (hS) : words S hS = Subgroup.closure S :=
  le_antisymm ((subset_iff_words_le S hS _).mp Subgroup.subset_closure)
    ((Subgroup.closure_le _).mpr ((subset_iff_words_le S hS _).mpr le_rfl))

theorem words_isLUB {ι : Sort*} (F : ι → Subgroup G) :
    IsLUB (range F) (words _ (union_inv F)) := by
  constructor
  · rintro _ ⟨i, rfl⟩ x hx
    exact (subset_iff_words_le _ (union_inv F) _).mpr le_rfl (mem_iUnion.mpr ⟨i, hx⟩)
  · intro L hL
    exact (subset_iff_words_le _ (union_inv F) L).mp
      (iUnion_subset fun i => hL (mem_range_self i))

theorem words_empty {ι : Sort*} [IsEmpty ι] (F : ι → Subgroup G) :
    words _ (union_inv F) = ⊥ := by
  refine eq_bot_iff.mpr ((subset_iff_words_le _ (union_inv F) _).mp ?_)
  rw [iUnion_of_empty]
  exact empty_subset _

/-- `grp.order.subgroup-lattice.proof-build-the-join-from-words`. The products of elements of the
members form a subgroup `W`, which is the least upper bound, and `W` is the generated subgroup. The
infima are the intersections, checked directly. -/
theorem build_the_join_from_words (G : Type u) [Group G] : CompleteLatticeTheorem.{u, v} G := by
  let none : PEmpty.{v + 1} → Subgroup G := fun i => i.elim
  refine ⟨fun ι F => ⟨fun _ => ⟨inter F, inter_coe F, inter_isGLB F, inter_isGLB_sets F⟩,
    fun _ => ⟨isGLB_empty F, isGLB_empty_sets F⟩, words_eq_closure _ (union_inv F) ▸ words_isLUB F, fun L => ?_,
    fun _ => words_eq_closure _ (union_inv F) ▸ words_empty F⟩,
    fun S => ⟨?_, ?_⟩, ⟨mem_univ _, ?_⟩, ⟨mem_univ _, ?_⟩⟩
  · rw [← words_eq_closure _ (union_inv F), ← subset_iff_words_le, iUnion_subset_iff]
    exact Iff.rfl
  · have := inter_isGLB fun H : S => (H : Subgroup G)
    rw [Subtype.range_coe] at this
    exact ⟨_, this⟩
  · have := words_isLUB fun H : S => (H : Subgroup G)
    rw [Subtype.range_coe] at this
    exact ⟨_, this⟩
  · intro L _
    rw [← words_empty none]
    exact (words_isLUB none).2 (by rintro _ ⟨i, -⟩; exact i.elim)
  · intro L _
    exact (isGLB_empty none).2 (by rintro _ ⟨i, -⟩; exact i.elim)

end Lattice

/-! ## Products of groups of coprime orders -/

section Coprime

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- `grp.order.product-of-coprime-lattices.proof-a-power-isolates-each-coordinate`. The conjuncts are
statement 1, and statement 2: `(A, B) ↦ A × B` is an isomorphism of lattices, with the two coordinate
formulas. An exponent that is `1` modulo `|G|` and `0` modulo `|H|` isolates the first coordinate. -/
theorem a_power_isolates_each_coordinate [Finite G] [Finite H]
    (co : Nat.gcd (Nat.card G) (Nat.card H) = 1) :
    (∀ L : Subgroup (G × H),
      L = (L.map (MonoidHom.fst G H)).prod (L.map (MonoidHom.snd G H))) ∧
    (∃ E : Subgroup G × Subgroup H ≃o Subgroup (G × H), ∀ A B, E (A, B) = A.prod B) ∧
    (∀ (A A' : Subgroup G) (B B' : Subgroup H),
      A.prod B ⊓ A'.prod B' = (A ⊓ A').prod (B ⊓ B') ∧
      A.prod B ⊔ A'.prod B' = (A ⊔ A').prod (B ⊔ B')) := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, (Nat.card G : ℤ) * a + Nat.card H * b = 1 :=
    ⟨_, _, by rw [← Nat.gcd_eq_gcd_ab, co, Nat.cast_one]⟩
  have killG : ∀ (g : G) (k : ℤ), g ^ ((Nat.card G : ℤ) * k) = 1 := fun g k => by
    rw [zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
  have killH : ∀ (h : H) (k : ℤ), h ^ ((Nat.card H : ℤ) * k) = 1 := fun h k => by
    rw [zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
  have keepG : ∀ g : G, g ^ ((Nat.card H : ℤ) * b) = g := fun g => by
    rw [eq_sub_of_add_eq' hab, zpow_sub, zpow_one, killG, inv_one, mul_one]
  have keepH : ∀ h : H, h ^ ((Nat.card G : ℤ) * a) = h := fun h => by
    rw [eq_sub_of_add_eq hab, zpow_sub, zpow_one, killH, inv_one, mul_one]
  have one : ∀ L : Subgroup (G × H),
      L = (L.map (MonoidHom.fst G H)).prod (L.map (MonoidHom.snd G H)) := by
    intro L
    have first : ∀ x ∈ L, ((x.1, 1) : G × H) ∈ L := fun x hx => by
      have := L.zpow_mem hx ((Nat.card H : ℤ) * b)
      rwa [show x ^ ((Nat.card H : ℤ) * b) = (x.1, 1) from
        Prod.ext (keepG x.1) (killH x.2 b)] at this
    have second : ∀ x ∈ L, ((1, x.2) : G × H) ∈ L := fun x hx => by
      have := L.zpow_mem hx ((Nat.card G : ℤ) * a)
      rwa [show x ^ ((Nat.card G : ℤ) * a) = (1, x.2) from
        Prod.ext (killG x.1 a) (keepH x.2)] at this
    refine le_antisymm (fun x hx => ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩) ?_
    rintro ⟨g, h⟩ ⟨⟨x, hx, hg⟩, ⟨y, hy, hh⟩⟩
    have hg' : x.1 = g := hg
    have hh' : y.2 = h := hh
    have := L.mul_mem (first x hx) (second y hy)
    rwa [Prod.mk_mul_mk, mul_one, one_mul, hg', hh'] at this
  have below : ∀ (A A' : Subgroup G) (B B' : Subgroup H),
      A.prod B ≤ A'.prod B' ↔ A ≤ A' ∧ B ≤ B' := fun A A' B B' =>
    ⟨fun h => ⟨fun g hg => (h (show ((g, 1) : G × H) ∈ A.prod B from ⟨hg, B.one_mem⟩)).1,
      fun k hk => (h (show ((1, k) : G × H) ∈ A.prod B from ⟨A.one_mem, hk⟩)).2⟩,
      fun h x hx => ⟨h.1 hx.1, h.2 hx.2⟩⟩
  let f : Subgroup G × Subgroup H ↪o Subgroup (G × H) :=
    OrderEmbedding.ofMapLEIff (fun p => p.1.prod p.2) fun p q => below p.1 q.1 p.2 q.2
  let E : Subgroup G × Subgroup H ≃o Subgroup (G × H) :=
    RelIso.ofSurjective f fun L => ⟨(_, _), (one L).symm⟩
  -- an order isomorphism of lattices keeps meets and joins, taken by coordinates in the product
  exact ⟨one, ⟨E, fun A B => rfl⟩, fun A A' B B' =>
    ⟨(E.map_inf (A, B) (A', B')).symm, (E.map_sup (A, B) (A', B')).symm⟩⟩

/-- `grp.order.product-of-coprime-lattices.proof-no-common-quotient`. In Goursat's description of `L`
the two isomorphic quotients have an order dividing `|G|` and `|H|`, so they are trivial and `L` is a
product, hence the product of its projections. -/
theorem no_common_quotient [Finite G] [Finite H] (co : (Nat.card G).Coprime (Nat.card H))
    (L : Subgroup (G × H)) :
    L = (L.map (MonoidHom.fst G H)).prod (L.map (MonoidHom.snd G H)) := by
  obtain ⟨A, B, M, N, _, _, θ, hL⟩ := Subgroup.goursat (I := L)
  have dG : Nat.card (A ⧸ M) ∣ Nat.card G :=
    M.card_quotient_dvd_card.trans A.card_subgroup_dvd_card
  have dH : Nat.card (A ⧸ M) ∣ Nat.card H :=
    Nat.card_congr θ.toEquiv ▸ N.card_quotient_dvd_card.trans B.card_subgroup_dvd_card
  have trivA : Nat.card (A ⧸ M) = 1 := Nat.eq_one_of_dvd_coprimes co dG dH
  have trivB : Nat.card (B ⧸ N) = 1 := (Nat.card_congr θ.toEquiv).symm.trans trivA
  have sB : Subsingleton (B ⧸ N) := (Nat.card_eq_one_iff_unique.mp trivB).1
  -- the condition `θ (a M) = b N` always holds
  have full : L = A.prod B := by
    rw [hL]
    ext ⟨g, h⟩
    constructor
    · rintro ⟨⟨a, b⟩, -, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨a.2, b.2⟩
    · rintro ⟨hg, hh⟩
      exact ⟨(⟨g, hg⟩, ⟨h, hh⟩), Subsingleton.elim (α := B ⧸ N) _ _, rfl⟩
  have pA : L.map (MonoidHom.fst G H) = A := by
    rw [full]
    ext g
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx.1, fun hg => ⟨(g, 1), ⟨hg, B.one_mem⟩, rfl⟩⟩
  have pB : L.map (MonoidHom.snd G H) = B := by
    rw [full]
    ext h
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx.2, fun hh => ⟨(1, h), ⟨A.one_mem, hh⟩, rfl⟩⟩
  rw [pA, pB]
  exact full

end Coprime

end Arche.Lessons.GroupProofs.Order.SubgroupLatticeAndProducts
