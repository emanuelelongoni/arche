import Mathlib.GroupTheory.Sylow
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The Sylow subgroups of a direct product

A Sylow subgroup of `G × H` lies in the product of its two projections, a `p`-subgroup, so by
maximality it is that product, and each projection is maximal.
-/

namespace Arche.Lessons.Catalogue.Sylow.ProductOfTwoGroups

open Subgroup

variable {G H : Type*} [Group G] [Group H] {p : ℕ}

theorem isPGroup_prod {A : Subgroup G} {B : Subgroup H} (hA : IsPGroup p A) (hB : IsPGroup p B) :
    IsPGroup p (A.prod B) := by
  rintro ⟨⟨a, b⟩, ha, hb⟩
  obtain ⟨i, hi⟩ := hA ⟨a, ha⟩
  obtain ⟨j, hj⟩ := hB ⟨b, hb⟩
  have hi' : a ^ p ^ i = 1 := congrArg Subtype.val hi
  have hj' : b ^ p ^ j = 1 := congrArg Subtype.val hj
  refine ⟨i + j, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change a ^ p ^ (i + j) = 1
    rw [pow_add, pow_mul, hi', one_pow]
  · change b ^ p ^ (i + j) = 1
    rw [pow_add, mul_comm, pow_mul, hj', one_pow]

/-- A product of Sylow subgroups has the full `p`-power order. -/
theorem card_prod [Finite G] [Finite H] [Fact p.Prime] (P : Sylow p G) (Q : Sylow p H) :
    Nat.card ((P : Subgroup G).prod (Q : Subgroup H)) =
      p ^ (Nat.card (G × H)).factorization p := by
  rw [Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, Nat.card_prod,
    Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', add_apply, pow_add]
  exact congrArg₂ _ P.card_eq_multiplicity Q.card_eq_multiplicity

theorem map_fst_prod (A : Subgroup G) (B : Subgroup H) :
    (A.prod B).map (MonoidHom.fst G H) = A := by
  ext x
  exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy.1, fun h => ⟨(x, 1), ⟨h, B.one_mem⟩, rfl⟩⟩

theorem map_snd_prod (A : Subgroup G) (B : Subgroup H) :
    (A.prod B).map (MonoidHom.snd G H) = B := by
  ext x
  exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy.2, fun h => ⟨(1, x), ⟨A.one_mem, h⟩, rfl⟩⟩

theorem le_prod_projections (R : Subgroup (G × H)) :
    R ≤ (R.map (MonoidHom.fst G H)).prod (R.map (MonoidHom.snd G H)) :=
  fun x hx => ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩

/-- Every Sylow subgroup of the product is a product of Sylow subgroups. -/
theorem exists_eq_prod (R : Sylow p (G × H)) :
    ∃ (P : Sylow p G) (Q : Sylow p H), (R : Subgroup (G × H)) = (P : Subgroup G).prod Q := by
  have h1 : IsPGroup p ((R : Subgroup (G × H)).map (MonoidHom.fst G H)) := R.isPGroup.map _
  have h2 : IsPGroup p ((R : Subgroup (G × H)).map (MonoidHom.snd G H)) := R.isPGroup.map _
  obtain ⟨P, hP⟩ := h1.exists_le_sylow
  obtain ⟨Q, hQ⟩ := h2.exists_le_sylow
  -- Enlarge the first projection: by maximality it is `P`.
  have e1 : (P : Subgroup G).prod ((R : Subgroup (G × H)).map (MonoidHom.snd G H)) = R :=
    R.maximal_isPGroup.eq_of_ge (isPGroup_prod P.isPGroup h2)
      ((le_prod_projections _).trans (Subgroup.prod_mono hP le_rfl))
  have e2 : ((R : Subgroup (G × H)).map (MonoidHom.fst G H)).prod (Q : Subgroup H) = R :=
    R.maximal_isPGroup.eq_of_ge (isPGroup_prod h1 Q.isPGroup)
      ((le_prod_projections _).trans (Subgroup.prod_mono le_rfl hQ))
  have f1 : (R : Subgroup (G × H)).map (MonoidHom.fst G H) = P := by
    conv_lhs => rw [← e1]
    exact map_fst_prod _ _
  exact ⟨P, Q, by rw [← f1, e2]⟩

/-- Atom: `grp.sylow.sylow-of-direct-product.proof-project-and-enlarge`. -/
theorem sylow_of_direct_product {p : ℕ} [Fact p.Prime] :
    (∀ {G H : Type*} [Group G] [Group H] [Finite G] [Finite H],
      (∀ R : Subgroup (G × H), (∃ S : Sylow p (G × H), (S : Subgroup (G × H)) = R) ↔
        ∃ (P : Sylow p G) (Q : Sylow p H), R = (P : Subgroup G).prod Q) ∧
      (∀ (P P' : Sylow p G) (Q Q' : Sylow p H),
        (P : Subgroup G).prod (Q : Subgroup H) = (P' : Subgroup G).prod (Q' : Subgroup H) →
          P = P' ∧ Q = Q') ∧
      Nat.card (Sylow p (G × H)) = Nat.card (Sylow p G) * Nat.card (Sylow p H)) ∧
    -- A `p`-subgroup need not be a product: the diagonal of `C_p × C_p`.
    ∃ D : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p)), IsPGroup p D ∧
      ∀ A B : Subgroup (Multiplicative (ZMod p)), D ≠ A.prod B := by
  constructor
  · intro G H _ _ _ _
    have hinj : ∀ (P P' : Sylow p G) (Q Q' : Sylow p H),
        (P : Subgroup G).prod (Q : Subgroup H) = (P' : Subgroup G).prod (Q' : Subgroup H) →
          P = P' ∧ Q = Q' := fun P P' Q Q' h =>
      ⟨Sylow.ext (by rw [← map_fst_prod (P : Subgroup G) (Q : Subgroup H), h, map_fst_prod]),
        Sylow.ext (by rw [← map_snd_prod (P : Subgroup G) (Q : Subgroup H), h, map_snd_prod])⟩
    refine ⟨fun R => ⟨?_, ?_⟩, hinj, ?_⟩
    · rintro ⟨S, rfl⟩
      exact exists_eq_prod S
    · rintro ⟨P, Q, rfl⟩
      exact ⟨Sylow.ofCard _ (card_prod P Q), rfl⟩
    · rw [← Nat.card_prod]
      refine (Nat.card_congr (Equiv.ofBijective
        (fun x : Sylow p G × Sylow p H => Sylow.ofCard _ (card_prod x.1 x.2)) ⟨?_, ?_⟩)).symm
      · rintro ⟨P, Q⟩ ⟨P', Q'⟩ h
        obtain ⟨h1, h2⟩ := hinj P P' Q Q' (congrArg Sylow.toSubgroup h)
        exact Prod.ext h1 h2
      · intro R
        obtain ⟨P, Q, h⟩ := exists_eq_prod R
        exact ⟨(P, Q), Sylow.ext h.symm⟩
  · have hp : 1 < p := (Fact.out : p.Prime).one_lt
    refine ⟨((MonoidHom.id _).prod (MonoidHom.id _)).range, ?_, fun A B h => ?_⟩
    · have hC : IsPGroup p (Multiplicative (ZMod p)) :=
        IsPGroup.of_card (n := 1) (by rw [pow_one]; exact Nat.card_zmod p)
      exact hC.of_surjective _ (MonoidHom.rangeRestrict_surjective _)
    · have : Nontrivial (Multiplicative (ZMod p)) :=
        haveI : Fact (1 < p) := ⟨hp⟩
        inferInstance
      obtain ⟨x, hx⟩ := exists_ne (1 : Multiplicative (ZMod p))
      have h1 : (x, x) ∈ A.prod B := h ▸ ⟨x, rfl⟩
      have h2 : (x, (1 : Multiplicative (ZMod p))) ∈ A.prod B := ⟨h1.1, B.one_mem⟩
      rw [← h] at h2
      obtain ⟨y, hy⟩ := h2
      have h3 : y = x := congrArg Prod.fst hy
      have h4 : y = 1 := congrArg Prod.snd hy
      exact hx (h3 ▸ h4)

end Arche.Lessons.Catalogue.Sylow.ProductOfTwoGroups
