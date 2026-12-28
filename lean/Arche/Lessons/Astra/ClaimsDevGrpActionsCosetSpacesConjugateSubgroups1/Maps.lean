import Arche.Lessons.Actions.CompareStabilisers
import Arche.Lessons.Astra.ClaimsDevGrpActionsCosetSpacesConjugateSubgroups1.Normal

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsCosetSpacesConjugateSubgroups1.Maps
open Arche.Lessons.Actions.CompareStabilisers Arche.Lessons.Astra.ClaimsDevGrpActionsCosetSpacesConjugateSubgroups1.Normal

variable {G : Type*} [Group G] {H K : Subgroup G}

abbrev Isos (H K : Subgroup G) :=
  {e : (G ⧸ H) ≃ (G ⧸ K) // ∀ (g : G) x, e (g • x) = g • e x}

def actionMap (a : A H K) : Isos H K :=
  ⟨s3 a.property, equivariant a.property⟩

def base (e : Isos H K) := e.val (↑(1 : G))

lemma base_map (a : A H K) : base (actionMap a) = ↑a.val := by
  change (↑(1 * a.val) : G ⧸ K) = ↑a.val
  rw [one_mul]

lemma determined : Function.Injective (base (H := H) (K := K)) := by
  intro e f he
  apply Subtype.ext
  apply Equiv.ext
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have eq : (↑g : G ⧸ H) = g • (↑(1 : G) : G ⧸ H) :=
    congrArg (fun z : G => (↑z : G ⧸ H)) (mul_one g).symm
  rw [eq, e.property, f.property]
  exact congrArg (fun z : G ⧸ K => g • z) he

noncomputable def rep (e : Isos H K) : G :=
  Classical.choose (QuotientGroup.mk_surjective (base e))

lemma rep_eq (e : Isos H K) : (↑(rep e) : G ⧸ K) = base e :=
  Classical.choose_spec (QuotientGroup.mk_surjective (base e))

noncomputable def liftPair (z : Isos H K × K) : A H K :=
  ⟨rep z.1 * z.2.val, s1 z.1.val z.1.property (by
    change base z.1 = ↑(rep z.1 * z.2.val)
    rw [← rep_eq z.1, QuotientGroup.eq, inv_mul_cancel_left]
    exact z.2.property)⟩

lemma recover (z : Isos H K × K) : actionMap (liftPair z) = z.1 := by
  apply determined
  rw [base_map, ← rep_eq z.1]
  exact (QuotientGroup.eq.mpr (by
    change (rep z.1)⁻¹ * (rep z.1 * z.2.val) ∈ K
    rw [inv_mul_cancel_left]
    exact z.2.property)).symm

lemma covers (a : A H K) : ∃ k : K, liftPair (actionMap a, k) = a := by
  have h := QuotientGroup.eq.mp ((rep_eq (actionMap a)).trans (base_map a))
  refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
  exact mul_inv_cancel_left _ _

theorem certificate [Finite G] (H K : Subgroup G) :
    (∀ a : A H K, ∀ g : G, (actionMap a).val ↑g = ↑(g * a.val)) ∧
    (∀ a b : A H K, actionMap a = actionMap b ↔ (↑a.val : G ⧸ K) = ↑b.val) ∧
    Function.Surjective (actionMap (H := H) (K := K)) ∧
    (Nonempty (A H K) → Nat.card (Isos H K) = Nat.card (A H K) / Nat.card K ∧
      Nat.card (A H K) / Nat.card K = H.relIndex (Subgroup.normalizer H)) := by
  refine ⟨fun _ _ => rfl, ?_, fun e => ⟨liftPair (e, 1), recover (e, 1)⟩, ?_⟩
  · intro a b
    rw [← determined.eq_iff, base_map, base_map]
  · rintro ⟨a⟩
    refine ⟨?_, Normal.count H K a⟩
    have bij : Function.Bijective (liftPair (H := H) (K := K)) := by
      constructor
      · rintro ⟨e, k⟩ ⟨f, l⟩ eq
        have ef : e = f := (recover (e,k)).symm.trans ((congrArg actionMap eq).trans (recover (f,l)))
        subst f
        have kl : k = l := Subtype.ext (mul_left_cancel (show rep e * k.val = rep e * l.val from congrArg Subtype.val eq))
        rw [kl]
      · intro b
        obtain ⟨k, hk⟩ := covers b
        exact ⟨_, hk⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_prod, Nat.mul_div_cancel _ Nat.card_pos]

end Arche.Lessons.Astra.ClaimsDevGrpActionsCosetSpacesConjugateSubgroups1.Maps
