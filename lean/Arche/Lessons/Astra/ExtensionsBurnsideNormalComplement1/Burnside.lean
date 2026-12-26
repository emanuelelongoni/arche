import Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Focal
import Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Fusion

namespace Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Burnside

open Subgroup MonoidHom
open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G)
  (h : normalizer (P : Set G) ≤ centralizer (P : Set G))

omit [Finite G] hp in
lemma equivalence :
    (P.subgroupOf (normalizer (P : Set G)) ≤ center (normalizer (P : Set G)) ↔
      normalizer (P : Set G) = centralizer (P : Set G)) ∧
    (normalizer (P : Set G) ≤ centralizer (P : Set G) → IsMulCommutative P) := by
  refine ⟨⟨fun hz => le_antisymm ?_ (centralizer_le_normalizer _), ?_⟩,
    fun hc => ⟨⟨fun a b => Subtype.ext (hc (P.le_normalizer b.property) a a.property)⟩⟩⟩
  · intro g hg x hx
    exact (congrArg Subtype.val (mem_center_iff.mp
      (hz (show (⟨x, P.le_normalizer hx⟩ : normalizer (P : Set G)) ∈ P.subgroupOf _ from hx))
      ⟨g,hg⟩)).symm
  · intro e x hx
    exact mem_center_iff.mpr fun g => Subtype.ext (e.le g.property x hx).symm

include h in
lemma noFusion (x y : P) (g : G) (e : (y : G) = g * x * g⁻¹) : y = x := by
  have comm : IsMulCommutative P := (equivalence P).2 h
  obtain ⟨u,hu,eq⟩ := Fusion.certificate P x y x.property y.property ⟨g,e⟩
  apply Subtype.ext
  rw [eq, ← h hu x x.property, mul_inv_cancel_right]

def Conclusion (V : G →* P) : Prop :=
  (∀ x : P, V x = x ^ P.index) ∧ Function.Surjective V ∧
  V.ker.Normal ∧ Nat.card V.ker = P.index ∧ ¬ p ∣ Nat.card V.ker ∧
  Nonempty (G ⧸ V.ker ≃* P) ∧ IsPGroup p (G ⧸ V.ker)

lemma kernel (V : G →* P) (pow : ∀ x : P, V x = x ^ P.index)
    (sur : Function.Surjective V) : Conclusion P V := by
  let e := QuotientGroup.quotientKerEquivOfSurjective V sur
  have size : Nat.card V.ker = P.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := P))
    exact (card_ker_mul_card_of_surjective sur).trans P.index_mul_card.symm
  exact ⟨pow,sur,inferInstance,size,size.symm ▸ P.not_dvd_index,⟨e⟩,P.isPGroup.of_equiv e.symm⟩

theorem direct : Conclusion P (transferSylow P h) := by
  have comm : IsMulCommutative P := (equivalence P).2 h
  have pow (x : P) : transferSylow P h x = x ^ P.index := by
    have key (k : ℕ) (u : G) (hu : u⁻¹ * (x : G) ^ k * u ∈ P) :
        u⁻¹ * (x : G) ^ k * u = (x : G) ^ k := by
      exact congrArg Subtype.val (noFusion P h (x ^ k) ⟨_,hu⟩ u⁻¹ (by rw [inv_inv]; rfl))
    exact transfer_eq_pow (MonoidHom.id P) x key
  apply kernel P _ pow
  intro x
  obtain ⟨y,hy⟩ := (P.isPGroup.powEquiv' P.not_dvd_index).surjective x
  exact ⟨y, (pow y).trans hy⟩

theorem viaFocal : Conclusion P (transferSylow P h) := by
  have comm : IsMulCommutative P := (equivalence P).2 h
  have trivial : P.focalSubgroupOf = ⊥ := by
    rw [Focal.generators, eq_bot_iff, closure_le]
    rintro z ⟨x,y,g,he,rfl⟩
    rw [noFusion P h x y g he, inv_mul_cancel]
    exact one_mem _
  let V := transferSylow P h
  let W := V.domRestrict (P : Subgroup G)
  obtain ⟨_,_,_,rep,_,hk,hi,_⟩ := Focal.certificate P (MonoidHom.id P) Group.IsAbelianization.id
  have inj : Function.Injective W := W.ker_eq_bot_iff.mp (hk.symm.trans trivial)
  have pow (x : P) : V x = x ^ P.index := by
    have e := rep x (V x) rfl
    rw [trivial, mem_bot, inv_mul_eq_one] at e
    exact e.symm
  apply kernel P V pow
  intro x
  have hx : x ∈ W.range := (Finite.surjective_of_injective inj) x
  change x ∈ V.range
  rwa [show V.range = W.range from hi]

end Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Burnside
