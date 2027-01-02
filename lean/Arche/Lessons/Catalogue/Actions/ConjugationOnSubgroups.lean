import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic

/-! The action of a group on the set of its subgroups by conjugation. -/

namespace Arche.Lessons.Catalogue.Actions.ConjugationOnSubgroups

open MulAction

universe u
variable {G : Type u} [Group G]

/-- The set `aHa⁻¹` is a subgroup. -/
def conj (a : G) (H : Subgroup G) : Subgroup G where
  carrier := {y | ∃ h ∈ H, a * h * a⁻¹ = y}
  one_mem' := ⟨1, H.one_mem, by group⟩
  mul_mem' := by
    rintro _ _ ⟨h, hh, rfl⟩ ⟨k, hk, rfl⟩
    exact ⟨h * k, H.mul_mem hh hk, by group⟩
  inv_mem' := by
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨h⁻¹, H.inv_mem hh, by group⟩

theorem mem_conj {a y : G} {H : Subgroup G} : y ∈ conj a H ↔ ∃ h ∈ H, a * h * a⁻¹ = y := Iff.rfl

/-- Conjugation by `a` is an isomorphism from `H` onto `aHa⁻¹`. -/
noncomputable def conjIso (a : G) (H : Subgroup G) : H ≃* conj a H :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun h : H => (⟨a * h * a⁻¹, h, h.2, rfl⟩ : conj a H)) (by
      intro h k
      apply Subtype.ext
      show a * ((h : G) * k) * a⁻¹ = (a * h * a⁻¹) * (a * k * a⁻¹)
      group))
    ⟨fun h k e => by
      have e' : a * (h : G) * a⁻¹ = a * k * a⁻¹ := congrArg Subtype.val e
      exact Subtype.ext (mul_left_cancel (mul_right_cancel e')),
    fun ⟨_, h, hh, e⟩ => ⟨⟨h, hh⟩, Subtype.ext e⟩⟩

/-- The rule `a · H = aHa⁻¹` satisfies the two laws of an action. -/
instance action : MulAction G (Subgroup G) where
  smul := conj
  one_smul H := by
    ext y
    show y ∈ conj 1 H ↔ _
    simp [mem_conj]
  mul_smul a b H := by
    ext y
    show y ∈ conj (a * b) H ↔ y ∈ conj a (conj b H)
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨b * h * b⁻¹, ⟨h, hh, rfl⟩, by group⟩
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨h, hh, by group⟩

theorem smul_def (a : G) (H : Subgroup G) : a • H = conj a H := rfl

theorem mk_conj (a : G) (H : Subgroup G) : Cardinal.mk (conj a H) = Cardinal.mk H :=
  (Cardinal.mk_congr (conjIso a H).toEquiv).symm

/-- The action restricted to the subgroups of one order `c`, finite or infinite. -/
@[instance_reducible] def restricted (c : Cardinal.{u}) : MulAction G {H : Subgroup G // Cardinal.mk H = c} where
  smul a H := ⟨a • H.1, (mk_conj a H.1).trans H.2⟩
  one_smul H := Subtype.ext (one_smul G H.1)
  mul_smul a b H := Subtype.ext (mul_smul a b H.1)

/-- The stabiliser of `H` is `{a : aHa⁻¹ = H}`, the normaliser. -/
theorem stabiliser_eq (H : Subgroup G) :
    stabilizer G H = Subgroup.normalizer (H : Set G) := by
  ext a
  rw [mem_stabilizer_iff, Subgroup.mem_normalizer_iff, smul_def]
  constructor
  · intro e h
    constructor
    · intro hh
      have : a * h * a⁻¹ ∈ conj a H := ⟨h, hh, rfl⟩
      rwa [e] at this
    · intro hh
      have hh' : a * h * a⁻¹ ∈ conj a H := by rw [e]; exact hh
      obtain ⟨k, hk, e'⟩ := hh'
      rwa [← mul_left_cancel (mul_right_cancel e')]
  · intro hn
    ext y
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact (hn h).mp hh
    · intro hy
      refine ⟨a⁻¹ * y * a, (hn _).mpr ?_, by group⟩
      convert hy using 1
      group

/-- `hHh⁻¹ = H` for `h` in `H`. -/
theorem le_stabiliser (H : Subgroup G) : H ≤ stabilizer G H := by
  intro h hh
  rw [mem_stabilizer_iff, smul_def]
  ext y
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact H.mul_mem (H.mul_mem hh hk) (H.inv_mem hh)
  · intro hy
    exact ⟨h⁻¹ * y * h, H.mul_mem (H.mul_mem (H.inv_mem hh) hy) hh, by group⟩

/-- In any action the stabiliser of `a · x` is `a G_x a⁻¹`. -/
theorem stabiliser_smul {X : Type*} [MulAction G X] (a : G) (x : X) :
    stabilizer G (a • x) = conj a (stabilizer G x) := by
  ext g
  constructor
  · intro hg
    refine ⟨a⁻¹ * g * a, ?_, by group⟩
    rw [mem_stabilizer_iff, mul_smul, mul_smul, mem_stabilizer_iff.mp hg, inv_smul_smul]
  · rintro ⟨s, hs, rfl⟩
    rw [mem_stabilizer_iff, ← mul_smul, inv_mul_cancel_right, mul_smul, mem_stabilizer_iff.mp hs]

theorem normal_iff (H : Subgroup G) : (∀ a : G, a • H = H) ↔ H.Normal := by
  constructor
  · intro h
    refine ⟨fun n hn g => ?_⟩
    have : g * n * g⁻¹ ∈ conj g H := ⟨n, hn, rfl⟩
    rwa [← smul_def, h g] at this
  · intro hN a
    rw [smul_def]
    ext y
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact hN.conj_mem h hh a
    · intro hy
      exact ⟨a⁻¹ * y * a, by simpa using hN.conj_mem y hy a⁻¹, by group⟩

/-- Conjugation of subgroups: conjugates are isomorphic subgroups, the rule is an action that
restricts to the subgroups of one order, its orbits are the sets of conjugates, its stabilisers the
normalisers, `N_G(aHa⁻¹) = a N_G(H) a⁻¹`, and its fixed points are the normal subgroups.

Atom: `grp.actions.conjugation-on-subgroups.proof-check-the-action-and-read-off`. -/
theorem certificate (H : Subgroup G) :
    -- 1. the set `aHa⁻¹` is a subgroup, and conjugation is an isomorphism onto it
    (∀ a : G, ∃ K : Subgroup G, (K : Set G) = {y | ∃ h ∈ H, a * h * a⁻¹ = y} ∧
      (∃ e : H ≃* K, ∀ h : H, (e h : G) = a * h * a⁻¹) ∧ Cardinal.mk K = Cardinal.mk H) ∧
    -- 2. the action, and its restriction to the subgroups of one order
    ((∀ (a : G) (K : Subgroup G), ((a • K : Subgroup G) : Set G) = {y | ∃ h ∈ K, a * h * a⁻¹ = y}) ∧
      (∀ K : Subgroup G, (1 : G) • K = K) ∧
      (∀ (a b : G) (K : Subgroup G), (a * b) • K = a • b • K) ∧
      ∀ c : Cardinal.{u}, ∃ A : MulAction G {K : Subgroup G // Cardinal.mk K = c},
        ∀ (a : G) (K : {K : Subgroup G // Cardinal.mk K = c}), (A.smul a K).1 = a • K.1) ∧
    -- 3. orbits and stabilisers
    (orbit G H = {K : Subgroup G | ∃ a : G, (K : Set G) = {y | ∃ h ∈ H, a * h * a⁻¹ = y}} ∧
      stabilizer G H = Subgroup.normalizer (H : Set G) ∧ H ≤ Subgroup.normalizer (H : Set G)) ∧
    -- 4. the normaliser of a conjugate
    (∀ a : G, Subgroup.normalizer ((a • H : Subgroup G) : Set G) =
      a • Subgroup.normalizer (H : Set G)) ∧
    -- 5. fixed points
    ((∀ a : G, a • H = H) ↔ H.Normal) := by
  refine ⟨fun a => ⟨conj a H, rfl, ⟨conjIso a H, fun h => rfl⟩, mk_conj a H⟩,
    ⟨fun a K => rfl, one_smul G, mul_smul, fun c => ⟨restricted c, fun a K => rfl⟩⟩,
    ⟨?_, stabiliser_eq H, stabiliser_eq H ▸ le_stabiliser H⟩, fun a => ?_, normal_iff H⟩
  · ext K
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, SetLike.coe_injective ha.symm⟩
  · rw [← stabiliser_eq, stabiliser_smul, stabiliser_eq, smul_def]

end Arche.Lessons.Catalogue.Actions.ConjugationOnSubgroups
