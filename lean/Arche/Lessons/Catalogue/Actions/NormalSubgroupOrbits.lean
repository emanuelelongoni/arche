import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! # The orbits of a normal subgroup of a transitive group have one size -/

namespace Arche.Lessons.Catalogue.Actions.NormalSubgroupOrbits

open MulAction
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] (N : Subgroup G)

/-- The stabiliser of `x` in `N` is `N ∩ G_x`. -/
lemma stabilizer_eq (x : X) : stabilizer N x = (stabilizer G x).subgroupOf N := by
  ext n; rfl

/-- If all orbits have the size of one of them, this size divides the number of points: the orbits
partition the set. -/
lemma card_orbit_dvd {H : Type*} [Group H] [MulAction H X]
    (h : ∀ x y : X, Nonempty (orbit H x ≃ orbit H y)) (x : X) :
    Nat.card (orbit H x) ∣ Nat.card X := by
  have e : X ≃ orbitRel.Quotient H X × orbit H x :=
    (selfEquivSigmaOrbits H X).trans
      ((Equiv.sigmaCongrRight fun ω : orbitRel.Quotient H X =>
        (h (Quotient.out ω) x).some).trans (Equiv.sigmaEquivProd _ _))
  rw [Nat.card_congr e, Nat.card_prod]
  exact dvd_mul_left _ _

/-- The orbit–stabiliser theorem for `N`. -/
noncomputable def orbitEquiv (x : X) : orbit N x ≃ N ⧸ (stabilizer G x).subgroupOf N :=
  (orbitEquivQuotientStabilizer N x).trans
    (Quotient.congr (Equiv.refl _) fun a b => by rw [stabilizer_eq]; rfl)

lemma card_orbit_dvd_group (x : X) : Nat.card (orbit N x) ∣ Nat.card N := by
  rw [Nat.card_congr (orbitEquiv N x)]
  exact Subgroup.card_quotient_dvd_card _

/-- Conjugation by `g` carries the stabiliser of `x` in `N` onto that of `g • x`. -/
lemma mem_stabilizer_conj [N.Normal] (g : G) (x : X) (n : N) :
    MulAut.conjNormal g n ∈ (stabilizer G (g • x)).subgroupOf N ↔
      n ∈ (stabilizer G x).subgroupOf N := by
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, MulAut.conjNormal_apply, mem_stabilizer_iff,
    mem_stabilizer_iff, smul_smul, inv_mul_cancel_right, mul_smul, smul_left_cancel_iff]

/-- The bijection between the cosets of the stabilisers in `N` of `x` and of `g • x` that
conjugation by `g` induces. -/
def cosetEquiv [N.Normal] (g : G) (x : X) :
    N ⧸ (stabilizer G x).subgroupOf N ≃ N ⧸ (stabilizer G (g • x)).subgroupOf N :=
  Quotient.congr (MulAut.conjNormal g).toEquiv fun a b => by
    change QuotientGroup.leftRel _ a b ↔
      QuotientGroup.leftRel _ (MulAut.conjNormal g a) (MulAut.conjNormal g b)
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul,
      mem_stabilizer_conj]

/-- Atom: `grp.actions.normal-subgroup-orbits-equal-size.proof-conjugate-stabilisers-inside-n`.
Let `G` act transitively on `X` and let `N` be normal in `G`. All orbits of `N` have the same size,
namely the index of `N ∩ G_x` in `N`, for any `x`; it divides `|X|` when `X` is finite, and `|N|`
when `N` is finite. -/
theorem byStabilisers [IsPretransitive G X] [N.Normal] :
    (∀ x y : X, Nonempty (orbit N x ≃ orbit N y)) ∧
    (∀ x y : X, Nonempty (orbit N y ≃ N ⧸ (stabilizer G x).subgroupOf N) ∧
      Nat.card (orbit N y) = ((stabilizer G x).subgroupOf N).index) ∧
    (Finite X → ∀ x : X, Nat.card (orbit N x) ∣ Nat.card X) ∧
    (Finite N → ∀ x : X, Nat.card (orbit N x) ∣ Nat.card N) := by
  have index (x y : X) : Nonempty (orbit N y ≃ N ⧸ (stabilizer G x).subgroupOf N) := by
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    exact ⟨(orbitEquiv N (g • x)).trans (cosetEquiv N g x).symm⟩
  have same (x y : X) : Nonempty (orbit N x ≃ orbit N y) :=
    ⟨(index x x).some.trans (index x y).some.symm⟩
  exact ⟨same, fun x y => ⟨index x y, Nat.card_congr (index x y).some⟩,
    fun _ => card_orbit_dvd same, fun _ => card_orbit_dvd_group N⟩

/-- `g (N x) = N (g x)`. -/
lemma smul_orbit_eq [hN : N.Normal] (g : G) (x : X) : g • orbit N x = orbit N (g • x) := by
  ext y
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨⟨g * n * g⁻¹, hN.conj_mem n n.2 g⟩, ?_⟩
    change (g * n * g⁻¹) • g • x = g • (n : G) • x
    rw [smul_smul, smul_smul, inv_mul_cancel_right]
  · rintro ⟨n, rfl⟩
    refine ⟨_, ⟨⟨g⁻¹ * n * g, by simpa using hN.conj_mem n n.2 g⁻¹⟩, rfl⟩, ?_⟩
    change g • (g⁻¹ * n * g) • x = (n : G) • g • x
    rw [smul_smul, smul_smul]
    congr 1
    group

/-- The set of orbits of `N` on `X`, each orbit a set of points. -/
abbrev Orbits (X : Type*) [MulAction G X] : Type _ := {S : Set X // ∃ x, S = orbit N x}

/-- The group `G` acts on the set of orbits of its normal subgroup `N`, by moving sets of points. -/
@[instance_reducible] def orbitsAction [N.Normal] : MulAction G (Orbits N X) where
  smul g S := ⟨g • S.1, by obtain ⟨_, x, rfl⟩ := S; exact ⟨g • x, smul_orbit_eq N g x⟩⟩
  one_smul S := Subtype.ext (one_smul G S.1)
  mul_smul g h S := Subtype.ext (mul_smul g h S.1)

/-- The union of the orbit of `aK` under `N`, as a set of elements of `G`, is `NaK`. -/
lemma preimage_orbit (K : Subgroup G) (a : G) :
    {b : G | (b : G ⧸ K) ∈ orbit N (a : G ⧸ K)} = DoubleCoset.doubleCoset a N K := by
  ext b
  rw [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨n, hn⟩
    have h : ((n * a : G) : G ⧸ K) = b := hn
    exact ⟨n, n.2, _, QuotientGroup.eq.mp h, by group⟩
  · rintro ⟨n, hn, k, hk, rfl⟩
    refine ⟨⟨n, hn⟩, ?_⟩
    change ((n * a : G) : G ⧸ K) = _
    exact QuotientGroup.eq.mpr (by
      have e : a⁻¹ * n⁻¹ * (n * a * k) = k := by group
      simpa [e] using hk)

/-- For `N` normal, `g N a K = N (g a) K`. -/
lemma smul_doubleCoset [N.Normal] (K : Subgroup G) (g a : G) :
    g • DoubleCoset.doubleCoset a (N : Set G) K = DoubleCoset.doubleCoset (g * a) N K := by
  rw [← preimage_orbit, ← preimage_orbit]
  have h := smul_orbit_eq N g (a : G ⧸ K)
  change _ = orbit N ((g * a : G) : G ⧸ K) at h
  ext b
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change ((g⁻¹ • b : G) : G ⧸ K) ∈ orbit N (a : G ⧸ K) ↔
    (b : G ⧸ K) ∈ orbit N ((g * a : G) : G ⧸ K)
  rw [← h, Set.mem_smul_set_iff_inv_smul_mem]
  rfl

/-- Atom: `grp.actions.normal-subgroup-orbits-equal-size.proof-translate-an-orbit`.
Let `G` act transitively on `X` and let `N` be normal in `G`. (1) `g (N x) = N (g x)`, and this is a
transitive action of `G` on the set of orbits of `N`. (2) Any two orbits of `N` are in bijection.
(3) Their size is the index of `N ∩ G_x` in `N`, for every `x`; it divides `|X|` when `X` is finite,
and `|N|` when `N` is finite. The last part is the case of the cosets of a subgroup `K`: the orbits
of `N` have one size, their unions are the double cosets `NaK`, and these have one size too. -/
theorem byTranslation [IsPretransitive G X] [N.Normal] :
    ((∀ (g : G) (x : X), g • orbit N x = orbit N (g • x)) ∧
      ∃ act : MulAction G (Orbits N X),
        (∀ (g : G) (S : Orbits N X), (act.smul g S).1 = g • S.1) ∧
        ∀ S T : Orbits N X, ∃ g : G, act.smul g S = T) ∧
    (∀ x y : X, Nonempty (orbit N x ≃ orbit N y)) ∧
    ((∀ x y : X, Nonempty (orbit N y ≃ N ⧸ (stabilizer G x).subgroupOf N) ∧
        Nat.card (orbit N y) = ((stabilizer G x).subgroupOf N).index) ∧
      (Finite X → ∀ x : X, Nat.card (orbit N x) ∣ Nat.card X) ∧
      (Finite N → ∀ x : X, Nat.card (orbit N x) ∣ Nat.card N)) ∧
    (∀ K : Subgroup G, (∀ a b : G ⧸ K, Nonempty (orbit N a ≃ orbit N b)) ∧
      (∀ a : G, {b : G | (b : G ⧸ K) ∈ orbit N (a : G ⧸ K)} = DoubleCoset.doubleCoset a N K) ∧
      ∀ a b : G, Nonempty (DoubleCoset.doubleCoset a (N : Set G) K ≃
        DoubleCoset.doubleCoset b (N : Set G) K)) := by
  have same {Y : Type _} [MulAction G Y] [IsPretransitive G Y] (x y : Y) :
      Nonempty (orbit N x ≃ orbit N y) := by
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    rw [← smul_orbit_eq]
    exact ⟨(MulAction.toPerm g).image _⟩
  have index (x y : X) : Nonempty (orbit N y ≃ N ⧸ (stabilizer G x).subgroupOf N) :=
    ⟨(same y x).some.trans (orbitEquiv N x)⟩
  refine ⟨⟨smul_orbit_eq N, orbitsAction N, fun _ _ => rfl, ?_⟩, same,
    ⟨fun x y => ⟨index x y, Nat.card_congr (index x y).some⟩, fun _ => card_orbit_dvd same,
      fun _ => card_orbit_dvd_group N⟩, fun K => ⟨?_, preimage_orbit N K, fun a b => ?_⟩⟩
  · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    exact ⟨g, Subtype.ext (smul_orbit_eq N g x)⟩
  · intro a b
    obtain ⟨g, rfl⟩ := exists_smul_eq G a b
    rw [← smul_orbit_eq]
    exact ⟨(MulAction.toPerm g).image _⟩
  · have h := smul_doubleCoset N K (b * a⁻¹) a
    rw [inv_mul_cancel_right] at h
    rw [← h]
    exact ⟨(MulAction.toPerm (b * a⁻¹)).image _⟩

end Arche.Lessons.Catalogue.Actions.NormalSubgroupOrbits
