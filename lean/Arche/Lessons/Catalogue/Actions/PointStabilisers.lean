import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! Point stabilisers: they are subgroups, their cosets are the points of an orbit, and the
stabiliser of a finite set under left translation has order dividing the size of the set. -/

namespace Arche.Lessons.Catalogue.Actions.PointStabilisers

open MulAction
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

/-- Atom: `grp.actions.stabiliser.proof-subgroup-test`.
The set of elements fixing `x` is (the underlying set of) a subgroup, by the subgroup test. -/
theorem subgroupTest (x : X) : ∃ K : Subgroup G, (K : Set G) = {g : G | g • x = x} := by
  have identity : (1 : G) • x = x := one_smul G x
  have products {g h : G} (hg : g • x = x) (hh : h • x = x) : (g * h) • x = x := by
    rw [mul_smul, hh, hg]
  have inverses {g : G} (hg : g • x = x) : g⁻¹ • x = x := by
    calc g⁻¹ • x = g⁻¹ • (g • x) := by rw [hg]
      _ = (g⁻¹ * g) • x := (mul_smul _ _ _).symm
      _ = x := by rw [inv_mul_cancel, one_smul]
  exact ⟨{ carrier := {g | g • x = x}
           one_mem' := identity
           mul_mem' := products
           inv_mem' := inverses }, rfl⟩

/-- An equivariant map between two sets on which `G` acts. -/
def Equivariant {Y Z : Type*} [MulAction G Y] [MulAction G Z] (f : Y → Z) : Prop :=
  ∀ (g : G) (y : Y), f (g • y) = g • f y

/-- A point fixed by `L` defines an equivariant map out of `G/L`. -/
lemma mapOfFixedPoint (L : Subgroup G) (x : X) (fixed : ∀ l ∈ L, l • x = x) :
    ∃ f : G ⧸ L → X, (∀ g : G, f (g : G ⧸ L) = g • x) ∧ Equivariant (G := G) f := by
  have well (a b : G) (h : QuotientGroup.leftRel L a b) : a • x = b • x := by
    have m := fixed _ (QuotientGroup.leftRel_apply.mp h)
    rw [mul_smul, inv_smul_eq_iff] at m
    exact m.symm
  refine ⟨Quotient.lift (fun g : G => g • x) well, fun _ => rfl, fun g p => ?_⟩
  induction p using QuotientGroup.induction_on with
  | H a => exact mul_smul g a x

/-- Atom: `grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points`.
The rule `gG_x ↦ g • x` is well defined, equivariant, injective with image the orbit; it is a
bijection when the action is transitive; and `G/H` is transitive with stabiliser `H` at `H`. -/
theorem transitiveIsCosetAction (x : X) :
    (∃ φ : G ⧸ stabilizer G x → X, (∀ g : G, φ (g : G ⧸ stabilizer G x) = g • x) ∧
      Equivariant (G := G) φ ∧ Function.Injective φ ∧ Set.range φ = orbit G x ∧
      ((∀ y z : X, ∃ g : G, g • y = z) → Function.Bijective φ)) ∧
    (∀ H : Subgroup G, Nonempty (G ⧸ H) ∧ (∀ p q : G ⧸ H, ∃ g : G, g • p = q) ∧
      stabilizer G ((1 : G) : G ⧸ H) = H) := by
  have cosets (H : Subgroup G) (g : G) : g • ((1 : G) : G ⧸ H) = (g : G ⧸ H) := by
    rw [Quotient.smul_coe, smul_eq_mul, mul_one]
  have trans (H : Subgroup G) (p q : G ⧸ H) : ∃ g : G, g • p = q := by
    induction p using QuotientGroup.induction_on with
    | H a =>
      induction q using QuotientGroup.induction_on with
      | H b =>
        exact ⟨b * a⁻¹, by rw [← cosets H a, smul_smul, inv_mul_cancel_right, cosets]⟩
  refine ⟨?_, fun H => ⟨⟨((1 : G) : G ⧸ H)⟩, trans H, stabilizer_quotient H⟩⟩
  obtain ⟨φ, val, eqv⟩ := mapOfFixedPoint (stabilizer G x) x (fun l hl => hl)
  -- the image is the orbit
  have image : Set.range φ = orbit G x := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      induction p using QuotientGroup.induction_on with
      | H a => exact ⟨a, (val a).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨(g : G ⧸ stabilizer G x), val g⟩
  -- a point and its image have the same stabiliser, the conjugate `g G_x g⁻¹`
  have same (p : G ⧸ stabilizer G x) : stabilizer G (φ p) = stabilizer G p := by
    induction p using QuotientGroup.induction_on with
    | H a =>
      rw [val, stabilizer_smul_eq_stabilizer_map_conj, ← cosets (stabilizer G x) a,
        stabilizer_smul_eq_stabilizer_map_conj, stabilizer_quotient]
  have inj : Function.Injective φ := by
    intro p q e
    obtain ⟨k, rfl⟩ := trans _ p q
    have m : k ∈ stabilizer G (φ p) := by
      rw [mem_stabilizer_iff, ← eqv, ← e]
    rw [same] at m
    exact (mem_stabilizer_iff.mp m).symm
  refine ⟨φ, val, eqv, inj, image, fun tr => ⟨inj, fun y => ?_⟩⟩
  have : y ∈ orbit G x := tr x y
  rwa [← image] at this

/-- Atom: `grp.actions.stabiliser-of-subset-under-translation.proof-free-action-of-the-stabiliser`.
`K = {g : gS = S}` is finite and its order divides the number of elements of `S`. -/
theorem translationStabiliser (S : Set G) (fin : S.Finite) (ne : S.Nonempty) :
    ∃ K : Subgroup G, (K : Set G) = {g : G | (fun s => g * s) '' S = S} ∧
      Finite K ∧ Nat.card K ∣ S.ncard := by
  let K : Subgroup G := stabilizer G S
  have stays (k : K) (s : S) : k.val * s.val ∈ S := by
    have h : k.val • S = S := k.property
    exact h.le ⟨s.val, s.property, rfl⟩
  have : Finite S := fin
  -- finiteness: `k ↦ k s₀` embeds `K` in `S`
  obtain ⟨s₀, h₀⟩ := ne
  have finK : Finite K := by
    refine Finite.of_injective (fun k : K => (⟨k.val * s₀, stays k ⟨s₀, h₀⟩⟩ : S)) ?_
    intro a b e
    exact Subtype.ext (mul_right_cancel (congrArg Subtype.val e))
  refine ⟨K, rfl, finK, ?_⟩
  -- `K` acts on `S` by left multiplication, with trivial stabilisers
  let act : MulAction K S :=
    { smul := fun k s => ⟨k.val * s.val, stays k s⟩
      one_smul := fun s => Subtype.ext (one_mul s.val)
      mul_smul := fun a b s => Subtype.ext (mul_assoc a.val b.val s.val) }
  have free (s : S) : stabilizer K s = ⊥ := by
    refine bot_unique fun k hk => ?_
    have e : k.val * s.val = s.val := congrArg Subtype.val (mem_stabilizer_iff.mp hk)
    exact Subtype.ext (mul_eq_right.mp e)
  have size (s : S) : Nat.card (orbit K s) = Nat.card K := by
    have h := Nat.card_congr (orbitProdStabilizerEquivGroup K s)
    rwa [Nat.card_prod, free, Subgroup.card_bot, mul_one] at h
  -- the orbits partition `S`
  have : Fintype (orbitRel.Quotient K S) := Fintype.ofFinite _
  refine ⟨Nat.card (orbitRel.Quotient K S), ?_⟩
  have sum : Nat.card S = ∑ ω : orbitRel.Quotient K S, Nat.card (orbit K ω.out) := by
    rw [Nat.card_congr (selfEquivSigmaOrbits K S), Nat.card_sigma]
  rw [← Nat.card_coe_set_eq, sum]
  simp only [size, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  ring

end Arche.Lessons.Catalogue.Actions.PointStabilisers
