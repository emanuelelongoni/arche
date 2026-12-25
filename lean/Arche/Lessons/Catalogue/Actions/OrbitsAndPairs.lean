import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-! # Orbits partition a set, and the orbits on pairs of points -/

namespace Arche.Lessons.Catalogue.Actions.OrbitsAndPairs

open MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- Atom: `grp.actions.orbits-partition.proof-check-equivalence`.
The relation "`y = g x` for some `g`" is an equivalence relation, its classes are the orbits, every
point lies in exactly one orbit, and two orbits are equal or disjoint. -/
theorem orbitsPartition :
    Equivalence (fun x y : X => ∃ g : G, y = g • x) ∧
    (∀ x : X, {y : X | ∃ g : G, y = g • x} = orbit G x) ∧
    (∀ x : X, ∃! S : Set X, (∃ z : X, S = orbit G z) ∧ x ∈ S) ∧
    (∀ x y : X, orbit G x = orbit G y ∨ Disjoint (orbit G x) (orbit G y)) := by
  have eqv : Equivalence (fun x y : X => ∃ g : G, y = g • x) := by
    refine ⟨fun x => ⟨1, (one_smul G x).symm⟩, ?_, ?_⟩
    · rintro x _ ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [← mul_smul, inv_mul_cancel, one_smul]⟩
    · rintro x _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, (mul_smul h g x).symm⟩
  have cls (x : X) : {y : X | ∃ g : G, y = g • x} = orbit G x := by
    ext y
    exact exists_congr fun g => eq_comm
  -- two classes with a common point are equal
  have meet {x y z : X} (hx : z ∈ orbit G x) (hy : z ∈ orbit G y) : orbit G x = orbit G y := by
    rw [← cls] at hx hy ⊢
    rw [← cls]
    ext w
    exact ⟨fun h => eqv.trans hy (eqv.trans (eqv.symm hx) h),
      fun h => eqv.trans hx (eqv.trans (eqv.symm hy) h)⟩
  have self (x : X) : x ∈ orbit G x := by rw [← cls]; exact eqv.refl x
  refine ⟨eqv, cls, fun x => ⟨orbit G x, ⟨⟨x, rfl⟩, self x⟩, ?_⟩, fun x y => ?_⟩
  · rintro _ ⟨⟨z, rfl⟩, h⟩
    exact meet h (self x)
  · by_cases h : Disjoint (orbit G x) (orbit G y)
    · exact .inr h
    · obtain ⟨z, hx, hy⟩ := Set.not_disjoint_iff.mp h
      exact .inl (meet hx hy)

/-- The number of orbits is the average number of fixed points. -/
lemma orbitCount (G X : Type*) [Group G] [MulAction G X] [Fintype G] [Finite X] :
    (Nat.card (orbitRel.Quotient G X) : ℚ) =
      1 / Nat.card G * ∑ g : G, (Nat.card (fixedBy X g) : ℚ) := by
  classical
  have := Fintype.ofFinite X
  have : Fintype (Quotient (orbitRel G X)) := Fintype.ofFinite _
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  simp only [← Nat.card_eq_fintype_card] at h
  have h' : (∑ g : G, (Nat.card (fixedBy X g) : ℚ)) =
      Nat.card (orbitRel.Quotient G X) * Nat.card G := by exact_mod_cast h
  have : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [h']
  field_simp

/-- A pair is fixed exactly when both entries are. -/
lemma card_fixedPairs (g : G) :
    Nat.card (fixedBy (X × X) g) = Nat.card (fixedBy X g) ^ 2 := by
  rw [pow_two, ← Nat.card_prod]
  have h : fixedBy (X × X) g = fixedBy X g ×ˢ fixedBy X g := by
    ext ⟨x, y⟩
    exact Prod.ext_iff
  rw [h]
  exact Nat.card_congr (Equiv.Set.prod (fixedBy X g) (fixedBy X g))

/-- The orbit of `(x, y)` on pairs. -/
abbrev pairOrbit (G : Type*) [Group G] [MulAction G X] (x y : X) : orbitRel.Quotient G (X × X) :=
  Quotient.mk'' (x, y)

lemma pairOrbit_eq {x y x' y' : X} :
    pairOrbit G x y = pairOrbit G x' y' ↔ ∃ g : G, g • x = x' ∧ g • y = y' := by
  rw [eq_comm, pairOrbit, pairOrbit, Quotient.eq'', orbitRel_apply]
  exact exists_congr fun g => Prod.ext_iff

/-- The orbits of the stabiliser of `x` correspond to the orbits on pairs. -/
lemma stabiliserOrbits [IsPretransitive G X] (x : X) :
    ∃ F : orbitRel.Quotient (stabilizer G x) X → orbitRel.Quotient G (X × X),
      (∀ y, F (Quotient.mk'' y) = pairOrbit G x y) ∧ Function.Bijective F := by
  refine ⟨Quotient.lift (fun y => pairOrbit G x y) ?_, fun _ => rfl, ?_, ?_⟩
  · intro y y' h
    obtain ⟨k, hk⟩ := (orbitRel_apply.mp h : y ∈ orbit (stabilizer G x) y')
    exact (pairOrbit_eq.mpr ⟨(k : G), k.2, hk⟩ : pairOrbit G x y' = pairOrbit G x y).symm
  · intro a b
    induction a using Quotient.inductionOn with | h y => ?_
    induction b using Quotient.inductionOn with | h y' => ?_
    intro h
    obtain ⟨g, hx, hy⟩ := pairOrbit_eq.mp (h : pairOrbit G x y = pairOrbit G x y')
    exact (Quotient.sound' (orbitRel_apply.mpr ⟨⟨g, hx⟩, hy⟩)).symm
  · intro q
    induction q using Quotient.inductionOn with | h p => ?_
    obtain ⟨u, v⟩ := p
    obtain ⟨g, rfl⟩ := exists_smul_eq G x u
    exact ⟨Quotient.mk'' (g⁻¹ • v), pairOrbit_eq.mpr ⟨g, rfl, smul_inv_smul g v⟩⟩

/-- Atom: `grp.actions.orbits-on-pairs.proof-fixed-pairs-are-pairs-of-fixed-points`.
A finite group `G` acts on a finite set `X`, and on `X × X` entry by entry. (1) The number `r` of
orbits on `X × X` is the average of `|Fix g| ^ 2`. (2) If `G` is transitive, `r` is the number of
orbits of the stabiliser of any point. (3) If `G` is transitive and `|X| ≥ 2`, then `r ≥ 2`, with
equality exactly when `G` is transitive on ordered pairs of distinct points. Last, for a transitive
action on a non-empty set the number of fixed points has average `1`, average square `r` and
variance `r - 1`. -/
theorem orbitsOnPairs [Fintype G] [Finite X] :
    (∀ (g : G) (x y : X), g • (x, y) = (g • x, g • y)) ∧
    ((Nat.card (orbitRel.Quotient G (X × X)) : ℚ) =
      1 / Nat.card G * ∑ g : G, (Nat.card (fixedBy X g) : ℚ) ^ 2) ∧
    (IsPretransitive G X → ∀ x : X, Nat.card (orbitRel.Quotient G (X × X)) =
      Nat.card (orbitRel.Quotient (stabilizer G x) X)) ∧
    (IsPretransitive G X → 2 ≤ Nat.card X →
      2 ≤ Nat.card (orbitRel.Quotient G (X × X)) ∧
      (Nat.card (orbitRel.Quotient G (X × X)) = 2 ↔
        ∀ x y x' y' : X, x ≠ y → x' ≠ y' → ∃ g : G, g • x = x' ∧ g • y = y')) ∧
    (IsPretransitive G X → Nonempty X →
      1 / (Nat.card G : ℚ) * ∑ g : G, (Nat.card (fixedBy X g) : ℚ) = 1 ∧
      1 / (Nat.card G : ℚ) * ∑ g : G, ((Nat.card (fixedBy X g) : ℚ) - 1) ^ 2 =
        (Nat.card (orbitRel.Quotient G (X × X)) : ℚ) - 1) := by
  have sq : (Nat.card (orbitRel.Quotient G (X × X)) : ℚ) =
      1 / Nat.card G * ∑ g : G, (Nat.card (fixedBy X g) : ℚ) ^ 2 := by
    rw [orbitCount]
    simp only [card_fixedPairs, Nat.cast_pow]
  refine ⟨fun _ _ _ => rfl, sq, fun _ x => ?_, fun _ two => ?_, fun _ _ => ?_⟩
  · obtain ⟨F, -, hF⟩ := stabiliserOrbits (G := G) x
    exact (Nat.card_congr (Equiv.ofBijective F hF)).symm
  · have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp two
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    -- the diagonal is one orbit, and no pair of distinct points lies in it
    have diag (y : X) : pairOrbit G a a = pairOrbit G y y := by
      obtain ⟨g, rfl⟩ := exists_smul_eq G a y
      exact pairOrbit_eq.mpr ⟨g, rfl, rfl⟩
    have off {x y : X} (h : x ≠ y) : pairOrbit G a a ≠ pairOrbit G x y := by
      intro e
      obtain ⟨g, rfl, h'⟩ := pairOrbit_eq.mp e
      exact h h'
    refine ⟨Finite.one_lt_card_iff_nontrivial.mpr ⟨_, _, off hab⟩, fun h => ?_, fun h => ?_⟩
    · intro x y x' y' hxy hxy'
      rw [← pairOrbit_eq]
      obtain ⟨u, v, -, huv⟩ := Nat.card_eq_two_iff.mp h
      have mem (q : orbitRel.Quotient G (X × X)) : q = u ∨ q = v := by
        have : q ∈ ({u, v} : Set _) := huv ▸ Set.mem_univ q
        simpa using this
      have o := off hxy
      have o' := off hxy'
      rcases mem (pairOrbit G a a) with h0 | h0 <;> rcases mem (pairOrbit G x y) with h1 | h1 <;>
        rcases mem (pairOrbit G x' y') with h2 | h2 <;> simp_all
    · refine Nat.card_eq_two_iff.mpr ⟨_, _, off hab, Set.eq_univ_of_forall fun q => ?_⟩
      induction q using Quotient.inductionOn with | h p => ?_
      obtain ⟨x, y⟩ := p
      by_cases hxy : x = y
      · subst hxy
        exact .inl (diag x).symm
      · exact .inr (pairOrbit_eq.mpr (h x y a b hxy hab))
  · have one : Nat.card (orbitRel.Quotient G X) = 1 := by
      have : Subsingleton (orbitRel.Quotient G X) :=
        (pretransitive_iff_subsingleton_quotient G X).mp inferInstance
      have : Nonempty (orbitRel.Quotient G X) := ⟨Quotient.mk'' (Classical.arbitrary X)⟩
      exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    have mean := orbitCount G X
    rw [one, Nat.cast_one] at mean
    refine ⟨mean.symm, ?_⟩
    have pos : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have total : 1 / (Nat.card G : ℚ) * ∑ _g : G, (1 : ℚ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one,
        one_div_mul_cancel pos]
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, one_pow,
      mul_one, ← Finset.mul_sum]
    rw [← sq, total, mul_left_comm, ← mean]
    ring

end Arche.Lessons.Catalogue.Actions.OrbitsAndPairs
