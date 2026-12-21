import Mathlib.GroupTheory.Index
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Arche.Lessons.Actions.OrbitIndexSums
open MulAction Set
open scoped Classical
variable (G X : Type*) [Group G] [MulAction G X] [Finite X]

-- Exactly one representative whose orbit contains each point of U,
-- and no representatives from outside U.
def reps (R : Finset X) (U : Set X) : Prop :=
  (∀ x, x ∈ U ↔ ∃ r ∈ R, x ∈ orbit G r) ∧
  ∀ r ∈ R, ∀ s ∈ R, orbit G r = orbit G s → r = s

-- s1 and s2
lemma sum (R : Finset X) (U : Set X) (h : reps G X R U) :
    U.ncard = ∑ r ∈ R, (stabilizer G r).index := by
  have cover : U = ⋃ r ∈ (R : Set X), orbit G r := by
    ext x
    simpa only [mem_iUnion, exists_prop, Finset.mem_coe] using h.1 x
  have dis : (R : Set X).PairwiseDisjoint (orbit G) := by
    intro r hr s hs ne
    exact Set.disjoint_left.mpr fun x hx hy =>
      ne (h.2 r hr s hs ((orbit_eq_iff.mpr hx).symm.trans (orbit_eq_iff.mpr hy)))
  rw [cover,R.finite_toSet.ncard_biUnion (fun _ _ => toFinite _) dis,
    finsum_mem_eq_finite_toFinset_sum _ R.finite_toSet]
  simp only [Finset.finite_toSet_toFinset,index_stabilizer]

lemma positive (x : X) : 0 < (stabilizer G x).index := by
  rw [index_stabilizer, Set.ncard_pos]
  exact ⟨x,mem_orbit_self x⟩

-- s3
lemma separate (T : Finset X) (ht : reps G X T (fixedPoints G X)ᶜ) :
    Nat.card X = Nat.card (fixedPoints G X) + ∑ r ∈ T, (stabilizer G r).index ∧
    ∀ r ∈ T, 2 ≤ (stabilizer G r).index := by
  constructor
  · rw [← sum G X T _ ht]
    exact (ncard_add_ncard_compl (fixedPoints G X)).symm
  intro r hr
  have hn : r ∉ fixedPoints G X := (ht.1 r).mpr ⟨r,hr,mem_orbit_self r⟩
  have pos := positive G X r
  let := Fintype.ofFinite (orbit G r)
  rw [mem_fixedPoints_iff_card_orbit_eq_one, ← Nat.card_eq_fintype_card] at hn
  change (orbit G r).ncard ≠ 1 at hn
  rw [← index_stabilizer] at hn
  omega

theorem equation (R T : Finset X) (hr : reps G X R univ) (ht : reps G X T (fixedPoints G X)ᶜ) :
    Nat.card X = ∑ r ∈ R, (stabilizer G r).index ∧
    Nat.card X = Nat.card (fixedPoints G X) + ∑ r ∈ T, (stabilizer G r).index ∧
    (∀ r ∈ T, 2 ≤ (stabilizer G r).index) ∧
    (Finite G → ∀ r : X, (stabilizer G r).index ∣ Nat.card G) := by
  -- s4
  exact ⟨by simpa only [ncard_univ] using sum G X R univ hr,
    (separate G X T ht).1,(separate G X T ht).2,fun _ r => (stabilizer G r).index_dvd_card⟩
#print axioms equation

theorem fixed {k : ℕ} (_hk : 0 < k)
    (h : ∀ x : X, 1 < (stabilizer G x).index → k ∣ (stabilizer G x).index) :
    Nat.card (fixedPoints G X) ≡ Nat.card X [MOD k] ∧
    (k ∣ Nat.card X → k ∣ Nat.card (fixedPoints G X)) := by
  -- s1: take one representative per nonsingleton orbit
  let := Fintype.ofFinite X
  let Q := orbitRel.Quotient G X
  let T := (Finset.univ.image fun w : Q => w.out).filter fun r => r ∉ fixedPoints G X
  have ht : reps G X T (fixedPoints G X)ᶜ := by
    constructor
    · intro x
      constructor
      · intro hx
        let q : Q := Quotient.mk'' x
        have e : orbit G q.out = orbit G x :=
          orbit_eq_iff.mpr (orbitRel_apply.mp (Quotient.eq''.mp (Quotient.out_eq' q)))
        refine ⟨q.out,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ q),?_⟩,
          orbit_eq_iff.mp e.symm⟩
        rw [← subsingleton_orbit_iff_mem_fixedPoints,e,subsingleton_orbit_iff_mem_fixedPoints]
        exact hx
      · rintro ⟨r,hr,hx⟩
        change x ∉ fixedPoints G X
        rw [← subsingleton_orbit_iff_mem_fixedPoints,orbit_eq_iff.mpr hx,
          subsingleton_orbit_iff_mem_fixedPoints]
        exact (Finset.mem_filter.mp hr).2
    · intro r hr s hs e
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).1
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).1
      have eq : u = v := (Quotient.out_eq' u).symm.trans
        ((Quotient.eq''.mpr (orbitRel_apply.mpr (orbit_eq_iff.mp e))).trans (Quotient.out_eq' v))
      rw [eq]
  obtain ⟨e,large⟩ := separate G X T ht
  -- s2: index equals the finite orbit size (positive even for infinite G)
  have term (r) (hr : r ∈ T) : k ∣ (stabilizer G r).index := by
    have finiteIndex := positive G X r
    exact h r (lt_of_le_of_ne finiteIndex (by have := large r hr; omega))
  -- s3 and s4
  have c : Nat.card (fixedPoints G X) ≡ Nat.card X [MOD k] := by
    rw [e]
    simpa using ((Nat.ModEq.refl (Nat.card (fixedPoints G X))).add
      (Nat.modEq_zero_iff_dvd.mpr (Finset.dvd_sum term))).symm
  exact ⟨c,(c.dvd_iff dvd_rfl).mpr⟩
#print axioms fixed
end Arche.Lessons.Actions.OrbitIndexSums
