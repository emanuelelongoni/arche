import Arche.Lessons.Products.ChineseRemainder

namespace Arche.Lessons.Astra.ProductsCrt1.Pair
open Arche.Lessons.Products.ChineseRemainder

/-- The final remark, including the case of an empty family. -/
theorem family {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)] :
    addOrderOf (fun i => (1 : ZMod (d i))) = Finset.univ.lcm d ∧
    (∀ x : (i : ι) → ZMod (d i), addOrderOf x ∣ Finset.univ.lcm d) ∧
    (IsAddCyclic ((i : ι) → ZMod (d i)) ↔ Finset.univ.lcm d = ∏ i, d i) := by
  classical
  have all (x : (i : ι) → ZMod (d i)) : addOrderOf x ∣ Finset.univ.lcm d := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    funext i
    change Finset.univ.lcm d • x i = 0
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    have h : addOrderOf (x i) ∣ d i := by
      simpa only [Nat.card_zmod] using addOrderOf_dvd_natCard (x i)
    exact h.trans (Finset.dvd_lcm (Finset.mem_univ i))
  let u := fun i => (1 : ZMod (d i))
  have ho : addOrderOf u = Finset.univ.lcm d := by
    refine Nat.dvd_antisymm (all u) (Finset.lcm_dvd fun i _ => ?_)
    have h : addOrderOf u • u i = 0 := congrFun (addOrderOf_nsmul_eq_zero u) i
    simpa only [u, ZMod.addOrderOf_one] using addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  refine ⟨ho, all, ?_⟩
  rw [isAddCyclic_iff_exists_addOrderOf_eq_natCard, Nat.card_pi]
  simp only [Nat.card_zmod]
  constructor
  · rintro ⟨x, hx⟩
    have h := addOrderOf_dvd_natCard u
    rw [ho, Nat.card_pi] at h
    simp only [Nat.card_zmod] at h
    exact Nat.dvd_antisymm h (hx ▸ all x)
  · exact fun h => ⟨u, ho.trans h⟩

/-- Reduction as multiples of (1,1), the three equivalent conditions and
the congruence formulation with uniqueness of the residue class. -/
theorem crt (m n : ℕ) [NeZero m] [NeZero n] :
    (∀ x : ℤ, twoModulusReduction m n x = ((x : ZMod m), (x : ZMod n)) ∧
      twoModulusReduction m n x = x • ((1 : ZMod m), (1 : ZMod n))) ∧
    addOrderOf ((1 : ZMod m), (1 : ZMod n)) = m.lcm n ∧
    (m.Coprime n ↔ Function.Bijective (twoModulusReduction m n)) ∧
    (m.Coprime n ↔ IsAddCyclic (ZMod m × ZMod n)) ∧
    (m.Coprime n ↔ Nonempty (ZMod (m*n) ≃+ ZMod m × ZMod n)) ∧
    (m.Coprime n → ∀ a b : ℤ, ∃ x : ℤ, ∀ y : ℤ,
      (y ≡ a [ZMOD (m : ℤ)] ∧ y ≡ b [ZMOD (n : ℤ)]) ↔ y ≡ x [ZMOD ((m*n : ℕ) : ℤ)]) := by
  have onto (h : m.Coprime n) : Function.Bijective (twoModulusReduction m n) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨crtReductionSurjectiveByGenerator h, ?_⟩
    simp only [Fintype.card_prod, ZMod.card]
  have cyc (h : Function.Bijective (twoModulusReduction m n)) :
      IsAddCyclic (ZMod m × ZMod n) := isAddCyclic_of_surjective _ h.2
  have back := @crtCyclicForcesCoprimeByKillingAll m n _ _
  refine ⟨?_, crtOrderOfPairOfOnes m n, ⟨onto, fun h => back (cyc h)⟩,
    ⟨fun h => cyc (onto h), back⟩, ⟨fun h => ⟨AddEquiv.ofBijective _ (onto h)⟩, ?_⟩, ?_⟩
  · intro x
    rw [twoModulusReduction_onInt]
    exact ⟨rfl, Prod.ext (zsmul_one x).symm (zsmul_one x).symm⟩
  · rintro ⟨e⟩
    exact back (isAddCyclic_of_surjective e e.surjective)
  · intro h a b
    obtain ⟨z, hz⟩ := (onto h).2 ((a : ZMod m), (b : ZMod n))
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective z
    refine ⟨x, fun y => ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff,
      ← ZMod.intCast_eq_intCast_iff, ← (onto h).1.eq_iff, hz,
      twoModulusReduction_onInt, Prod.ext_iff]

end Arche.Lessons.Astra.ProductsCrt1.Pair
