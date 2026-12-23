import Mathlib

namespace Arche.Lessons.Galois.AbelianInverse

open IntermediateField

private lemma cyclicFactor (p n : ℕ) [hp : Fact p.Prime] (hd : n ∣ p-1) :
    ∃ f : (ZMod p)ˣ →* Multiplicative (ZMod n), Function.Surjective f := by
  have d : n ∣ Nat.card (ZMod p)ˣ := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp.out]
    exact hd
  let e := (zmodCyclicMulEquiv (inferInstance : IsCyclic (ZMod p)ˣ)).symm
  let q := AddMonoidHom.toMultiplicative (ZMod.castHom d (ZMod n)).toAddMonoidHom
  refine ⟨q.comp e.toMonoidHom,Function.Surjective.comp (f := e) (g := q) ?_ e.surjective⟩
  intro y
  obtain ⟨x,hx⟩ := ZMod.castHom_surjective d y.toAdd
  exact ⟨Multiplicative.ofAdd x,congrArg Multiplicative.ofAdd hx⟩

-- The partial map hits every prescribed tuple on the indices already processed.
private lemma assemble {ι : Type} (n : ι → ℕ) (hn : ∀ i, 1 < n i) (s : Finset ι) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ f : (ZMod m)ˣ →* (∀ i, Multiplicative (ZMod (n i))),
      ∀ y : (∀ i, Multiplicative (ZMod (n i))), ∃ x, ∀ i ∈ s, f x i = y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,1,fun _ => ⟨1,by simp⟩⟩
  | @insert i s hi ih =>
    obtain ⟨m,hm,f,hf⟩ := ih
    obtain ⟨p,hp,lt,cong⟩ := Nat.exists_prime_gt_modEq_one m (k := n i) (by have := hn i; omega)
    have := Fact.mk hp
    obtain ⟨q,hq⟩ := cyclicFactor p (n i) ((Nat.modEq_iff_dvd' hp.one_le).mp cong.symm)
    have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm) lt)
    let e : (ZMod (p*m))ˣ ≃* (ZMod p)ˣ × (ZMod m)ˣ :=
      (Units.mapEquiv (ZMod.chineseRemainder cop).toMulEquiv).trans MulEquiv.prodUnits
    let g : (ZMod p)ˣ × (ZMod m)ˣ →* (∀ i, Multiplicative (ZMod (n i))) :=
      { toFun := fun x => Function.update (f x.2) i (q x.1)
        map_one' := by
          ext j
          by_cases h : j = i
          · subst j; simp
          · simp [Function.update_of_ne h]
        map_mul' := by
          intro x y
          ext j
          by_cases h : j = i
          · subst j; simp
          · simp [Function.update_of_ne h] }
    refine ⟨p*m,mul_ne_zero hp.ne_zero hm,g.comp e.toMonoidHom,?_⟩
    intro y
    obtain ⟨u,hu⟩ := hq (y i)
    obtain ⟨v,hv⟩ := hf y
    refine ⟨e.symm (u,v),?_⟩
    intro j hj
    change g (e _) j = _
    rw [e.apply_symm_apply]
    rcases Finset.mem_insert.mp hj with rfl|mem
    · simpa [g] using hu
    · have ne : j ≠ i := fun h => hi (h ▸ mem)
      simpa [g,Function.update_of_ne ne] using hv j mem

/-- fld.galois.abelian-inverse.proof. Realize the quotient by fixing the kernel. -/
theorem realize (A : Type*) [CommGroup A] [Finite A] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L), FiniteDimensional ℚ L ∧
      IsGalois ℚ L ∧ Nonempty (Gal(L/ℚ) ≃* A) := by
  obtain ⟨ι,_,n,hn,⟨a⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  obtain ⟨m,hm,f,hf⟩ := assemble n hn Finset.univ
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := hf y
    exact ⟨x,funext fun i => hx i (Finset.mem_univ _)⟩
  have : NeZero m := ⟨hm⟩
  have hz := Complex.isPrimitiveRoot_exp m hm
  let L := ℚ⟮Complex.exp (2 * Real.pi * Complex.I / m)⟯
  have cyc : IsCyclotomicExtension {m} ℚ L := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.numberField {m} ℚ L
  have := IsCyclotomicExtension.isGalois {m} ℚ L
  let e := IsCyclotomicExtension.Rat.galEquivZMod m L
  let q := a.symm.toMonoidHom.comp (f.comp e.toMonoidHom)
  have sur : Function.Surjective q := a.symm.surjective.comp (onto.comp e.surjective)
  exact ⟨fixedField q.ker,inferInstance,inferInstance,inferInstance,inferInstance,
    ⟨(IsGalois.normalAutEquivQuotient q.ker).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective q sur)⟩⟩

end Arche.Lessons.Galois.AbelianInverse
