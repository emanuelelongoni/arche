import Arche.Lessons.Products.Holomorph

open Arche.Lessons.Products.Holomorph Arche.Lessons.Products.ProductHomomorphisms
open Arche.Lessons.Products.SemidirectProducts
open scoped MatrixGroups

namespace Arche.Lessons.Astra.ProductsHolomorph1.Elementary

abbrev V (p n : ℕ) := Fin n → ZMod p

/-- The holomorph represented on the underlying additive group. -/
abbrev hol (A : Type*) [AddGroup A] : Subgroup (Equiv.Perm A) :=
  (holAffineRepresentation (Multiplicative A)).range

theorem affine (p n : ℕ) (σ : Equiv.Perm (V p n)) :
    σ ∈ hol (V p n) ↔ ∃ M : GL (Fin n) (ZMod p), ∃ w : V p n,
      ∀ v, σ v = M.val.mulVec v + w := by
  constructor
  · rintro ⟨⟨w,a⟩,rfl⟩
    obtain ⟨M,hM⟩ := (elementaryAutomorphismsByMatrices p n).symm.surjective a
    subst a
    exact ⟨M,w.toAdd,fun v => holElementaryAffineFormula p n _ w.toAdd v⟩
  · rintro ⟨M,w,h⟩
    let a := (elementaryAutomorphismsByMatrices p n).symm M
    refine ⟨⟨Multiplicative.ofAdd w,a⟩, Equiv.ext fun v => ?_⟩
    exact (holElementaryAffineFormula p n a w v).trans (h v).symm

/-- The subgroup with carrier explicitly the invertible matrix-affine maps. -/
def AGL (p n : ℕ) : Subgroup (Equiv.Perm (V p n)) :=
  (hol (V p n)).copy {σ | ∃ M : GL (Fin n) (ZMod p), ∃ w : V p n,
    ∀ v, σ v = M.val.mulVec v + w} (Set.ext fun σ => (affine p n σ).symm)

theorem elementary (p n : ℕ) [Fact p.Prime] :
    hol (V p n) = AGL p n ∧
    HolLeftNormalizer (Multiplicative (V p n)) = AGL p n ∧
    Nonempty (HolomorphGroup (Multiplicative (V p n)) ≃* AGL p n) ∧
    Nat.card (AGL p n) = p^n * ∏ j : Fin n, (p^n-p^(j : ℕ)) ∧
    Nat.card (HolomorphGroup (Multiplicative (V p n))) =
      p^n * ∏ j : Fin n, (p^n-p^(j : ℕ)) := by
  have eq : hol (V p n) = AGL p n := Subgroup.ext (affine p n)
  have norm : HolLeftNormalizer (Multiplicative (V p n)) = AGL p n :=
    (holAffineImageIsNormalizer _).symm.trans eq
  let e₀ : HolomorphGroup (Multiplicative (V p n)) ≃* hol (V p n) :=
    MonoidHom.ofInjective (holAffineRepresentationInjective (Multiplicative (V p n)))
  let e := e₀.trans (MulEquiv.subgroupCongr eq)
  have h := holElementaryOrder p n
  exact ⟨eq, norm, ⟨e⟩, (Nat.card_congr e.symm.toEquiv).trans h, h⟩

/-- In extension fields Frobenius is additive, but cannot be a scalar. -/
theorem extension_field {p n : ℕ} [hp : Fact p.Prime] (hn : 1 < n)
    (F : Type*) [Field F] (hc : Nat.card F = p^n) :
    SemiNamedAffineMaps F < hol F ∧
    Nat.card (SemiNamedAffineMaps F) = p^n * (p^n - 1) ∧
    Nat.card (semiNamedScalarAction F).range = p^n - 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite F := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero n hp.out.ne_zero)
  let := Fintype.ofFinite F
  have : CharP F p := charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hc)
  have hu : Nat.card Fˣ = p^n - 1 := (Nat.card_units F).trans (by rw [hc])
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro _ ⟨⟨w,a⟩,rfl⟩
    refine ⟨⟨w,semiNamedScalarAction F a⟩, Equiv.ext fun x => ?_⟩
    exact add_comm w.toAdd ((a : F) * x.toAdd)
  · intro sub
    let φ := frobeniusEquiv F p
    have mem : φ.toEquiv ∈ hol F := by
      refine ⟨⟨1,φ.toAddEquiv.toMultiplicative⟩, Equiv.ext fun x => ?_⟩
      exact zero_add (φ x)
    obtain ⟨⟨b,a⟩,eq⟩ := sub mem
    have he (x : F) : (a : F)*x + b.toAdd = φ x := DFunLike.congr_fun eq x
    have hb : b.toAdd = 0 := by simpa using he 0
    have ha : (a : F) = 1 := by simpa [hb] using he 1
    obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
    have fix : g^p = g := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      change φ (g : F) = g.val
      simpa only [hb,ha,one_mul,add_zero] using (he (g : F)).symm
    have pg : g^(p-1) = 1 := by
      apply mul_right_cancel (b := g)
      rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, fix, one_mul]
    have bound := Nat.le_of_dvd (by have := hp.out.one_lt; omega : 0 < p-1)
      (orderOf_dvd_of_pow_eq_one pg)
    rw [hg,hu] at bound
    have := Nat.pow_lt_pow_right hp.out.one_lt hn
    rw [pow_one] at this
    have := hp.out.pos
    omega
  · rw [Nat.card_congr (semiNamedAffineGroupByComposition F).symm.toEquiv,
      Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hu]
    exact congrArg (· * (p^n - 1)) hc
  · have inj : Function.Injective (semiNamedScalarAction F) := by
      intro a b eq
      have h := congrArg (fun f : MulAut (Multiplicative F) =>
        (f (Multiplicative.ofAdd 1)).toAdd) eq
      exact Units.ext (by simpa using h)
    exact (Nat.card_congr (MonoidHom.ofInjective inj).symm.toEquiv).trans hu

/-- In dimension one, using the coordinate itself, scalar affine maps exhaust the image. -/
theorem prime_line (p : ℕ) [Fact p.Prime] :
    hol (ZMod p) = SemiNamedAffineMaps (ZMod p) ∧
    Nat.card (SemiNamedAffineMaps (ZMod p)) = p * (p-1) := by
  refine ⟨?_,?_⟩
  · apply le_antisymm
    · rintro _ ⟨u,rfl⟩
      obtain ⟨⟨w,a⟩,rfl⟩ := (holCyclicAsAffinePairs p).surjective u
      exact ⟨semiNamedAffinePair (ZMod p) w.toAdd a, Equiv.ext fun x =>
        (holCyclicAffineFormula p a w.toAdd x).symm⟩
    · rintro _ ⟨⟨w,a⟩,rfl⟩
      exact ⟨holCyclicAsAffinePairs p (semiNamedAffinePair (ZMod p) w.toAdd a),
        Equiv.ext fun x => holCyclicAffineFormula p a w.toAdd x.toAdd⟩
  · rw [holNamedCyclicAffineCard,Nat.totient_prime (Fact.out : p.Prime)]

theorem holomorph (p n : ℕ) [Fact p.Prime] :
    hol (V p n) = AGL p n ∧
    HolLeftNormalizer (Multiplicative (V p n)) = AGL p n ∧
    Nonempty (HolomorphGroup (Multiplicative (V p n)) ≃* AGL p n) ∧
    Nat.card (AGL p n) = p^n * ∏ j : Fin n, (p^n-p^(j : ℕ)) ∧
    Nat.card (HolomorphGroup (Multiplicative (V p n))) =
      p^n * ∏ j : Fin n, (p^n-p^(j : ℕ)) ∧
    (hol (ZMod p) = SemiNamedAffineMaps (ZMod p) ∧
      Nat.card (SemiNamedAffineMaps (ZMod p)) = p * (p-1)) ∧
    (1 < n → ∀ (F : Type*) [Field F], Nat.card F = p^n →
      SemiNamedAffineMaps F < hol F ∧
      Nat.card (SemiNamedAffineMaps F) = p^n * (p^n - 1) ∧
      Nat.card (semiNamedScalarAction F).range = p^n - 1) := by
  obtain ⟨h,k,e,c,d⟩ := elementary p n
  exact ⟨h,k,e,c,d,prime_line p,fun hn F _ hc => extension_field hn F hc⟩

end Arche.Lessons.Astra.ProductsHolomorph1.Elementary
