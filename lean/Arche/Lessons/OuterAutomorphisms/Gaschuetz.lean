import Arche.Lessons.OuterAutomorphisms.OddPrime
import Arche.Lessons.OuterAutomorphisms.PrimeTwo
import Arche.Lessons.Induction.Monomial

/-!
# Outer automorphisms of `p`-power order
-/

namespace Arche.Lessons.OuterAutomorphisms.Gaschuetz

open Shared ModuleGenerator LieRings.VanishingShared Multiplicative

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- The abelian case, which the proof cites: `1 + φ` for a homomorphism `φ ≠ 0` with `φ² = 0` and
`pφ = 0`. -/
theorem abelian (hc : ∀ a b : G, a * b = b * a) (hG : IsPGroup p G) (h : p ^ 2 ≤ Nat.card G) :
    ¬ AllInner p G := by
  intro hall
  let _ : CommGroup G := { ‹Group G› with mul_comm := hc }
  obtain ⟨n, hn⟩ := hG.exists_card_eq
  have hA : ∃ n, ∀ a : Additive G, p ^ n • a = 0 :=
    ⟨n, fun a => by rw [← hn]; exact card_nsmul_eq_zero' (G := Additive G)⟩
  obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card' (G := Additive G) p (by
    change p ∣ Nat.card G
    rw [hn]
    refine dvd_pow_self p fun h0 => ?_
    rw [hn, h0, pow_zero] at h
    exact absurd h (not_le.2 (Nat.one_lt_pow two_ne_zero hp.out.one_lt)))
  have hz0 : z ≠ 0 := fun h0 => by
    rw [h0, addOrderOf_zero] at hz; exact hp.out.one_lt.ne hz
  have hzp : p • z = 0 := by rw [← hz, addOrderOf_nsmul_eq_zero]
  let R : AddSubgroup (Additive G) :=
    AddSubgroup.zmultiples z ⊔ (nsmulAddMonoidHom p : Additive G →+ _).range
  have hzR {a : Additive G} (ha : a ∈ AddSubgroup.zmultiples z) : a ∈ R := AddSubgroup.mem_sup_left ha
  have hR : R ≠ ⊤ := fun htop => by
    have h1 : (⊤ : AddSubgroup (Additive G)) ≤ AddSubgroup.zmultiples z :=
      nakayama hA _ _ fun r _ => by
        have : r ∈ R := by rw [htop]; trivial
        obtain ⟨a, ha, _, ⟨s, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 this
        exact ⟨a, ha, s, trivial, rfl⟩
    have h2 : Nat.card G = p := by
      rw [← hz, ← Nat.card_zmultiples, top_le_iff.1 h1, AddSubgroup.card_top]; rfl
    rw [h2, pow_two] at h
    exact absurd h (not_le.2 (lt_mul_of_one_lt_left hp.out.pos hp.out.one_lt))
  obtain ⟨φ, h0, hφR, hφz⟩ := exists_hom R hR (fun a => AddSubgroup.mem_sup_right ⟨a, rfl⟩) hzp hz0
  have hφ (a) : φ (φ a) = 0 := hφR _ (hzR (hφz a))
  let α : MulAut G := AddEquiv.toMultiplicative (oneAdd φ hφ)
  have hα (n : ℕ) (g : G) : (α ^ n) g = ((oneAdd φ hφ)^[n] (Additive.ofMul g)).toMul := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, Function.iterate_succ_apply']; rfl
  obtain ⟨g, hg⟩ := hall α ⟨1, MulEquiv.ext fun g => by
    obtain ⟨k, hk⟩ := hφz (Additive.ofMul g)
    have hk' : k • z = φ (Additive.ofMul g) := hk
    rw [hα, pow_one, oneAdd_pow, ← hk', smul_comm, hzp, smul_zero, add_zero]; rfl⟩
  refine h0 (AddMonoidHom.ext fun a => ?_)
  have h1 : a + φ a = a := by
    have := hg a.toMul
    rw [hc g, mul_inv_cancel_right] at this
    exact this
  exact left_eq_add.1 h1.symm

/-- The case of a group that is not abelian: steps 1 to 5. -/
theorem nonabelian (hc : ¬ ∀ a b : G, a * b = b * a) (hG : IsPGroup p G) : ¬ AllInner p G := by
  intro hall
  have := hG.isNilpotent
  -- a maximal abelian normal subgroup is its own centraliser
  obtain ⟨A, hAn, hAc, hmax⟩ := Induction.Monomial.exists_maximal (G := G)
  have hself := Induction.Monomial.selfCentralising A hAc hmax
  let _ : CommGroup A :=
    { (inferInstance : Group A) with mul_comm := fun a b => Subtype.ext (hAc a a.2 b b.2) }
  let ψ : G ⧸ A →* MulAut A := QuotientGroup.lift A MulAut.conjNormal fun g hg => by
    ext a
    rw [MulAut.conjNormal_apply, hAc g hg a a.2, mul_inv_cancel_right]; rfl
  let _ : DistribMulAction (G ⧸ A) (Additive A) :=
    { smul := fun q a => Additive.ofMul (ψ q a.toMul)
      one_smul := fun a => by change Additive.ofMul (ψ 1 a.toMul) = a; rw [map_one]; rfl
      mul_smul := fun q r a => by
        change Additive.ofMul (ψ (q * r) a.toMul) = _; rw [map_mul]; rfl
      smul_zero := fun q => congrArg Additive.ofMul (map_one (ψ q))
      smul_add := fun q a b => congrArg Additive.ofMul (map_mul (ψ q) a.toMul b.toMul) }
  let ι : Multiplicative (Additive A) →* G := A.subtype
  have E : Ext (A := Additive A) ι (QuotientGroup.mk' A) :=
    { inj := A.subtype_injective
      surj := QuotientGroup.mk'_surjective A
      ker := fun g => by
        change (g : G ⧸ A) = 1 ↔ _
        rw [QuotientGroup.eq_one_iff]
        exact ⟨fun h => ⟨Additive.ofMul ⟨g, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.toMul.2⟩
      act := fun g a => (MulAut.conjNormal_apply g a.toMul).symm }
  have hf : ∀ q : G ⧸ A, (∀ a : Additive A, q • a = a) → q = 1 := fun q hq => by
    induction q using QuotientGroup.induction_on with | H g => ?_
    refine (QuotientGroup.eq_one_iff g).2 (hself (Subgroup.mem_centralizer_iff.2 fun a ha => ?_))
    have h1 : g * a * g⁻¹ = a := congrArg Subtype.val (hq (Additive.ofMul ⟨a, ha⟩))
    exact (mul_inv_eq_iff_eq_mul.1 h1).symm
  have hQ : IsPGroup p (G ⧸ A) := hG.to_quotient A
  have hA : ∃ n, Nat.card (Additive A) = p ^ n := (hG.to_subgroup A).exists_card_eq
  have hA' : ∃ n, ∀ a : Additive A, p ^ n • a = 0 := by
    obtain ⟨n, hn⟩ := hA
    exact ⟨n, fun a => by rw [← hn]; exact card_nsmul_eq_zero'⟩
  have hnt : Nontrivial (G ⧸ A) := by
    rw [QuotientGroup.nontrivial_iff]
    rintro rfl
    exact hc fun a b => hAc a trivial b trivial
  have h1 : Van1 (G ⧸ A) (Additive A) := E.step1 hall hf hA'
  obtain ⟨e⟩ := E.semi (LieRings.VanishingCohomology.vanishingCohomology hQ hA h1).1
  have hP := hall.transfer e
  have hr : Realised p (G ⧸ A) (Additive A) := fun β hβ hk => step2 hP β hβ hk
  by_cases h2 : p = 2
  · subst h2
    exact PrimeTwo.step5 hQ hA h1 hf hr hP
  · exact OddPrime.step4 h2 hQ hA h1 hf hr hP

/-- Certificate for `grp.pgroups.outer-automorphism-of-p-power-order.proof-units-of-a-module`.
Every finite `p`-group of order at least `p²` has an automorphism of `p`-power order that is not
inner; equivalently, `p` divides the order of `Out(G) = Aut(G)/Inn(G)`. -/
theorem outerAutomorphism (hG : IsPGroup p G) (h : p ^ 2 ≤ Nat.card G) :
    (∃ α : MulAut G, (∃ k, orderOf α = p ^ k) ∧ α ∉ (MulAut.conj : G →* MulAut G).range) ∧
      p ∣ Nat.card (MulAut G ⧸ (MulAut.conj : G →* MulAut G).range) := by
  have hall : ¬ AllInner p G := by
    by_cases hc : ∀ a b : G, a * b = b * a
    · exact abelian hc hG h
    · exact nonabelian hc hG
  obtain ⟨α, hα, hα'⟩ : ∃ α : MulAut G, (∃ k, orderOf α = p ^ k) ∧
      α ∉ (MulAut.conj : G →* MulAut G).range := by
    unfold AllInner at hall
    push Not at hall
    obtain ⟨α, ⟨k, hk⟩, hg⟩ := hall
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one hk)
    refine ⟨α, ⟨m, hm⟩, ?_⟩
    rintro ⟨g, rfl⟩
    obtain ⟨x, hx⟩ := hg g
    exact hx rfl
  refine ⟨⟨α, hα, hα'⟩, ?_⟩
  have hN : (MulAut.conj : G →* MulAut G).range.Normal := ⟨by
    rintro _ ⟨g, rfl⟩ β
    exact ⟨β g, by ext x; simp⟩⟩
  obtain ⟨k, hk⟩ := hα
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).1
    (hk ▸ orderOf_map_dvd (QuotientGroup.mk' (MulAut.conj : G →* MulAut G).range) α)
  have : Finite (MulAut G) := Finite.of_injective (fun e : MulAut G => (e : G → G))
    DFunLike.coe_injective
  rcases m with - | m
  · exact absurd ((QuotientGroup.eq_one_iff α).1 (orderOf_eq_one_iff.1 (hm.trans (pow_zero p)))) hα'
  · exact (dvd_pow_self p m.succ_ne_zero).trans (hm ▸ orderOf_dvd_natCard _)

end Arche.Lessons.OuterAutomorphisms.Gaschuetz
