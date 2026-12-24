import Arche.Lessons.MissingAlgebra.KroneckerWeber.Total
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! # Subfields and composites of fields with commutative groups

The Galois correspondence and the facts on cyclotomic fields that the proofs of
`nt.kronecker-weber.prime-degree` and `nt.kronecker-weber.theorem` take as known. -/

namespace Arche.Lessons.MissingAlgebra.KroneckerWeber.Abelian

open NumberField Ideal Total IntermediateField

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- `K` is a finite Galois extension of `ℚ` with a commutative group. -/
structure Ab (K : IntermediateField ℚ Ω) : Prop where
  fin : FiniteDimensional ℚ K
  gal : IsGalois ℚ K
  comm : ∀ a b : Gal(K/ℚ), a * b = b * a

theorem Ab.nf {K : IntermediateField ℚ Ω} (h : Ab K) : NumberField K :=
  have := h.fin; ⟨⟩

/-- `q` is unramified in `K`. -/
def Unr (q : ℕ) (K : IntermediateField ℚ Ω) : Prop :=
  Algebra.IsUnramifiedIn (𝓞 K) (span {(q : ℤ)})

/-- The subfield of `E` that corresponds to `H`, as a subfield of `Ω`. -/
def fx (E : IntermediateField ℚ Ω) (H : Subgroup Gal(E/ℚ)) : IntermediateField ℚ Ω :=
  (fixedField H).map E.val

theorem fx_le (E : IntermediateField ℚ Ω) (H : Subgroup Gal(E/ℚ)) : fx E H ≤ E := by
  rintro _ ⟨x, -, rfl⟩; exact x.2

theorem mem_fx {E : IntermediateField ℚ Ω} {H : Subgroup Gal(E/ℚ)} {x : E} :
    (x : Ω) ∈ fx E H ↔ ∀ σ ∈ H, σ x = x := by
  constructor
  · rintro ⟨y, hy, hyx⟩ σ hσ
    obtain rfl : y = x := Subtype.ext hyx
    exact hy ⟨σ, hσ⟩
  · exact fun h => ⟨x, fun σ => h σ.1 σ.2, rfl⟩

/-- Every subfield of `E` corresponds to a subgroup. -/
theorem exists_fx {K E : IntermediateField ℚ Ω} (hE : Ab E) (h : K ≤ E) :
    ∃ H : Subgroup Gal(E/ℚ), K = fx E H := by
  have := hE.fin
  have := hE.gal
  refine ⟨(K.comap E.val).fixingSubgroup, ?_⟩
  rw [fx, IsGalois.fixedField_fixingSubgroup]
  exact (map_comap_eq_self (by rwa [fieldRange_val])).symm

theorem Ab.fx {E : IntermediateField ℚ Ω} (hE : Ab E) (H : Subgroup Gal(E/ℚ)) :
    Ab (Abelian.fx E H) := by
  have := hE.fin
  have := hE.gal
  have : H.Normal := ⟨fun a ha b => by rwa [hE.comm b a, mul_inv_cancel_right]⟩
  have : IsGalois ℚ (fixedField H) := IsGalois.of_fixedField_normal_subgroup H
  let e : fixedField H ≃ₐ[ℚ] Abelian.fx E H := equivMap (fixedField H) E.val
  refine ⟨e.toLinearEquiv.finiteDimensional, IsGalois.of_algEquiv e, fun a b => ?_⟩
  apply (AlgEquiv.autCongr e.symm).injective
  rw [map_mul, map_mul]
  obtain ⟨a', ha⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := fixedField H) E
    (AlgEquiv.autCongr e.symm a)
  obtain ⟨b', hb⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := fixedField H) E
    (AlgEquiv.autCongr e.symm b)
  rw [← ha, ← hb, ← map_mul, ← map_mul, hE.comm]

theorem finrank_fx {E : IntermediateField ℚ Ω} (hE : Ab E) (H : Subgroup Gal(E/ℚ)) :
    Module.finrank ℚ (fx E H) = H.index := by
  have := hE.fin
  have := hE.gal
  refine (equivMap (fixedField H) E.val).toLinearEquiv.finrank_eq.symm.trans ?_
  rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField]

theorem Ab.down {K E : IntermediateField ℚ Ω} (hE : Ab E) (h : K ≤ E) : Ab K := by
  obtain ⟨H, rfl⟩ := exists_fx hE h
  exact hE.fx H

theorem Ab.card {E : IntermediateField ℚ Ω} (hE : Ab E) :
    Nat.card Gal(E/ℚ) = Module.finrank ℚ E := by
  have := hE.fin
  have := hE.gal
  exact IsGalois.card_aut_eq_finrank ℚ E

theorem Unr.down {K E : IntermediateField ℚ Ω} (hE : Ab E) (h : K ≤ E) {q : ℕ} (hq : Unr q E) :
    Unr q K := by
  have hK := hE.down h
  have := hE.gal; have := hK.gal; have := hE.nf; have := hK.nf
  let : Algebra K E := (inclusion h).toAlgebra
  exact unramified_down (K := E) K hq

/-- If all inertia groups above `q` lie in `H`, then `q` is unramified in the fixed field. -/
theorem unr_fx {E : IntermediateField ℚ Ω} (hE : Ab E) (H : Subgroup Gal(E/ℚ)) {q : ℕ}
    (h : ∀ [NumberField E] (Q : Ideal (𝓞 E)) [Q.IsPrime], Q.LiesOver (span {(q : ℤ)}) →
      Q.inertia Gal(E/ℚ) ≤ H) : Unr q (fx E H) := by
  have hK := hE.fx H
  have := hE.gal; have := hK.gal; have := hE.nf; have := hK.nf
  let : Algebra (fx E H) E := (inclusion (fx_le E H)).toAlgebra
  rw [Unr, Inertia.unramified_iff]
  intro Q' _ hQ'
  obtain ⟨Q, hQ, hQQ⟩ := (inferInstance : Nonempty (Q'.primesOver (𝓞 E)))
  have hover : Q.LiesOver (span {(q : ℤ)}) := LiesOver.trans Q Q' _
  rw [hQQ.over, ← Inertia.partA (fx E H) E Q, eq_bot_iff]
  rintro _ ⟨σ, hσ, rfl⟩
  rw [Subgroup.mem_bot]
  ext x
  have h1 := AlgEquiv.restrictNormal_commutes σ (fx E H) x
  have h2 : σ (algebraMap (fx E H) E x) = algebraMap (fx E H) E x :=
    mem_fx.1 (show ((algebraMap (fx E H) E x : E) : Ω) ∈ fx E H from x.2) σ (h Q hover hσ)
  rw [h2] at h1
  exact congrArg (fun t : E => (t : Ω)) h1

/-- An element of the group of `E` that fixes the field of `H` lies in `H`. -/
theorem mem_of_fix {E : IntermediateField ℚ Ω} (hE : Ab E) {H : Subgroup Gal(E/ℚ)}
    {σ : Gal(E/ℚ)} (h : ∀ x : E, (x : Ω) ∈ fx E H → σ x = x) : σ ∈ H := by
  have := hE.fin
  rw [← fixingSubgroup_fixedField H]
  exact fun x => h x (mem_fx.2 fun τ hτ => x.2 ⟨τ, hτ⟩)

theorem fx_bot (E : IntermediateField ℚ Ω) : fx E ⊥ = E := by
  refine le_antisymm (fx_le _ _) fun x hx => ?_
  exact mem_fx (x := ⟨x, hx⟩).2 fun σ hσ => by rw [Subgroup.mem_bot.1 hσ]; rfl

theorem OnlyAt.down' {K E : IntermediateField ℚ Ω} {p : ℕ} (hE : Ab E) (h : K ≤ E)
    (ho : OnlyAt p E) : OnlyAt p K := fun q hq hqp => Unr.down hE h (ho q hq hqp)

/-! ### Composites -/

variable {K₁ K₂ : IntermediateField ℚ Ω}

theorem Ab.sup (h₁ : Ab K₁) (h₂ : Ab K₂) : Ab (K₁ ⊔ K₂) := by
  have := h₁.fin; have := h₁.gal; have := h₂.fin; have := h₂.gal
  obtain ⟨g, c, -⟩ := Inertia.partC K₁ K₂ h₁.comm h₂.comm
  exact ⟨inferInstance, g, c⟩

theorem Unr.sup (h₁ : Ab K₁) (h₂ : Ab K₂) {q : ℕ} (u₁ : Unr q K₁) (u₂ : Unr q K₂) :
    Unr q (K₁ ⊔ K₂) := by
  have := h₁.fin; have := h₁.gal; have := h₂.fin; have := h₂.gal
  obtain ⟨-, -, u⟩ := Inertia.partC K₁ K₂ h₁.comm h₂.comm
  exact u q u₁ u₂

theorem OnlyAt.sup {p : ℕ} (h₁ : Ab K₁) (h₂ : Ab K₂) (o₁ : OnlyAt p K₁) (o₂ : OnlyAt p K₂) :
    OnlyAt p (K₁ ⊔ K₂ : IntermediateField ℚ Ω) :=
  fun q hq hqp => Unr.sup h₁ h₂ (o₁ q hq hqp) (o₂ q hq hqp)

/-- Restriction to a subfield, as a homomorphism of the groups. -/
theorem exists_res {K E : IntermediateField ℚ Ω} (hE : Ab E) (h : K ≤ E) :
    ∃ r : Gal(E/ℚ) →* Gal(K/ℚ), Function.Surjective r ∧
      ∀ σ (x : K), ((r σ x : K) : Ω) = (σ (inclusion h x) : E) := by
  have hK := hE.down h
  have := hE.gal; have := hK.gal; have := hE.fin
  let : Algebra K E := (inclusion h).toAlgebra
  refine ⟨AlgEquiv.restrictNormalHom K, AlgEquiv.restrictNormalHom_surjective (F := ℚ) E,
    fun σ x => ?_⟩
  exact congrArg (fun t : E => (t : Ω)) (AlgEquiv.restrictNormal_commutes σ K x)

theorem res_injective {E : IntermediateField ℚ Ω} (hE : Ab E) (h : E = K₁ ⊔ K₂)
    (r₁ : Gal(E/ℚ) →* Gal(K₁/ℚ)) (r₂ : Gal(E/ℚ) →* Gal(K₂/ℚ))
    (hr₁ : ∀ σ (x : K₁), ((r₁ σ x : K₁) : Ω) = (σ (inclusion (h ▸ le_sup_left) x) : E))
    (hr₂ : ∀ σ (x : K₂), ((r₂ σ x : K₂) : Ω) = (σ (inclusion (h ▸ le_sup_right) x) : E)) :
    Function.Injective (r₁.prod r₂) := by
  have h₁ := hE.down (h ▸ le_sup_left : K₁ ≤ E)
  have h₂ := hE.down (h ▸ le_sup_right : K₂ ≤ E)
  have := h₁.gal; have := h₂.gal
  let : Algebra K₁ E := (inclusion (h ▸ le_sup_left : K₁ ≤ E)).toAlgebra
  let : Algebra K₂ E := (inclusion (h ▸ le_sup_right : K₂ ≤ E)).toAlgebra
  rw [injective_iff_map_eq_one]
  intro σ hσ
  rw [MonoidHom.prod_apply, Prod.mk_eq_one] at hσ
  refine Inertia.restrict_injective K₁ K₂ E h (fun _ => rfl) (fun _ => rfl) σ ?_ ?_
  · ext x
    have h3 := congrArg (fun t : E => (t : Ω)) (AlgEquiv.restrictNormal_commutes σ K₁ x)
    refine h3.trans ((hr₁ σ x).symm.trans ?_)
    rw [hσ.1]
  · ext x
    have h3 := congrArg (fun t : E => (t : Ω)) (AlgEquiv.restrictNormal_commutes σ K₂ x)
    refine h3.trans ((hr₂ σ x).symm.trans ?_)
    rw [hσ.2]

/-- The group of `K₁K₂` is mapped injectively to the product of the groups. -/
theorem exists_prod (h₁ : Ab K₁) (h₂ : Ab K₂) :
    ∃ r : Gal((K₁ ⊔ K₂ : IntermediateField ℚ Ω)/ℚ) →* Gal(K₁/ℚ) × Gal(K₂/ℚ),
      Function.Injective r := by
  have hE := h₁.sup h₂
  obtain ⟨r₁, -, hr₁⟩ := exists_res hE le_sup_left
  obtain ⟨r₂, -, hr₂⟩ := exists_res hE le_sup_right
  exact ⟨_, res_injective hE rfl r₁ r₂ hr₁ hr₂⟩

theorem finrank_sup_dvd (h₁ : Ab K₁) (h₂ : Ab K₂) :
    Module.finrank ℚ (K₁ ⊔ K₂ : IntermediateField ℚ Ω) ∣
      Module.finrank ℚ K₁ * Module.finrank ℚ K₂ := by
  obtain ⟨r, hr⟩ := exists_prod h₁ h₂
  rw [← (h₁.sup h₂).card, ← h₁.card, ← h₂.card, ← Nat.card_prod]
  exact Subgroup.card_dvd_of_injective r hr

theorem finrank_dvd {K E : IntermediateField ℚ Ω} (hE : Ab E) (h : K ≤ E) :
    Module.finrank ℚ K ∣ Module.finrank ℚ E := by
  obtain ⟨H, rfl⟩ := exists_fx hE h
  rw [finrank_fx hE, ← hE.card]
  exact H.index_dvd_card

/-! ### Fields with a cyclic group -/

/-- A field with a cyclic group has at most one subfield of each degree. -/
theorem cyclic_unique {E : IntermediateField ℚ Ω} (hE : Ab E) [IsCyclic Gal(E/ℚ)] (h₁ : K₁ ≤ E)
    (h₂ : K₂ ≤ E) (h : Module.finrank ℚ K₁ = Module.finrank ℚ K₂) : K₁ = K₂ := by
  have := hE.fin
  obtain ⟨H₁, rfl⟩ := exists_fx hE h₁
  obtain ⟨H₂, rfl⟩ := exists_fx hE h₂
  rw [finrank_fx hE, finrank_fx hE] at h
  have e₁ := H₁.card_mul_index
  have e₂ := H₂.card_mul_index
  rw [← e₂, h] at e₁
  have h0 : 0 < H₂.index := Nat.pos_of_ne_zero H₂.index_ne_zero_of_finite
  rw [IsCyclic.subgroup_eq_iff_card_eq.2 (Nat.eq_of_mul_eq_mul_right h0 e₁)]

/-- A field with a cyclic group has a subfield of every possible degree. -/
theorem cyclic_exists {E : IntermediateField ℚ Ω} (hE : Ab E) [IsCyclic Gal(E/ℚ)] {d : ℕ}
    (hd : d ∣ Module.finrank ℚ E) : ∃ K ≤ E, Module.finrank ℚ K = d := by
  have := hE.fin
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Gal(E/ℚ))
  rw [← hE.card] at hd
  refine ⟨fx E (Subgroup.zpowers (g ^ d)), fx_le _ _, ?_⟩
  have h0 : 0 < Nat.card Gal(E/ℚ) := Nat.card_pos
  have h1 : Nat.card (Subgroup.zpowers (g ^ d)) = Nat.card Gal(E/ℚ) / d := by
    rw [Nat.card_zpowers, orderOf_pow, hg, Nat.gcd_eq_right hd]
  have h2 := (Subgroup.zpowers (g ^ d)).card_mul_index
  rw [finrank_fx hE]
  obtain ⟨c, hc⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
  rw [h1, hc, Nat.mul_div_cancel_left _ hd0, mul_comm d c] at h2
  exact Nat.eq_of_mul_eq_mul_left hc0 h2

/-! ### Cyclotomic fields -/

/-- The field `ℚ(e^(2πi/n))`. -/
noncomputable def cyc (n : ℕ) : IntermediateField ℚ ℂ :=
  adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / n)}

theorem cyc_ext (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (cyc n) :=
  (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).intermediateField_adjoin_isCyclotomicExtension ℚ

theorem cyc_equiv (n : ℕ) [NeZero n] : Nonempty (Gal(cyc n/ℚ) ≃* (ZMod n)ˣ) :=
  have := cyc_ext n
  ⟨IsCyclotomicExtension.autEquivPow (cyc n)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))⟩

theorem ab_cyc (n : ℕ) [NeZero n] : Ab (cyc n) := by
  have := cyc_ext n
  obtain ⟨e⟩ := cyc_equiv n
  refine ⟨IsCyclotomicExtension.finiteDimensional {n} ℚ (cyc n),
    IsCyclotomicExtension.isGalois {n} ℚ (cyc n), fun a b => e.injective ?_⟩
  rw [map_mul, map_mul, mul_comm]

theorem finrank_cyc (n : ℕ) [NeZero n] : Module.finrank ℚ (cyc n) = n.totient := by
  have := cyc_ext n
  exact IsCyclotomicExtension.finrank (cyc n) (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))

/-- `nt.frobenius.cyclotomic`: a prime that does not divide `n` is unramified in `ℚ(ζ_n)`. -/
theorem unr_cyc {n : ℕ} [NeZero n] {q : ℕ} (hq : q.Prime) (h : ¬ q ∣ n) : Unr q (cyc n) := by
  have := cyc_ext n
  have := (ab_cyc n).nf
  have : Fact q.Prime := ⟨hq⟩
  rw [Unr, Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro Q _ hQ
  exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd q (cyc n) Q h

theorem onlyAt_cyc (p k : ℕ) [Fact p.Prime] : OnlyAt p (cyc (p ^ k)) := fun _ hq hqp =>
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unr_cyc hq fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq Fact.out).1 (hq.dvd_of_dvd_pow h))

theorem cyclic_cyc_pow {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (k : ℕ) :
    IsCyclic Gal(cyc (p ^ k)/ℚ) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have := ZMod.isCyclic_units_of_prime_pow p hp h2 k
  obtain ⟨e⟩ := cyc_equiv (p ^ k)
  exact isCyclic_of_injective e.toMonoidHom e.injective

theorem cyclic_cyc_prime {q : ℕ} (hq : q.Prime) : IsCyclic Gal(cyc q/ℚ) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have := ZMod.isCyclic_units_prime hq
  obtain ⟨e⟩ := cyc_equiv q
  exact isCyclic_of_injective e.toMonoidHom e.injective

theorem cyc_le_mul (m n : ℕ) [NeZero m] [NeZero n] : cyc m ≤ cyc (m * n) := by
  rw [cyc, adjoin_simple_le_iff]
  have h : Complex.exp (2 * Real.pi * Complex.I / m) =
      Complex.exp (2 * Real.pi * Complex.I / (m * n : ℕ)) ^ n := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    push_cast; field_simp
  rw [h]
  exact pow_mem (mem_adjoin_simple_self ℚ _) n

end Arche.Lessons.MissingAlgebra.KroneckerWeber.Abelian
