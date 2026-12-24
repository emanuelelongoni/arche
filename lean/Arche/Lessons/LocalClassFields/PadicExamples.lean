import Arche.Lessons.LocalClassFields.Existence
import Arche.Lessons.LocalClassFields.CubicExtensions
import Arche.Lessons.LocalFields.Quadratic

/-!
# Abelian extensions of the `p`-adic numbers

Certificate for `nt.lcf.eg-p-adic-numbers`.
-/

universe u

namespace Arche.Lessons.LocalClassFields.PadicExamples

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Extension
  Arche.Lessons.LocalFields.ExtensionClosure Arche.Lessons.LocalFields.Unramified
  Arche.Lessons.LocalFields.LubinTateSeries Arche.Lessons.LocalFields.LubinTateClosure
  Arche.Lessons.LocalFields.LubinTate Arche.Lessons.LocalFields.Norm
  Arche.Lessons.LocalFields.Shared Arche.Lessons.LocalFields.Quadratic
  Module IntermediateField Reciprocity LubinTateNorms Existence
  ChangeUniformiser

/-! ### Roots of unity -/

section RootsOfUnity

variable (p : ℕ) [hp : Fact p.Prime]

/-- `p` as an element of the integers of `ℚ_p`. -/
noncomputable abbrev P : 𝒪 (vp p) := (p : 𝒪 (vp p))

theorem unif_P : IsUnif (vp p) ((P p : 𝒪 (vp p)) : ℚ_[p]) := vp_p

/-- `f = pX + X^p`. -/
noncomputable abbrev f : PowerSeries (𝒪 (vp p)) :=
  PowerSeries.C (P p) * PowerSeries.X + PowerSeries.X ^ resCard (vp p)

/-- **The series `ψ`.** `g = (1+X)^p - 1` and `f = pX + X^p` belong to `𝓕_p`, so there is a series
`ψ = X + ⋯` over `ℤ_p` with `g ∘ ψ = ψ ∘ f`, and it has an inverse series. -/
theorem exists_psi : ∃ ψ : PowerSeries (𝒪 (vp p)),
    PowerSeries.constantCoeff ψ = 0 ∧ PowerSeries.coeff 1 ψ = 1 ∧
    PowerSeries.subst ψ ((1 + PowerSeries.X) ^ p - 1 : PowerSeries (𝒪 (vp p))) =
      PowerSeries.subst (f p) ψ ∧
    ∃ ρ : PowerSeries (𝒪 (vp p)), PowerSeries.constantCoeff ρ = 0 ∧
      PowerSeries.subst ψ ρ = PowerSeries.X ∧ PowerSeries.subst ρ ψ = PowerSeries.X := by
  have hv := isLocalField_padic (p := p)
  have hf : IsLift (P p) (resCard (vp p)) (f p) := example_binomial hv.one_lt_resCard
  have hg : IsLift (P p) (resCard (vp p))
      ((1 + PowerSeries.X) ^ p - 1 : PowerSeries (𝒪 (vp p))) := by
    have h := example_power (R := 𝒪 (vp p)) hp.out
    have h1 := resCard_padic (p := p)
    exact h1.symm ▸ h
  obtain ⟨ψ, ⟨hl, h⟩, -⟩ := existsUnique (lift_integers hv (unif_P p)) hg hf
    fun _ : Unit => (1 : 𝒪 (vp p))
  have h0 : PowerSeries.constantCoeff (R := 𝒪 (vp p)) ψ = 0 := hl.1
  have h1 : PowerSeries.coeff (R := 𝒪 (vp p)) 1 ψ = 1 := hl.2 ()
  obtain ⟨ρ, h2, -, h3, h4⟩ := exists_inverse h0 (h1 ▸ isUnit_one)
  refine ⟨ψ, h0, h1, h.trans ?_, ρ, h2, h3, h4⟩
  have h5 : PowerSeries.subst (PowerSeries.X : PowerSeries (𝒪 (vp p))) (f p) = f p :=
    subst_X_left _
  change MvPowerSeries.subst (fun _ : Unit => PowerSeries.subst
    (PowerSeries.X : PowerSeries (𝒪 (vp p))) (f p)) ψ = _
  rw [h5]; rfl

variable {p}
variable {Ω : Type u} [Field Ω] [Algebra ℚ_[p] Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
  {ψ ρ : PowerSeries (𝒪 (vp p))}

/-- The maximal ideal `𝔪` of `Ω` with the module structure of `f`. -/
abbrev 𝔪p (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [Algebra ℚ_[p] Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω] : Type _ := 𝔪 Ω (isLocalField_padic (p := p)) (unif_P p)

/-- The field `K_{p,m}`. -/
noncomputable abbrev Kp (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [Algebra ℚ_[p] Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω] (m : ℕ) : IntermediateField ℚ_[p] Ω :=
  KΛ Ω (isLocalField_padic (p := p)) (unif_P p) m

/-- The group `Λ_m`. -/
noncomputable abbrev Λp (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [Algebra ℚ_[p] Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω] (m : ℕ) : Submodule (𝒪 (vp p)) (𝔪p p Ω) :=
  Λ Ω (isLocalField_padic (p := p)) (unif_P p) m

section Values

variable {L : IntermediateField ℚ_[p] Ω} [FiniteDimensional ℚ_[p] L]

/-- The valuation of `L`. -/
noncomputable abbrev vL (L : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] L] :
    AddValuation L (WithTop ℤ) := extVal L (isLocalField_padic (p := p))

/-- A point of `L` as an integer of `L`. -/
noncomputable def Q (x : 𝔪p p Ω) (hx : x.coe ∈ L) : 𝒪 (vL L) :=
  (LocalFields.LubinTateClosure.lift L x hx).val

theorem coe_Q (x : 𝔪p p Ω) (hx : x.coe ∈ L) : ((Q x hx : 𝒪 (vL L)) : L) = ⟨x.coe, hx⟩ := rfl

theorem one_le_Q (x : 𝔪p p Ω) (hx : x.coe ∈ L) : ((1 : ℤ) : WithTop ℤ) ≤ vL L (Q x hx : L) :=
  (LocalFields.LubinTateClosure.lift L x hx).val.2

/-- The coefficients in `L`. -/
noncomputable abbrev κL (L : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] L] :
    𝒪 (vp p) →+* 𝒪 (vL L) := algebraMap _ _

variable (ψ) in
/-- The value `ψ(λ)`. -/
noncomputable def R (x : 𝔪p p Ω) (hx : x.coe ∈ L) : 𝒪 (vL L) :=
  (exists_val (κ := κL L) (one_le_Q x hx)
    (isLocalField_ext (L := L) (isLocalField_padic (p := p))).complete ψ).choose

theorem R_spec (x : 𝔪p p Ω) (hx : x.coe ∈ L) : IsVal (κL L) (Q x hx) ψ (R ψ x hx) :=
  (exists_val (κ := κL L) (one_le_Q x hx)
    (isLocalField_ext (L := L) (isLocalField_padic (p := p))).complete ψ).choose_spec

/-- `f(λ) = [p](λ)` in `L`. -/
theorem Q_smul (x : 𝔪p p Ω) (hx : x.coe ∈ L) :
    (fp (P p) (resCard (vp p))).eval₂ (κL L) (Q x hx) = Q (P p • x) (smul_mem L _ hx) := by
  refine Subtype.ext (Subtype.ext ?_)
  have h := coe_pi_smul (hv := isLocalField_padic (p := p)) (hπ := unif_P p) x
  refine Eq.trans ?_ h.symm
  let G : 𝒪 (vL L) →+* Ω := L.val.toRingHom.comp (𝒪 (vL L)).subtype
  change G _ = _
  rw [Polynomial.hom_eval₂]
  rfl

/-- `ψ([p](λ)) = g(ψ(λ))`, that is, `1 + ψ([p](λ)) = (1 + ψ(λ))^p`. -/
theorem R_smul (h0 : PowerSeries.constantCoeff ψ = 0)
    (h : PowerSeries.subst ψ ((1 + PowerSeries.X) ^ p - 1 : PowerSeries (𝒪 (vp p))) =
      PowerSeries.subst (f p) ψ) (x : 𝔪p p Ω) (hx : x.coe ∈ L) :
    1 + R ψ (P p • x) (smul_mem L _ hx) = (1 + R ψ x hx) ^ p := by
  have hR := R_spec (ψ := ψ) x hx
  have h1 := hR.subst (one_le_Q x hx) h0
    (isVal_coe ((1 + Polynomial.X) ^ p - 1) (hR.pos (one_le_Q x hx) h0))
  have e1 : (((1 + Polynomial.X) ^ p - 1 : Polynomial (𝒪 (vp p))) : PowerSeries (𝒪 (vp p))) =
      (1 + PowerSeries.X) ^ p - 1 := by simp
  have e2 : ((fp (P p) (resCard (vp p)) : Polynomial (𝒪 (vp p))) : PowerSeries (𝒪 (vp p))) =
      f p := by
    rw [fp, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
      Polynomial.coe_X]
  have hf0 : PowerSeries.constantCoeff (f p) = 0 := by
    have := (isLocalField_padic (p := p)).resCard_pos.ne'
    simp [this]
  rw [e1, h] at h1
  have h2 := isVal_coe (κ := κL L) (fp (P p) (resCard (vp p))) (one_le_Q x hx)
  rw [e2, Q_smul] at h2
  have h3 := h1.unique (one_le_Q x hx)
    (h2.subst (one_le_Q x hx) hf0 (R_spec (ψ := ψ) _ (smul_mem L _ hx)))
  rw [← h3]
  simp

theorem R_pow (h0 : PowerSeries.constantCoeff ψ = 0)
    (h : PowerSeries.subst ψ ((1 + PowerSeries.X) ^ p - 1 : PowerSeries (𝒪 (vp p))) =
      PowerSeries.subst (f p) ψ) (n : ℕ) (x : 𝔪p p Ω) (hx : x.coe ∈ L) :
    1 + R ψ (P p ^ n • x) (smul_mem L _ hx) = (1 + R ψ x hx) ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p n, pow_mul, ← ih, ← R_smul h0 h]
    simp only [pow_succ', mul_smul]

theorem R_zero (h0 : PowerSeries.constantCoeff ψ = 0) (hx : (0 : 𝔪p p Ω).coe ∈ L) :
    R ψ (0 : 𝔪p p Ω) hx = 0 := by
  have h1 : Q (0 : 𝔪p p Ω) hx = 0 := Subtype.ext rfl
  refine (R_spec (ψ := ψ) _ hx).unique (one_le_Q _ hx) (isVal_of (one_le_Q _ hx) fun n => ?_)
  refine ⟨_, trunc_dvd (one_le_Q _ hx) ψ n, ?_⟩
  rw [h1, Polynomial.eval₂_at_zero, PowerSeries.coeff_trunc]
  have : PowerSeries.coeff 0 ψ = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  simp [this]

/-- `ψ` has an inverse series, so it is injective. -/
theorem R_inj (h0 : PowerSeries.constantCoeff ψ = 0) (hρ : PowerSeries.subst ψ ρ = PowerSeries.X)
    {x y : 𝔪p p Ω} (hx : x.coe ∈ L) (hy : y.coe ∈ L) (h : R ψ x hx = R ψ y hy) : x = y := by
  have key {x : 𝔪p p Ω} (hx : x.coe ∈ L) : IsVal (κL L) (R ψ x hx) ρ (Q x hx) := by
    have h1 := (R_spec (ψ := ψ) x hx).pos (one_le_Q x hx) h0
    obtain ⟨z, hz⟩ := exists_val (κ := κL L) h1
      (isLocalField_ext (L := L) (isLocalField_padic (p := p))).complete ρ
    have h2 := (R_spec (ψ := ψ) x hx).subst (one_le_Q x hx) h0 hz
    rw [hρ, ← Polynomial.coe_X] at h2
    have h3 := h2.unique (one_le_Q x hx) (isVal_coe Polynomial.X (one_le_Q x hx))
    rw [Polynomial.eval₂_X] at h3
    rwa [h3] at hz
  have h1 := key hx
  rw [h] at h1
  have h2 := h1.unique ((R_spec (ψ := ψ) y hy).pos (one_le_Q y hy) h0) (key hy)
  exact Pts.ext (congrArg (fun z : 𝒪 (vL L) => ((z : L) : Ω)) h2)

/-- Automorphisms of `L` commute with `ψ`. -/
theorem R_aut (σ : L ≃ₐ[ℚ_[p]] L) {x y : 𝔪p p Ω} (hx : x.coe ∈ L) (hy : y.coe ∈ L)
    (h : σ ⟨x.coe, hx⟩ = ⟨y.coe, hy⟩) : σ (R ψ x hx) = R ψ y hy := by
  have hv := isLocalField_padic (p := p)
  have hσ : ∀ a, vL L ((σ : L →+* L) a) = vL L a := extVal_algEquiv hv σ
  have h1 := (R_spec (ψ := ψ) x hx).map (intEnd (σ : L →+* L) hσ) (fun a => hσ a) (RingHom.id _)
    (fun a => Subtype.ext (σ.commutes (a : ℚ_[p]))) (one_le_Q x hx)
  have h2 : intEnd (σ : L →+* L) hσ (Q x hx) = Q y hy := Subtype.ext h
  rw [h2, PowerSeries.map_id] at h1
  exact congrArg Subtype.val (h1.unique (one_le_Q y hy) (R_spec (ψ := ψ) y hy))

end Values

variable [IsAlgClosed Ω]

/-- **`λ ↦ ψ(λ)` maps `Λ_m` bijectively to the numbers `ζ - 1` with `ζ^(p^m) = 1`.** -/
theorem bijOn (h0 : PowerSeries.constantCoeff ψ = 0)
    (h : PowerSeries.subst ψ ((1 + PowerSeries.X) ^ p - 1 : PowerSeries (𝒪 (vp p))) =
      PowerSeries.subst (f p) ψ) (hρ : PowerSeries.subst ψ ρ = PowerSeries.X)
    (m : ℕ) [FiniteDimensional ℚ_[p] (Kp p Ω m)] :
    Set.BijOn (fun x : Λp p Ω m => ((R ψ x.1 (mem_KΛ x.2) : Kp p Ω m) : Ω)) Set.univ
      {z | (1 + z) ^ p ^ m = 1} := by
  classical
  have hmap (x : Λp p Ω m) : (1 + ((R ψ x.1 (mem_KΛ x.2) : Kp p Ω m) : Ω)) ^ p ^ m = 1 := by
    have h1 := R_pow h0 h m x.1 (mem_KΛ x.2)
    have h2 : P p ^ m • x.1 = 0 := mem_Λ.1 x.2
    simp only [h2] at h1
    rw [R_zero h0, add_zero] at h1
    exact (congrArg (fun z : 𝒪 (vL (Kp p Ω m)) => ((z : Kp p Ω m) : Ω)) h1).symm
  have hinj : Function.Injective fun x : Λp p Ω m => ((R ψ x.1 (mem_KΛ x.2) : Kp p Ω m) : Ω) :=
    fun x y hxy => Subtype.ext (R_inj h0 hρ _ _ (Subtype.ext (Subtype.ext hxy)))
  refine ⟨fun x _ => hmap x, hinj.injOn, ?_⟩
  have hpm : 0 < p ^ m := pow_pos hp.out.pos m
  have hfin : ({z : Ω | (1 + z) ^ p ^ m = 1}).Finite := by
    refine ((Polynomial.nthRootsFinset (p ^ m) (1 : Ω)).finite_toSet.preimage
      (add_right_injective (1 : Ω)).injOn).subset fun z hz => ?_
    exact (Polynomial.mem_nthRootsFinset hpm _).2 hz
  have hcard : ({z : Ω | (1 + z) ^ p ^ m = 1}).ncard ≤ p ^ m := by
    refine le_trans (Set.ncard_le_ncard_of_injOn (fun z => 1 + z) (fun z hz => ?_)
      (add_right_injective (1 : Ω)).injOn
      (Polynomial.nthRootsFinset (p ^ m) (1 : Ω)).finite_toSet) ?_
    · exact (Polynomial.mem_nthRootsFinset hpm _).2 hz
    · rw [Set.ncard_coe_finset]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have himg := Set.eq_of_subset_of_ncard_le (s := Set.range fun x : Λp p Ω m =>
    ((R ψ x.1 (mem_KΛ x.2) : Kp p Ω m) : Ω)) (by rintro _ ⟨x, rfl⟩; exact hmap x) (by
      rw [← Nat.card_coe_set_eq (Set.range _), Nat.card_range_of_injective hinj, card_Λ,
        resCard_padic]
      exact hcard) hfin
  rw [← himg, ← Set.image_univ]
  exact Set.surjOn_image _ _

variable (p Ω) in
theorem abFin_Kp {m : ℕ} (hm : 1 ≤ m) : AbFin (Kp p Ω m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hm)
  exact abFin _ Ω _ k

/-- **`K_{p,m} = ℚ_p(ζ)`** with a root of unity `ζ` of order `p^m`. -/
theorem Kp_eq {m : ℕ} (hm : 1 ≤ m) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    Kp p Ω m = ℚ_[p]⟮ζ⟯ := by
  have hv := isLocalField_padic (p := p)
  obtain ⟨ψ, h0, -, h, ρ, -, hρ, -⟩ := exists_psi p
  have := (abFin_Kp p Ω hm).fin
  have := (abFin_Kp p Ω hm).gal
  have hB := bijOn (Ω := Ω) h0 h hρ m
  obtain ⟨x₀, -, hx₀⟩ := hB.surjOn (show ζ - 1 ∈ {z : Ω | (1 + z) ^ p ^ m = 1} by
    change (1 + (ζ - 1)) ^ p ^ m = 1
    rw [add_sub_cancel]; exact hζ.pow_eq_one)
  have hζL : ζ ∈ Kp p Ω m := by
    rw [← sub_add_cancel ζ 1, ← hx₀]
    exact add_mem (SetLike.coe_mem _) (one_mem _)
  refine le_antisymm ?_ (adjoin_simple_le_iff.2 hζL)
  -- an automorphism that fixes `ζ` fixes all `ψ(λ)`, and so all `λ`
  let N : IntermediateField ℚ_[p] (Kp p Ω m) := ℚ_[p]⟮(⟨ζ, hζL⟩ : Kp p Ω m)⟯
  have hpm : 0 < p ^ m := pow_pos hp.out.pos m
  have hbot : N.fixingSubgroup = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
    have hσζ : σ ⟨ζ, hζL⟩ = ⟨ζ, hζL⟩ :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ (mem_adjoin_simple_self _ _)
    have hfix (x : Λp p Ω m) : σ ⟨x.1.coe, mem_KΛ x.2⟩ = ⟨x.1.coe, mem_KΛ x.2⟩ := by
      have hpos : 0 < closureVal Ω hv (σ ⟨x.1.coe, mem_KΛ x.2⟩ : Ω) := by
        rw [LocalFields.LubinTateClosure.pos_iff hv, extVal_algEquiv]
        exact (LocalFields.LubinTateClosure.pos_iff hv (Kp p Ω m)
          ⟨x.1.coe, mem_KΛ x.2⟩).1 x.1.pos
      let y : 𝔪p p Ω := ⟨_, hpos⟩
      have h1 := R_aut (ψ := ψ) σ (mem_KΛ x.2) (y := y) (SetLike.coe_mem _) rfl
      -- `1 + ψ(λ)` is a power of `ζ`
      obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one (hB.mapsTo (Set.mem_univ x))
      have h2 : (R ψ x.1 (mem_KΛ x.2) : Kp p Ω m) = ⟨ζ, hζL⟩ ^ j - 1 := Subtype.ext (by
        change ((R ψ x.1 (mem_KΛ x.2) : Kp p Ω m) : Ω) = ζ ^ j - 1
        rw [hj]; ring)
      have h3 : σ (R ψ x.1 (mem_KΛ x.2) : Kp p Ω m) = (R ψ x.1 (mem_KΛ x.2) : Kp p Ω m) := by
        rw [h2, map_sub, map_pow, hσζ, map_one]
      have h4 : x.1 = y := R_inj h0 hρ (mem_KΛ x.2) (SetLike.coe_mem _)
        (Subtype.ext (h3.symm.trans h1))
      exact Subtype.ext (congrArg Pts.coe h4).symm
    have hle : Kp p Ω m ≤ (fixedField (Subgroup.zpowers σ)).map (Kp p Ω m).val := by
      refine adjoin_le_iff.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨x.coe, mem_KΛ hx⟩, ?_, rfl⟩
      rintro ⟨g, hg⟩
      exact (Subgroup.zpowers_le.2 (show σ ∈ MulAction.stabilizer _
        (⟨x.coe, mem_KΛ hx⟩ : Kp p Ω m) from hfix ⟨x, hx⟩)) hg
    refine AlgEquiv.ext fun y => ?_
    obtain ⟨z, hz, hzy⟩ := hle y.2
    obtain rfl : z = y := Subtype.ext hzy
    exact hz ⟨_, Subgroup.mem_zpowers _⟩
  have htop : N = ⊤ := by
    rw [← IsGalois.fixedField_fixingSubgroup N, hbot, fixedField_bot]
  intro y hy
  have h1 : (⟨y, hy⟩ : Kp p Ω m) ∈ N := htop ▸ mem_top
  have h2 : y ∈ N.map (Kp p Ω m).val := ⟨_, h1, rfl⟩
  rw [adjoin_map, Set.image_singleton] at h2
  exact h2

/-- Every finite abelian extension of `ℚ_p` is in some `ℚ_p(ζ_M)`. -/
theorem abelian_le {L : IntermediateField ℚ_[p] Ω} (hL : AbFin L) :
    ∃ M, 0 < M ∧ ∀ ζ : Ω, IsPrimitiveRoot ζ M → L ≤ ℚ_[p]⟮ζ⟯ := by
  have hv := isLocalField_padic (p := p)
  have : IsAlgClosure ℚ_[p] Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨m, n, hm, hn, hle⟩ := step_four hv (unif_P p) hL
  have hpn : 0 < p ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) hp.out.one_lt)
  have hpm : 0 < p ^ m := pow_pos hp.out.pos m
  refine ⟨p ^ m * (p ^ n - 1), Nat.mul_pos hpm hpn, fun ζ hζ => hle.trans (sup_le ?_ ?_)⟩
  · refine (Kp_eq hm (hζ.pow (Nat.mul_pos hpm hpn) (mul_comm _ _))).le.trans ?_
    exact adjoin_simple_le_iff.2 (pow_mem (mem_adjoin_simple_self _ ζ) _)
  · obtain ⟨-, ⟨ξ, hξ, hU⟩, -⟩ := (LocalFields.Unramified.unramified hv Ω).1 n hn
    rw [resCard_padic] at hξ
    have h1 := hζ.pow (Nat.mul_pos hpm hpn) rfl
    have : NeZero (p ^ n - 1) := ⟨hpn.ne'⟩
    obtain ⟨j, -, hj⟩ := h1.eq_pow_of_pow_eq_one hξ.pow_eq_one
    rw [hU, ← hj]
    exact adjoin_simple_le_iff.2 (pow_mem (pow_mem (mem_adjoin_simple_self _ ζ) _) _)

/-- `p` in `ℚ_p^×`. -/
noncomputable def pu (p : ℕ) [hp : Fact p.Prime] : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (by exact_mod_cast hp.out.ne_zero)

/-- The norms from `ℚ_p(ζ_{p^m})` are the numbers `p^k u` with `u ≡ 1` modulo `p^m`. -/
theorem norms_cyclotomic {m : ℕ} (hm : 1 ≤ m) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (p ^ m))
    (x : ℚ_[p]ˣ) : x ∈ (normHom ℚ_[p] ℚ_[p]⟮ζ⟯).range ↔
      ∃ (k : ℤ) (u : (𝒪 (vp p))ˣ), (u : 𝒪 (vp p)) - 1 ∈ 𝔭 (vp p) ^ m ∧ x = pu p ^ k * toK u := by
  obtain ⟨-, -, h, -⟩ := lubinTateNorms (Ω := Ω) (isLocalField_padic (p := p)) (unif_P p)
    (ϖ := pu p) rfl hm
  rw [← Kp_eq hm hζ]
  exact h x

end RootsOfUnity

/-! ### Norms from quadratic extensions -/

section Quadratic

variable {K : Type*} [Field K] [CharZero K] {Ω : Type*} [Field Ω] [Algebra K Ω]

theorem isGalois_quad {L : IntermediateField K Ω} (h : finrank K L = 2) : IsGalois K L := by
  have : Algebra.IsQuadraticExtension K L := ⟨h⟩
  infer_instance

/-- The norm of `a + b √c` is `a² - c b²`. -/
theorem norm_quad {c : K} (hc : ¬ IsSquare c) {s : Ω} (hs : s ^ 2 = algebraMap K Ω c) :
    (∀ a b : K, Algebra.norm K (algebraMap K K⟮s⟯ a + algebraMap K K⟮s⟯ b *
      AdjoinSimple.gen K s) = a ^ 2 - c * b ^ 2) ∧
    ∀ y : K⟮s⟯, ∃ a b : K, y = algebraMap K K⟮s⟯ a + algebraMap K K⟮s⟯ b *
      AdjoinSimple.gen K s := by
  classical
  obtain ⟨hi, hd⟩ := finrank_adjoin hc hs
  have hfin : FiniteDimensional K K⟮s⟯ := FiniteDimensional.of_finrank_pos (by omega)
  have hg : IsGalois K K⟮s⟯ := isGalois_quad hd
  set t := AdjoinSimple.gen K s
  have ht : t ^ 2 = algebraMap K K⟮s⟯ c := Subtype.ext hs
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at ht
    exact hc (((_root_.map_eq_zero (algebraMap K K⟮s⟯)).1 ht.symm) ▸ IsSquare.zero)
  have hcard : Nat.card (K⟮s⟯ ≃ₐ[K] K⟮s⟯) = 2 := (IsGalois.card_aut_eq_finrank _ _).trans hd
  have hext (g : K⟮s⟯ ≃ₐ[K] K⟮s⟯) (h : g t = t) : g = 1 :=
    AlgEquiv.ext (LocalFields.Norm.eq_self_of_fix (mem_adjoin_simple_self K s) rfl g h)
  have : Nontrivial (K⟮s⟯ ≃ₐ[K] K⟮s⟯) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : K⟮s⟯ ≃ₐ[K] K⟮s⟯)
  have hneg (g : K⟮s⟯ ≃ₐ[K] K⟮s⟯) : g t = t ∨ g t = -t :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, ht, g.commutes])
  have hσt : σ t = -t := (hneg σ).resolve_left fun h => hσ (hext σ h)
  have hall (g : K⟮s⟯ ≃ₐ[K] K⟮s⟯) : g = 1 ∨ g = σ := by
    rcases hneg g with h | h
    · exact Or.inl (hext g h)
    · right
      have h1 : σ⁻¹ * g = 1 := hext _ (by
        change σ.symm (g t) = t
        rw [AlgEquiv.symm_apply_eq, h, hσt])
      exact (inv_mul_eq_one.1 h1).symm
  have huniv : (Finset.univ : Finset (K⟮s⟯ ≃ₐ[K] K⟮s⟯)) = {1, σ} := by
    ext g; simpa using hall g
  have hσσ (y : K⟮s⟯) : σ (σ y) = y := by
    have h1 : σ * σ = 1 := hext _ (by
      change σ (σ t) = t
      rw [hσt, map_neg, hσt, neg_neg])
    exact congrArg (fun g : K⟮s⟯ ≃ₐ[K] K⟮s⟯ => g y) h1
  have hbase {y : K⟮s⟯} (h : σ y = y) : ∃ a, algebraMap K K⟮s⟯ a = y := by
    refine IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed y).2 fun g => ?_)
    rcases hall g with rfl | rfl
    · rfl
    · exact h
  constructor
  · intro a b
    apply (algebraMap K K⟮s⟯).injective
    rw [Algebra.norm_eq_prod_automorphisms, huniv, Finset.prod_pair hσ.symm]
    simp only [AlgEquiv.one_apply, map_add, map_mul, AlgEquiv.commutes, hσt, map_sub, map_pow]
    linear_combination -(algebraMap K K⟮s⟯ b) ^ 2 * ht
  · intro y
    have h2 : (2 : K⟮s⟯) ≠ 0 := by
      have := (map_ne_zero (algebraMap K K⟮s⟯)).2 (two_ne_zero : (2 : K) ≠ 0)
      rwa [map_ofNat] at this
    obtain ⟨a, ha⟩ := hbase (y := (y + σ y) / 2) (by
      rw [map_div₀, map_add, hσσ, map_ofNat, add_comm])
    obtain ⟨b, hb⟩ := hbase (y := (y - σ y) / (2 * t)) (by
      rw [map_div₀, map_sub, hσσ, map_mul, map_ofNat, hσt]
      field_simp
      ring)
    refine ⟨a, b, ?_⟩
    rw [ha, hb]
    field_simp
    ring

theorem mem_norm_quad {c : K} (hc : ¬ IsSquare c) {s : Ω} (hs : s ^ 2 = algebraMap K Ω c)
    (x : Kˣ) : x ∈ (normHom K K⟮s⟯).range ↔ ∃ a b : K, a ^ 2 - c * b ^ 2 = x := by
  obtain ⟨h1, h2⟩ := norm_quad hc hs
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, b, hy⟩ := h2 y
    exact ⟨a, b, by rw [← h1, ← hy]; rfl⟩
  · rintro ⟨a, b, h⟩
    rw [← h1] at h
    have hy : algebraMap K K⟮s⟯ a + algebraMap K K⟮s⟯ b * AdjoinSimple.gen K s ≠ 0 := by
      intro h0
      have := (finrank_adjoin hc hs).1
      have hfin : FiniteDimensional K K⟮s⟯ := adjoin.finiteDimensional this
      rw [h0, Algebra.norm_zero] at h
      exact x.ne_zero h.symm
    exact ⟨Units.mk0 _ hy, Units.ext h⟩

end Quadratic

/-! ### Sums of two squares in `ℚ_2` -/

section Two

/-- `-1` is not a square in `ℚ_2`, since `ℚ_2(i) = K_{2,2}` has the degree `2`. -/
theorem neg_one_two : ¬ IsSquare (-1 : ℚ_[2]) := by
  rintro ⟨r, hr⟩
  let Ω := AlgebraicClosure ℚ_[2]
  have hζ : IsPrimitiveRoot (algebraMap ℚ_[2] Ω r) (2 ^ 2) := by
    refine (IsPrimitiveRoot.map_iff_of_injective (algebraMap ℚ_[2] Ω).injective).2 ?_
    have : orderOf r = 2 ^ (1 + 1) := orderOf_eq_prime_pow
      (by rw [pow_one, sq, ← hr]; norm_num)
      (by rw [show (2 : ℕ) ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, sq r, ← hr]; norm_num)
    exact this ▸ IsPrimitiveRoot.orderOf r
  have h1 := Kp_eq (Ω := Ω) (p := 2) (m := 2) (by norm_num) hζ
  obtain ⟨l, h2, h3⟩ := exists_point Ω (isLocalField_padic (p := 2)) (unif_P 2) 1
  obtain ⟨-, h4, -⟩ := field_props h2 h3
  rw [resCard_padic] at h4
  change finrank ℚ_[2] (Kp 2 Ω 2) = _ at h4
  rw [h1, IntermediateField.adjoin_simple_eq_bot_iff.2 (IntermediateField.mem_bot.2 ⟨r, rfl⟩),
    IntermediateField.finrank_bot] at h4
  norm_num at h4

/-- `2^k u` is a sum of two squares in `ℚ_2` if and only if `u ≡ 1` modulo `4`. -/
theorem sum_two_squares (k : ℤ) (u : (𝒪 (vp 2))ˣ) :
    (∃ a b : ℚ_[2], a ^ 2 + b ^ 2 = 2 ^ k * ((u : 𝒪 (vp 2)) : ℚ_[2])) ↔
      (u : 𝒪 (vp 2)) - 1 ∈ 𝔭 (vp 2) ^ 2 := by
  let Ω := AlgebraicClosure ℚ_[2]
  obtain ⟨i, hi⟩ := exists_sqrt (Ω := Ω) (-1 : ℚ_[2])
  have hi' : i ^ 2 = -1 := by rw [hi, map_neg, map_one]
  have hζ : IsPrimitiveRoot i (2 ^ 2) := by
    have : orderOf i = 2 ^ (1 + 1) := orderOf_eq_prime_pow
      (by rw [pow_one, hi']; norm_num)
      (by rw [show (2 : ℕ) ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, hi']; norm_num)
    exact this ▸ IsPrimitiveRoot.orderOf i
  have h1 := mem_norm_quad neg_one_two hi (pu 2 ^ k * toK u)
  rw [norms_cyclotomic (by norm_num) hζ] at h1
  have e : ((pu 2 ^ k * toK u : ℚ_[2]ˣ) : ℚ_[2]) = 2 ^ k * ((u : 𝒪 (vp 2)) : ℚ_[2]) := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val]; rfl
  rw [e] at h1
  simp only [neg_mul, one_mul, sub_neg_eq_add] at h1
  rw [← h1]
  constructor
  · rintro ⟨l, w, hw, h⟩
    have hk := congrArg (fun x : ℚ_[2]ˣ => ord (vp 2) (x : ℚ_[2])) h
    simp only [ord_mul_toK (unif_P 2) (ϖ := pu 2) rfl] at hk
    subst hk
    have h2 : u = w := Units.ext (Subtype.ext (congrArg Units.val (mul_left_cancel h)))
    rwa [h2]
  · exact fun h => ⟨k, u, h, rfl⟩

/-- An odd integer with `n ≢ 1` modulo `4` gives no sum of two squares. -/
theorem not_sum (k : ℕ) (n : ℤ) (hn : n % 4 = 3) :
    ¬ ∃ a b : ℚ_[2], a ^ 2 + b ^ 2 = 2 ^ k * n := by
  have hv := isLocalField_padic (p := 2)
  -- `v(n - 1) = 1` and `v(n) = 0`
  have two_mem : (2 : 𝒪 (vp 2)) ∈ 𝔭 (vp 2) := (vp_p (p := 2)).ge
  have hodd (m : ℤ) : ((2 * m + 1 : ℤ) : 𝒪 (vp 2)) ∉ 𝔭 (vp 2) := fun h => by
    have h1 := (𝔭 (vp 2)).sub_mem h (Ideal.mul_mem_right (m : 𝒪 (vp 2)) _ two_mem)
    push_cast at h1
    rw [add_sub_cancel_left] at h1
    exact (isUnit_iff_not_mem (vp 2)).1 isUnit_one h1
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = 2 * (2 * m + 1) + 1 := ⟨n / 4, by omega⟩
  have hu := (isUnit_iff_not_mem (vp 2)).2 (hodd (2 * m + 1))
  intro h
  have h1 := (sum_two_squares k hu.unit).1 (by
    obtain ⟨a, b, hab⟩ := h
    refine ⟨a, b, hab.trans ?_⟩
    rw [zpow_natCast, IsUnit.unit_spec]
    congr 1)
  rw [IsUnit.unit_spec, hv.mem_𝔭_pow] at h1
  have h2 := (not_mem_𝔭 (vp 2)).1 (hodd m)
  have h3 : (((2 * (2 * m + 1) + 1 : ℤ) : 𝒪 (vp 2)) - 1 : 𝒪 (vp 2)) =
      2 * ((2 * m + 1 : ℤ) : 𝒪 (vp 2)) := by push_cast; ring
  rw [h3, Subring.coe_mul, AddValuation.map_mul, h2, add_zero] at h1
  have h4 : vp 2 ((2 : 𝒪 (vp 2)) : ℚ_[2]) = ((1 : ℤ) : WithTop ℤ) := vp_p (p := 2)
  rw [h4] at h1
  have := WithTop.coe_le_coe.1 h1
  norm_num at this

end Two

/-! ### Quadratic extensions of `ℚ_3` -/

section Three

theorem resChar_three : resChar (vp 3) ≠ 2 := by
  intro h
  obtain ⟨n, hn, h1⟩ := LocalFields.Hensel.exists_resCard_eq_pow (isLocalField_padic (p := 3))
  rw [resCard_padic, h] at h1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ] at h1
  omega

theorem neg_one_nonneg : 0 ≤ vp 3 (-1 : ℚ_[3]) := by simp

/-- `-1` is not a square modulo `3`. -/
theorem neg_one_three : ¬ IsSquare (red (vp 3) ⟨-1, neg_one_nonneg⟩) := by
  intro h
  have h1 := h.map (resEquiv (p := 3))
  have h2 : (⟨-1, neg_one_nonneg⟩ : 𝒪 (vp 3)) = -1 := rfl
  rw [h2, map_neg, map_one, map_neg, map_one] at h1
  exact absurd h1 (by decide)

/-- The four classes `1, -1, 3, -3` modulo squares. -/
theorem four (x : ℚ_[3]) (hx : x ≠ 0) :
    IsSquare x ∨ IsSquare (-x) ∨ IsSquare (3 * x) ∨ IsSquare (-3 * x) := by
  have h := four_classes (isLocalField_padic (p := 3)) resChar_three (vp_p (p := 3))
    neg_one_nonneg neg_one_three hx
  push_cast at h
  rwa [neg_one_mul, neg_one_mul] at h

theorem odd_three {x : ℚ_[3]} (hx : x ≠ 0) (h : IsSquare (3 * x) ∨ IsSquare (-3 * x)) :
    Odd (ord (vp 3) x) := by
  have h3 : ord (vp 3) (3 : ℚ_[3]) = 1 := (vp_p (p := 3)).ord_eq_one
  have h30 : (3 : ℚ_[3]) ≠ 0 := three_ne_zero
  have key : Even (ord (vp 3) (3 * x)) := by
    rcases h with h | h
    · exact even_ord (mul_ne_zero h30 hx) h
    · have := even_ord (v := vp 3) (mul_ne_zero (neg_ne_zero.2 h30) hx) h
      rwa [neg_mul, ord_neg] at this
  rw [ord_mul _ h30 hx, h3] at key
  obtain ⟨r, hr⟩ := key
  exact ⟨r - 1, by omega⟩

variable {Ω : Type u} [Field Ω] [Algebra ℚ_[3] Ω] [Algebra.IsAlgebraic ℚ_[3] Ω] [IsAlgClosed Ω]

/-- `ℚ_3^×` has three subgroups of index `2`. -/
theorem three_subgroups : {H : Subgroup ℚ_[3]ˣ | H.index = 2}.ncard = 3 := by
  rw [CubicExtensions.index_quot]
  have h2 : Nat.card (ℚ_[3]ˣ ⧸ (powMonoidHom 2 : ℚ_[3]ˣ →* ℚ_[3]ˣ).range) = 4 :=
    LocalFields.UnitsMixed.squares_odd 3 (by norm_num)
  have hfin : Finite (ℚ_[3]ˣ ⧸ (powMonoidHom 2 : ℚ_[3]ˣ →* ℚ_[3]ˣ).range) :=
    Nat.finite_of_card_ne_zero (by rw [h2]; norm_num)
  have h4 : {S : Subgroup (ℚ_[3]ˣ ⧸ (powMonoidHom 2 : ℚ_[3]ˣ →* ℚ_[3]ˣ).range) | S.index = 2} =
      {S : Subgroup (ℚ_[3]ˣ ⧸ (powMonoidHom 2 : ℚ_[3]ˣ →* ℚ_[3]ˣ).range) | Nat.card S = 2} := by
    ext S
    have := S.index_mul_card
    rw [h2] at this
    constructor
    · intro h; rw [Set.mem_ofPred_eq] at h ⊢; rw [h] at this; omega
    · intro h; rw [Set.mem_ofPred_eq] at h ⊢; rw [h] at this; omega
  have h5 := CubicExtensions.card_subgroups Nat.prime_two
    (Q := ℚ_[3]ˣ ⧸ (powMonoidHom 2 : ℚ_[3]ˣ →* ℚ_[3]ˣ).range) fun x => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      exact (QuotientGroup.eq_one_iff _).2 ⟨x, rfl⟩
  rw [h4]; omega

omit [Algebra.IsAlgebraic ℚ_[3] Ω] [IsAlgClosed Ω] in
theorem abFin_quad {L : IntermediateField ℚ_[3] Ω} (hL : finrank ℚ_[3] L = 2) : AbFin L := by
  have hg := isGalois_quad hL
  have hfin : FiniteDimensional ℚ_[3] L := FiniteDimensional.of_finrank_pos (by omega)
  have hc : Nat.card (L ≃ₐ[ℚ_[3]] L) = 2 := (IsGalois.card_aut_eq_finrank _ _).trans hL
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := isCyclic_of_prime_card hc
  let _ := IsCyclic.commGroup (α := L ≃ₐ[ℚ_[3]] L)
  exact ⟨hfin, hg, fun a b => mul_comm a b⟩

/-- A norm group of index `2` that contains `d` consists of the classes `1` and `d`, if `d = 3` or
`d = -3`. -/
theorem classes_of {H : Subgroup ℚ_[3]ˣ} (hH : H.index = 2) {d : ℚ_[3]ˣ} (hd : d ∈ H)
    (hd3 : (d : ℚ_[3]) = 3 ∨ (d : ℚ_[3]) = -3) (x : ℚ_[3]ˣ) :
    x ∈ H ↔ IsSquare (x : ℚ_[3]) ∨ IsSquare (d * x : ℚ_[3]) := by
  have hsq (y : ℚ_[3]ˣ) (h : IsSquare (y : ℚ_[3])) : y ∈ H := by
    obtain ⟨r, hr⟩ := h
    have hr0 : r ≠ 0 := by rintro rfl; exact y.ne_zero (by rw [hr, mul_zero])
    have h1 : y = Units.mk0 r hr0 ^ H.index := Units.ext (by rw [hH, hr, sq]; rfl)
    rw [h1]; exact H.pow_index_mem _
  have hmul {e : ℚ_[3]ˣ} (he : e ∈ H) (y : ℚ_[3]ˣ) (h : IsSquare (e * y : ℚ_[3])) : y ∈ H :=
    (H.mul_mem_cancel_left he).1 (hsq (e * y) h)
  -- `-1` is not in `H`
  have hm : (-1 : ℚ_[3]ˣ) ∉ H := fun hm => by
    have hdm : -d ∈ H := by rw [← neg_one_mul]; exact H.mul_mem hm hd
    have htop : H = ⊤ := (Subgroup.eq_top_iff' H).2 fun y => by
      rcases four y y.ne_zero with h | h | h | h
      · exact hsq y h
      · exact hmul hm y (by simpa using h)
      · rcases hd3 with h3 | h3
        · exact hmul hd y (by rwa [h3])
        · exact hmul hdm y (by rwa [Units.val_neg, h3, neg_neg])
      · rcases hd3 with h3 | h3
        · exact hmul hdm y (by rwa [Units.val_neg, h3])
        · exact hmul hd y (by rwa [h3])
    rw [htop, Subgroup.index_top] at hH
    omega
  constructor
  · intro hx
    by_contra! hcon
    refine hm ?_
    rw [← H.mul_mem_cancel_right hx, neg_one_mul]
    rcases four x x.ne_zero with h | h | h | h
    · exact absurd h hcon.1
    · exact hsq _ (by simpa using h)
    · rcases hd3 with h3 | h3
      · exact absurd h (by rw [← h3]; exact hcon.2)
      · exact hmul hd _ (by rw [h3, Units.val_neg]; simpa using h)
    · rcases hd3 with h3 | h3
      · exact hmul hd _ (by rw [h3, Units.val_neg]; simpa using h)
      · exact absurd h (by rw [← h3]; exact hcon.2)
  · rintro (h | h)
    · exact hsq x h
    · exact hmul hd x h

/-- `3` and `-3` have an odd valuation, so they are not squares. -/
theorem not_square_three : ¬ IsSquare (3 : ℚ_[3]) ∧ ¬ IsSquare (-3 : ℚ_[3]) := by
  have h3 : ord (vp 3) (3 : ℚ_[3]) = 1 := (vp_p (p := 3)).ord_eq_one
  exact ⟨ne_square_of_odd (v := vp 3) three_ne_zero (by rw [h3]; exact odd_one),
    ne_square_of_odd (v := vp 3) (neg_ne_zero.2 three_ne_zero) (by
      rw [ord_neg, h3]; exact odd_one)⟩

/-- The table for `ℚ_3(√c)` with `c = 3` or `c = -3`: the norms have the classes `1` and `-c`. -/
theorem norms_ramified {c : ℚ_[3]} (hc : c = 3 ∨ c = -3) (x : ℚ_[3]ˣ) :
    x ∈ (normHom ℚ_[3] (sqrtExt Ω c)).range ↔ IsSquare (x : ℚ_[3]) ∨ IsSquare (-c * x : ℚ_[3]) := by
  have hns : ¬ IsSquare c := by
    rcases hc with rfl | rfl
    exacts [not_square_three.1, not_square_three.2]
  have hc0 : c ≠ 0 := by rintro rfl; exact hns IsSquare.zero
  have hd := finrank_sqrtExt (Ω := Ω) hns
  refine classes_of (d := Units.mk0 (-c) (neg_ne_zero.2 hc0))
    ((index_eq (isLocalField_padic (p := 3)) (abFin_quad hd)).trans hd) ?_ ?_ x
  · -- `-c = 0² - c 1²` is a norm
    obtain ⟨s, hs⟩ := exists_sqrt (Ω := Ω) c
    rw [sqrtExt_eq hs, mem_norm_quad hns hs]
    exact ⟨0, 1, by simp⟩
  · rcases hc with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)

omit [Algebra.IsAlgebraic ℚ_[3] Ω] [IsAlgClosed Ω] in
/-- The table for `ℚ_3(√-1)`: the norms are the numbers with an even valuation. -/
theorem norms_unramified (hu : ∃ _ : FiniteDimensional ℚ_[3] (sqrtExt Ω (-1 : ℚ_[3])),
      IsUnramified (sqrtExt Ω (-1 : ℚ_[3])) (isLocalField_padic (p := 3)))
    (hd : finrank ℚ_[3] (sqrtExt Ω (-1 : ℚ_[3])) = 2) (x : ℚ_[3]ˣ) :
    (x ∈ (normHom ℚ_[3] (sqrtExt Ω (-1 : ℚ_[3]))).range ↔ Even (ord (vp 3) (x : ℚ_[3]))) ∧
    (Even (ord (vp 3) (x : ℚ_[3])) ↔ IsSquare (x : ℚ_[3]) ∨ IsSquare (-x : ℚ_[3])) := by
  obtain ⟨hf, hu⟩ := hu
  constructor
  · rw [mem_range_normHom _ hu, hd, even_iff_two_dvd]; rfl
  · constructor
    · intro h
      rcases four x x.ne_zero with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · exact absurd h (Int.not_even_iff_odd.2 (odd_three x.ne_zero (Or.inl h1)))
      · exact absurd h (Int.not_even_iff_odd.2 (odd_three x.ne_zero (Or.inr h1)))
    · rintro (h | h)
      · exact even_ord x.ne_zero h
      · have := even_ord (v := vp 3) (neg_ne_zero.2 x.ne_zero) h
        rwa [ord_neg] at this

end Three

/-- **`nt.lcf.eg-p-adic-numbers`.** The examples: roots of unity and the fields `K_{p,m}`, sums of two
squares in `ℚ_2`, and the quadratic extensions of `ℚ_3` with their norms. `sqrtExt Ω c` is `ℚ_3(√c)`,
and `pu p` is `p` as an element of `ℚ_p^×`. -/
theorem padicExamples :
    -- roots of unity
    (∀ (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
      [IsAlgClosed Ω],
      -- the series `ψ`
      (∃ ψ : PowerSeries (𝒪 (vp p)),
        PowerSeries.constantCoeff ψ = 0 ∧ PowerSeries.coeff 1 ψ = 1 ∧
        PowerSeries.subst ψ ((1 + PowerSeries.X) ^ p - 1 : PowerSeries (𝒪 (vp p))) =
          PowerSeries.subst (f p) ψ ∧
        (∃ ρ : PowerSeries (𝒪 (vp p)), PowerSeries.constantCoeff ρ = 0 ∧
          PowerSeries.subst ψ ρ = PowerSeries.X ∧ PowerSeries.subst ρ ψ = PowerSeries.X) ∧
        ∀ m, 1 ≤ m → ∃ (_ : FiniteDimensional ℚ_[p] (Kp p Ω m)) (V : Λp p Ω m → 𝒪 (vL (Kp p Ω m))),
          (∀ x, IsVal (κL (Kp p Ω m)) (Q x.1 (mem_KΛ x.2)) ψ (V x)) ∧
          Set.BijOn (fun x => ((V x : Kp p Ω m) : Ω)) Set.univ {z | (1 + z) ^ p ^ m = 1}) ∧
      (∀ m, 1 ≤ m → ∀ ζ : Ω, IsPrimitiveRoot ζ (p ^ m) → Kp p Ω m = ℚ_[p]⟮ζ⟯ ∧
        ∀ x : ℚ_[p]ˣ, x ∈ (normHom ℚ_[p] ℚ_[p]⟮ζ⟯).range ↔ ∃ (k : ℤ) (u : (𝒪 (vp p))ˣ),
          (u : 𝒪 (vp p)) - 1 ∈ 𝔭 (vp p) ^ m ∧ x = pu p ^ k * toK u) ∧
      (∀ n, 0 < n → ∃ ζ : Ω, IsPrimitiveRoot ζ (p ^ n - 1) ∧ unramExt Ω (vp p) n = ℚ_[p]⟮ζ⟯) ∧
      ∀ L : IntermediateField ℚ_[p] Ω, AbFin L →
        ∃ M, 0 < M ∧ ∃ ζ : Ω, IsPrimitiveRoot ζ M ∧ L ≤ ℚ_[p]⟮ζ⟯) ∧
    -- sums of two squares in `ℚ_2`
    ((∀ (k : ℤ) (u : (𝒪 (vp 2))ˣ),
        (∃ a b : ℚ_[2], a ^ 2 + b ^ 2 = 2 ^ k * ((u : 𝒪 (vp 2)) : ℚ_[2])) ↔
          (u : 𝒪 (vp 2)) - 1 ∈ 𝔭 (vp 2) ^ 2) ∧
      (∃ a b : ℚ_[2], a ^ 2 + b ^ 2 = 2) ∧ (∃ a b : ℚ_[2], a ^ 2 + b ^ 2 = 5) ∧
      (¬ ∃ a b : ℚ_[2], a ^ 2 + b ^ 2 = 3) ∧ (¬ ∃ a b : ℚ_[2], a ^ 2 + b ^ 2 = -1) ∧
      ¬ ∃ a b : ℚ_[2], a ^ 2 + b ^ 2 = 6) ∧
    -- quadratic extensions of `ℚ_3`
    ((powMonoidHom 2 : ℚ_[3]ˣ →* ℚ_[3]ˣ).range.index = 4 ∧
      (∀ x : ℚ_[3], x ≠ 0 →
        IsSquare x ∨ IsSquare (-x) ∨ IsSquare (3 * x) ∨ IsSquare (-3 * x)) ∧
      {H : Subgroup ℚ_[3]ˣ | H.index = 2}.ncard = 3 ∧
      ∀ (Ω : Type u) [Field Ω] [Algebra ℚ_[3] Ω] [Algebra.IsAlgebraic ℚ_[3] Ω] [IsAlgClosed Ω],
        {L : IntermediateField ℚ_[3] Ω | finrank ℚ_[3] L = 2}.ncard = 3 ∧
        (∀ L : IntermediateField ℚ_[3] Ω, finrank ℚ_[3] L = 2 ↔
          L = sqrtExt Ω (-1) ∨ L = sqrtExt Ω 3 ∨ L = sqrtExt Ω (-3)) ∧
        (∃ _ : FiniteDimensional ℚ_[3] (sqrtExt Ω (-1 : ℚ_[3])),
          IsUnramified (sqrtExt Ω (-1 : ℚ_[3])) (isLocalField_padic (p := 3))) ∧
        ∀ x : ℚ_[3]ˣ,
          (x ∈ (normHom ℚ_[3] (sqrtExt Ω (-1 : ℚ_[3]))).range ↔
            Even (ord (vp 3) (x : ℚ_[3]))) ∧
          (x ∈ (normHom ℚ_[3] (sqrtExt Ω (-1 : ℚ_[3]))).range ↔
            IsSquare (x : ℚ_[3]) ∨ IsSquare (-x : ℚ_[3])) ∧
          (x ∈ (normHom ℚ_[3] (sqrtExt Ω (3 : ℚ_[3]))).range ↔
            IsSquare (x : ℚ_[3]) ∨ IsSquare (-3 * x : ℚ_[3])) ∧
          (x ∈ (normHom ℚ_[3] (sqrtExt Ω (-3 : ℚ_[3]))).range ↔
            IsSquare (x : ℚ_[3]) ∨ IsSquare (3 * x : ℚ_[3]))) := by
  refine ⟨fun p _ Ω _ _ _ _ => ⟨?_, fun m hm ζ hζ => ⟨Kp_eq hm hζ, norms_cyclotomic hm hζ⟩,
    fun n hn => ?_, fun L hL => ?_⟩, ⟨sum_two_squares, ⟨1, 1, by norm_num⟩, ⟨2, 1, by norm_num⟩,
    ?_, ?_, ?_⟩, LocalFields.UnitsMixed.squares_odd 3 (by norm_num), four, three_subgroups,
    fun Ω _ _ _ _ => ?_⟩
  · obtain ⟨ψ, h0, h1, h, ρ, h2, h3, h4⟩ := exists_psi p
    refine ⟨ψ, h0, h1, h, ⟨ρ, h2, h3, h4⟩, fun m hm => ?_⟩
    have := (abFin_Kp p Ω hm).fin
    exact ⟨this, fun x => R ψ x.1 (mem_KΛ x.2), fun x => R_spec _ _, bijOn h0 h h3 m⟩
  · have : IsAlgClosure ℚ_[p] Ω := ⟨inferInstance, inferInstance⟩
    obtain ⟨-, ⟨ξ, hξ, hU⟩, -⟩ := (LocalFields.Unramified.unramified
      (isLocalField_padic (p := p)) Ω).1 n hn
    rw [resCard_padic] at hξ
    exact ⟨ξ, hξ, hU⟩
  · obtain ⟨M, hM, h⟩ := abelian_le hL
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
    have : NeZero (M : Ω) := ⟨by exact_mod_cast hM.ne'⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω M
    exact ⟨M, hM, ζ, hζ, h ζ hζ⟩
  · simpa using not_sum 0 3 (by norm_num)
  · simpa using not_sum 0 (-1) (by norm_num)
  · have := not_sum 1 3 (by norm_num)
    norm_num at this ⊢
    exact this
  · have : IsAlgClosure ℚ_[3] Ω := ⟨inferInstance, inferInstance⟩
    obtain ⟨h1, h2, h3, -⟩ := quadratic_odd Ω (isLocalField_padic (p := 3)) resChar_three
      (vp_p (p := 3)) neg_one_nonneg neg_one_three
    have e1 : ((3 : ℕ) : ℚ_[3]) = 3 := by norm_num
    have e2 : (-1 : ℚ_[3]) * 3 = -3 := by norm_num
    rw [e1, e2] at h1
    have hd : finrank ℚ_[3] (sqrtExt Ω (-1 : ℚ_[3])) = 2 := (h1 _).2 (Or.inl rfl)
    have hu := (h3 _ hd).2 rfl
    refine ⟨h2, h1, hu, fun x => ?_⟩
    obtain ⟨h5, h6⟩ := norms_unramified hu hd x
    refine ⟨h5, h5.trans h6, norms_ramified (Or.inl rfl) x, ?_⟩
    have h7 := norms_ramified (Ω := Ω) (c := -3) (Or.inr rfl) x
    rwa [neg_neg] at h7

end Arche.Lessons.LocalClassFields.PadicExamples
