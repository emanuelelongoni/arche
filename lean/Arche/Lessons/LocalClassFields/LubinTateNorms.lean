import Arche.Lessons.LocalClassFields.Reciprocity
import Arche.Lessons.LocalClassFields.ChangeUniformiser
import Arche.Lessons.LocalFields.LubinTate
import Arche.Lessons.LocalFields.Norm

/-!
# The reciprocity map on Lubin–Tate extensions

Certificate for `nt.lcf.lubin-tate-norms.proof`.
-/
set_option linter.unusedSectionVars false

universe u

namespace Arche.Lessons.LocalClassFields.LubinTateNorms

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Extension
  Arche.Lessons.LocalFields.ExtensionClosure Arche.Lessons.LocalFields.Unramified
  Arche.Lessons.LocalFields.Hensel Arche.Lessons.LocalFields.LubinTateSeries
  Arche.Lessons.LocalFields.LubinTateGroup Arche.Lessons.LocalFields.LubinTateClosure
  Arche.Lessons.LocalFields.LubinTate Arche.Lessons.LocalFields.Norm
  Module IntermediateField Shared Shared.IsUr FrobeniusLifts
  ReciprocityHomomorphism Reciprocity ChangeUniformiser

/-! ### Values of series over a complete field -/

section Values

variable {A : Type*} [CommRing A] {M : Type*} [Field M] {w : AddValuation M (WithTop ℤ)}

/-- `y` is the value of the series `φ` at `x`, where `κ` maps the coefficients to the integers. -/
def IsVal (κ : A →+* 𝒪 w) (x : 𝒪 w) (φ : PowerSeries A) (y : 𝒪 w) : Prop :=
  ∀ (n : ℕ) (p : Polynomial A), PowerSeries.X ^ n ∣ φ - (p : PowerSeries A) →
    ((n : ℤ) : WithTop ℤ) ≤ w ((y - p.eval₂ κ x : 𝒪 w) : M)

variable {κ : A →+* 𝒪 w} {x : 𝒪 w} (hx : ((1 : ℤ) : WithTop ℤ) ≤ w (x : M))
include hx

theorem eval_high {n : ℕ} {p : Polynomial A} (hp : PowerSeries.X ^ n ∣ (p : PowerSeries A)) :
    ((n : ℤ) : WithTop ℤ) ≤ w ((p.eval₂ κ x : 𝒪 w) : M) := by
  have h1 : Polynomial.X ^ n ∣ p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have := PowerSeries.X_pow_dvd_iff.1 hp d hd
    rwa [Polynomial.coeff_coe] at this
  obtain ⟨r, rfl⟩ := h1
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have h2 := coe_add_le w (coe_mul_le_pow w hx n) (n := 0) (r.eval₂ κ x).2
  simpa using h2

/-- One polynomial for each `n` is enough. -/
theorem isVal_of {φ : PowerSeries A} {y : 𝒪 w}
    (h : ∀ n : ℕ, ∃ p : Polynomial A, PowerSeries.X ^ n ∣ φ - (p : PowerSeries A) ∧
      ((n : ℤ) : WithTop ℤ) ≤ w ((y - p.eval₂ κ x : 𝒪 w) : M)) : IsVal κ x φ y := fun n p hp => by
  obtain ⟨r, hr, hy⟩ := h n
  have h1 := eval_high (κ := κ) hx (n := n) (p := r - p) (by
    have := dvd_sub hp hr
    rwa [sub_sub_sub_cancel_left, ← Polynomial.coe_sub] at this)
  have h2 := w.map_le_add hy h1
  rw [Polynomial.eval₂_sub, ← Subring.coe_add, sub_add_sub_cancel] at h2
  exact h2

theorem trunc_dvd (φ : PowerSeries A) (n : ℕ) :
    PowerSeries.X ^ n ∣ φ - (PowerSeries.trunc n φ : PowerSeries A) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro d hd
  rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hd, sub_self]

theorem exists_val (hc : ∀ x : ℕ → M, ToInf (fun n => w (x (n + 1) - x n)) → ∃ y, Conv w x y)
    (φ : PowerSeries A) : ∃ y, IsVal κ x φ y := by
  let s (n : ℕ) : 𝒪 w := (PowerSeries.trunc n φ).eval₂ κ x
  have hs (n : ℕ) : ((n : ℤ) : WithTop ℤ) ≤ w ((s (n + 1) : M) - s n) := by
    rw [← AddSubgroupClass.coe_sub, ← Polynomial.eval₂_sub]
    refine eval_high hx ?_
    have := dvd_sub (trunc_dvd hx φ n) ((pow_dvd_pow _ (Nat.le_succ n)).trans
      (trunc_dvd hx φ (n + 1)))
    rwa [sub_sub_sub_cancel_left, ← Polynomial.coe_sub] at this
  obtain ⟨y, hy⟩ := hc (fun n => (s n : M)) (toInf_of_le hs)
  exact ⟨⟨y, hy.nonneg fun n => (s n).2⟩, isVal_of hx fun n => ⟨_, trunc_dvd hx φ n,
    hy.le_val_sub fun k hk => le_trans (WithTop.coe_le_coe.2 (by omega)) (hs k)⟩⟩

theorem IsVal.unique {φ : PowerSeries A} {y z : 𝒪 w} (hy : IsVal κ x φ y) (hz : IsVal κ x φ z) :
    y = z := by
  refine Subtype.ext (sub_eq_zero.1 (eq_zero_of_forall w fun m => ?_))
  have h1 := w.map_le_sub (hy m.toNat _ (trunc_dvd hx φ _)) (hz m.toNat _ (trunc_dvd hx φ _))
  rw [← AddSubgroupClass.coe_sub, sub_sub_sub_cancel_right] at h1
  exact (WithTop.coe_le_coe.2 (Int.self_le_toNat m)).trans h1

omit hx in
theorem isVal_coe (p : Polynomial A) (hx : ((1 : ℤ) : WithTop ℤ) ≤ w (x : M)) :
    IsVal κ x (p : PowerSeries A) (p.eval₂ κ x) :=
  isVal_of hx fun n => ⟨p, by simp, by simp⟩

theorem IsVal.pos {φ : PowerSeries A} {y : 𝒪 w} (hy : IsVal κ x φ y)
    (h0 : PowerSeries.constantCoeff φ = 0) : ((1 : ℤ) : WithTop ℤ) ≤ w (y : M) := by
  have := hy 1 0 (by simpa [PowerSeries.X_dvd_iff] using h0)
  simpa using this

omit hx in
theorem eval_congr (p : Polynomial A) {a b : 𝒪 w} {n : ℕ}
    (h : ((n : ℤ) : WithTop ℤ) ≤ w ((a - b : 𝒪 w) : M)) :
    ((n : ℤ) : WithTop ℤ) ≤ w ((p.eval₂ κ a - p.eval₂ κ b : 𝒪 w) : M) := by
  rw [Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_eval_map]
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub a b (p.map κ)
  rw [hc]
  simpa using coe_add_le w h (n := 0) c.2

/-- Series may be inserted into each other. -/
theorem IsVal.subst {φ ψ : PowerSeries A} (h0 : PowerSeries.constantCoeff ψ = 0) {y z : 𝒪 w}
    (hy : IsVal κ x ψ y) (hz : IsVal κ y φ z) : IsVal κ x (PowerSeries.subst ψ φ) z := by
  refine isVal_of hx fun n => ?_
  let p := PowerSeries.trunc n φ
  let r := PowerSeries.trunc n ψ
  refine ⟨p.comp r, ?_, ?_⟩
  · have h1 := subst_dvd h0 (trunc_dvd hx φ n)
    rw [PowerSeries.subst_sub (ChangeUniformiser.hs h0),
      PowerSeries.subst_coe (ChangeUniformiser.hs h0)] at h1
    have h2 : PowerSeries.X ^ n ∣ Polynomial.aeval ψ p - ((p.comp r : Polynomial A) :
        PowerSeries A) := by
      have e : ((p.comp r : Polynomial A) : PowerSeries A) =
          Polynomial.aeval (r : PowerSeries A) p := by
        have := Polynomial.hom_eval₂ p Polynomial.C (Polynomial.coeToPowerSeries.ringHom (R := A)) r
        have h2 : (Polynomial.coeToPowerSeries.ringHom (R := A)).comp Polynomial.C =
            algebraMap A (PowerSeries A) := RingHom.ext fun a => by simp
        rw [h2] at this
        rw [Polynomial.comp, Polynomial.aeval_def]
        exact this
      rw [e, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        Polynomial.eval₂_eq_eval_map]
      exact (trunc_dvd hx ψ n).trans (Polynomial.sub_dvd_eval_sub _ _ _)
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this
  · have h1 := hz n p (trunc_dvd hx φ n)
    have h2 := eval_congr (κ := κ) p (hy n r (trunc_dvd hx ψ n))
    have h3 := w.map_le_add h1 h2
    rw [← Subring.coe_add, sub_add_sub_cancel] at h3
    rwa [Polynomial.eval₂_comp]

omit hx in
/-- Values are respected by ring homomorphisms that preserve the valuation. -/
theorem IsVal.map {φ : PowerSeries A} {y : 𝒪 w} (hy : IsVal κ x φ y) (G : 𝒪 w →+* 𝒪 w)
    (hG : ∀ a, w (G a : M) = w (a : M)) (g : A →+* A) (hg : ∀ a, G (κ a) = κ (g a))
    (hx : ((1 : ℤ) : WithTop ℤ) ≤ w (x : M)) :
    IsVal κ (G x) (PowerSeries.map g φ) (G y) := by
  refine isVal_of ((hG x).symm ▸ hx) fun n => ⟨(PowerSeries.trunc n φ).map g, ?_, ?_⟩
  · have h1 := map_dvd (PowerSeries.map g) (trunc_dvd hx φ n)
    rw [map_pow, PowerSeries.map_X, map_sub] at h1
    convert h1 using 2
    ext d; simp
  · have h1 := hy n _ (trunc_dvd hx φ n)
    rw [← hG, map_sub, Polynomial.hom_eval₂] at h1
    rw [Polynomial.eval₂_map]
    have e : G.comp κ = κ.comp g := RingHom.ext hg
    rwa [e] at h1

end Values

/-! ### The series `θ` over the completion of `L^ur` -/

section Setup

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {hv : IsLocalField v}
  {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {π : 𝒪 v}

/-- The objects of the proof. `M` with the valuation `w'` is the completion of `E = L^ur`, whose
normalised valuation is `w`, and `Φ` is the extension of `τ` to `M`. `A` is the ring of integers of
the completion of `K^ur`, `κ` maps it to the integers of `M`, and `g` is the action of `Φ` on it.
`θ` is the series of `nt.lcf.change-uniformiser`, and `ρ` is its inverse. -/
structure Setup {E A M : Type*} [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] [CommRing A]
    [Field M] (hπ : IsUnif v (π : K)) (u π' : 𝒪 v) (e : ℕ) (τ : E ≃ₐ[K] E)
    (w : AddValuation E (WithTop ℤ)) (w' : AddValuation M (WithTop ℤ)) (i : E →+* M) (Φ : M →+* M)
    (κ : A →+* 𝒪 w') (κ₀ : 𝒪 v →+* A) (g : A →+* A) (θ ρ : PowerSeries A) : Prop where
  val : ∀ x, closureVal E hv x = scale e (w x)
  compl : IsCompl w w' i
  Φ_i : ∀ a, Φ (i a) = i (τ a)
  Φ_val : ∀ x, w' (Φ x) = w' x
  κ_base : ∀ c, (κ (κ₀ c) : M) = i (algebraMap K E c)
  Φ_κ : ∀ a, Φ (κ a) = κ (g a)
  θ_zero : PowerSeries.constantCoeff θ = 0
  ρ_zero : PowerSeries.constantCoeff ρ = 0
  θρ : PowerSeries.subst θ ρ = PowerSeries.X
  θ_unit : PowerSeries.map g θ = PowerSeries.subst (PowerSeries.map κ₀
    (act (lift_integers hv hπ) (example_binomial (π := π) hv.one_lt_resCard) u)) θ
  θ_pi : PowerSeries.subst θ (PowerSeries.C (κ₀ π') * PowerSeries.X +
      PowerSeries.X ^ resCard v : PowerSeries A) = PowerSeries.subst (PowerSeries.map κ₀
    (act (lift_integers hv hπ) (example_binomial (π := π) hv.one_lt_resCard) π')) θ

theorem exists_setup {E : Type u} [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    [Algebra.IsAlgebraic K E] (hE : IsUr v L E) {τ : E ≃ₐ[K] E} (hτ : IsFrob v τ 1)
    (hπ : IsUnif v (π : K)) {π' u : 𝒪 v} (hu : IsUnit u) (hπ' : π' = u * π) :
    ∃ (A M : Type u) (_ : CommRing A) (_ : Field M) (w : AddValuation E (WithTop ℤ))
      (w' : AddValuation M (WithTop ℤ)) (i : E →+* M) (Φ : M →+* M) (κ : A →+* 𝒪 w')
      (κ₀ : 𝒪 v →+* A) (g : A →+* A) (θ ρ : PowerSeries A),
      Setup (hv := hv) hπ u π' (ramIdx L hv) τ w w' i Φ κ κ₀ g θ ρ := by
  have he := ramIdx_pos (L := L) hv
  -- the completion of `K^ur`
  have hE₀ : IsUr v K (Kur E v) := isUr_of_sup hE.full (by
    refine (sup_eq_right.2 ?_).symm
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact (Kur E v).algebraMap_mem a)
  have := hE₀.isGalois hv
  have : Normal K (Kur E v) := IsGalois.to_normal
  let φ : Kur E v ≃ₐ[K] Kur E v := AlgEquiv.restrictNormalHom (Kur E v) τ
  have hφτ (x : Kur E v) : (φ x : E) = τ x := AlgEquiv.restrictNormal_commutes τ _ x
  have hφ : IsFrob v φ 1 := fun n hn x hx => Subtype.ext ((hφτ x).trans
    (hτ n hn x (congrArg Subtype.val hx)))
  obtain ⟨w₀, hw₀, M₀, _, w₀', i₀, hM₀, Φ₀, hΦi, hΦ⟩ := exists_data hE₀ hv φ
  obtain ⟨θ, h1, h2, h3, h4⟩ := changeUniformiser hE₀ hw₀ hM₀ hφ hΦi hΦ hπ hu hπ'
  obtain ⟨ρ, h5, -, h6, -⟩ := exists_inverse h1 h2
  -- the completion of `L^ur`
  obtain ⟨w, hw⟩ := exists_intVal hE hv
  have hw1 : ∃ x, w x = ((1 : ℤ) : WithTop ℤ) := by
    obtain ⟨ϖ, hϖ⟩ := (isLocalField_ext (L := L) hv).exists_unif
    refine ⟨algebraMap L E ϖ, scale_injective he ?_⟩
    rw [← hw, ← (show extVal L hv ϖ = _ from hϖ)]
    exact closureVal_algHom hv (IsScalarTower.toAlgHom K L E) ϖ
  obtain ⟨M, _, w', i, hM⟩ := exists_completion w hw1
  obtain ⟨Φ, hΦ1, hΦ2⟩ := hM.extend hM.complete (i.comp (τ : E →+* E)) one_pos (fun x => by
    rw [one_smul, RingHom.comp_apply, hM.val]
    apply scale_injective he
    rw [← hw, ← hw]; exact w_map hv τ x)
  -- the map between them
  have hval (x : Kur E v) : w (x : E) = ramIdx L hv • w₀ x := by
    apply scale_injective he
    have := scale_mul_nsmul he 1 (w₀ x)
    rw [mul_one] at this
    rw [← hw, this, ← hw₀ x]
    have := finite_adjoin (K := K) (Kur E v) x
    have a1 := closureVal_algHom hv ((Kur E v).val.comp K⟮x⟯.val) (AdjoinSimple.gen K x)
    have a2 := closureVal_algHom hv K⟮x⟯.val (AdjoinSimple.gen K x)
    exact a1.trans a2.symm
  obtain ⟨j, hj1, hj2⟩ := hM₀.extend hM.complete (i.comp (Kur E v).val.toRingHom) he (fun x => by
    rw [← hval, ← hM.val]; rfl)
  have hjΦ : Φ.comp j = j.comp Φ₀ := hM₀.ext he (fun x => by
      rw [RingHom.comp_apply, hΦ2, one_smul, hj2]) (fun x => by
      rw [RingHom.comp_apply, hj2, hΦ]) fun a => by
    rw [RingHom.comp_apply, RingHom.comp_apply, hj1, hΦi, hj1]
    exact (hΦ1 _).trans (congrArg i (hφτ a).symm)
  let κ : 𝒪 w₀' →+* 𝒪 w' := (j.comp (𝒪 w₀').subtype).codRestrict _ fun c => by
    change 0 ≤ w' (j c)
    rw [hj2]; exact nsmul_nonneg c.2 _
  refine ⟨𝒪 w₀', M, inferInstance, _, w, w', i, Φ, κ, intMap hw₀ hM₀, intEnd Φ₀ hΦ, θ, ρ,
    ⟨hw, hM, hΦ1, fun x => by rw [hΦ2, one_smul], fun c => ?_, fun a => ?_, h1, h5, h6, h3, h4⟩⟩
  · exact hj1 _
  · exact RingHom.congr_fun hjΦ a

end Setup

/-! ### Step 1: the elements `θ(λ)` -/

section StepOne

theorem coe_aeval_X {R : Type*} [CommRing R] (p : Polynomial R) :
    ((Polynomial.aeval (MvPolynomial.X () : MvPolynomial Unit R) p : MvPolynomial Unit R) :
      MvPowerSeries Unit R) = (p : PowerSeries R) := by
  have h : ((MvPolynomial.coeToMvPowerSeries.ringHom (σ := Unit) (R := R)).comp
      (Polynomial.aeval (MvPolynomial.X () : MvPolynomial Unit R) :
        Polynomial R →ₐ[R] MvPolynomial Unit R).toRingHom) =
      Polynomial.coeToPowerSeries.ringHom (R := R) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp
      rfl
    · simp
      rfl
  exact RingHom.congr_fun h p

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {hv : IsLocalField v}
  {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
  {L : IntermediateField K Ω} [FiniteDimensional K L]
  {E A M : Type*} [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
  [Algebra.IsAlgebraic K E] [CommRing A] [Field M]
  {π u π' : 𝒪 v} {hπ : IsUnif v (π : K)} {τ : E ≃ₐ[K] E}
  {w : AddValuation E (WithTop ℤ)} {w' : AddValuation M (WithTop ℤ)} {i : E →+* M} {Φ : M →+* M}
  {κ : A →+* 𝒪 w'} {κ₀ : 𝒪 v →+* A} {g : A →+* A} {θ ρ : PowerSeries A}
  (S : Setup (hv := hv) hπ u π' (ramIdx L hv) τ w w' i Φ κ κ₀ g θ ρ)
include S

theorem val_L (y : L) : w' (i (algebraMap L E y)) = extVal L hv y := by
  apply scale_injective (ramIdx_pos (L := L) hv)
  rw [S.compl.val, ← S.val]
  exact closureVal_algHom hv (IsScalarTower.toAlgHom K L E) y

theorem one_le_val (x : 𝔪 Ω hv hπ) (hx : x.coe ∈ L) :
    ((1 : ℤ) : WithTop ℤ) ≤ w' (i (algebraMap L E ⟨x.coe, hx⟩)) := by
  rw [val_L S]; exact (LocalFields.LubinTateClosure.lift L x hx).val.2

/-- The point `λ` of `L` as an element of `M`. -/
noncomputable def P (x : 𝔪 Ω hv hπ) (hx : x.coe ∈ L) : 𝒪 w' :=
  ⟨i (algebraMap L E ⟨x.coe, hx⟩), (pos_of_one_le (one_le_val S x hx)).le⟩

theorem one_le_P (x : 𝔪 Ω hv hπ) (hx : x.coe ∈ L) :
    ((1 : ℤ) : WithTop ℤ) ≤ w' (P S x hx : M) := one_le_val S x hx

/-- `[a](λ)` is also the value of the series in `M`. -/
theorem isVal_act (a : 𝒪 v) (x : 𝔪 Ω hv hπ) (hx : x.coe ∈ L) :
    IsVal κ (P S x hx) (PowerSeries.map κ₀ (act (lift_integers hv hπ)
      (example_binomial (π := π) hv.one_lt_resCard) a)) (P S (a • x) (smul_mem L a hx)) := by
  refine isVal_of (one_le_P S x hx) fun n => ?_
  set f := act (lift_integers hv hπ) (example_binomial (π := π) hv.one_lt_resCard) a
  let q := PowerSeries.trunc n f
  have hq : PowerSeries.X ^ n ∣ f - (q : PowerSeries (𝒪 v)) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hd, sub_self]
  refine ⟨q.map κ₀, ?_, ?_⟩
  · have h1 := _root_.map_dvd (PowerSeries.map κ₀) hq
    rw [map_pow, PowerSeries.map_X, map_sub] at h1
    convert h1 using 2
    ext d; simp
  · have hL := isLocalField_ext (L := L) hv
    let y := LocalFields.LubinTateClosure.lift L x hx
    have h1 := ev_spec hL (fun _ : Unit => y.val) (f : MvPowerSeries Unit (𝒪 v)) n
      (Polynomial.aeval (MvPolynomial.X ()) q) (by
        rw [coe_aeval_X]
        intro d hd
        have h2 := PowerSeries.X_pow_dvd_iff.1 hq (d ()) (by
          rwa [Finsupp.degree_eq_sum, Fintype.sum_unique] at hd)
        rw [PowerSeries.coeff] at h2
        rw [← h2]
        congr 1
        exact congrArg _ (Finsupp.ext fun _ => by simp))
    have h3 := hL.mem_𝔭_pow.1 h1
    rw [← val_L S (E := E)] at h3
    refine h3.trans_eq (congrArg w' ?_)
    have e1 : (((ev hL (fun _ : Unit => y.val) (f : MvPowerSeries Unit (𝒪 v)) :
        𝒪 (extVal L hv)) : L) : L) = ⟨(a • x).coe, smul_mem L a hx⟩ := Subtype.ext (by
      change (LocalFields.LubinTateClosure.incl L (a • y)).coe = _
      rw [incl_smul, incl_lift])
    rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, map_sub, map_sub, e1]
    refine congrArg (_ - ·) ?_
    have e2 : MvPolynomial.aeval (fun _ : Unit => (y.val : 𝒪 (extVal L hv)))
        (Polynomial.aeval (MvPolynomial.X () : MvPolynomial Unit (𝒪 v)) q) =
        q.eval₂ (algebraMap (𝒪 v) (𝒪 (extVal L hv))) (y.val : 𝒪 (extVal L hv)) := by
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.aeval_def]
    rw [e2, Polynomial.eval₂_map]
    let G₁ : 𝒪 (extVal L hv) →+* M := (i.comp (algebraMap L E)).comp (𝒪 (extVal L hv)).subtype
    change G₁ _ = (𝒪 w').subtype _
    rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    congr 1
    refine RingHom.ext fun c => ?_
    refine Eq.trans ?_ (S.κ_base c).symm
    exact congrArg i (IsScalarTower.algebraMap_apply K L E c).symm

/-- The element `θ(λ)` of `M`. -/
noncomputable def T (x : 𝔪 Ω hv hπ) (hx : x.coe ∈ L) : 𝒪 w' :=
  (exists_val (κ := κ) (one_le_P S x hx) S.compl.complete θ).choose

theorem T_spec (x : 𝔪 Ω hv hπ) (hx : x.coe ∈ L) : IsVal κ (P S x hx) θ (T S x hx) :=
  (exists_val (κ := κ) (one_le_P S x hx) S.compl.complete θ).choose_spec

theorem const_map_act (a : 𝒪 v) : PowerSeries.constantCoeff (PowerSeries.map κ₀
    (act (lift_integers hv hπ) (example_binomial (π := π) hv.one_lt_resCard) a)) = 0 :=
  const_map (act_linear (lift_integers hv hπ) _ a).1 κ₀

/-- `Φ(θ(λ)) = θ([u]([u⁻¹](λ))) = θ(λ)`, where `y = [u⁻¹](λ)`. -/
theorem T_fix {x y : 𝔪 Ω hv hπ} (hx : x.coe ∈ L) (hy : y.coe ∈ L) (hxy : u • y = x)
    (hτ : τ (algebraMap L E ⟨x.coe, hx⟩) = algebraMap L E ⟨y.coe, hy⟩) :
    Φ (T S x hx) = T S x hx := by
  subst hxy
  have h1 := (T_spec S (u • y) hx).map (intEnd Φ S.Φ_val) (fun a => S.Φ_val a) g
    (fun a => Subtype.ext (S.Φ_κ a)) (one_le_P S _ hx)
  have h2 : intEnd Φ S.Φ_val (P S (u • y) hx) = P S y hy := Subtype.ext
    ((S.Φ_i _).trans (congrArg i hτ))
  rw [h2, S.θ_unit] at h1
  have h3 := (isVal_act S u y hy).subst (one_le_P S y hy) (const_map_act S u) (T_spec S (u • y) hx)
  exact congrArg Subtype.val (h1.unique (one_le_P S y hy) h3)

/-- `θ` has an inverse series, so it is injective. -/
theorem T_inj {x y : 𝔪 Ω hv hπ} (hx : x.coe ∈ L) (hy : y.coe ∈ L) (h : T S x hx = T S y hy) :
    x = y := by
  have key {x : 𝔪 Ω hv hπ} (hx : x.coe ∈ L) : IsVal κ (T S x hx) ρ (P S x hx) := by
    have h1 := (T_spec S x hx).pos (one_le_P S x hx) S.θ_zero
    obtain ⟨z, hz⟩ := exists_val (κ := κ) h1 S.compl.complete ρ
    have h2 := (T_spec S x hx).subst (one_le_P S x hx) S.θ_zero hz
    rw [S.θρ, ← Polynomial.coe_X] at h2
    have h3 := h2.unique (one_le_P S x hx) (isVal_coe Polynomial.X (one_le_P S x hx))
    rw [Polynomial.eval₂_X] at h3
    rwa [h3] at hz
  have h1 := key hx
  rw [h] at h1
  have h2 := congrArg Subtype.val (h1.unique
    ((T_spec S y hy).pos (one_le_P S y hy) S.θ_zero) (key hy))
  have h3 : (⟨x.coe, hx⟩ : L) = ⟨y.coe, hy⟩ := (algebraMap L E).injective (i.injective h2)
  exact Pts.ext (congrArg (Subtype.val : L → Ω) h3)

theorem T_zero (h0 : (0 : 𝔪 Ω hv hπ).coe ∈ L) : T S 0 h0 = 0 := by
  have h1 : P S 0 h0 = 0 := Subtype.ext (by
    change i (algebraMap L E ⟨0, h0⟩) = 0
    rw [show (⟨0, h0⟩ : L) = 0 from rfl, map_zero, map_zero])
  refine (T_spec S 0 h0).unique (one_le_P S 0 h0) (isVal_of (one_le_P S 0 h0) fun n => ?_)
  refine ⟨_, trunc_dvd (one_le_P S 0 h0) θ n, ?_⟩
  rw [h1, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
    ← Polynomial.coeff_zero_eq_eval_zero, PowerSeries.coeff_trunc]
  have : PowerSeries.coeff 0 θ = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, S.θ_zero]
  simp [this]

/-- `f'(θ(λ)) = θ([π'](λ))`, and the same for the iterates. -/
theorem eval_fp (x : 𝔪 Ω hv hπ) (hx : x.coe ∈ L) :
    (fp π' (resCard v)).eval₂ (κ.comp κ₀) (T S x hx) = T S (π' • x) (smul_mem L π' hx) := by
  have h1 := (T_spec S x hx).subst (one_le_P S x hx) S.θ_zero
    (isVal_coe ((fp π' (resCard v)).map κ₀)
      ((T_spec S x hx).pos (one_le_P S x hx) S.θ_zero))
  have h2 : (((fp π' (resCard v)).map κ₀ : Polynomial A) : PowerSeries A) =
      PowerSeries.C (κ₀ π') * PowerSeries.X + PowerSeries.X ^ resCard v := by
    simp [fp]
  rw [h2, S.θ_pi, Polynomial.eval₂_map] at h1
  exact h1.unique (one_le_P S x hx) ((isVal_act S π' x hx).subst (one_le_P S x hx)
    (const_map_act S π') (T_spec S _ (smul_mem L π' hx)))

theorem eval_fn (n : ℕ) (x : 𝔪 Ω hv hπ) (hx : x.coe ∈ L) :
    (fn π' (resCard v) n).eval₂ (κ.comp κ₀) (T S x hx) =
      T S (π' ^ n • x) (smul_mem L _ hx) := by
  induction n with
  | zero => simp [fn]
  | succ n ih =>
    rw [fn, Polynomial.eval₂_comp, ih, eval_fp]
    simp only [pow_succ', mul_smul]

/-- `θ(λ)` is a root of `f'_m`. -/
theorem eval_fn_zero (hπ' : π' = u * π) {n : ℕ} {x : 𝔪 Ω hv hπ} (hx : x.coe ∈ L)
    (hn : x ∈ Λ Ω hv hπ n) : (fn π' (resCard v) n).eval₂ (κ.comp κ₀) (T S x hx) = 0 := by
  have h : π' ^ n • x = 0 := by rw [hπ', mul_pow, mul_smul, mem_Λ.1 hn, smul_zero]
  rw [eval_fn]
  simp only [h]
  exact T_zero S _

/-! ### Step 2: the fixed field -/

/-- The elements `θ(λ)` that `Φ` fixes are in the image of the fixed field `Σ` of `τ`: the field `F`
that `Σ` and `θ(λ)` generate is totally ramified, and its ramification index is that of `Σ`. -/
theorem mem_fixed (hE : Full E v) (hτ : IsFrob v τ 1) [FiniteDimensional K (fixedOf τ)]
    (hdeg : finrank K (fixedOf τ) = ramIdx L hv) (hram : ramIdx (fixedOf τ) hv = ramIdx L hv)
    {t : M} (hfix : Φ t = t) {p : Polynomial (𝒪 v)} (hp : p.Monic)
    (ht : p.eval₂ (i.comp ((algebraMap K E).comp (𝒪 v).subtype)) t = 0) :
    ∃ s ∈ fixedOf τ, i s = t := by
  let _ : Algebra K M := (i.comp (algebraMap K E)).toAlgebra
  let ι : E →ₐ[K] M := { i with commutes' := fun _ => rfl }
  have ht' : IsIntegral K t := ⟨p.map (𝒪 v).subtype, hp.map _, by
    rw [Polynomial.eval₂_map]; exact ht⟩
  let B : IntermediateField K M := (fixedOf τ).map ι
  have hB : FiniteDimensional K B :=
    ((fixedOf τ).equivMap ι).toLinearEquiv.finiteDimensional
  have hKt : FiniteDimensional K K⟮t⟯ := adjoin.finiteDimensional ht'
  let F : IntermediateField K M := B ⊔ K⟮t⟯
  have hF : FiniteDimensional K F := finiteDimensional_sup _ _
  -- `Φ` is the identity on `F`
  let Φ' : M →ₐ[K] M := { Φ with commutes' := fun c => (S.Φ_i _).trans (congrArg i (τ.commutes c)) }
  have hfixF : ∀ x ∈ F, Φ x = x := by
    have : F ≤ (AlgHom.equalizer Φ' (AlgHom.id K M)).toIntermediateField fun x hx => by
        change Φ' x⁻¹ = x⁻¹
        rw [map_inv₀]; exact congrArg _ hx := by
      refine sup_le ?_ (adjoin_le_iff.2 ?_)
      · rintro _ ⟨x, hx, rfl⟩
        exact (S.Φ_i x).trans (congrArg i (mem_fixedOf.1 hx))
      · rintro _ rfl; exact hfix
    exact fun x hx => this hx
  -- the valuation of `F` is the restriction of that of `M`
  have hval : w'.comap F.val.toRingHom = extVal F hv := by
    refine extVal_unique hv ?_ fun c hc => ?_
    · obtain ⟨ϖ, hϖ⟩ := (isLocalField_ext (L := fixedOf τ) hv).exists_unif
      refine ⟨⟨i ϖ, le_sup_left (a := B) (b := K⟮t⟯) ⟨ϖ, ϖ.2, rfl⟩⟩, ?_⟩
      change w' (i ϖ) = _
      rw [S.compl.val]
      apply scale_injective (ramIdx_pos (L := L) hv)
      rw [← S.val, closureVal_coe hv, hram]; exact congrArg _ hϖ
    · change 0 ≤ w' (i (algebraMap K E c))
      rw [IsScalarTower.algebraMap_apply K L E, val_L S, val_algebraMap]
      exact nsmul_nonneg hc _
  -- the ramification index is `e`
  have hramF : ramIdx F hv = ramIdx L hv := by
    obtain ⟨ϖ, hϖ⟩ := hv.exists_unif
    have h1 := val_algebraMap (L := F) hv ϖ
    have h2 := val_algebraMap (L := L) hv ϖ
    rw [← val_L S, ← IsScalarTower.algebraMap_apply K L E] at h2
    rw [← hval] at h1
    have h3 := h1.symm.trans h2
    rw [hϖ, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul] at h3
    simpa using WithTop.coe_injective h3
  -- the residue degree is `1`
  have hresF : resDeg F hv = 1 := by
    have hj := resDeg_pos (L := F) hv
    have h1 : fixSet M v (resDeg F hv) = i '' fixSet E v (resDeg F hv) := by
      refine (Set.eq_of_subset_of_ncard_le ?_ ?_ ?_).symm
      · rintro _ ⟨x, hx, rfl⟩
        rw [mem_fixSet, ← map_pow, mem_fixSet.1 hx]
      · rw [Set.ncard_image_of_injective _ i.injective, hE _ hj]
        exact ncard_fixSet_le hv hj
      · rw [← rootSet_eq hv hj]; exact Polynomial.rootSet_finite _ _
    have h2 : fixSet F v (resDeg F hv) ⊆ fixSet F v 1 := fun x hx => by
      have h3 : (x : M) ∈ fixSet M v (resDeg F hv) := congrArg Subtype.val hx
      rw [h1] at h3
      obtain ⟨z, hz, hzx⟩ := h3
      have h4 := hfixF x x.2
      rw [← hzx, S.Φ_i, hτ _ hj z hz, map_pow, hzx] at h4
      exact Subtype.ext h4
    obtain ⟨h3, -⟩ := LocalFields.UnramifiedPart.unramExt_spec (L := F) hv dvd_rfl
    obtain ⟨h4, -⟩ := LocalFields.UnramifiedPart.unramExt_spec (L := F) hv (one_dvd _)
    have h5 := finrank_le_of_le_right (adjoin.mono K _ _ h2 :
      unramExt F v (resDeg F hv) ≤ unramExt F v 1)
    change finrank K (unramExt F v (resDeg F hv)) ≤ finrank K (unramExt F v 1) at h5
    rw [h3, h4] at h5
    omega
  have h1 : B = F := eq_of_le_of_finrank_eq le_sup_left (by
    rw [finrank_eq F hv, hresF, hramF, mul_one, ← hdeg]
    exact ((fixedOf τ).equivMap ι).toLinearEquiv.finrank_eq.symm)
  have h2 : t ∈ B := h1 ▸ (le_sup_right : K⟮t⟯ ≤ F) (mem_adjoin_simple_self K t)
  obtain ⟨s, hs, hst⟩ := h2
  exact ⟨s, hs, hst⟩

end StepOne

/-! ### Step 3: the action of a uniformiser -/

section Action

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {hv : IsLocalField v}
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
  {π : 𝒪 v} {hπ : IsUnif v (π : K)}

/-- `λ ∈ Λ_n` is in `K_{π,n}`. -/
theorem mem_KΛ {n : ℕ} {x : 𝔪 Ω hv hπ} (hx : x ∈ Λ Ω hv hπ n) : x.coe ∈ KΛ Ω hv hπ n :=
  subset_adjoin K _ ⟨x, hx, rfl⟩

/-- **Steps 1 to 3 for one automorphism.** If `σ(λ) = [u⁻¹](λ)` on `Λ_m`, then the fixed field of
its Frobenius lift of degree `1` is `K_{π',m}` with `π' = uπ`, and `π'` is the norm of one of its
uniformisers. -/
theorem isRec_lubinTate (k : ℕ) [FiniteDimensional K (KΛ Ω hv hπ (k + 1))]
    [IsGalois K (KΛ Ω hv hπ (k + 1))] {π' u u' : 𝒪 v} (hu : u * u' = 1) (hπ' : π' = u * π)
    {σ : KΛ Ω hv hπ (k + 1) ≃ₐ[K] KΛ Ω hv hπ (k + 1)}
    (hσ : ∀ (x : 𝔪 Ω hv hπ) (hx : x ∈ Λ Ω hv hπ (k + 1)),
      (σ ⟨x.coe, mem_KΛ hx⟩ : Ω) = (u' • x).coe) :
    IsRec hv (Lur v (KΛ Ω hv hπ (k + 1))) σ (π' : K) := by
  have hu1 : IsUnit u := IsUnit.of_mul_eq_one _ hu
  have hunif : IsUnif v (π' : K) := by
    rw [IsUnif, hπ', Subring.coe_mul, AddValuation.map_mul, (isUnit_iff v).1 hu1, hπ, zero_add]
  obtain ⟨l, hl1, hl2⟩ := exists_point Ω hv hπ k
  obtain ⟨_, hdeg, htot, -⟩ := field_props hl1 hl2
  have hram : ramIdx (KΛ Ω hv hπ (k + 1)) hv = resCard v ^ k * (resCard v - 1) := by
    rw [LocalFields.Totally.ramIdx_eq hv htot, hdeg]
  have hE := isUr_Lur hv (KΛ Ω hv hπ (k + 1))
  obtain ⟨τ, hτ, hτσ⟩ := hE.exists_lift_deg hv σ (j := 1) (fun x hx => by
    rw [show resDeg (KΛ Ω hv hπ (k + 1)) hv = 1 from htot] at hx
    obtain ⟨a, rfl⟩ := fixSet_one hE hv hx
    rw [σ.commutes]; exact hx.symm)
  obtain ⟨hfinS, hd, -, hr, -⟩ := fixed_field hE hv hτ one_pos
  rw [one_mul] at hd
  obtain ⟨A, M, _, _, w, w', i, Φ, κ, κ₀, g, θ, ρ, S⟩ := exists_setup hE hτ hπ hu1 hπ'
  -- the elements `θ(λ)` are in the fixed field
  have key (x : Λ Ω hv hπ (k + 1)) : ∃ s ∈ fixedOf τ, i s = T S x.1 (mem_KΛ x.2) := by
    have hy : u' • x.1 ∈ Λ Ω hv hπ (k + 1) := Submodule.smul_mem _ _ x.2
    refine mem_fixed S hE.full hτ hd hr (T_fix S (mem_KΛ x.2) (mem_KΛ hy)
      (by rw [← mul_smul, hu, one_smul]) ?_) (monic_fn (π := π') (two_le hv) (k + 1)).1 ?_
    · rw [← restrict_apply, hτσ]
      exact congrArg _ (Subtype.ext (hσ x.1 x.2))
    · have h1 := congrArg (𝒪 w').subtype (eval_fn_zero S hπ' (mem_KΛ x.2) x.2)
      rw [Polynomial.hom_eval₂, map_zero] at h1
      rw [← h1]
      exact congrArg (fun f => Polynomial.eval₂ f _ _) (RingHom.ext fun c => (S.κ_base c).symm)
  choose s hsf hs using key
  -- they are the roots of `f'_m`
  have hroot (x : Λ Ω hv hπ (k + 1)) :
      Polynomial.aeval (s x : Ω) (fn π' (resCard v) (k + 1)) = 0 := by
    have h1 := congrArg (𝒪 w').subtype (eval_fn_zero S hπ' (mem_KΛ x.2) x.2)
    rw [Polynomial.hom_eval₂, map_zero] at h1
    have h2 : i ((fn π' (resCard v) (k + 1)).eval₂ ((algebraMap K _).comp (𝒪 v).subtype) (s x)) =
        i 0 := by
      rw [Polynomial.hom_eval₂, hs, map_zero, ← h1]
      exact congrArg (fun f => Polynomial.eval₂ f _ _) (RingHom.ext fun c => (S.κ_base c).symm)
    have h3 := congrArg (Lur v (KΛ Ω hv hπ (k + 1))).val.toRingHom (i.injective h2)
    rw [Polynomial.hom_eval₂, map_zero] at h3
    exact h3
  have hinj : Function.Injective fun x => (s x : Ω) := fun x y h => by
    have h1 : s x = s y := Subtype.ext h
    have h2 := hs x
    rw [h1, hs y] at h2
    exact Subtype.ext (T_inj S _ _ (Subtype.ext h2).symm)
  have hfinΛ : Finite (Λ Ω hv hunif (k + 1)) := Nat.finite_of_card_ne_zero (by
    rw [card_Λ]; exact (pow_pos hv.resCard_pos _).ne')
  have himg : Set.range (fun x => (s x : Ω)) =
      Pts.coe '' (Λ Ω hv hunif (k + 1) : Set (𝔪 Ω hv hunif)) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ ⟨x, rfl⟩
      exact ⟨⟨_, pos_of_fn Ω hunif (k + 1) (hroot x)⟩, mem_Λ_iff.2 (hroot x), rfl⟩
    · rw [Set.ncard_image_of_injective _ (fun _ _ h => Pts.ext h), ← Nat.card_coe_set_eq,
        ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, card_Λ]
      exact (card_Λ (hπ := hunif) (k + 1)).le
  -- `Σ = K_{π',m}`
  obtain ⟨l', hl1', hl2'⟩ := exists_point Ω hv hunif k
  obtain ⟨hfin', hdeg', -, hl', hlu, hln⟩ := field_props hl1' hl2'
  let ε := (fixedOf τ).equivMap (Lur v (KΛ Ω hv hπ (k + 1))).val
  have hfinS' : FiniteDimensional K ((fixedOf τ).map (Lur v (KΛ Ω hv hπ (k + 1))).val) :=
    ε.toLinearEquiv.finiteDimensional
  have hS : KΛ Ω hv hunif (k + 1) = (fixedOf τ).map (Lur v (KΛ Ω hv hπ (k + 1))).val := by
    refine eq_of_le_of_finrank_eq ?_ ?_
    · rw [KΛ, ← himg, adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      exact ⟨s x, hsf x, rfl⟩
    · rw [hdeg', ← hram, ← hd]; exact ε.toLinearEquiv.finrank_eq
  let ε' : KΛ Ω hv hunif (k + 1) ≃ₐ[K] fixedOf τ := (equivOfEq hS).trans ε.symm
  refine ⟨τ, 1, one_pos, hτ, hτσ, hfinS, ε' (-⟨l'.coe, hl'⟩), ?_, ?_⟩
  · rw [IsUnif, extVal_algEquiv hv ε', AddValuation.map_neg]; exact hlu
  · rw [Algebra.norm_eq_of_algEquiv ε', hln]

variable (Ω hv hπ) in
/-- `K_{π,m} / K` is finite and abelian. -/
theorem abFin (k : ℕ) : AbFin (KΛ Ω hv hπ (k + 1)) := by
  obtain ⟨l, h1, h2⟩ := exists_point Ω hv hπ k
  obtain ⟨hfin, -⟩ := field_props h1 h2
  obtain ⟨Θ, -⟩ := exists_galEquiv (Ω := Ω) (hv := hv) (hπ := hπ) k
  exact ⟨hfin, isGalois (k + 1), fun a b => Θ.injective (by
    rw [map_mul, map_mul]; exact mul_comm (Θ a) (Θ b))⟩

/-- A unit of `𝒪` as an element of `K^×`. -/
def toK (u : (𝒪 v)ˣ) : Kˣ := Units.map (𝒪 v).subtype.toMonoidHom u

variable (Ω) in
/-- **Step 3.** `(π^n u, K_{π,m}/K)` is the automorphism that belongs to the class of `u⁻¹`. -/
theorem exists_symb (k : ℕ) (ϖ : Kˣ) (hϖ : (ϖ : K) = π) :
    ∃ Θ : (KΛ Ω hv hπ (k + 1) ≃ₐ[K] KΛ Ω hv hπ (k + 1)) ≃* (𝒪 v ⧸ 𝔭 v ^ (k + 1))ˣ,
      ∀ (n : ℤ) (u : (𝒪 v)ˣ), Θ (symb hv _ (abFin hv Ω hπ k) (ϖ ^ n * toK u)) =
          Units.map (Ideal.Quotient.mk (𝔭 v ^ (k + 1))).toMonoidHom u⁻¹ ∧
        ∀ (x : 𝔪 Ω hv hπ) (hx : x ∈ Λ Ω hv hπ (k + 1)),
          (symb hv _ (abFin hv Ω hπ k) (ϖ ^ n * toK u) ⟨x.coe, mem_KΛ hx⟩ : Ω) =
            (((u⁻¹ : (𝒪 v)ˣ) : 𝒪 v) • x).coe := by
  have hA := abFin hv Ω hπ k
  have := hA.fin
  have := hA.gal
  obtain ⟨Θ, hΘ⟩ := exists_galEquiv (Ω := Ω) (hv := hv) (hπ := hπ) k
  let c : (𝒪 v)ˣ →* (𝒪 v ⧸ 𝔭 v ^ (k + 1))ˣ := Units.map (Ideal.Quotient.mk _).toMonoidHom
  -- `(uπ, E/K) = σ_u`
  have h1 (u : (𝒪 v)ˣ) : symb hv _ hA (toK u * ϖ) = Θ.symm (c u⁻¹) := by
    refine (artin_eq_iff _ hv hA.comm).2 (recHom_eq _ ?_)
    have h2 : ((toK u * ϖ : Kˣ) : K) = ((u * π : 𝒪 v) : K) := by
      rw [Units.val_mul, hϖ]; rfl
    rw [h2]
    exact isRec_lubinTate k (u' := ((u⁻¹ : (𝒪 v)ˣ) : 𝒪 v)) (Units.mul_inv u) rfl
      fun x hx => hΘ _ _ (by rw [MulEquiv.apply_symm_apply]; rfl) x hx
  -- `(π, E/K) = 1`
  have h2 : symb hv _ hA ϖ = 1 := by
    have h3 := h1 1
    rwa [inv_one, map_one, map_one, show toK (1 : (𝒪 v)ˣ) = 1 from map_one _, one_mul] at h3
  have h3 (n : ℤ) (u : (𝒪 v)ˣ) : symb hv _ hA (ϖ ^ n * toK u) = Θ.symm (c u⁻¹) := by
    rw [← h1, map_mul, map_mul, map_zpow, h2, one_zpow, one_mul, mul_one]
  refine ⟨Θ, fun n u => ?_⟩
  rw [h3]
  exact ⟨MulEquiv.apply_symm_apply _ _,
    fun x hx => hΘ _ _ (by rw [MulEquiv.apply_symm_apply]; rfl) x hx⟩

/-! ### Step 4: the norms -/

variable (Ω) in
/-- `K_n / K` is finite and abelian. -/
theorem abFin_unramExt (hv : IsLocalField v) {n : ℕ} (hn : 0 < n) : AbFin (unramExt Ω v n) := by
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨-, -, -, hg, hc, hf, -⟩ := (LocalFields.Unramified.unramified hv Ω).1 n hn
  refine ⟨hf, hg, fun a b => ?_⟩
  let _ := IsCyclic.commGroup (α := unramExt Ω v n ≃ₐ[K] unramExt Ω v n)
  exact mul_comm a b

/-- `(x, LM/K) = 1` if and only if `(x, L/K) = 1` and `(x, M/K) = 1`. -/
theorem symb_sup_eq_one (hv : IsLocalField v) {L M : IntermediateField K Ω} (hL : AbFin L)
    (hM : AbFin M) (hLM : AbFin (L ⊔ M)) (x : Kˣ) :
    symb hv _ hLM x = 1 ↔ symb hv L hL x = 1 ∧ symb hv M hM x = 1 := by
  have h1 (y : L) := symb_restrict hv le_sup_left hL hLM x y
  have h2 (y : M) := symb_restrict hv le_sup_right hM hLM x y
  constructor
  · intro h
    rw [h] at h1 h2
    exact ⟨AlgEquiv.ext fun y => Subtype.ext (h1 y), AlgEquiv.ext fun y => Subtype.ext (h2 y)⟩
  · rintro ⟨h3, h4⟩
    rw [h3] at h1
    rw [h4] at h2
    let N : IntermediateField K Ω :=
      (fixedField (Subgroup.zpowers (symb hv _ hLM x))).map (L ⊔ M).val
    have hfix (y : ↑(L ⊔ M)) (hy : symb hv _ hLM x y = y) : (y : Ω) ∈ N := by
      refine ⟨y, ?_, rfl⟩
      rintro ⟨g, hg⟩
      exact (Subgroup.zpowers_le.2 (show symb hv _ hLM x ∈
        MulAction.stabilizer (↑(L ⊔ M) ≃ₐ[K] ↑(L ⊔ M)) y from hy)) hg
    have hle : L ⊔ M ≤ N := sup_le
      (fun y hy => hfix ⟨y, le_sup_left (a := L) hy⟩ (Subtype.ext (h1 ⟨y, hy⟩).symm))
      (fun y hy => hfix ⟨y, le_sup_right (a := L) hy⟩ (Subtype.ext (h2 ⟨y, hy⟩).symm))
    refine AlgEquiv.ext fun y => ?_
    obtain ⟨z, hz, hzy⟩ := hle y.2
    obtain rfl : z = y := Subtype.ext hzy
    exact hz ⟨_, Subgroup.mem_zpowers _⟩

/-- Every `x ∈ K^×` is `π^n u` with a unit `u`. -/
theorem exists_unit_part (hπ : IsUnif v (π : K)) {ϖ : Kˣ} (hϖ : (ϖ : K) = π) (x : Kˣ) :
    ∃ u : (𝒪 v)ˣ, x = ϖ ^ ord v (x : K) * toK u := by
  let y : Kˣ := (ϖ ^ ord v (x : K))⁻¹ * x
  have hy : v (y : K) = 0 := by
    have h1 : ord v (y : K) = 0 := by
      change ord v (((ϖ ^ ord v (x : K))⁻¹ * x : Kˣ) : K) = 0
      rw [Units.val_mul, ord_mul v (Units.ne_zero _) (Units.ne_zero _), Units.val_inv_eq_inv_val,
        ord_inv v (Units.ne_zero _), Units.val_zpow_eq_zpow_val, ord_zpow v (Units.ne_zero _), hϖ,
        hπ.ord_eq_one]
      ring
    rw [← coe_ord v y.ne_zero, h1]; rfl
  have hu : IsUnit (⟨y, hy.ge⟩ : 𝒪 v) := (isUnit_iff v).2 hy
  refine ⟨hu.unit, ?_⟩
  have : toK hu.unit = y := Units.ext rfl
  rw [this, mul_inv_cancel_left]

theorem ord_mul_toK (hπ : IsUnif v (π : K)) {ϖ : Kˣ} (hϖ : (ϖ : K) = π) (n : ℤ) (u : (𝒪 v)ˣ) :
    ord v ((ϖ ^ n * toK u : Kˣ) : K) = n := by
  have h1 : ord v (toK u : K) = 0 := ord_eq v ((isUnit_iff v).1 u.isUnit)
  rw [Units.val_mul, ord_mul v (Units.ne_zero _) (Units.ne_zero _), h1, Units.val_zpow_eq_zpow_val,
    ord_zpow v (Units.ne_zero _), hϖ, hπ.ord_eq_one]
  ring

/-- `(π^n u, K_{π,m}/K) = 1` if and only if `u ∈ U_m`. -/
theorem symb_eq_one_iff (k : ℕ) {ϖ : Kˣ} (hϖ : (ϖ : K) = π) (n : ℤ) (u : (𝒪 v)ˣ) :
    symb hv _ (abFin hv Ω hπ k) (ϖ ^ n * toK u) = 1 ↔ (u : 𝒪 v) - 1 ∈ 𝔭 v ^ (k + 1) := by
  obtain ⟨Θ, hΘ⟩ := exists_symb (hv := hv) Ω (hπ := hπ) k ϖ hϖ
  rw [← map_eq_one_iff Θ Θ.injective, (hΘ n u).1, map_inv, inv_eq_one, Units.ext_iff,
    ← Ideal.Quotient.eq]
  rfl

/-- **`nt.lcf.lubin-tate-norms.proof`.** Let `π` be a uniformiser of the local field `K` and `m ≥ 1`,
let `K_{π,m} = K(Λ_m)`, and let `K_n` be the unramified extension of degree `n`.
(a) `(π^k u, K_{π,m}/K)` acts on `Λ_m` by `[u⁻¹]`. (b) The norms from `K_{π,m}` are the elements
`π^k u` with `u ∈ U_m = 1 + 𝔭^m`. (c) The norms from `K_{π,m} K_n` are the elements `π^{nk} u` with
`u ∈ U_m`. -/
theorem lubinTateNorms (hv : IsLocalField v) (hπ : IsUnif v (π : K)) {ϖ : Kˣ} (hϖ : (ϖ : K) = π)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ hA : AbFin (KΛ Ω hv hπ m),
      -- (a)
      (∀ (k : ℤ) (u : (𝒪 v)ˣ) (x : 𝔪 Ω hv hπ) (hx : x ∈ Λ Ω hv hπ m),
        (symb hv _ hA (ϖ ^ k * toK u) ⟨x.coe, mem_KΛ hx⟩ : Ω) =
          (((u⁻¹ : (𝒪 v)ˣ) : 𝒪 v) • x).coe) ∧
      -- (b)
      (∀ x : Kˣ, x ∈ (normHom K (KΛ Ω hv hπ m)).range ↔
        ∃ (k : ℤ) (u : (𝒪 v)ˣ), (u : 𝒪 v) - 1 ∈ 𝔭 v ^ m ∧ x = ϖ ^ k * toK u) ∧
      -- (c)
      ∀ n : ℕ, 0 < n → AbFin (KΛ Ω hv hπ m ⊔ unramExt Ω v n) ∧
        ∀ x : Kˣ, x ∈ (normHom K ↑(KΛ Ω hv hπ m ⊔ unramExt Ω v n)).range ↔
          ∃ (k : ℤ) (u : (𝒪 v)ˣ), (u : 𝒪 v) - 1 ∈ 𝔭 v ^ m ∧ x = ϖ ^ (n * k) * toK u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hm)
  have hA := abFin hv Ω hπ k
  have hker {L : IntermediateField K Ω} (hL : AbFin L) (x : Kˣ) :
      x ∈ (normHom K L).range ↔ symb hv L hL x = 1 := by
    rw [← ((reciprocity (Ω := Ω) hv).1 L hL).2.2.2]; exact Iff.rfl
  refine ⟨hA, fun n u x hx => ?_, fun x => ?_, fun n hn => ?_⟩
  · obtain ⟨Θ, hΘ⟩ := exists_symb (hv := hv) Ω (hπ := hπ) k ϖ hϖ
    exact (hΘ n u).2 x hx
  · rw [hker hA]
    constructor
    · intro h
      obtain ⟨u, hu⟩ := exists_unit_part hπ hϖ x
      rw [hu] at h
      exact ⟨_, u, (symb_eq_one_iff k hϖ _ u).1 h, hu⟩
    · rintro ⟨n, u, hu, rfl⟩
      exact (symb_eq_one_iff k hϖ n u).2 hu
  · have hU := abFin_unramExt Ω hv hn
    have hAU := hA.sup hU
    have := hU.fin
    refine ⟨hAU, fun x => ?_⟩
    rw [hker hAU, symb_sup_eq_one hv hA hU, ← hker hU,
      mem_range_normHom hv (isUnramified_unramExt hv hn), finrank_unramExt hv hn]
    constructor
    · rintro ⟨h1, l, hl⟩
      obtain ⟨u, hu⟩ := exists_unit_part hπ hϖ x
      rw [hu] at h1
      exact ⟨l, u, (symb_eq_one_iff k hϖ _ u).1 h1, by rw [← hl]; exact hu⟩
    · rintro ⟨l, u, hu, rfl⟩
      exact ⟨(symb_eq_one_iff k hϖ _ u).2 hu, by rw [ord_mul_toK hπ hϖ]; exact dvd_mul_right _ _⟩

end Action

end Arche.Lessons.LocalClassFields.LubinTateNorms
