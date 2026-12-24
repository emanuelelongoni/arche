import Arche.Lessons.MissingAlgebra.Modules.PolynomialLift
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Projective modules over `R[t]` for a principal ideal domain `R`

Seshadri's theorem. A free submodule that contains a multiple `sP` of the module is enlarged until
`s` is a unit.
-/

open Module Polynomial Matrix

namespace Arche.Lessons.MissingAlgebra.Modules.PolynomialRings

open PolynomialLift

universe u

section
variable {A : Type u} [CommRing A] {P : Type u} [AddCommGroup P] [Module A P] {r : ℕ}

/-- The combination `∑ c_i f_i`. -/
abbrev Φ (f : Fin r → P) : (Fin r → A) →ₗ[A] P := Fintype.linearCombination A f

lemma Φ_apply (f : Fin r → P) (c : Fin r → A) : Φ f c = ∑ i, c i • f i :=
  Fintype.linearCombination_apply A f c

/-- The new basis `∑_j G_ij f_j`. -/
lemma change (f : Fin r → P) (G : Matrix (Fin r) (Fin r) A) (c : Fin r → A) :
    Φ (fun i => Φ f (G i)) c = Φ f (c ᵥ* G) := by
  rw [Φ_apply]
  simp only [Φ_apply, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
  exact Finset.sum_comm

end

section
variable {R : Type u} [CommRing R] [IsDomain R] {P : Type u} [AddCommGroup P] [Module R[X] P]

/-- `F ⊆ P` is free with a finite basis `f` and contains `sP`. -/
def Good (P : Type u) [AddCommGroup P] [Module R[X] P] (s : R) : Prop :=
  s ≠ 0 ∧ ∃ (r : ℕ) (f : Fin r → P), Function.Injective (Φ (A := R[X]) f) ∧
    ∀ x : P, C s • x ∈ LinearMap.range (Φ (A := R[X]) f)

/-! ### Step 1 -/

/-- Common denominators in `K[t]`. -/
lemma clear (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] (c : K[X]) :
    ∃ b : R, b ≠ 0 ∧ ∃ d : R[X], d.map (algebraMap R K) = C (algebraMap R K b) * c := by
  obtain ⟨b, hM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) c
  refine ⟨b, nonZeroDivisors.ne_zero hM, 
    IsLocalization.integerNormalization (nonZeroDivisors R) c, ?_⟩
  rw [hb]
  ext i
  rw [coeff_C_mul, ← Algebra.smul_def]
  rfl

/-- Step 1. There are `s ≠ 0` and a free submodule `F` with `sP ⊆ F ⊆ P`. The module `P_K` of
fractions is the span of `P` in `K[t]^n`, where `P ⊆ R[t]^n`. -/
lemma start [Module.Finite R[X] P] [Module.Projective R[X] P] : ∃ s : R, Good P s := by
  classical
  let K := FractionRing R
  have inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  obtain ⟨n, -, g, -, hg, -⟩ := Module.Finite.exists_comp_eq_id_of_projective R[X] P
  let τ : R[X] →+* K[X] := mapRingHom (algebraMap R K)
  have τC (a : R) : τ (C a) = C (algebraMap R K a) := map_C _
  have hτ : Function.Injective τ := Polynomial.map_injective _ inj
  let ι : P →ₛₗ[τ] (Fin n → K[X]) :=
    { toFun := fun x j => τ (g x j)
      map_add' := fun x y => by ext1 j; simp
      map_smul' := fun a x => by ext1 j; simp }
  have hι : Function.Injective ι := fun x y h =>
    hg (funext fun j => hτ (congrFun h j))
  have nz {a : R} (ha : a ≠ 0) : (C (algebraMap R K a) : K[X]) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact (map_ne_zero_iff _ inj).mpr ha
  -- The elements of which a multiple lies in `F`.
  let D (F : Submodule R[X] P) : Submodule K[X] (Fin n → K[X]) :=
    { carrier := {z | ∃ a : R, a ≠ 0 ∧ ∃ y ∈ F, τ (C a) • z = ι y}
      zero_mem' := ⟨1, one_ne_zero, 0, F.zero_mem, by simp⟩
      add_mem' := by
        rintro z z' ⟨a, ha, y, hy, e⟩ ⟨a', ha', y', hy', e'⟩
        refine ⟨a * a', mul_ne_zero ha ha', C a' • y + C a • y',
          F.add_mem (F.smul_mem _ hy) (F.smul_mem _ hy'), ?_⟩
        rw [map_add, map_smulₛₗ, map_smulₛₗ, ← e, ← e', smul_add, smul_smul, smul_smul, C_mul,
          map_mul, mul_comm (τ (C a'))]
      smul_mem' := by
        rintro c z ⟨a, ha, y, hy, e⟩
        obtain ⟨b, hb, d, hd⟩ := clear (R := R) K c
        refine ⟨b * a, mul_ne_zero hb ha, d • y, F.smul_mem _ hy, ?_⟩
        have hd : τ d = τ (C b) * c := by rw [τC]; exact hd
        rw [map_smulₛₗ, ← e, hd, C_mul, map_mul, smul_smul, smul_smul]
        congr 1
        ring }
  -- `P_K` has a basis, whose multiples `f_i` lie in `P`.
  let N : Submodule K[X] (Fin n → K[X]) := Submodule.span K[X] (Set.range ι)
  obtain ⟨r, ⟨v⟩⟩ := ModulesPid.TorsionFree.finiteBasis (R := K[X]) (M := N)
  have top : N ≤ D ⊤ := Submodule.span_le.mpr (by
    rintro _ ⟨x, rfl⟩
    exact ⟨1, one_ne_zero, x, trivial, by simp⟩)
  choose a ha f _ hf using fun i => top (v i).2
  let F := LinearMap.range (Φ (A := R[X]) f)
  have hfF (i) : f i ∈ F := ⟨Pi.single i 1, by simp [Φ]⟩
  have indep : Function.Injective (Φ (A := R[X]) f) := by
    refine (injective_iff_map_eq_zero _).mpr fun c hc => funext fun i => ?_
    have h : ∑ i, (τ (c i) * τ (C (a i))) • v i = 0 := by
      refine Subtype.ext ?_
      have h := congrArg ι hc
      rw [Φ_apply, map_sum, map_zero] at h
      rw [Submodule.coe_sum, Submodule.coe_zero, ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smulₛₗ, ← hf, smul_smul]; rfl
    have := Fintype.linearIndependent_iff.mp v.linearIndependent _ h i
    have := (mul_eq_zero.mp this).resolve_right (by rw [τC]; exact nz (ha i))
    exact hτ (this.trans (map_zero τ).symm)
  -- Each element of `P` has a multiple in `F`.
  have le : N ≤ D F := by
    intro z hz
    have e := congrArg Subtype.val (v.sum_repr ⟨z, hz⟩)
    rw [Submodule.coe_sum] at e
    rw [← show _ = z from e]
    exact Submodule.sum_mem _ fun i _ =>
      (D F).smul_mem _ ⟨a i, ha i, f i, hfF i, hf i⟩
  have each (x : P) : ∃ b : R, b ≠ 0 ∧ C b • x ∈ F := by
    obtain ⟨b, hb, y, hy, e⟩ := le (Submodule.subset_span ⟨x, rfl⟩)
    rw [← map_smulₛₗ] at e
    exact ⟨b, hb, hι e ▸ hy⟩
  -- A common denominator for finitely many generators.
  obtain ⟨S, hS⟩ := (inferInstance : Module.Finite R[X] P)
  choose b hb hbF using each
  refine ⟨∏ x ∈ S, b x, Finset.prod_ne_zero_iff.mpr fun x _ => hb x, r, f, indep, fun x => ?_⟩
  have : (⊤ : Submodule R[X] P) ≤ F.comap (LinearMap.lsmul R[X] P (C (∏ x ∈ S, b x))) := by
    rw [← hS, Submodule.span_le]
    intro x hx
    change C (∏ x ∈ S, b x) • x ∈ F
    rw [← Finset.prod_erase_mul _ _ hx, C_mul, mul_smul]
    exact F.smul_mem _ (hbF x)
  exact this trivial

/-! ### Steps 2 and 3 -/

omit [IsDomain R] in
/-- `P/pP` is torsion-free over `(R/p)[t]`, because `P` is a summand of `R[t]^n`. -/
lemma torsion [Module.Finite R[X] P] [Module.Projective R[X] P] {p : R} (hp : Prime p) {a : R[X]}
    (ha : ¬ C p ∣ a) {x y : P} (h : a • x = C p • y) : ∃ z : P, x = C p • z := by
  obtain ⟨n, π, g, -, -, e⟩ := Module.Finite.exists_comp_eq_id_of_projective R[X] P
  have (j : Fin n) : C p ∣ g x j := by
    refine ((Polynomial.prime_C_iff.mpr hp).dvd_or_dvd ⟨g y j, ?_⟩).resolve_left ha
    have := congrFun (congrArg g h) j
    simpa using this
  choose z hz using this
  refine ⟨π z, ?_⟩
  rw [← map_smul, ← show π (g x) = x from LinearMap.congr_fun e x]
  exact congrArg π (funext hz)

/-- Steps 2 and 3. If `s = ps'` belongs to a free submodule, then so does `s'`. -/
lemma enlarge [IsPrincipalIdealRing R] [Module.Finite R[X] P] [Module.Projective R[X] P] {p s : R}
    (hp : Prime p) (h : Good P (p * s)) : Good P s := by
  classical
  obtain ⟨h0, r, f, inj, sub⟩ := h
  have Cp : (C p : R[X]) ≠ 0 := C_ne_zero.mpr hp.ne_zero
  have : IsTorsionFree R[X] P := inferInstance
  have cancel {x y : P} (h : (C p : R[X]) • x = C p • y) : x = y := smul_right_injective P Cp h
  -- The field `k = R/pR` and the reduction `R[t] → k[t]`.
  have := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  let _ : Field (R ⧸ Ideal.span {p}) := Ideal.Quotient.field _
  let ρ : R[X] →+* (R ⧸ Ideal.span {p})[X] := mapRingHom (Ideal.Quotient.mk _)
  have hρ : Function.Surjective ρ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have ker {c : R[X]} (h : ρ c = 0) : C p ∣ c := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun q => q.coeff i) h
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    simpa [ρ] using this
  have ρp : ρ (C p) = 0 := by
    simp only [ρ, coe_mapRingHom, map_C, C_eq_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self p)
  -- The kernel `N` of `F/pF → P/pP`, as a submodule of `k[t]^r`.
  let N : Submodule (R ⧸ Ideal.span {p})[X] (Fin r → (R ⧸ Ideal.span {p})[X]) :=
    { carrier := {d | ∃ c : Fin r → R[X], (fun j => ρ (c j)) = d ∧ ∃ y : P, Φ f c = C p • y}
      zero_mem' := ⟨0, by ext1; simp, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨c, rfl, y, hy⟩ ⟨c', rfl, y', hy'⟩
        exact ⟨c + c', by ext1; simp, y + y', by rw [map_add, hy, hy', smul_add]⟩
      smul_mem' := by
        rintro q _ ⟨c, rfl, y, hy⟩
        obtain ⟨a, rfl⟩ := hρ q
        exact ⟨a • c, by ext1; simp, a • y, by rw [map_smul, hy, smul_comm]⟩ }
  have mem (c : Fin r → R[X]) : (fun j => ρ (c j)) ∈ N ↔ ∃ y : P, Φ f c = C p • y := by
    refine ⟨fun ⟨c', e, y, hy⟩ => ?_, fun h => ⟨c, rfl, h⟩⟩
    have (j : Fin r) : C p ∣ c j - c' j := ker (by rw [map_sub, sub_eq_zero]; exact (congrFun e j).symm)
    choose d hd using this
    refine ⟨y + Φ f d, ?_⟩
    rw [smul_add, ← hy, ← map_smul, ← map_add]
    exact congrArg _ (funext fun j => by simp [← hd])
  -- The image of `F/pF` in `P/pP` is torsion-free.
  have : IsTorsionFree (R ⧸ Ideal.span {p})[X] ((Fin r → (R ⧸ Ideal.span {p})[X]) ⧸ N) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun q z h => ?_
    obtain ⟨a, rfl⟩ := hρ q
    obtain ⟨d, rfl⟩ := N.mkQ_surjective z
    choose c hc using fun j => hρ (d j)
    obtain rfl : (fun j => ρ (c j)) = d := funext hc
    refine or_iff_not_imp_left.mpr fun ha => (Submodule.Quotient.mk_eq_zero N).mpr ((mem c).mpr ?_)
    have h : ρ a • (fun j => ρ (c j)) ∈ N := (Submodule.Quotient.mk_eq_zero N).mp h
    rw [show ρ a • (fun j => ρ (c j)) = fun j => ρ ((a • c) j) by ext1; simp, mem] at h
    obtain ⟨y, hy⟩ := h
    rw [map_smul] at hy
    refine torsion hp (fun ⟨b, hb⟩ => ha ?_) hy
    rw [hb, map_mul, ρp, zero_mul]
  -- Step 2: the basis `f'_i = ∑ G_ij f_j` of `F`.
  obtain ⟨G, J, hJ, ind⟩ := adapted ρ hρ N
  let f' : Fin r → P := fun i => Φ f (G.1 i)
  have old (c : Fin r → R[X]) : Φ f c = Φ f' (c ᵥ* G⁻¹.1) := by
    rw [change, Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.vecMul_one]
  have inj' : Function.Injective (Φ (A := R[X]) f') := by
    intro c c' h
    rw [change, change] at h
    have := congrArg (· ᵥ* G⁻¹.1) (inj h)
    simpa only [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.vecMul_one] using this
  -- Step 3: divide the first basis elements by `p`.
  choose y hy using fun i hi => (mem (G.1 i)).mp (hJ i hi)
  let g : Fin r → P := fun i => if hi : J i then y i hi else f' i
  let q : Fin r → R[X] := fun i => if J i then C p else 1
  let q' : Fin r → R[X] := fun i => if J i then 1 else C p
  have fg (i) : f' i = q i • g i := by
    by_cases hi : J i
    · simp only [g, q, dite_eq_left hi, ite_eq_left hi]; exact hy i hi
    · simp only [g, q, dite_eq_right hi, ite_eq_right hi, one_smul]
  have qq (i) : q' i * q i = C p := by by_cases hi : J i <;> simp [q, q', hi]
  have conv (c : Fin r → R[X]) : Φ f' c = Φ g (fun i => c i * q i) := by
    rw [Φ_apply, Φ_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [fg, smul_smul]
  refine ⟨right_ne_zero_of_mul h0, r, g, ?_, fun x => ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
    have h : Φ f' (fun i => c i * q' i) = 0 := by
      rw [conv, show (fun i => c i * q' i * q i) = C p • c from funext fun i => by
        rw [mul_assoc, qq, Pi.smul_apply, smul_eq_mul, mul_comm], map_smul, hc, smul_zero]
    have h := inj' (h.trans (map_zero _).symm)
    funext i
    have ne : q' i ≠ 0 := left_ne_zero_of_mul (qq i ▸ Cp)
    exact (mul_eq_zero.mp (congrFun h i)).resolve_right ne
  · obtain ⟨c, hc⟩ := sub x
    obtain ⟨a, ha⟩ : ∃ a, Φ f' a = C (p * s) • x := ⟨_, (old c).symm.trans hc⟩
    -- The coefficients outside `J` are divisible by `p`.
    have dvd (i : Fin r) (hi : ¬ J i) : C p ∣ a i := by
      refine ker (ind a ((mem _).mpr ⟨C s • x, ?_⟩) i hi)
      rw [← change, smul_smul, ← C_mul]
      exact ha
    have (i : Fin r) : ∃ e, a i * q i = C p * e := by
      by_cases hi : J i
      · exact ⟨a i, by simp only [q, ite_eq_left hi]; exact mul_comm _ _⟩
      · obtain ⟨e, he⟩ := dvd i hi
        exact ⟨e, by simp only [q, ite_eq_right hi, mul_one, he]⟩
    choose e he using this
    refine ⟨e, cancel ?_⟩
    rw [← map_smul, smul_smul, ← C_mul, ← ha, conv]
    exact congrArg _ (funext fun i => (he i).symm)

/-! ### Step 4 -/

/-- Step 4. If the number of prime factors of `s` is as small as possible, then `s` is a unit, and
`P = F`. -/
lemma free [IsPrincipalIdealRing R] [Module.Finite R[X] P] [Module.Projective R[X] P] :
    Module.Free R[X] P := by
  classical
  let ℓ (s : R) := Multiset.card (UniqueFactorizationMonoid.factors s)
  have ex : ∃ n, ∃ s : R, Good P s ∧ ℓ s = n := by
    obtain ⟨s, h⟩ := start (R := R) (P := P)
    exact ⟨_, s, h, rfl⟩
  obtain ⟨s, h, e⟩ := Nat.find_spec ex
  have unit : IsUnit s := by
    by_contra hs
    obtain ⟨p, ip, s', rfl⟩ := WfDvdMonoid.exists_irreducible_factor hs h.1
    have h' := enlarge ip.prime h
    have c := Multiset.card_eq_card_of_rel (UniqueFactorizationMonoid.factors_mul ip.ne_zero h'.1)
    rw [Multiset.card_add] at c
    have pos := Multiset.card_pos.mpr ((UniqueFactorizationMonoid.factors_pos ip.ne_zero).mpr
      ip.not_isUnit).ne'
    have := Nat.find_min' ex ⟨s', h', rfl⟩
    change ℓ (p * s') = ℓ p + ℓ s' at c
    change 0 < ℓ p at pos
    omega
  obtain ⟨-, r, f, inj, sub⟩ := h
  have onto : Function.Surjective (Φ (A := R[X]) f) := by
    intro x
    obtain ⟨u, rfl⟩ := unit
    have h := sub (C (↑u⁻¹ : R) • x)
    rwa [smul_smul, ← C_mul, u.mul_inv, C_1, one_smul] at h
  exact Module.Free.of_equiv (LinearEquiv.ofBijective _ ⟨inj, onto⟩)

end

/-- Projective modules over an isomorphic ring. -/
lemma transport {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (h : ∀ (P : Type u) [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P],
      Module.Free A P) (P : Type u) [AddCommGroup P] [Module B P] [Module.Finite B P]
    [Module.Projective B P] : Module.Free B P := by
  let _ : Module A P := Module.compHom P e.toRingHom
  let _ := RingHomInvPair.of_ringEquiv e
  have : RingHomInvPair (e.symm : B →+* A) (e : A →+* B) := RingHomInvPair.of_ringEquiv e.symm
  let E : P ≃ₛₗ[(e.symm : B →+* A)] P :=
    { AddEquiv.refl P with
      map_smul' := fun b x => by
        change b • x = e (e.symm b) • x
        rw [e.apply_symm_apply] }
  have : Module.Finite A P := Module.Finite.of_surjective E.toLinearMap E.surjective
  have : Module.Projective A P := Module.Projective.of_equiv E
  have := h P
  exact Module.Free.of_equiv E.symm

/-- ring.projective.polynomial-rings.proof, part (a) (Seshadri). Every finitely generated
projective module over `R[t]` is free, where `R` is a principal ideal domain. In particular this
holds for `ℤ[t]` and for `K[x, y]` over a field `K`. -/
theorem polynomialRings :
    (∀ (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (P : Type u)
      [AddCommGroup P] [Module R[X] P] [Module.Finite R[X] P] [Module.Projective R[X] P],
      Module.Free R[X] P) ∧
    (∀ (P : Type) [AddCommGroup P] [Module ℤ[X] P] [Module.Finite ℤ[X] P]
      [Module.Projective ℤ[X] P], Module.Free ℤ[X] P) ∧
    ∀ (K : Type u) [Field K] (P : Type u) [AddCommGroup P] [Module (MvPolynomial (Fin 2) K) P]
      [Module.Finite (MvPolynomial (Fin 2) K) P] [Module.Projective (MvPolynomial (Fin 2) K) P],
      Module.Free (MvPolynomial (Fin 2) K) P := by
  refine ⟨fun R _ _ _ P _ _ _ _ => free, fun P _ _ _ _ => free, fun K _ => ?_⟩
  let i := (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv
  let e : K[X][X] ≃+* MvPolynomial (Fin 2) K :=
    (Polynomial.mapEquiv i.symm).trans (MvPolynomial.finSuccEquiv K 1).toRingEquiv.symm
  exact transport e fun P _ _ _ _ => free

end Arche.Lessons.MissingAlgebra.Modules.PolynomialRings
