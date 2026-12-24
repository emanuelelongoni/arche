import Arche.Lessons.Valuations.TwoGenerators
import Mathlib.RingTheory.Localization.Module

/-! Finitely generated torsion-free modules over a Dedekind domain: one ideal and a free module. -/

namespace Arche.Lessons.Valuations.Steinitz
open Dedekind Module
open scoped nonZeroDivisors

section domain
variable {R : Type*} [CommRing R] [IsDomain R]
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Division by `c`: if `x b` is a multiple of `c` for all `x ∈ I`, then `x ↦ x b / c` is a
homomorphism from `I` to `R`. -/
lemma quotient_map {I : Ideal R} {b c : R} (hc : c ≠ 0) (h : ∀ x ∈ I, x * b ∈ Ideal.span {c}) :
    ∃ q : I →ₗ[R] R, ∀ x, c * q x = x * b := by
  have h' (x : I) : ∃ r, c * r = x * b := by
    obtain ⟨r, e⟩ := Ideal.mem_span_singleton'.mp (h x x.2)
    exact ⟨r, by rw [mul_comm, e]⟩
  choose q hq using h'
  refine ⟨⟨⟨q, fun x y => mul_left_cancel₀ hc ?_⟩, fun r x => mul_left_cancel₀ hc ?_⟩, hq⟩
  · rw [mul_add, hq, hq, hq, Submodule.coe_add, add_mul]
  · rw [hq, RingHom.id_apply, smul_eq_mul, mul_left_comm, hq, SetLike.val_smul, smul_eq_mul,
      mul_assoc]

/-- Step 1. The homomorphism `s(x) = ∑ (x b_i) m_i`, with `h (m_i) = a_i` and `∑ a_i b_i = 1`.
Here `b_i ∈ I⁻¹` is a fraction with the fixed denominator `c`. -/
lemma section_exists {I : Ideal R} (hI : Dedekind.Inv I) (h : M →ₗ[R] I) (hh : Function.Surjective h) :
    ∃ s : I →ₗ[R] M, ∀ x, h (s x) = x := by
  obtain ⟨J, c, hc, e⟩ := hI
  have key : ∀ z ∈ I * J, ∃ s : I →ₗ[R] M, ∀ x : I, c * (h (s x) : R) = x * z := by
    intro z hz
    refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) ?_
    · obtain ⟨m, hm⟩ := hh ⟨a, ha⟩
      obtain ⟨q, hq⟩ := quotient_map (I := I) hc fun x hx => e ▸ Ideal.mul_mem_mul hx hb
      refine ⟨q.smulRight m, fun x => ?_⟩
      rw [LinearMap.smulRight_apply, map_smul, hm, SetLike.val_smul, smul_eq_mul, ← mul_assoc, hq]
      ring
    · rintro z w ⟨s, hs⟩ ⟨t, ht⟩
      exact ⟨s + t, fun x => by
        rw [LinearMap.add_apply, map_add, Submodule.coe_add, mul_add, mul_add, hs, ht]⟩
  obtain ⟨s, hs⟩ := key c (e ▸ Ideal.mem_span_singleton_self c)
  exact ⟨s, fun x => Subtype.ext (mul_left_cancel₀ hc ((hs x).trans (mul_comm _ _)))⟩

omit [IsDomain R] in
/-- A homomorphism with a right inverse splits. -/
lemma split_of_section {N : Type*} [AddCommGroup N] [Module R N] (h : M →ₗ[R] N) (s : N →ₗ[R] M)
    (hs : ∀ x, h (s x) = x) : Nonempty (M ≃ₗ[R] LinearMap.ker h × N) := by
  let p : M →ₗ[R] LinearMap.ker h :=
    (LinearMap.id - s ∘ₗ h).codRestrict _ fun m => by simp [LinearMap.mem_ker, hs]
  refine ⟨LinearEquiv.ofLinearMap (p.prod h) ((LinearMap.ker h).subtype.coprod s) ?_ ?_⟩
  · ext x
    · simp [p, LinearMap.mem_ker.mp x.2]
    · simp [LinearMap.mem_ker.mp x.2]
    · simp [p, hs]
    · simp [hs]
  · ext m
    simp [p]

/-- Step 1. Invertible ideals split off. -/
lemma split {I : Ideal R} (hI : Dedekind.Inv I) (h : M →ₗ[R] I) (hh : Function.Surjective h) :
    Nonempty (M ≃ₗ[R] LinearMap.ker h × I) :=
  let ⟨s, hs⟩ := section_exists hI h hh
  split_of_section h s hs

/-- Step 2. A finitely generated torsion-free module lies in the vector space that it generates;
with a basis and a common denominator, it is contained in some `R^r`. -/
lemma embed [Module.Finite R M] [IsTorsionFree R M] :
    ∃ (r : ℕ) (f : M →ₗ[R] Fin r → R), Function.Injective f := by
  let K := FractionRing R
  let V := LocalizedModule R⁰ M
  let i : M →ₗ[R] V := LocalizedModule.mkLinearMap R⁰ M
  have hi : Function.Injective i := fun x y e => by
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists R⁰ i).mp e
    exact smul_right_injective M (nonZeroDivisors.ne_zero c.2) hc
  have : Module.Finite K V := Module.Finite.of_isLocalizedModule R⁰ i
  let b := Module.finBasis K V
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  -- `d` is a common denominator of the coordinates of the generators.
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰
    fun p : Fin n × Fin (finrank K V) => b.repr (i (g p.1)) p.2
  have d0 : (d : R) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have all (m : M) (j) : ∃ r : R, algebraMap R K r = (d : R) • b.repr (i m) j := by
    have hm : m ∈ Submodule.span R (Set.range g) := hg ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem _ h => obtain ⟨k, rfl⟩ := h; exact hd (k, j)
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr⟩ := hx; obtain ⟨s, hs⟩ := hy
      exact ⟨r + s, by simp [hr, hs]⟩
    | smul a x _ hx =>
      obtain ⟨r, hr⟩ := hx
      refine ⟨a * r, ?_⟩
      have : b.repr (i (a • x)) j = a • b.repr (i x) j := by
        rw [map_smul, ← IsScalarTower.algebraMap_smul K a (i x), map_smul, smul_apply,
          IsScalarTower.algebraMap_smul]
      rw [map_mul, hr, this, smul_comm, Algebra.smul_def a]
  choose f hf using all
  have inj := IsFractionRing.injective R K
  refine ⟨_, ⟨⟨f, fun x y => funext fun j => inj ?_⟩, fun a x => funext fun j => inj ?_⟩, ?_⟩
  · simp [hf]
  · have : b.repr (i (a • x)) j = a • b.repr (i x) j := by
      rw [map_smul, ← IsScalarTower.algebraMap_smul K a (i x), map_smul, smul_apply,
        IsScalarTower.algebraMap_smul]
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, hf, this]
    rw [smul_comm, Algebra.smul_def a]
  · intro x y e
    refine hi (b.repr.injective (Finsupp.ext fun j => ?_))
    have h : (d : R) • b.repr (i x) j = (d : R) • b.repr (i y) j := by
      rw [← hf, ← hf]; exact congrArg _ (congrFun e j)
    exact smul_right_injective K d0 h

end domain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Step 2. A submodule of `R^r` is a direct sum of nonzero ideals: the last coordinate (here the
first one) maps it onto an ideal, which splits off if it is not zero. -/
lemma sum_of_ideals (r : ℕ) : ∀ {N : Type*} [AddCommGroup N] [Module R N] (f : N →ₗ[R] Fin r → R),
    Function.Injective f →
    ∃ (k : ℕ) (I : Fin k → Ideal R), (∀ i, I i ≠ ⊥) ∧ Nonempty (N ≃ₗ[R] ∀ i, I i) := by
  induction r with
  | zero =>
    intro N _ _ f hf
    have : Subsingleton N := hf.subsingleton
    exact ⟨0, fun _ => ⊤, fun i => i.elim0, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  | succ r ih =>
    intro N _ _ f hf
    let p : N →ₗ[R] R := LinearMap.proj 0 ∘ₗ f
    let A : Ideal R := LinearMap.range p
    let h : N →ₗ[R] A := p.rangeRestrict
    have hh : Function.Surjective h := p.surjective_rangeRestrict
    have zero (x : LinearMap.ker h) : f x 0 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp x.2)
    let f' : LinearMap.ker h →ₗ[R] Fin r → R :=
      LinearMap.funLeft R R Fin.succ ∘ₗ f ∘ₗ (LinearMap.ker h).subtype
    have hf' : Function.Injective f' := by
      intro x y e
      refine Subtype.ext (hf (funext fun j => ?_))
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [zero, zero]
      · exact congrFun e j
    obtain ⟨k, I, hI, ⟨e⟩⟩ := ih f' hf'
    by_cases hA : A = ⊥
    · have ker : LinearMap.ker h = ⊤ := by
        rw [LinearMap.ker_rangeRestrict, LinearMap.ker_eq_top, ← LinearMap.range_eq_bot]
        exact hA
      exact ⟨k, I, hI, ⟨(LinearEquiv.ofTop _ ker).symm ≪≫ₗ e⟩⟩
    · obtain ⟨e'⟩ := split (allInv_of_dedekind A hA) h hh
      refine ⟨k + 1, Fin.cons A I, fun i => Fin.cases hA hI i, ⟨e' ≪≫ₗ
        LinearEquiv.prodComm R _ _ ≪≫ₗ (LinearEquiv.refl R A).prodCongr e ≪≫ₗ
        Fin.consLinearEquiv R fun i => ((Fin.cons A I : Fin (k + 1) → Ideal R) i)⟩⟩

omit [IsDedekindDomain R] in
/-- If `d A = b B` with `b, d ≠ 0`, that is `A = (b/d) B`, then `A` and `B` are isomorphic. -/
lemma equiv_of_scaled [IsDomain R] {A B : Ideal R} {b d : R} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : Ideal.span {d} * A = Ideal.span {b} * B) : Nonempty (A ≃ₗ[R] B) := by
  have im (c : R) (I : Ideal R) : Submodule.map (LinearMap.mulLeft R c) I = Ideal.span {c} * I := by
    ext x; rw [Ideal.mem_span_singleton_mul]; rfl
  exact ⟨Submodule.equivMapOfInjective (LinearMap.mulLeft R d) (mul_right_injective₀ hd) A ≪≫ₗ
    LinearEquiv.ofEq _ _ ((im d A).trans (h.trans (im b B).symm)) ≪≫ₗ
    (Submodule.equivMapOfInjective (LinearMap.mulLeft R b) (mul_right_injective₀ hb) B).symm⟩

/-- Step 3. `J' = (b/d) J` with `I + J' = R`. If `I = R`, we take `J' = J`. -/
lemma coprime_multiple (I J : Ideal R) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    ∃ (J' : Ideal R) (b d : R), b ≠ 0 ∧ d ≠ 0 ∧ Ideal.span {d} * J' = Ideal.span {b} * J ∧
      J' ≠ ⊥ ∧ I ⊔ J' = ⊤ := by
  classical
  by_cases top : I = ⊤
  · exact ⟨J, 1, 1, one_ne_zero, one_ne_zero, rfl, hJ, by rw [top, top_sup_eq]⟩
  obtain ⟨d, dJ, d0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  obtain ⟨L, hL⟩ := (allInv_of_dedekind J hJ).divides ((Ideal.span_singleton_le_iff_mem J).mpr dJ)
  have L0 : L ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hL; exact d0 hL
  -- The prime ideals that contain `I` are among its factors.
  obtain ⟨t, ht, et⟩ := products_of_dedekind I hI
  have t0 {P} (hP : P ∈ t) : P ≠ ⊥ := fun h =>
    hI (le_bot_iff.mp (h ▸ et ▸ prod_le_factor hP))
  obtain ⟨b, -, J', hb, no⟩ := (TwoGenerators.twoGenerators R).2.1 L L0 t.toFinset fun P hP =>
    ⟨t0 (Multiset.mem_toFinset.mp hP), ht P (Multiset.mem_toFinset.mp hP)⟩
  have sup : I ⊔ J' = ⊤ := by
    by_contra ne
    obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ ne
    obtain ⟨Q, hQ, Qm⟩ := hm.isPrime.multiset_prod_le.mp (et.trans_le (le_sup_left.trans le))
    have eq : Q = m := ((ht Q hQ).isMaximal (t0 hQ)).eq_of_le hm.ne_top Qm
    exact no Q (Multiset.mem_toFinset.mpr hQ) (eq ▸ le_sup_right.trans le)
  have J0 : J' ≠ ⊥ := by rintro rfl; exact top (by rwa [sup_bot_eq] at sup)
  have b0 : b ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at hb
    exact mul_ne_zero L0 J0 hb.symm
  exact ⟨J', b, d, b0, d0, by rw [hL, hb]; ring, J0, sup⟩

/-- Step 3. `I ⊕ J ≅ R ⊕ I J'`, where `J' = (b/d) J`. -/
lemma two_ideals (I J : Ideal R) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    ∃ (J' : Ideal R) (b d : R), b ≠ 0 ∧ d ≠ 0 ∧ Ideal.span {d} * J' = Ideal.span {b} * J ∧
      J' ≠ ⊥ ∧ Nonempty ((I × J) ≃ₗ[R] R × (I * J' : Ideal R)) := by
  obtain ⟨J', b, d, b0, d0, e, J0, sup⟩ := coprime_multiple I J hI hJ
  refine ⟨J', b, d, b0, d0, e, J0, ?_⟩
  obtain ⟨g⟩ := equiv_of_scaled b0 d0 e
  let a : (I × J') →ₗ[R] R := I.subtype.coprod J'.subtype
  let a' : (I × J') →ₗ[R] (⊤ : Ideal R) := a.codRestrict ⊤ fun _ => Submodule.mem_top
  have ha : Function.Surjective a' := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.mp (sup.ge hx)
    exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), Subtype.ext e⟩
  obtain ⟨s⟩ := split ⟨⊤, 1, one_ne_zero, by simp⟩ a' ha
  -- The kernel is isomorphic to `I ∩ J' = I J'`.
  have ker (z : LinearMap.ker a') : (z.1.1 : R) = -z.1.2 :=
    eq_neg_of_add_eq_zero_left (congrArg Subtype.val (LinearMap.mem_ker.mp z.2))
  let k : LinearMap.ker a' ≃ₗ[R] (I ⊓ J' : Ideal R) := LinearEquiv.ofBijective
    ((I.subtype ∘ₗ LinearMap.fst R I J' ∘ₗ (LinearMap.ker a').subtype).codRestrict (I ⊓ J') fun z =>
      Submodule.mem_inf.mpr ⟨z.1.1.2, by
        change (z.1.1 : R) ∈ J'
        rw [ker z]; exact neg_mem z.1.2.2⟩) <| by
    constructor
    · intro z w e
      have e : (z.1.1 : R) = w.1.1 := congrArg (fun t : (I ⊓ J' : Ideal R) => (t : R)) e
      refine Subtype.ext (Prod.ext (Subtype.ext e) (Subtype.ext (neg_injective ?_)))
      rw [← ker, ← ker, e]
    · rintro ⟨x, hx, hx'⟩
      exact ⟨⟨(⟨x, hx⟩, ⟨-x, neg_mem hx'⟩), LinearMap.mem_ker.mpr
        (Subtype.ext (add_neg_cancel x))⟩, rfl⟩
  exact ⟨(LinearEquiv.refl R I).prodCongr g.symm ≪≫ₗ s ≪≫ₗ LinearEquiv.prodComm R _ _ ≪≫ₗ
    (Submodule.topEquiv).prodCongr
      (k ≪≫ₗ LinearEquiv.ofEq _ _ (Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr sup)).symm)⟩

/-- Step 3. A sum of `k + 1` nonzero ideals is isomorphic to `R^k ⊕ I`. -/
lemma collect (k : ℕ) : ∀ I : Fin (k + 1) → Ideal R, (∀ i, I i ≠ ⊥) →
    ∃ J : Ideal R, J ≠ ⊥ ∧ Nonempty ((∀ i, I i) ≃ₗ[R] (Fin k → R) × J) := by
  induction k with
  | zero =>
    intro I hI
    let _ : Unique (Fin (0 + 1)) := ⟨⟨0⟩, Fin.fin_one_eq_zero⟩
    let e : (∀ i, I i) ≃ₗ[R] I 0 := LinearEquiv.piUnique R fun i => I i
    exact ⟨I 0, hI 0, ⟨e ≪≫ₗ LinearEquiv.uniqueProd.symm⟩⟩
  | succ k ih =>
    intro I hI
    obtain ⟨J, hJ, ⟨e⟩⟩ := ih (fun i => I i.succ) fun i => hI _
    obtain ⟨J', -, -, -, -, -, J0, ⟨g⟩⟩ := two_ideals (I 0) J (hI 0) hJ
    refine ⟨I 0 * J', mul_ne_zero (hI 0) J0, ⟨(Fin.consLinearEquiv R fun i => I i).symm ≪≫ₗ
      (LinearEquiv.refl R (I 0)).prodCongr (e ≪≫ₗ LinearEquiv.prodComm R _ _) ≪≫ₗ
      (LinearEquiv.prodAssoc R _ _ _).symm ≪≫ₗ
      g.prodCongr (LinearEquiv.refl R _) ≪≫ₗ ?_⟩⟩
    exact LinearEquiv.prodAssoc R _ _ _ ≪≫ₗ
      (LinearEquiv.refl R R).prodCongr (LinearEquiv.prodComm R _ _) ≪≫ₗ
      (LinearEquiv.prodAssoc R _ _ _).symm ≪≫ₗ
      (Fin.consLinearEquiv R fun _ : Fin (k + 1) => R).prodCongr (LinearEquiv.refl R _)

/-- Part (a). -/
lemma partA (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [IsTorsionFree R M]
    [Nontrivial M] :
    ∃ (m : ℕ) (I : Ideal R), I ≠ ⊥ ∧ Nonempty (M ≃ₗ[R] (Fin m → R) × I) := by
  obtain ⟨r, f, hf⟩ := embed (R := R) (M := M)
  obtain ⟨k, I, hI, ⟨e⟩⟩ := sum_of_ideals r f hf
  cases k with
  | zero => exact absurd e.toEquiv.subsingleton (not_subsingleton M)
  | succ k =>
    obtain ⟨J, hJ, ⟨g⟩⟩ := collect k I hI
    exact ⟨k, J, hJ, ⟨e ≪≫ₗ g⟩⟩

end Arche.Lessons.Valuations.Steinitz
