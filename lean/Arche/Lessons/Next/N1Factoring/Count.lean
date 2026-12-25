import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-! `ring.factoring.count`: the fixed elements of `a ↦ a ^ q` count the irreducible factors. -/

namespace Arche.Lessons.Next.N1Factoring.Count

open Polynomial UniqueFactorizationMonoid

universe u

section General

variable {F : Type u} [Field F]

/-- `f` is not divisible by the square of a polynomial of positive degree. -/
def NoSquare (f : F[X]) : Prop := ∀ g : F[X], 0 < g.natDegree → ¬ g ^ 2 ∣ f

/-- The irreducible factors of `f`, one for each class up to constants: the monic one. -/
def factors (f : F[X]) : Set F[X] := {g | g.Monic ∧ Irreducible g ∧ g ∣ f}

/-- The greatest common divisor with leading coefficient `1`. -/
noncomputable def mgcd [DecidableEq F] (a b : F[X]) : F[X] := normalize (EuclideanDomain.gcd a b)

theorem NoSquare.squarefree {f : F[X]} (h : NoSquare f) (h0 : f ≠ 0) : Squarefree f := by
  intro g hg
  by_contra hu
  have g0 : g ≠ 0 := by rintro rfl; exact h0 (by simpa using hg)
  refine h g (Nat.pos_of_ne_zero fun hd => hu ?_) (by rwa [sq])
  exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree g0, hd]; rfl)

theorem mem_factors [DecidableEq F] {f : F[X]} (h0 : f ≠ 0) (g : F[X]) :
    g ∈ (normalizedFactors f).toFinset ↔ g ∈ factors f := by
  rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff h0]
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

theorem factors_coe [DecidableEq F] {f : F[X]} (h0 : f ≠ 0) :
    ((normalizedFactors f).toFinset : Set F[X]) = factors f :=
  Set.ext fun g => mem_factors h0 g

/-- `f = c f₁ ⋯ f_r` with irreducible monic polynomials that are different. -/
theorem prod_factors [DecidableEq F] {f : F[X]} (h0 : f ≠ 0) (h : NoSquare f) :
    C f.leadingCoeff * ∏ g ∈ (normalizedFactors f).toFinset, g = f := by
  have nd := (squarefree_iff_nodup_normalizedFactors h0).mp (h.squarefree h0)
  conv_rhs => rw [← leadingCoeff_mul_prod_normalizedFactors f]
  rw [Finset.prod_multiset_count_of_subset _ _ (Finset.Subset.refl _)]
  congr 1
  refine Finset.prod_congr rfl fun g hg => ?_
  rw [Multiset.count_eq_one_of_mem nd (Multiset.mem_toFinset.mp hg), pow_one]

theorem coprime_of_ne {g k : F[X]} (hg : g.Monic ∧ Irreducible g) (hk : k.Monic ∧ Irreducible k)
    (h : g ≠ k) : IsCoprime g k := by
  refine (hg.2.coprime_iff_not_dvd).mpr fun hd => h ?_
  exact eq_of_monic_of_associated hg.1 hk.1 (hg.2.associated_of_dvd hk.2 hd)

/-- If every irreducible factor of `f` divides `p`, then `f` divides `p`. -/
theorem dvd_of_factors {f p : F[X]} (h0 : f ≠ 0) (h : NoSquare f)
    (hp : ∀ g ∈ factors f, g ∣ p) : f ∣ p := by
  classical
  rw [← prod_factors h0 h]
  refine (IsUnit.mul_left_dvd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr h0)))).mpr (Finset.prod_dvd_of_coprime ?_ ?_)
  · intro g hg k hk hne
    have hg := (mem_factors h0 g).mp hg
    have hk := (mem_factors h0 k).mp hk
    exact coprime_of_ne ⟨hg.1, hg.2.1⟩ ⟨hk.1, hk.2.1⟩ hne
  · exact fun g hg => hp g ((mem_factors h0 g).mp hg)

/-- For `f` without a square, irreducible means: exactly one irreducible factor. -/
theorem irreducible_iff {f : F[X]} (h0 : f ≠ 0) (h : NoSquare f) :
    Irreducible f ↔ (factors f).ncard = 1 := by
  classical
  constructor
  · intro hf
    refine Set.ncard_eq_one.mpr ⟨normalize f, Set.ext fun g => ?_⟩
    constructor
    · rintro ⟨hm, hi, hd⟩
      exact eq_of_monic_of_associated hm (monic_normalize h0)
        ((hi.associated_of_dvd hf hd).trans (associated_normalize f))
    · rintro rfl
      exact ⟨monic_normalize h0, (associated_normalize f).irreducible hf, normalize_dvd_iff.mpr dvd_rfl⟩
  · intro hc
    obtain ⟨g, hg⟩ := Set.ncard_eq_one.mp hc
    have hgf : g ∈ factors f := by rw [hg]; rfl
    have hd : f ∣ g := dvd_of_factors h0 h fun k hk => by rw [hg] at hk; rw [hk]
    exact (associated_of_dvd_dvd hgf.2.2 hd).irreducible hgf.2.1

variable [Fintype F]

/-- Step 1. The map `a ↦ a ^ q` is `F`-linear on `F[X]/(f)`. -/
noncomputable def power (f : F[X]) : AdjoinRoot f →ₗ[F] AdjoinRoot f where
  toFun a := a ^ Fintype.card F
  map_add' a b := by
    obtain ⟨p, hp⟩ := CharP.exists F
    obtain ⟨k, hpp, hk⟩ := FiniteField.card F p
    have : Fact p.Prime := ⟨hpp⟩
    have h0 : (p : AdjoinRoot f) = 0 := by
      rw [← map_natCast (AdjoinRoot.of f), CharP.cast_eq_zero, map_zero]
    have once (x y : AdjoinRoot f) : (x + y) ^ p = x ^ p + y ^ p := by
      obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hpp x y
      rw [hr, h0]; ring
    have rep (n : ℕ) : (a + b) ^ p ^ n = a ^ p ^ n + b ^ p ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_mul, ih, once, ← pow_mul, ← pow_mul]
    rw [hk]; exact rep k
  map_smul' c a := by
    rw [Algebra.smul_def, mul_pow, ← map_pow, FiniteField.pow_card, RingHom.id_apply,
      Algebra.smul_def]

@[simp] theorem power_apply (f : F[X]) (a : AdjoinRoot f) : power f a = a ^ Fintype.card F := rfl

/-- The space `B` of the elements with `a ^ q = a`. -/
noncomputable def fixed (f : F[X]) : Submodule F (AdjoinRoot f) :=
  LinearMap.eqLocus (power f) LinearMap.id

theorem mem_fixed (f : F[X]) (a : AdjoinRoot f) : a ∈ fixed f ↔ a ^ Fintype.card F = a := Iff.rfl

/-- In a field that contains `F` only the elements of `F` satisfy `a ^ q = a`. -/
theorem constants {E : Type*} [Field E] [Algebra F E] {a : E} (h : a ^ Fintype.card F = a) :
    ∃ c : F, algebraMap F E c = a := by
  classical
  by_contra hn
  push Not at hn
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have p0 : (X ^ Fintype.card F - X : E[X]) ≠ 0 := X_pow_sub_X_ne_zero h1
  let Z : Finset E := insert a (Finset.univ.image (algebraMap F E))
  have hZ : Z.card = Fintype.card F + 1 := by
    rw [Finset.card_insert_of_notMem (by simpa using hn),
      Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ]
  have hle : Z.card ≤ (X ^ Fintype.card F - X : E[X]).natDegree := by
    refine card_le_degree_of_subset_roots fun z hz => ?_
    rw [mem_roots p0, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, FiniteField.pow_card]
  rw [natDegree_X_pow_sub_X h1] at hle
  omega

/-- Step 2, part (a): `F[X]/(f)` is a product of fields, and `B` corresponds to `F ^ r`. -/
theorem finrank_fixed {f : F[X]} (h0 : f ≠ 0) (h : NoSquare f) :
    Module.finrank F (fixed f) = (factors f).ncard := by
  classical
  let S := (normalizedFactors f).toFinset
  have hS (i : S) : (i : F[X]) ∈ factors f := (mem_factors h0 i).mp i.2
  have (i : S) : Fact (Irreducible (i : F[X])) := ⟨(hS i).2.1⟩
  -- the isomorphism with the product of the fields `E i`
  let ψ : AdjoinRoot f →ₐ[F] (∀ i : S, AdjoinRoot (i : F[X])) :=
    AlgHom.pi fun i => AdjoinRoot.algHomOfDvd F f i (hS i).2.2
  have hψ (p : F[X]) (i : S) : ψ (AdjoinRoot.mk f p) i = AdjoinRoot.mk (i : F[X]) p := by
    change AdjoinRoot.algHomOfDvd F f i (hS i).2.2 (AdjoinRoot.mk f p) = _
    rw [← AdjoinRoot.aeval_eq p, ← AdjoinRoot.aeval_eq p, ← aeval_algHom_apply,
      AdjoinRoot.algHomOfDvd_root]
  have inj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).mpr fun a ha => ?_
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    refine AdjoinRoot.mk_eq_zero.mpr (dvd_of_factors h0 h fun g hg => ?_)
    have := congrFun ha ⟨g, (mem_factors h0 g).mpr hg⟩
    rw [hψ] at this
    exact AdjoinRoot.mk_eq_zero.mp this
  have surj : Function.Surjective ψ := by
    intro y
    choose p hp using fun i => AdjoinRoot.mk_surjective (y i)
    obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal 
      (I := fun i : S => Ideal.span {(i : F[X])}) (fun i j hij =>
        (Ideal.isCoprime_span_singleton_iff _ _).mpr (coprime_of_ne ⟨(hS i).1, (hS i).2.1⟩
          ⟨(hS j).1, (hS j).2.1⟩ fun e => hij (Subtype.ext e))) p
    refine ⟨AdjoinRoot.mk f x, funext fun i => ?_⟩
    rw [hψ, ← hp i]
    exact AdjoinRoot.mk_eq_mk.mpr (Ideal.mem_span_singleton.mp (hx i))
  let e := AlgEquiv.ofBijective ψ ⟨inj, surj⟩
  -- `F ^ r` goes to `B`
  let L : (S → F) →ₗ[F] AdjoinRoot f := e.symm.toLinearMap ∘ₗ
    LinearMap.pi fun i => Algebra.linearMap F (AdjoinRoot (i : F[X])) ∘ₗ LinearMap.proj i
  have hL (c : S → F) (i : S) : ψ (L c) i = algebraMap F _ (c i) :=
    congrFun (e.apply_symm_apply _) i
  have Linj : Function.Injective L := fun c d hcd => funext fun i =>
    (algebraMap F (AdjoinRoot (i : F[X]))).injective (by rw [← hL, ← hL, hcd])
  have range : LinearMap.range L = fixed f := by
    ext a
    rw [LinearMap.mem_range, mem_fixed]
    constructor
    · rintro ⟨c, rfl⟩
      refine inj (funext fun i => ?_)
      rw [map_pow, Pi.pow_apply, hL, ← map_pow, FiniteField.pow_card]
    · intro ha
      have (i : S) : ∃ c : F, algebraMap F (AdjoinRoot (i : F[X])) c = ψ a i :=
        constants (by rw [← Pi.pow_apply, ← map_pow, ha])
      choose c hc using this
      exact ⟨c, inj (funext fun i => by rw [hL, hc])⟩
  rw [← range, LinearMap.finrank_range_of_inj Linj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, ← factors_coe h0, Set.ncard_coe_finset]

/-- Step 3: `T ^ q - T` is the product of the `T - c`. -/
theorem prod_constants : (X ^ Fintype.card F - X : F[X]) = ∏ c : F, (X - C c) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hdvd : (∏ c : F, (X - C c)) ∣ (X ^ Fintype.card F - X : F[X]) := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => pairwise_coprime_X_sub_C
      Function.injective_id hab) fun c _ => dvd_iff_isRoot.mpr ?_
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self]
  refine (eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) ?_ hdvd ?_)
  · exact monic_X_pow_sub (by rw [degree_X]; exact_mod_cast h1)
  · rw [natDegree_X_pow_sub_X h1, natDegree_prod_of_monic _ _ fun c _ => monic_X_sub_C c]
    simp

variable [DecidableEq F]

omit [Fintype F] in
theorem mgcd_dvd (a b : F[X]) : mgcd a b ∣ a ∧ mgcd a b ∣ b :=
  ⟨normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left a b),
    normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right a b)⟩

omit [Fintype F] in
theorem dvd_mgcd {a b d : F[X]} (h : d ∣ a) (h' : d ∣ b) : d ∣ mgcd a b :=
  dvd_normalize_iff.mpr (EuclideanDomain.dvd_gcd h h')

omit [Fintype F] in
theorem mgcd_monic {a b : F[X]} (h : a ≠ 0) : (mgcd a b).Monic :=
  monic_normalize fun e => h (EuclideanDomain.gcd_eq_zero_iff.mp e).1

omit [Fintype F] in
theorem mgcd_eq {d u v : F[X]} (hd : d.Monic) (hu : u ≠ 0) (h : IsCoprime u v) :
    mgcd (d * u) (d * v) = d := by
  obtain ⟨a, b, hab⟩ := h
  refine eq_of_monic_of_associated (mgcd_monic (mul_ne_zero hd.ne_zero hu)) hd
    (associated_of_dvd_dvd ?_ (dvd_mgcd (dvd_mul_right _ _) (dvd_mul_right _ _)))
  have : d = a * (d * u) + b * (d * v) := by linear_combination (-d) * hab
  conv_rhs => rw [this]
  exact dvd_add ((mgcd_dvd _ _).1.mul_left a) ((mgcd_dvd _ _).2.mul_left b)

/-- Step 3, part (b): the product of the greatest common divisors. -/
theorem product {f h : F[X]} (hf : f.Monic) (hs : NoSquare f)
    (hB : AdjoinRoot.mk f h ∈ fixed f) : f = ∏ c : F, mgcd f (h - C c) := by
  -- `f` divides `h ^ q - h`, the product of the `h - c`
  have hprod : h ^ Fintype.card F - h = ∏ c : F, (h - C c) := by
    simpa [Polynomial.prod_comp] using congrArg (fun p : F[X] => p.comp h) (prod_constants (F := F))
  have hdvd : f ∣ ∏ c : F, (h - C c) := by
    rw [← hprod, ← AdjoinRoot.mk_eq_mk, map_pow]
    exact hB
  -- the factors are coprime in pairs
  have cop (c d : F) (hcd : c ≠ d) : IsCoprime (h - C c) (h - C d) := by
    refine ⟨C (d - c)⁻¹, -C (d - c)⁻¹, ?_⟩
    have : C (d - c)⁻¹ * (C d - C c) = (1 : F[X]) := by
      rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hcd.symm), C_1]
    linear_combination this
  refine eq_of_monic_of_associated hf
    (monic_prod_of_monic _ _ fun c _ => mgcd_monic hf.ne_zero) (associated_of_dvd_dvd ?_ ?_)
  · -- each irreducible factor divides one of them
    refine dvd_of_factors hf.ne_zero hs fun g hg => ?_
    obtain ⟨c, -, hc⟩ := Prime.exists_mem_finset_dvd hg.2.1.prime (hg.2.2.trans hdvd)
    exact (dvd_mgcd hg.2.2 hc).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ c))
  · refine Finset.prod_dvd_of_coprime (fun c _ d _ hcd => ?_) fun c _ => (mgcd_dvd _ _).1
    exact ((cop c d hcd).of_isCoprime_of_dvd_left (mgcd_dvd _ _).2).of_isCoprime_of_dvd_right
      (mgcd_dvd _ _).2

omit [Fintype F] in
theorem not_all {f h : F[X]} (h1 : 1 ≤ h.natDegree) (h2 : h.natDegree < f.natDegree) (c : F) :
    mgcd f (h - C c) ≠ f := by
  intro e
  have hd : (h - C c).natDegree = h.natDegree := natDegree_sub_C
  have := natDegree_le_of_dvd (e ▸ (mgcd_dvd f (h - C c)).2) (ne_zero_of_natDegree_gt (n := 0)
    (by omega))
  omega

/-- So `f` is split: one of the factors has a degree strictly between `0` and `n`. -/
theorem split {f h : F[X]} (hf : f.Monic) (hs : NoSquare f) (hB : AdjoinRoot.mk f h ∈ fixed f)
    (h1 : 1 ≤ h.natDegree) (h2 : h.natDegree < f.natDegree) :
    ∃ c : F, 0 < (mgcd f (h - C c)).natDegree ∧ (mgcd f (h - C c)).natDegree < f.natDegree := by
  by_contra hn
  push Not at hn
  have hp := congrArg natDegree (product hf hs hB)
  rw [natDegree_prod_of_monic _ _ fun c _ => mgcd_monic hf.ne_zero] at hp
  have : ∀ c : F, (mgcd f (h - C c)).natDegree = 0 := by
    intro c
    by_contra h0
    have hle := hn c (Nat.pos_of_ne_zero h0)
    exact not_all h1 h2 c (eq_of_monic_of_dvd_of_natDegree_le (mgcd_monic hf.ne_zero) hf
      (mgcd_dvd _ _).1 hle).symm
  rw [Finset.sum_eq_zero fun c _ => this c] at hp
  omega

end General

section Examples

/-- `c₀ + c₁X + c₂X² + c₃X³ + c₄X⁴`. -/
noncomputable def poly (c : Fin 5 → ZMod 2) : (ZMod 2)[X] :=
  C (c 0) + C (c 1) * X + C (c 2) * X ^ 2 + C (c 3) * X ^ 3 + C (c 4) * X ^ 4

theorem poly_sub (c d : Fin 5 → ZMod 2) : poly c - poly d = poly (c - d) := by
  simp only [poly, Pi.sub_apply, C_sub]; ring

theorem poly_degree (c : Fin 5 → ZMod 2) : (poly c).natDegree < 5 := by
  have : (poly c).natDegree ≤ 4 := by unfold poly; compute_degree
  omega

theorem poly_coeff (c : Fin 5 → ZMod 2) (i : Fin 5) : (poly c).coeff i = c i := by
  fin_cases i <;> simp [poly, coeff_X, coeff_C, coeff_X_pow]

/-- Every class modulo a polynomial of degree `5` has exactly one representative of this form. -/
theorem represent {f : (ZMod 2)[X]} (hf : f.Monic) (hd : f.natDegree = 5) :
    Function.Bijective fun c => AdjoinRoot.mk f (poly c) := by
  constructor
  · intro c d hcd
    have h := AdjoinRoot.mk_eq_mk.mp hcd
    rw [poly_sub] at h
    have h0 : poly (c - d) = 0 := by
      by_contra hn
      have := natDegree_le_of_dvd h hn
      have := poly_degree (c - d)
      omega
    funext i
    have := poly_coeff (c - d) i
    rw [h0, coeff_zero] at this
    exact (sub_eq_zero.mp this.symm)
  · intro a
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    have hlt : (p %ₘ f).natDegree < 5 := by
      rw [← hd]; exact natDegree_modByMonic_lt p hf (by rintro rfl; simp at hd)
    refine ⟨fun i => (p %ₘ f).coeff i, ?_⟩
    have e : poly (fun i => (p %ₘ f).coeff i) = p %ₘ f := by
      conv_rhs => rw [as_sum_range_C_mul_X_pow' _ hlt]
      simp [poly, Finset.sum_range_succ]
    change AdjoinRoot.mk f (poly _) = _
    rw [e]
    refine (AdjoinRoot.mk_eq_mk.mpr ?_).symm
    exact ⟨p /ₘ f, by linear_combination -(modByMonic_add_div p f)⟩

theorem two_zero : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

theorem C_sq (c : ZMod 2) : (C c : (ZMod 2)[X]) ^ 2 = C c := by
  rw [← C_pow]; congr 1; revert c; decide

/-- `X⁵ + X + 1`. -/
noncomputable def f₁ : (ZMod 2)[X] := X ^ 5 + X + 1
/-- `X⁵ + X² + 1`. -/
noncomputable def f₂ : (ZMod 2)[X] := X ^ 5 + X ^ 2 + 1
/-- `X⁴ + X³ + X`. -/
noncomputable def h₁ : (ZMod 2)[X] := X ^ 4 + X ^ 3 + X

theorem f₁_monic : f₁.Monic := by unfold f₁; monicity!
theorem f₂_monic : f₂.Monic := by unfold f₂; monicity!
theorem f₁_degree : f₁.natDegree = 5 := by unfold f₁; compute_degree!
theorem f₂_degree : f₂.natDegree = 5 := by unfold f₂; compute_degree!

/-- The square modulo `X⁵ + X + 1`, with `x⁶ = x² + x` and `x⁸ = x⁴ + x³`. -/
theorem square₁ (c : Fin 5 → ZMod 2) : AdjoinRoot.mk f₁ (poly c) ^ 2 =
    AdjoinRoot.mk f₁ (poly ![c 0, c 3, c 1 + c 3, c 4, c 2 + c 4]) := by
  rw [← map_pow, AdjoinRoot.mk_eq_mk]
  refine ⟨C (c 3) * X + C (c 4) * X ^ 3, ?_⟩
  simp only [poly, f₁, Matrix.cons_val, C_add]
  generalize e0 : (C (c 0) : (ZMod 2)[X]) = a0
  generalize e1 : (C (c 1) : (ZMod 2)[X]) = a1
  generalize e2 : (C (c 2) : (ZMod 2)[X]) = a2
  generalize e3 : (C (c 3) : (ZMod 2)[X]) = a3
  generalize e4 : (C (c 4) : (ZMod 2)[X]) = a4
  have h0 : a0 ^ 2 = a0 := e0 ▸ C_sq _
  have h1 : a1 ^ 2 = a1 := e1 ▸ C_sq _
  have h2 : a2 ^ 2 = a2 := e2 ▸ C_sq _
  have h3 : a3 ^ 2 = a3 := e3 ▸ C_sq _
  have h4 : a4 ^ 2 = a4 := e4 ▸ C_sq _
  linear_combination h0 + X ^ 2 * h1 + X ^ 4 * h2 + X ^ 6 * h3 + X ^ 8 * h4 +
    (a0 * a1 * X + a0 * a2 * X ^ 2 + a0 * a3 * X ^ 3 + a0 * a4 * X ^ 4 + a1 * a2 * X ^ 3
      + a1 * a3 * X ^ 4 + a1 * a4 * X ^ 5 + a2 * a3 * X ^ 5 + a2 * a4 * X ^ 6 + a3 * a4 * X ^ 7
      - a3 * X - a3 * X ^ 2 - a4 * X ^ 3 - a4 * X ^ 4) * two_zero

/-- The square modulo `X⁵ + X² + 1`, with `x⁶ = x³ + x` and `x⁸ = x³ + x² + 1`. -/
theorem square₂ (c : Fin 5 → ZMod 2) : AdjoinRoot.mk f₂ (poly c) ^ 2 =
    AdjoinRoot.mk f₂ (poly ![c 0 + c 4, c 3, c 1 + c 4, c 3 + c 4, c 2]) := by
  rw [← map_pow, AdjoinRoot.mk_eq_mk]
  refine ⟨C (c 3) * X + C (c 4) * (X ^ 3 + 1), ?_⟩
  simp only [poly, f₂, Matrix.cons_val, C_add]
  generalize e0 : (C (c 0) : (ZMod 2)[X]) = a0
  generalize e1 : (C (c 1) : (ZMod 2)[X]) = a1
  generalize e2 : (C (c 2) : (ZMod 2)[X]) = a2
  generalize e3 : (C (c 3) : (ZMod 2)[X]) = a3
  generalize e4 : (C (c 4) : (ZMod 2)[X]) = a4
  have h0 : a0 ^ 2 = a0 := e0 ▸ C_sq _
  have h1 : a1 ^ 2 = a1 := e1 ▸ C_sq _
  have h2 : a2 ^ 2 = a2 := e2 ▸ C_sq _
  have h3 : a3 ^ 2 = a3 := e3 ▸ C_sq _
  have h4 : a4 ^ 2 = a4 := e4 ▸ C_sq _
  linear_combination h0 + X ^ 2 * h1 + X ^ 4 * h2 + X ^ 6 * h3 + X ^ 8 * h4 +
    (a0 * a1 * X + a0 * a2 * X ^ 2 + a0 * a3 * X ^ 3 + a0 * a4 * X ^ 4 + a1 * a2 * X ^ 3
      + a1 * a3 * X ^ 4 + a1 * a4 * X ^ 5 + a2 * a3 * X ^ 5 + a2 * a4 * X ^ 6 + a3 * a4 * X ^ 7
      - a3 * X - a3 * X ^ 3 - a4 * X ^ 5 - a4 * X ^ 3 - a4 * X ^ 2 - a4) * two_zero

/-- For `X⁵ + X + 1` the fixed elements are the combinations of `1` and `h`. -/
theorem fixed₁ (a : AdjoinRoot f₁) :
    a ∈ fixed f₁ ↔ ∃ c d : ZMod 2, a = c • 1 + d • AdjoinRoot.mk f₁ h₁ := by
  have form (c d : ZMod 2) :
      c • 1 + d • AdjoinRoot.mk f₁ h₁ = AdjoinRoot.mk f₁ (poly ![c, d, 0, d, d]) := by
    rw [← map_one (AdjoinRoot.mk f₁), AdjoinRoot.smul_mk, AdjoinRoot.smul_mk, ← map_add]
    congr 1
    simp only [poly, h₁, smul_eq_C_mul, Matrix.cons_val, C_0]; ring
  obtain ⟨c, rfl⟩ := (represent f₁_monic f₁_degree).2 a
  simp only [mem_fixed, ZMod.card, form]
  rw [square₁, (represent f₁_monic f₁_degree).1.eq_iff]
  simp only [(represent f₁_monic f₁_degree).1.eq_iff]
  revert c; decide

theorem independent₁ : LinearIndependent (ZMod 2) ![1, AdjoinRoot.mk f₁ h₁] := by
  rw [LinearIndependent.pair_iff]
  intro c d h
  have e : AdjoinRoot.mk f₁ (poly ![c, d, 0, d, d]) = AdjoinRoot.mk f₁ (poly 0) := by
    rw [show poly 0 = 0 by simp [poly], map_zero, ← h, ← map_one (AdjoinRoot.mk f₁),
      AdjoinRoot.smul_mk, AdjoinRoot.smul_mk, ← map_add]
    congr 1
    simp only [poly, h₁, smul_eq_C_mul, Matrix.cons_val, C_0]; ring
  have := (represent f₁_monic f₁_degree).1 e
  exact ⟨congrFun this 0, congrFun this 1⟩

/-- For `X⁵ + X² + 1` the fixed elements are `0` and `1`. -/
theorem fixed₂ (a : AdjoinRoot f₂) : a ∈ fixed f₂ ↔ a = 0 ∨ a = 1 := by
  have z : (0 : AdjoinRoot f₂) = AdjoinRoot.mk f₂ (poly 0) := by simp [poly]
  have o : (1 : AdjoinRoot f₂) = AdjoinRoot.mk f₂ (poly ![1, 0, 0, 0, 0]) := by simp [poly]
  obtain ⟨c, rfl⟩ := (represent f₂_monic f₂_degree).2 a
  rw [mem_fixed, ZMod.card, z, o]
  simp only []
  rw [square₂, (represent f₂_monic f₂_degree).1.eq_iff, (represent f₂_monic f₂_degree).1.eq_iff,
    (represent f₂_monic f₂_degree).1.eq_iff]
  revert c; decide

theorem cubic : Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) := by
  have hd : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x => ?_
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one]; revert x; decide

theorem quadratic : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have hd : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x => ?_
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one]; revert x; decide

theorem f₁_eq : f₁ = (X ^ 3 + X ^ 2 + 1) * (X ^ 2 + X + 1) := by
  unfold f₁; linear_combination (-X ^ 4 - X ^ 3 - X ^ 2) * two_zero

/-- `h = X(X³ + X² + 1)` and `h + 1 = (X² + X + 1)(X² + 1)`. -/
theorem gcds₁ : mgcd f₁ h₁ = X ^ 3 + X ^ 2 + 1 ∧ mgcd f₁ (h₁ + 1) = X ^ 2 + X + 1 := by
  constructor
  · rw [f₁_eq, show h₁ = (X ^ 3 + X ^ 2 + 1) * X by unfold h₁; ring]
    exact mgcd_eq (by monicity!) quadratic.ne_zero ⟨1, -(X + 1), by ring⟩
  · rw [f₁_eq, mul_comm, show h₁ + 1 = (X ^ 2 + X + 1) * (X ^ 2 + 1) by
      unfold h₁; linear_combination -X ^ 2 * two_zero]
    refine mgcd_eq (by monicity!) cubic.ne_zero ⟨X, X ^ 2 + X + 1, ?_⟩
    linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X) * two_zero

/-- `X⁵ + X² + 1` has no repeated factor: its derivative is `X⁴`. The prose does not say this. -/
theorem noSquare₂ : NoSquare f₂ := by
  rintro g hg ⟨k, hk⟩
  have h4 : derivative f₂ = X ^ 4 := by
    simp only [f₂, derivative_add, derivative_X_pow, derivative_one, Nat.cast_ofNat, C_ofNat]
    linear_combination (2 * X ^ 4 + X) * two_zero
  have hd : g ∣ X ^ 4 := by
    rw [← h4, hk, derivative_mul, sq, derivative_mul]
    exact ⟨2 * derivative g * k + g * derivative k, by ring⟩
  have hf : g ∣ f₂ := ⟨g * k, by rw [hk]; ring⟩
  have h1 : g ∣ 1 := by
    have : (1 : (ZMod 2)[X]) = f₂ - X * X ^ 4 - X ^ 2 * f₂ + X ^ 3 * X ^ 4 + X ^ 4 := by
      unfold f₂; ring
    rw [this]
    exact dvd_add (dvd_add (dvd_sub (dvd_sub hf (hd.mul_left _)) (hf.mul_left _))
      (hd.mul_left _)) hd
  have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one h1)
  omega

theorem irreducible₂ : Irreducible f₂ := by
  rw [irreducible_iff f₂_monic.ne_zero noSquare₂, ← finrank_fixed f₂_monic.ne_zero noSquare₂]
  have : fixed f₂ = Submodule.span (ZMod 2) {1} := by
    ext a
    rw [fixed₂, Submodule.mem_span_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, zero_smul _ _⟩
      · exact ⟨1, one_smul _ _⟩
    · rintro ⟨c, rfl⟩
      obtain rfl | rfl : c = 0 ∨ c = 1 := by revert c; decide
      · exact .inl (zero_smul _ _)
      · exact .inr (one_smul _ _)
  rw [this]
  have : Nontrivial (AdjoinRoot f₂) := AdjoinRoot.nontrivial f₂ (by
    rw [degree_eq_natDegree f₂_monic.ne_zero, f₂_degree]; decide)
  exact finrank_span_singleton one_ne_zero

end Examples

/-- `ring.factoring.count.proof`: for a field `F` with `q` elements and `f` of degree `n ≥ 1`
without a repeated factor, (a) `a ↦ a ^ q` is linear on `A = F[X]/(f)`, a space of dimension `n`,
and the dimension of `B = {a : a ^ q = a}` is the number of irreducible factors of `f` up to
constants; (b) if the class of `h` lies in `B` and `f` is monic, then `f` is the product of the
`gcd(f, h - c)`, and if `1 ≤ deg h < n`, no factor is `f` and one of them is a proper divisor
of positive degree. Then the two examples over the field with two elements. -/
theorem count :
    (∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F] (f : F[X]), 1 ≤ f.natDegree →
      NoSquare f →
      Module.finrank F (AdjoinRoot f) = f.natDegree ∧
      (∃ (φ : AdjoinRoot f →ₗ[F] AdjoinRoot f) (B : Submodule F (AdjoinRoot f)),
        (∀ a, φ a = a ^ Fintype.card F) ∧ (∀ a, a ∈ B ↔ a ^ Fintype.card F = a) ∧
        Module.finrank F B = (factors f).ncard) ∧
      (f.Monic → ∀ h : F[X], AdjoinRoot.mk f h ^ Fintype.card F = AdjoinRoot.mk f h →
        f = ∏ c : F, mgcd f (h - C c) ∧
        (1 ≤ h.natDegree → h.natDegree < f.natDegree →
          (∀ c, mgcd f (h - C c) ≠ f) ∧
          ∃ c, 0 < (mgcd f (h - C c)).natDegree ∧
            (mgcd f (h - C c)).natDegree < f.natDegree))) ∧
    ((∀ a : AdjoinRoot f₁, a ^ 2 = a ↔ ∃ c d : ZMod 2, a = c • 1 + d • AdjoinRoot.mk f₁ h₁) ∧
      LinearIndependent (ZMod 2) ![1, AdjoinRoot.mk f₁ h₁] ∧
      mgcd f₁ h₁ = X ^ 3 + X ^ 2 + 1 ∧ mgcd f₁ (h₁ + 1) = X ^ 2 + X + 1 ∧
      f₁ = (X ^ 3 + X ^ 2 + 1) * (X ^ 2 + X + 1) ∧
      Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ∧
      Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) ∧
    ((∀ a : AdjoinRoot f₂, a ^ 2 = a ↔ a = 0 ∨ a = 1) ∧ Irreducible f₂) := by
  refine ⟨?_, ⟨fun a => ?_, independent₁, gcds₁.1, gcds₁.2, f₁_eq, cubic, quadratic⟩,
    fun a => ?_, irreducible₂⟩
  · intro F _ _ _ f hn hs
    have h0 : f ≠ 0 := by rintro rfl; simp at hn
    refine ⟨?_, ⟨power f, fixed f, power_apply f, mem_fixed f, finrank_fixed h0 hs⟩, ?_⟩
    · rw [(AdjoinRoot.powerBasis h0).finrank, AdjoinRoot.powerBasis_dim]
    · exact fun hf h hB => ⟨product hf hs hB, fun h1 h2 => ⟨not_all h1 h2, split hf hs hB h1 h2⟩⟩
  · simpa only [mem_fixed, ZMod.card] using fixed₁ a
  · simpa only [mem_fixed, ZMod.card] using fixed₂ a

end Arche.Lessons.Next.N1Factoring.Count
