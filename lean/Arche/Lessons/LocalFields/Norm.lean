import Arche.Lessons.LocalFields.Unramified
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Norms in unramified extensions

Certificate for `nt.local-fields.norm.proof`. A unit is approached by norms, one digit after another;
the norm and the trace of the residue fields are shown to be onto by counting roots.
-/
namespace Arche.Lessons.LocalFields.Norm

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Extension
  Arche.Lessons.LocalFields.Unramified Module Polynomial

/-! ### Step 1: norm and trace of finite fields -/

section Finite

variable {k l : Type*} [Field k] [Field l] [Algebra k l] [Finite l]

/-- The norm `x ↦ x^r` with `r = (q^n - 1)/(q - 1)` has at most `r` elements in its kernel, so it is
onto. -/
theorem norm_surjective {c : k} (hc : c ≠ 0) : ∃ x : l, x ≠ 0 ∧ Algebra.norm k x = c := by
  classical
  have : Finite k := Finite.of_injective _ (algebraMap k l).injective
  have : Module.Finite k l := Module.Finite.of_finite
  set q := Nat.card k
  set n := finrank k l
  set r := ∑ i ∈ Finset.range n, q ^ i
  have hq : 1 < q := Finite.one_lt_card
  have hn : 0 < n := finrank_pos
  have hr : 0 < r := Finset.sum_pos (fun i _ => by positivity) ⟨0, by simpa using hn⟩
  have hrq : r * (q - 1) = q ^ n - 1 := by
    have h := Nat.geomSum_eq hq n
    have h1 := Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one q n)
    rw [← h] at h1; exact h1
  have hpow (x : l) : algebraMap k l (Algebra.norm k x) = x ^ r := by
    rw [FiniteField.algebraMap_norm_eq_prod_pow, Finset.prod_pow_eq_pow_sum]
  let N : lˣ →* kˣ := Units.map (Algebra.norm k)
  -- the kernel
  have hker : Nat.card N.ker ≤ r := by
    have := Fintype.ofFinite l
    have hsub : ∀ x : N.ker, x.1 ∈ rootsOfUnity r l := fun x => by
      rw [mem_rootsOfUnity']
      have h1 : Algebra.norm k ((x : lˣ) : l) = 1 := congrArg Units.val x.2
      rw [← hpow, h1, map_one]
    have : NeZero r := ⟨hr.ne'⟩
    refine (Nat.card_le_card_of_injective (fun x : N.ker => (⟨x.1, hsub x⟩ : rootsOfUnity r l))
      fun a b h => Subtype.ext (congrArg (fun z => z.1) h)).trans ?_
    exact card_rootsOfUnity l r
  have hcard : Nat.card N.ker * Nat.card N.range = q ^ n - 1 := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange N).toEquiv, mul_comm,
      ← Subgroup.card_eq_card_quotient_mul_card_subgroup, Nat.card_units,
      Module.natCard_eq_pow_finrank (K := k)]
  have hrange : Nat.card kˣ ≤ Nat.card N.range := by
    rw [Nat.card_units]
    refine Nat.le_of_mul_le_mul_left ?_ hr
    rw [hrq, ← hcard]
    exact Nat.mul_le_mul_right _ hker
  have htop : N.range = ⊤ := Subgroup.eq_top_of_le_card _ hrange
  obtain ⟨x, hx⟩ : Units.mk0 c hc ∈ N.range := htop ▸ Subgroup.mem_top _
  exact ⟨x, x.ne_zero, congrArg Units.val hx⟩

/-- The trace `x ↦ x + x^q + ⋯ + x^{q^(n-1)}` has at most `q^(n-1)` zeros, so it is not `0`, and it is
linear. -/
theorem trace_surjective (c : k) : ∃ x : l, Algebra.trace k l x = c := by
  classical
  have : Finite k := Finite.of_injective _ (algebraMap k l).injective
  have : Module.Finite k l := Module.Finite.of_finite
  have := Fintype.ofFinite l
  set q := Nat.card k
  have hq : 1 < q := Finite.one_lt_card
  obtain ⟨m, hm⟩ : ∃ m, finrank k l = m + 1 := Nat.exists_eq_succ_of_ne_zero finrank_pos.ne'
  obtain ⟨y, hy⟩ : ∃ y : l, Algebra.trace k l y ≠ 0 := by
    by_contra! h
    let P : l[X] := ∑ i ∈ Finset.range (m + 1), X ^ q ^ i
    have hlow : (∑ i ∈ Finset.range m, (X : l[X]) ^ q ^ i).degree < ((q ^ m : ℕ) : WithBot ℕ) := by
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_)
      rw [degree_X_pow]
      exact_mod_cast Nat.pow_lt_pow_right hq (Finset.mem_range.1 hi)
    have hP : P.degree = ((q ^ m : ℕ) : WithBot ℕ) := by
      simp only [P, Finset.sum_range_succ]
      rw [degree_add_eq_right_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
    have hP0 : P ≠ 0 := fun h0 => by rw [h0, degree_zero] at hP; exact WithBot.bot_ne_coe hP
    have hroot (x : l) : x ∈ P.roots := by
      rw [mem_roots hP0, IsRoot, eval_finsetSum]
      have := FiniteField.algebraMap_trace_eq_sum_pow k l x
      rw [h x, map_zero, hm] at this
      simpa using this.symm
    have h1 : Fintype.card l ≤ q ^ m := by
      calc Fintype.card l ≤ P.roots.toFinset.card :=
            Finset.card_le_card fun x _ => Multiset.mem_toFinset.2 (hroot x)
        _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (card_roots' _)
        _ = q ^ m := natDegree_eq_of_degree_eq_some hP
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k), hm] at h1
    exact absurd h1 (not_le.2 (Nat.pow_lt_pow_right hq (Nat.lt_succ_self m)))
  exact ⟨(c / Algebra.trace k l y) • y, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy]⟩

end Finite

/-! ### Automorphisms of the extension and of the residue fields -/

/-- An automorphism of `E = F(x)` over `F` that fixes `x` is the identity. -/
theorem eq_self_of_fix {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {E : IntermediateField F Ω}
    {x : Ω} (hx : x ∈ E) (hE : E = IntermediateField.adjoin F {x}) (τ : E ≃ₐ[F] E)
    (hτ : τ ⟨x, hx⟩ = ⟨x, hx⟩) (y : E) : τ y = y := by
  have h1 : IntermediateField.adjoin F {x} ≤
      (IntermediateField.fixedField (Subgroup.zpowers τ)).map E.val := by
    rw [IntermediateField.adjoin_simple_le_iff]
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rintro ⟨g, hg⟩
    exact Subgroup.zpowers_le.2 (show τ ∈ MulAction.stabilizer _ (⟨x, hx⟩ : E) from hτ) hg
  obtain ⟨z, hz, hzy⟩ := h1 (hE.le y.2)
  have : z = y := Subtype.ext hzy
  rw [← this]; exact hz ⟨τ, Subgroup.mem_zpowers τ⟩

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
variable {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]

/-- An unramified extension is isomorphic to the field `K_n`, so it is Galois. -/
theorem exists_equiv (hv : IsLocalField v) (hL : IsUnramified L hv) :
    Nonempty (L ≃ₐ[K] unramExt (AlgebraicClosure L) v (finrank K L)) := by
  have : Algebra.IsAlgebraic K (AlgebraicClosure L) := Algebra.IsAlgebraic.trans K L _
  let g : L →ₐ[K] AlgebraicClosure L := IsScalarTower.toAlgHom K L _
  let e : L ≃ₐ[K] g.fieldRange := AlgEquiv.ofInjectiveField g
  have : FiniteDimensional K g.fieldRange := e.toLinearEquiv.finiteDimensional
  have h : g.fieldRange = unramExt (AlgebraicClosure L) v (finrank K L) :=
    eq_unramExt hv finrank_pos _ e.toLinearEquiv.finrank_eq.symm
      ((resDeg_algEquiv hv e).symm.trans (resDeg_of_isUnramified hv L hL))
  exact ⟨h ▸ e⟩

theorem isGalois (hv : IsLocalField v) (hL : IsUnramified L hv) : IsGalois K L := by
  have : Algebra.IsAlgebraic K (AlgebraicClosure L) := Algebra.IsAlgebraic.trans K L _
  obtain ⟨e⟩ := exists_equiv hv hL
  have := isGalois_unramExt (Ω := AlgebraicClosure L) hv (n := finrank K L) finrank_pos
  exact IsGalois.of_algEquiv e.symm

/-- The automorphisms of `L / K` give those of the residue fields. -/
theorem resAut_bij (hv : IsLocalField v) (hL : IsUnramified L hv) :
    Function.Bijective (resAut L hv) := by
  have : Algebra.IsAlgebraic K (AlgebraicClosure L) := Algebra.IsAlgebraic.trans K L _
  have := isGalois hv hL
  have := hv.finite_res
  have := finite_res_ext (L := L) hv
  obtain ⟨e⟩ := exists_equiv hv hL
  have : FiniteDimensional K (unramExt (AlgebraicClosure L) v (finrank K L)) :=
    e.toLinearEquiv.finiteDimensional
  have hinj : Function.Injective (resAut L hv) := by
    refine (injective_iff_map_eq_one _).2 fun σ hσ => ?_
    have h1 : resAut _ hv ((e.symm.trans σ).trans e) = 1 := AlgEquiv.ext fun c => by
      obtain ⟨x, rfl⟩ := red_surjective _ c
      rw [resAut_red]
      refine (red_eq _).2 ?_
      have hx : e.symm x ∈ 𝒪 (extVal L hv) := by
        rw [mem_𝒪, extVal_algEquiv hv e.symm]; exact x.2
      have h2 := congrArg (fun τ => τ (red _ ⟨_, hx⟩)) hσ
      rw [resAut_red] at h2
      have h3 := (red_eq _).1 h2
      rw [mem_𝔭] at h3 ⊢
      rw [← extVal_algEquiv hv e.symm]
      simpa using h3
    have h2 := resAut_injective hv finrank_pos (h1.trans (map_one _).symm)
    ext x
    have h3 := congrArg (fun τ => e.symm (τ (e x))) h2
    simpa using h3
  refine hinj.bijective_of_nat_card_le (le_of_eq ?_)
  rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank]
  exact resDeg_of_isUnramified hv L hL

theorem val_coe (hv : IsLocalField v) (hL : IsUnramified L hv) (x : K) :
    extVal L hv (algebraMap K L x) = v x := by
  have h : ramIdx L hv = 1 := hL
  rw [val_algebraMap, h, one_smul]

/-- The class of `N(y)` is the norm of the class of `y`. -/
theorem red_norm (hv : IsLocalField v) (hL : IsUnramified L hv) (y : 𝒪 (extVal L hv)) :
    red v ⟨Algebra.norm K (y : L), (mem_𝒪_iff_norm hv).1 y.2⟩ = Algebra.norm (Res v) (red _ y) := by
  have := isGalois hv hL
  have := hv.finite_res
  have := finite_res_ext (L := L) hv
  apply (algebraMap (Res v) (Res (extVal L hv))).injective
  rw [Algebra.norm_eq_prod_automorphisms, algebraMap_red,
    ← (Equiv.ofBijective _ (resAut_bij hv hL)).prod_comp]
  have h : algebraMap (𝒪 v) (𝒪 (extVal L hv)) ⟨Algebra.norm K (y : L), (mem_𝒪_iff_norm hv).1 y.2⟩ =
      ∏ σ : L ≃ₐ[K] L, ⟨σ y, algEquiv_mem hv σ y.2⟩ := Subtype.ext (by
    rw [coe_algebraMap_int, Algebra.norm_eq_prod_automorphisms]
    exact (map_prod (𝒪 (extVal L hv)).subtype
      (fun σ : L ≃ₐ[K] L => ⟨σ y, algEquiv_mem hv σ y.2⟩) _).symm)
  rw [h, map_prod]
  rfl

/-- The trace of an integer, and its class. -/
theorem red_trace (hv : IsLocalField v) (hL : IsUnramified L hv) (y : 𝒪 (extVal L hv)) :
    ∃ t : 𝒪 v, (t : K) = Algebra.trace K L y ∧ red v t = Algebra.trace (Res v) _ (red _ y) := by
  have := isGalois hv hL
  have := hv.finite_res
  have := finite_res_ext (L := L) hv
  have h0 : algebraMap K L (Algebra.trace K L y) =
      ((∑ σ : L ≃ₐ[K] L, ⟨σ y, algEquiv_mem hv σ y.2⟩ : 𝒪 (extVal L hv)) : L) := by
    rw [trace_eq_sum_automorphisms]
    exact (map_sum (𝒪 (extVal L hv)).subtype
      (fun σ : L ≃ₐ[K] L => ⟨σ y, algEquiv_mem hv σ y.2⟩) _).symm
  have hm : Algebra.trace K L y ∈ 𝒪 v := by
    have h1 : 0 ≤ extVal L hv (algebraMap K L (Algebra.trace K L y)) :=
      h0 ▸ (∑ σ : L ≃ₐ[K] L, (⟨σ y, algEquiv_mem hv σ y.2⟩ : 𝒪 (extVal L hv))).2
    rwa [val_coe hv hL] at h1
  refine ⟨⟨_, hm⟩, rfl, ?_⟩
  apply (algebraMap (Res v) (Res (extVal L hv))).injective
  have h : algebraMap (𝒪 v) (𝒪 (extVal L hv)) ⟨_, hm⟩ =
      ∑ σ : L ≃ₐ[K] L, ⟨σ y, algEquiv_mem hv σ y.2⟩ := Subtype.ext h0
  rw [trace_eq_sum_automorphisms (K := Res v), algebraMap_red, h, map_sum,
    ← (Equiv.ofBijective _ (resAut_bij hv hL)).sum_comp]
  rfl

/-! ### Step 2: norms near `1` -/

/-- When `∏ (1 + b_i t)` is multiplied out, all terms but `1 + (∑ b_i) t` contain `t²`. -/
theorem prod_one_add {R ι : Type*} [CommRing R] (s : Finset ι) (b : ι → R) (t : R) :
    ∃ c, ∏ i ∈ s, (1 + b i * t) = 1 + (∑ i ∈ s, b i) * t + c * t ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + b a * (∑ i ∈ s, b i) + b a * c * t, ?_⟩
    rw [Finset.prod_insert ha, Finset.sum_insert ha, hc]; ring

/-- Step 2. `N(1 + a π^m) - (1 + Tr(a) π^m) ∈ 𝔭^{m+1}` for `m ≥ 1`. -/
theorem norm_near_one (hv : IsLocalField v) (hL : IsUnramified L hv) {π : K} (hπ : IsUnif v π)
    {m : ℕ} (hm : 1 ≤ m) (a : 𝒪 (extVal L hv)) :
    ((m + 1 : ℤ) : WithTop ℤ) ≤ v (Algebra.norm K (1 + (a : L) * algebraMap K L π ^ m) -
      (1 + Algebra.trace K L a * π ^ m)) := by
  have := isGalois hv hL
  have hπL : IsUnif (extVal L hv) (algebraMap K L π) := (val_coe hv hL π).trans hπ
  let t : 𝒪 (extVal L hv) := ⟨_, hπL.mem_𝒪⟩ ^ m
  obtain ⟨c, hc⟩ := prod_one_add Finset.univ
    (fun σ : L ≃ₐ[K] L => (⟨σ a, algEquiv_mem hv σ a.2⟩ : 𝒪 (extVal L hv))) t
  have h : algebraMap K L (Algebra.norm K (1 + (a : L) * algebraMap K L π ^ m) -
      (1 + Algebra.trace K L a * π ^ m)) = c * (algebraMap K L π ^ m) ^ 2 := by
    have hc' := congrArg (𝒪 (extVal L hv)).subtype hc
    simp only [map_prod, map_add, map_mul, map_sum, map_one, map_pow, t] at hc'
    rw [map_sub, map_add (algebraMap K L), map_mul (algebraMap K L), Algebra.norm_eq_prod_automorphisms, trace_eq_sum_automorphisms]
    simp only [map_add, map_mul, map_pow, map_one, AlgEquiv.commutes]
    exact sub_eq_of_eq_add' hc'
  rw [← val_coe hv hL, h, ← pow_mul]
  refine le_trans (WithTop.coe_le_coe.2 ?_) (coe_add_le _ (m := 0) c.2 (hπL.val_pow (m * 2)).ge)
  push_cast; omega

/-! ### Step 3: every unit is a norm -/

/-- Conjugates are continuous, so the norm is. -/
theorem conv_norm (hv : IsLocalField v) (hL : IsUnramified L hv) {y : ℕ → L} {z : L}
    (h : Conv (extVal L hv) y z) : Conv v (fun m => Algebra.norm K (y m)) (Algebra.norm K z) := by
  have := isGalois hv hL
  have h1 : Conv (extVal L hv) (fun m => ∏ σ : L ≃ₐ[K] L, σ (y m)) (∏ σ : L ≃ₐ[K] L, σ z) :=
    Conv.prod _ fun σ _ => h.mono fun m => by rw [← map_sub, extVal_algEquiv]
  refine h1.mono fun m => le_of_eq ?_
  rw [← val_coe hv hL, map_sub (algebraMap K L), Algebra.norm_eq_prod_automorphisms,
    Algebra.norm_eq_prod_automorphisms]

/-- One further digit. -/
theorem step (hv : IsLocalField v) (hL : IsUnramified L hv) {π : K} (hπ : IsUnif v π) {u : K}
    {m : ℕ} (hm : 1 ≤ m) {y : L} (hy : extVal L hv y = 0)
    (h : ((m : ℤ) : WithTop ℤ) ≤ v (u * (Algebra.norm K y)⁻¹ - 1)) :
    ∃ y' : L, extVal L hv y' = 0 ∧ ((m : ℤ) : WithTop ℤ) ≤ extVal L hv (y' - y) ∧
      ((m + 1 : ℤ) : WithTop ℤ) ≤ v (u * (Algebra.norm K y')⁻¹ - 1) := by
  have := hv.finite_res
  have := finite_res_ext (L := L) hv
  have hπL : IsUnif (extVal L hv) (algebraMap K L π) := (val_coe hv hL π).trans hπ
  have hm1 : ((1 : ℤ) : WithTop ℤ) ≤ ((m : ℤ) : WithTop ℤ) := WithTop.coe_le_coe.2 (by omega)
  -- `u N(y)⁻¹ = 1 + b π^m`
  let b : 𝒪 v := ⟨_, hπ.le_iff.1 h⟩
  have hb : u * (Algebra.norm K y)⁻¹ = 1 + b * π ^ m := by
    have := hπ.ne_zero
    simp only [b, zpow_neg, zpow_natCast]; field_simp; ring
  obtain ⟨c, hc⟩ := trace_surjective (l := Res (extVal L hv)) (red v b)
  obtain ⟨a, rfl⟩ := red_surjective _ c
  obtain ⟨t, ht, htr⟩ := red_trace hv hL a
  have hbt : b - t ∈ 𝔭 v := (red_eq v).1 (by rw [htr, hc])
  set f : L := 1 + (a : L) * algebraMap K L π ^ m
  have haπ : ((m : ℤ) : WithTop ℤ) ≤ extVal L hv ((a : L) * algebraMap K L π ^ m) := by
    simpa using coe_add_le _ (m := 0) a.2 (hπL.val_pow m).ge
  have hf : extVal L hv f = 0 := by
    rw [(extVal L hv).map_add_eq_of_lt_left (by
      rw [(extVal L hv).map_one]; exact pos_of_one_le (hm1.trans haπ)), (extVal L hv).map_one]
  refine ⟨y * f, by rw [(extVal L hv).map_mul, hy, hf, add_zero], ?_, ?_⟩
  · rw [show y * f - y = y * ((a : L) * algebraMap K L π ^ m) by simp only [f]; ring,
      (extVal L hv).map_mul, hy, zero_add]
    exact haπ
  · have hNf : v (Algebra.norm K f) = 0 := by rw [val_norm hv, hf, smul_zero]
    have hNf0 : Algebra.norm K f ≠ 0 := ne_zero_of_eq v (m := 0) hNf
    have h2 := norm_near_one hv hL hπ hm a
    have h3 : ((m + 1 : ℤ) : WithTop ℤ) ≤ v (((b - t : 𝒪 v) : K) * π ^ m) := by
      have := coe_add_le v ((mem_𝔭 v).1 hbt) (hπ.val_pow m).ge
      rwa [add_comm] at this
    rw [map_mul, mul_inv, ← mul_assoc, hb]
    have e : (1 + (b : K) * π ^ m) * (Algebra.norm K f)⁻¹ - 1 = (((b - t : 𝒪 v) : K) * π ^ m -
        (Algebra.norm K f - (1 + Algebra.trace K L a * π ^ m))) * (Algebra.norm K f)⁻¹ := by
      rw [← ht]; push_cast; field_simp; ring
    rw [e, v.map_mul, AddValuation.map_inv, hNf]
    simpa using v.map_le_sub h3 h2

/-- Step 3. Every unit of `𝒪_K` is the norm of a unit of `𝒪_L`. -/
theorem unit_norm (hv : IsLocalField v) (hL : IsUnramified L hv) {u : K} (hu : v u = 0) :
    ∃ y : L, extVal L hv y = 0 ∧ Algebra.norm K y = u := by
  classical
  have := hv.finite_res
  have := finite_res_ext (L := L) hv
  obtain ⟨π, hπ⟩ := hv.exists_unif
  have hu0 : u ≠ 0 := ne_zero_of_eq v (m := 0) hu
  -- the first approximation
  obtain ⟨y1, h1, h1'⟩ : ∃ y : L, extVal L hv y = 0 ∧
      ((1 : ℤ) : WithTop ℤ) ≤ v (u * (Algebra.norm K y)⁻¹ - 1) := by
    have hc : red v ⟨u, hu.ge⟩ ≠ 0 := fun h => (not_mem_𝔭 v).2 hu ((red_eq_zero v).1 h)
    obtain ⟨x, hx0, hx⟩ := norm_surjective (l := Res (extVal L hv)) hc
    obtain ⟨y, rfl⟩ := red_surjective _ x
    have hy : extVal L hv y = 0 := (not_mem_𝔭 _).1 fun h => hx0 ((red_eq_zero _).2 h)
    refine ⟨y, hy, ?_⟩
    have hN : v (Algebra.norm K (y : L)) = 0 := by rw [val_norm hv, hy, smul_zero]
    have hN0 : Algebra.norm K (y : L) ≠ 0 := ne_zero_of_eq v (m := 0) hN
    rw [← red_norm hv hL] at hx
    have h2 := (mem_𝔭 v).1 ((red_eq v).1 hx.symm)
    rw [show u * (Algebra.norm K (y : L))⁻¹ - 1 = (u - Algebra.norm K (y : L)) *
      (Algebra.norm K (y : L))⁻¹ by field_simp, v.map_mul, AddValuation.map_inv, hN]
    simpa using h2
  -- all approximations
  let S (m : ℕ) := {y : L // extVal L hv y = 0 ∧
    ((m + 1 : ℤ) : WithTop ℤ) ≤ v (u * (Algebra.norm K y)⁻¹ - 1)}
  have hs (m : ℕ) (y : S m) : ∃ y' : S (m + 1),
      ((m : ℤ) : WithTop ℤ) ≤ extVal L hv (y'.1 - y.1) := by
    obtain ⟨y', h2, h3, h4⟩ := step hv hL hπ (m := m + 1) (by omega) y.2.1
      (by exact_mod_cast y.2.2)
    exact ⟨⟨y', h2, by exact_mod_cast h4⟩,
      le_trans (WithTop.coe_le_coe.2 (by push_cast; omega)) h3⟩
  choose nxt hnxt using hs
  let y (m : ℕ) : S m := Nat.rec ⟨y1, h1, by simpa using h1'⟩ nxt m
  obtain ⟨z, hz, -⟩ := (isLocalField_ext (L := L) hv).exists_limit (x := fun m => (y m).1)
    fun m => hnxt m (y m)
  -- the norm of the limit
  have hN (m : ℕ) : v (Algebra.norm K (y m).1) = 0 := by rw [val_norm hv, (y m).2.1, smul_zero]
  have hlim : Conv v (fun m => Algebra.norm K (y m).1) u := toInf_of_le fun m => by
    have h0 : Algebra.norm K (y m).1 ≠ 0 := ne_zero_of_eq v (m := 0) (hN m)
    rw [show u - Algebra.norm K (y m).1 = (u * (Algebra.norm K (y m).1)⁻¹ - 1) *
      Algebra.norm K (y m).1 by field_simp, v.map_mul, hN, add_zero]
    exact le_trans (WithTop.coe_le_coe.2 (by omega)) (y m).2.2
  have hzu : Algebra.norm K z = u := (conv_norm hv hL hz).unique hlim
  refine ⟨z, ?_, hzu⟩
  have hz0 : z ≠ 0 := by rintro rfl; exact hu0 (by rw [← hzu, Algebra.norm_zero])
  obtain ⟨M, hM⟩ := hz.eventually_val_eq hz0
  rw [← hM M le_rfl]; exact (y M).2.1

/-! ### Step 4: all norms -/

/-- Step 4. `x ≠ 0` is a norm if and only if `n` divides `v(x)`. -/
theorem norm_iff (hv : IsLocalField v) (hL : IsUnramified L hv) {x : K} (hx : x ≠ 0) :
    (∃ y : L, Algebra.norm K y = x) ↔ (finrank K L : ℤ) ∣ ord v x := by
  constructor
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := by rintro rfl; exact hx (Algebra.norm_zero)
    exact ⟨_, by rw [ord_norm hv hy, resDeg_of_isUnramified hv L hL]⟩
  · rintro ⟨m, hm⟩
    obtain ⟨π, hπ⟩ := hv.exists_unif
    obtain ⟨u, hu, hxu⟩ := hπ.exists_unit hx
    obtain ⟨y, -, hy⟩ := unit_norm hv hL hu
    refine ⟨algebraMap K L π ^ m * y, ?_⟩
    rw [map_mul, hy, hxu, hm, ← map_zpow₀, Algebra.norm_algebraMap, mul_comm (finrank K L : ℤ), zpow_mul,
      zpow_natCast]

/-- The norm as a homomorphism of the groups of nonzero elements. -/
noncomputable def normHom (K L : Type*) [Field K] [Field L] [Algebra K L] : Lˣ →* Kˣ :=
  Units.map (Algebra.norm K)

theorem mem_range_normHom (hv : IsLocalField v) (hL : IsUnramified L hv) (x : Kˣ) :
    x ∈ (normHom K L).range ↔ (finrank K L : ℤ) ∣ ord v (x : K) := by
  rw [← norm_iff hv hL x.ne_zero]
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by rintro rfl; exact x.ne_zero (hy ▸ Algebra.norm_zero)
    exact ⟨Units.mk0 y hy0, Units.ext hy⟩

/-! ### The statement -/

/-- **Norms in unramified extensions** (`nt.local-fields.norm.proof`), parts (a) and (b), for an
unramified extension `L / K` of degree `n`. The first part says that `Algebra.norm` is the product
over all conjugates. -/
theorem norm (hv : IsLocalField v) (hL : IsUnramified L hv) :
    (IsGalois K L ∧ ∀ y : L, algebraMap K L (Algebra.norm K y) = ∏ σ : L ≃ₐ[K] L, σ y) ∧
    -- (a)
    (∀ u : (𝒪 v)ˣ, ∃ y : (𝒪 (extVal L hv))ˣ,
      Algebra.norm K ((y : 𝒪 (extVal L hv)) : L) = ((u : 𝒪 v) : K)) ∧
    -- (b)
    (∀ x : K, x ≠ 0 → ((∃ y : L, Algebra.norm K y = x) ↔ (finrank K L : ℤ) ∣ ord v x)) ∧
    Nat.card (Kˣ ⧸ (normHom K L).range) = finrank K L ∧
    ∀ (π : K) (hπ : IsUnif v π) (c : Kˣ ⧸ (normHom K L).range),
      c ∈ Subgroup.zpowers (QuotientGroup.mk (Units.mk0 π hπ.ne_zero) : Kˣ ⧸ (normHom K L).range) := by
  have := isGalois hv hL
  have hgen (π : K) (hπ : IsUnif v π) (c : Kˣ ⧸ (normHom K L).range) : c ∈ Subgroup.zpowers
      (QuotientGroup.mk (Units.mk0 π hπ.ne_zero) : Kˣ ⧸ (normHom K L).range) := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨ord v (x : K), ?_⟩
    change (QuotientGroup.mk (Units.mk0 π hπ.ne_zero) : Kˣ ⧸ (normHom K L).range) ^ _ = _
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq, mem_range_normHom hv hL]
    have : ord v ((((Units.mk0 π hπ.ne_zero) ^ ord v (x : K))⁻¹ * x : Kˣ) : K) = 0 := by
      push_cast
      rw [Units.val_mk0, ord_mul v (inv_ne_zero (zpow_ne_zero _ hπ.ne_zero)) x.ne_zero,
        ord_inv v (zpow_ne_zero _ hπ.ne_zero), ord_zpow v hπ.ne_zero, hπ.ord_eq_one]
      ring
    rw [this]; exact dvd_zero _
  refine ⟨⟨this, fun y => Algebra.norm_eq_prod_automorphisms K y⟩, fun u => ?_,
    fun x hx => norm_iff hv hL hx, ?_, hgen⟩
  · obtain ⟨y, hy, hyu⟩ := unit_norm hv hL ((isUnit_iff v).1 u.isUnit)
    exact ⟨((isUnit_iff _ (x := ⟨y, hy.ge⟩)).2 hy).unit, hyu⟩
  · obtain ⟨π, hπ⟩ := hv.exists_unif
    rw [← orderOf_eq_card_of_forall_mem_zpowers (hgen π hπ)]
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_range_normHom hv hL]
      push_cast
      rw [Units.val_mk0, ord_pow v hπ.ne_zero, hπ.ord_eq_one, mul_one]
    · have h := pow_orderOf_eq_one (QuotientGroup.mk (Units.mk0 π hπ.ne_zero) :
        Kˣ ⧸ (normHom K L).range)
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_range_normHom hv hL] at h
      push_cast at h
      rw [Units.val_mk0, ord_pow v hπ.ne_zero, hπ.ord_eq_one, mul_one] at h
      exact_mod_cast h

end Arche.Lessons.LocalFields.Norm
