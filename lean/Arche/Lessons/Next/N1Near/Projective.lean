import Arche.Lessons.Next.N1Near.Idempotent
import Arche.Lessons.Next.N1Shape.Cover
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.LocalizedModule.Int
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Projective means free near every point, on finitely many pieces

Certificate for `ring.near.projective.proof`.  The pieces come from the repaired bases of an
idempotent matrix; conversely splittings over the pieces are glued with `∑ b_i f_i ^ m = 1`.
Mathlib's local criteria for finite, finitely presented and projective modules are not used.
-/

open Module Matrix
open Arche.Lessons.Next.N1Near.Idempotent
open Arche.Lessons.Next.N1Shape

namespace Arche.Lessons.Next.N1Near.Projective

variable {R : Type*} [CommRing R]

/-- Step 1 at one point: over `R_f` with `f = det W` the image of `E` is isomorphic to `M_f`, and the
first columns of `W` are a basis of it. -/
theorem piece {M : Type*} [AddCommGroup M] [Module R M] {n r : ℕ} {π : (Fin n → R) →ₗ[R] M}
    {σ : M →ₗ[R] (Fin n → R)} {E W : Matrix (Fin n) (Fin n) R} (hσ : π ∘ₗ σ = LinearMap.id)
    (hE : E.mulVecLin = σ ∘ₗ π) (h : E * W = W * ones R n r) :
    ∃ m : ℕ, Nonempty (Basis (Fin m) (Localization.Away W.det)
      (LocalizedModule (Submonoid.powers W.det) M)) := by
  let S := Submonoid.powers W.det
  let A := Localization S
  let ι : (Fin n → R) →ₗ[R] (Fin n → A) := .pi fun i => Algebra.linearMap R A ∘ₗ .proj i
  have : IsLocalizedModule S ι := inferInstance
  let mk := LocalizedModule.mkLinearMap S M
  let σ' : LocalizedModule S M →ₗ[A] (Fin n → A) :=
    LinearMap.extendScalarsOfIsLocalization S A (IsLocalizedModule.map S mk ι σ)
  let π' : (Fin n → A) →ₗ[A] LocalizedModule S M :=
    LinearMap.extendScalarsOfIsLocalization S A (IsLocalizedModule.map S ι mk π)
  have hs (x) : σ' (mk x) = ι (σ x) := IsLocalizedModule.map_apply S mk ι σ x
  have hp (x) : π' (ι x) = mk (π x) := IsLocalizedModule.map_apply S ι mk π x
  have h1 : π' ∘ₗ σ' = LinearMap.id := by
    apply LinearMap.restrictScalars_injective R
    apply IsLocalizedModule.linearMap_ext S mk mk
    refine LinearMap.ext fun x => ?_
    change π' (σ' (mk x)) = mk x
    rw [hs, hp, ← LinearMap.comp_apply π, hσ, LinearMap.id_apply]
  have h2 : (E.map (algebraMap R A)).mulVecLin = σ' ∘ₗ π' := by
    apply LinearMap.restrictScalars_injective R
    apply IsLocalizedModule.linearMap_ext S ι ι
    refine LinearMap.ext fun x => ?_
    change E.map (algebraMap R A) *ᵥ ι x = σ' (π' (ι x))
    rw [hp, hs, ← LinearMap.comp_apply σ, ← hE]
    exact funext fun j => (RingHom.map_mulVec (algebraMap R A) E x j).symm
  obtain ⟨V, V', -, g1, g2, g3⟩ := conjugate (algebraMap R A) h
    (IsLocalization.Away.algebraMap_isUnit W.det)
  obtain ⟨b, -⟩ := columns g1 g2 g3
  obtain ⟨e⟩ := retract σ' π' h1
  rw [h2] at b
  exact ⟨_, ⟨(b.map e.symm).reindex (Fintype.equivFin _)⟩⟩

/-- Step 1: from projective to finitely many free pieces. -/
theorem pieces (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] :
    ∃ (k : ℕ) (f : Fin k → R), Ideal.span (Set.range f) = ⊤ ∧ ∀ i, ∃ m : ℕ,
      Nonempty (Basis (Fin m) (Localization.Away (f i))
        (LocalizedModule (Submonoid.powers (f i)) M)) := by
  obtain ⟨n, π, σ, E, -, hσ, hE, hEE⟩ := image (R := R) (M := M)
  choose W hW h using fun P : PrimeSpectrum R => repaired E hEE P.asIdeal
  obtain ⟨J, c, hJ⟩ := Cover.sum_of_covers (fun P => (W P).det)
    ((Cover.covers_iff _).2 fun P => ⟨P, hW P⟩)
  refine ⟨J.card, fun i => (W (J.equivFin.symm i)).det, ?_, fun i => piece hσ hE (h _)⟩
  rw [Ideal.eq_top_iff_one, ← hJ]
  refine Ideal.sum_mem _ fun P hP => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
  exact ⟨J.equivFin ⟨P, hP⟩, by simp⟩

/-- Step 2: the powers of the `f_i` generate `R` too, because they have no common zero. -/
theorem powers {k : ℕ} {f : Fin k → R} (hf : Ideal.span (Set.range f) = ⊤) (m : ℕ) :
    ∃ b : Fin k → R, ∑ i, b i * f i ^ m = 1 := by
  obtain ⟨J, b, hb⟩ := Cover.sum_of_covers (fun i => f i ^ m) ((Cover.covers_iff _).2 fun P => by
    by_contra! hP
    refine P.isPrime.ne_top (top_le_iff.1 (hf ▸ Ideal.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    exact P.isPrime.mem_of_pow_mem m (hP i))
  refine ⟨fun i => if i ∈ J then b i else 0, ?_⟩
  simpa [ite_mul] using hb

/-- Step 2: the numerators of finitely many generators of a module of fractions. -/
theorem numerators (S : Submonoid R) (L : Type*) [AddCommGroup L] [Module R L]
    [Module.Finite (Localization S) (LocalizedModule S L)] :
    ∃ N : Submodule R L, N.FG ∧ ∀ x : L, ∃ s ∈ S, s • x ∈ N := by
  let mk := LocalizedModule.mkLinearMap S L
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := Localization S) (M := LocalizedModule S L)
  choose l hl using fun j => IsLocalizedModule.surj S mk (g j)
  let N := Submodule.span R (Set.range fun j => (l j).1)
  refine ⟨N, Submodule.fg_span (Set.finite_range _), fun x => ?_⟩
  have all (y : LocalizedModule S L) : ∃ s : S, ∃ u ∈ N, s • y = mk u := by
    have hy : y ∈ Submodule.span (Localization S) (Set.range g) := hg ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact ⟨(l j).2, (l j).1, Submodule.subset_span ⟨j, rfl⟩, hl j⟩
    | zero => exact ⟨1, 0, N.zero_mem, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨s, u, hu, hs⟩ := hy
      obtain ⟨t, v, hv, ht⟩ := hz
      refine ⟨s * t, (t : R) • u + (s : R) • v,
        N.add_mem (N.smul_mem _ hu) (N.smul_mem _ hv), ?_⟩
      rw [map_add, map_smul, map_smul, ← hs, ← ht, smul_add]
      simp only [Submonoid.smul_def, Submonoid.coe_mul, smul_smul, mul_comm]
    | smul a y _ hy =>
      obtain ⟨s, u, hu, hs⟩ := hy
      obtain ⟨⟨c, t⟩, hc⟩ := IsLocalization.surj S a
      refine ⟨t * s, c • u, N.smul_mem _ hu, ?_⟩
      have hc' : (t : R) • a = algebraMap R (Localization S) c := by
        rw [Algebra.smul_def, mul_comm]; exact hc
      rw [map_smul, ← hs]
      simp only [Submonoid.smul_def, Submonoid.coe_mul]
      rw [mul_smul, smul_comm (s : R) a y, ← smul_assoc, hc', algebraMap_smul]
  obtain ⟨s, u, hu, hs⟩ := all (mk x)
  have : mk ((s : R) • x) = mk u := by rw [map_smul]; exact hs
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists S mk).1 this
  refine ⟨t * s, S.mul_mem t.2 s.2, ?_⟩
  rw [mul_smul]
  exact (show (t : R) • (s : R) • x = (t : R) • u from ht) ▸ N.smul_mem _ hu

/-- Step 2: a module is finitely generated if all its pieces are. -/
theorem finite {k : ℕ} {f : Fin k → R} (hf : Ideal.span (Set.range f) = ⊤) (L : Type*)
    [AddCommGroup L] [Module R L]
    (h : ∀ i, Module.Finite (Localization.Away (f i))
      (LocalizedModule (Submonoid.powers (f i)) L)) : Module.Finite R L := by
  choose N hN hx using fun i => numerators (Submonoid.powers (f i)) L
  refine ⟨?_⟩
  suffices ⊤ = ⨆ i, N i by rw [this]; exact Submodule.fg_iSup _ hN
  refine (top_le_iff.1 fun x _ => ?_).symm
  have power (i : Fin k) : ∃ m : ℕ, f i ^ m • x ∈ ⨆ i, N i := by
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hx i x
    exact ⟨m, Submodule.mem_iSup_of_mem i hm⟩
  choose m hm using power
  obtain ⟨b, hb⟩ := powers hf (Finset.univ.sup m)
  rw [← one_smul R x, ← hb, Finset.sum_smul]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [← Nat.sub_add_cancel (Finset.le_sup (f := m) hi), pow_add, ← mul_assoc, mul_smul]
  exact Submodule.smul_mem _ _ (hm i)

/-- Step 3 at one piece: if `F_f → M_f` splits, then the fractions of the kernel are a quotient of
`F_f` and so finitely generated. -/
theorem kernel_piece {F M : Type*} [AddCommGroup F] [Module R F] [Module.Finite R F]
    [AddCommGroup M] [Module R M] (S : Submonoid R) (π : F →ₗ[R] M)
    (σ : LocalizedModule S M →ₗ[Localization S] LocalizedModule S F)
    (hσ : ∀ y, IsLocalizedModule.map S (LocalizedModule.mkLinearMap S F)
      (LocalizedModule.mkLinearMap S M) π (σ y) = y) :
    Module.Finite (Localization S) (LocalizedModule S (LinearMap.ker π)) := by
  let A := Localization S
  let mF := LocalizedModule.mkLinearMap S F
  let mM := LocalizedModule.mkLinearMap S M
  let mK := LocalizedModule.mkLinearMap S (LinearMap.ker π)
  let π' : LocalizedModule S F →ₗ[A] LocalizedModule S M :=
    LinearMap.extendScalarsOfIsLocalization S A (IsLocalizedModule.map S mF mM π)
  let i' : LocalizedModule S (LinearMap.ker π) →ₗ[A] LocalizedModule S F :=
    LinearMap.extendScalarsOfIsLocalization S A
      (IsLocalizedModule.map S mK mF (LinearMap.ker π).subtype)
  have inj : Function.Injective i' :=
    IsLocalizedModule.map_injective S mK mF _ (Submodule.subtype_injective _)
  have exact : Function.Exact i' π' :=
    IsLocalizedModule.map_exact S mK mF mM _ _ (LinearMap.exact_subtype_ker_map π)
  -- `y ↦ y - σ π y` maps `F_f` onto the kernel
  let ρ : LocalizedModule S F →ₗ[A] LinearMap.range i' :=
    (LinearMap.id - σ ∘ₗ π').codRestrict _ fun y => (exact _).1 (by
      change π' (y - σ (π' y)) = 0
      rw [map_sub, sub_eq_zero]
      exact (hσ _).symm)
  have onto : Function.Surjective ρ := by
    rintro ⟨y, hy⟩
    refine ⟨y, Subtype.ext ?_⟩
    change y - σ (π' y) = y
    rw [(exact y).2 hy, map_zero, sub_zero]
  exact Module.Finite.of_surjective
    ((LinearEquiv.ofInjective i' inj).symm.toLinearMap ∘ₗ ρ)
    ((LinearEquiv.ofInjective i' inj).symm.surjective.comp onto)

/-- Step 4: one element of `S` kills finitely many elements that are `0` as fractions. -/
theorem killer (S : Submonoid R) {L : Type*} [AddCommGroup L] [Module R L] {ι : Type*} [Finite ι]
    (y : ι → L) (hy : ∀ i, LocalizedModule.mkLinearMap S L (y i) = 0) :
    ∃ s ∈ S, ∀ i, s • y i = 0 := by
  classical
  have := Fintype.ofFinite ι
  choose s hs using fun i => (IsLocalizedModule.eq_zero_iff S (LocalizedModule.mkLinearMap S L)).1
    (hy i)
  refine ⟨∏ i, (s i : R), S.prod_mem fun i _ => (s i).2, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
  exact (congrArg _ (hs i)).trans (smul_zero _)

/-- Step 4: a splitting over `R_f` gives a linear map `τ : M → R^n` with `π τ = f ^ m`. -/
theorem almost {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ} (f : R)
    (π : (Fin n → R) →ₗ[R] M) (hπ : Function.Surjective π) (hK : (LinearMap.ker π).FG)
    (σ : LocalizedModule (Submonoid.powers f) M →ₗ[Localization.Away f]
      LocalizedModule (Submonoid.powers f) (Fin n → R))
    (hσ : ∀ y, IsLocalizedModule.map (Submonoid.powers f)
      (LocalizedModule.mkLinearMap (Submonoid.powers f) (Fin n → R))
      (LocalizedModule.mkLinearMap (Submonoid.powers f) M) π (σ y) = y) :
    ∃ (m : ℕ) (τ : M →ₗ[R] (Fin n → R)), ∀ x, π (τ x) = f ^ m • x := by
  let S := Submonoid.powers f
  let mF := LocalizedModule.mkLinearMap S (Fin n → R)
  let mM := LocalizedModule.mkLinearMap S M
  let x (j : Fin n) : M := π (Pi.single j 1)
  have hx (c : Fin n → R) : π c = ∑ j, c j • x j := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  -- the numerators `z_j` of `f^m σ(x_j)`
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalizedModule.exist_integer_multiples_of_finite S mF
    fun j => σ (mM (x j))
  choose z hz using hm
  change ∀ j, mF (z j) = f ^ m • σ (mM (x j)) at hz
  -- a power of `f` kills `∑ c_j z_j` for the generators `c` of `K`
  obtain ⟨T, hT⟩ := hK
  have rel (c : T) : mF (∑ j, c.1 j • z j) = 0 := by
    have hc : π c.1 = 0 := by
      have : c.1 ∈ LinearMap.ker π := hT ▸ Submodule.subset_span c.2
      exact this
    have hs (r : R) (y) : σ (r • y) = r • σ y := LinearMap.map_smul_of_tower σ r y
    calc mF (∑ j, c.1 j • z j) = ∑ j, c.1 j • f ^ m • σ (mM (x j)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hz]
      _ = f ^ m • σ (mM (∑ j, c.1 j • x j)) := by
          rw [map_sum, map_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hs, smul_comm]
      _ = 0 := by rw [← hx, hc, map_zero, map_zero, smul_zero]
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := killer S _ rel
  -- a power of `f` kills `π(z_j) - f^m x_j`
  have dif (j) : mM (π (z j) - f ^ m • x j) = 0 := by
    rw [map_sub, map_smul, ← IsLocalizedModule.map_apply S mF mM π, hz, map_smul, hσ, sub_self]
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := killer S _ dif
  -- the new `z_j` and the new `m`
  let z' (j) := f ^ (p + q) • z j
  have rel' (c : Fin n → R) (hc : c ∈ T) : ∑ j, c j • z' j = 0 := by
    have : ∑ j, c j • z' j = f ^ q • f ^ p • ∑ j, c j • z j := by
      rw [smul_smul, ← pow_add, add_comm q p, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    rw [this]
    exact (congrArg _ (hp ⟨c, hc⟩)).trans (smul_zero _)
  have val (j) : π (z' j) = f ^ (p + q + m) • x j := by
    have : f ^ q • π (z j) = f ^ q • f ^ m • x j := by
      rw [← sub_eq_zero, ← smul_sub]; exact hq j
    rw [map_smul, pow_add, mul_smul, this, smul_smul, smul_smul, ← pow_add, ← pow_add]
  -- the linear map with `x_j ↦ z_j`, by generators and relations
  let η : (Fin n → R) →ₗ[R] (Fin n → R) := Fintype.linearCombination R z'
  have hη : LinearMap.ker π ≤ LinearMap.ker η := by
    rw [← hT, Submodule.span_le]
    exact fun c hc => by simpa [η, Fintype.linearCombination_apply] using rel' c hc
  let τ : M →ₗ[R] (Fin n → R) :=
    (LinearMap.ker π).liftQ η hη ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  have hτ (c) : τ (π c) = ∑ j, c j • z' j := by
    have : (π.quotKerEquivOfSurjective hπ).symm (π c) = Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    change (LinearMap.ker π).liftQ η hη ((π.quotKerEquivOfSurjective hπ).symm (π c)) = _
    rw [this]
    exact Fintype.linearCombination_apply R z' c
  refine ⟨p + q + m, τ, fun y => ?_⟩
  obtain ⟨c, rfl⟩ := hπ y
  rw [hτ, map_sum, hx, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, val, smul_comm]

/-- Steps 2 to 5: from free pieces to projective. -/
theorem glue {M : Type*} [AddCommGroup M] [Module R M] {k : ℕ} {f : Fin k → R}
    (hf : Ideal.span (Set.range f) = ⊤)
    (h : ∀ i, ∃ m : ℕ, Nonempty (Basis (Fin m) (Localization.Away (f i))
      (LocalizedModule (Submonoid.powers (f i)) M))) :
    Module.Finite R M ∧ Module.Projective R M := by
  -- Step 2
  have fin : Module.Finite R M := finite hf M fun i => by
    obtain ⟨m, ⟨b⟩⟩ := h i
    exact Module.Finite.of_basis b
  refine ⟨fin, ?_⟩
  -- Step 3
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R M
  have split (i) : ∃ σ : LocalizedModule (Submonoid.powers (f i)) M →ₗ[Localization.Away (f i)]
      LocalizedModule (Submonoid.powers (f i)) (Fin n → R),
      ∀ y, IsLocalizedModule.map (Submonoid.powers (f i))
        (LocalizedModule.mkLinearMap (Submonoid.powers (f i)) (Fin n → R))
        (LocalizedModule.mkLinearMap (Submonoid.powers (f i)) M) π (σ y) = y := by
    obtain ⟨m, ⟨b⟩⟩ := h i
    let π' := LinearMap.extendScalarsOfIsLocalization (Submonoid.powers (f i))
      (Localization.Away (f i)) (IsLocalizedModule.map (Submonoid.powers (f i))
        (LocalizedModule.mkLinearMap (Submonoid.powers (f i)) (Fin n → R))
        (LocalizedModule.mkLinearMap (Submonoid.powers (f i)) M) π)
    have onto : Function.Surjective π' := IsLocalizedModule.map_surjective _ _ _ _ hπ
    choose u hu using fun j => onto (b j)
    refine ⟨b.constr (Localization.Away (f i)) u, fun y => ?_⟩
    have : π' ∘ₗ b.constr (Localization.Away (f i)) u = LinearMap.id :=
      b.ext fun j => by rw [LinearMap.comp_apply, Basis.constr_basis, hu, LinearMap.id_apply]
    exact LinearMap.congr_fun this y
  choose σ hσ using split
  have hK : (LinearMap.ker π).FG := by
    have := finite hf (LinearMap.ker π) fun i => kernel_piece _ π (σ i) (hσ i)
    exact Module.Finite.iff_fg.1 this
  -- Step 4
  choose m τ hτ using fun i => almost (f i) π hπ hK (σ i) (hσ i)
  -- Step 5
  let N := Finset.univ.sup m
  obtain ⟨b, hb⟩ := powers hf N
  let T : M →ₗ[R] (Fin n → R) := ∑ i, (b i * f i ^ (N - m i)) • τ i
  refine Module.Projective.of_split T π (LinearMap.ext fun x => ?_)
  rw [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.id_apply]
  calc ∑ i, π (((b i * f i ^ (N - m i)) • τ i) x) = ∑ i, (b i * f i ^ N) • x := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [LinearMap.smul_apply, map_smul, hτ, smul_smul, mul_assoc, ← pow_add,
          Nat.sub_add_cancel (Finset.le_sup (f := m) hi)]
    _ = x := by rw [← Finset.sum_smul, hb, one_smul]

/-- `ring.near.projective.proof`. -/
theorem projective (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :
    (Module.Finite R M ∧ Module.Projective R M) ↔
      ∃ (k : ℕ) (f : Fin k → R), Ideal.span (Set.range f) = ⊤ ∧ ∀ i, ∃ m : ℕ,
        Nonempty (Basis (Fin m) (Localization.Away (f i))
          (LocalizedModule (Submonoid.powers (f i)) M)) :=
  ⟨fun ⟨_, _⟩ => pieces M, fun ⟨_, _, hf, h⟩ => glue hf h⟩

end Arche.Lessons.Next.N1Near.Projective
