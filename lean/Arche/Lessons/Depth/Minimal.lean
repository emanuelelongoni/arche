import Arche.Lessons.Depth.SharedB
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

namespace Arche.Lessons.Depth.Minimal
open IsLocalRing TensorProduct Arche.Lessons.Depth.SharedB
universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- A resolution by free modules of finite rank is minimal if `∂(Fᵢ₊₁) ⊆ 𝔪 Fᵢ` for all `i`. -/
structure IsMinimal (F : Res R M) : Prop where
  free : ∀ i, Module.Free R (F.X i)
  finite : ∀ i, Module.Finite R (F.X i)
  small : ∀ i, LinearMap.range (F.d i) ≤ maximalIdeal R • (⊤ : Submodule R (F.X i))

/-- The coordinates of an element of `𝔪F` are in `𝔪`. -/
lemma coord_small {ι : Type*} (w : Module.Basis ι R M) {z : M}
    (hz : z ∈ maximalIdeal R • (⊤ : Submodule R M)) (t : ι) : w.repr z t ∈ maximalIdeal R := by
  induction hz using Submodule.smul_induction_on' with
  | smul r hr n _ => simpa using Ideal.mul_mem_right _ _ hr
  | add x _ y _ hx hy => simpa using add_mem hx hy

-- Step 1. The first cover: a basis of `M/𝔪M`, lifted with Nakayama's lemma.
lemma cover [Module.Finite R M] : ∃ (b : ℕ) (f : (Fin b → R) →ₗ[R] M), Function.Surjective f ∧
    LinearMap.ker f ≤ maximalIdeal R • (⊤ : Submodule R (Fin b → R)) := by
  let := Ideal.Quotient.field (maximalIdeal R)
  let V := M ⧸ (maximalIdeal R • (⊤ : Submodule R M))
  have : Module.Finite (R ⧸ maximalIdeal R) V := .of_restrictScalars_finite R _ _
  let b := Module.finBasis (R ⧸ maximalIdeal R) V
  choose y hy using fun i => Submodule.mkQ_surjective (maximalIdeal R • (⊤ : Submodule R M)) (b i)
  let f := Fintype.linearCombination R y
  have hf (a : Fin _ → R) : Submodule.mkQ _ (f a) = ∑ i, Ideal.Quotient.mk (maximalIdeal R) (a i) • b i := by
    rw [Fintype.linearCombination_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hy]; rfl
  refine ⟨_, f, ?_, fun a ha => ?_⟩
  · rw [← LinearMap.range_eq_top, eq_top_iff]
    refine Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal R) Module.Finite.fg_top
      (ringJacobson_eq_maximalIdeal R).ge fun m _ => ?_
    choose a ha using fun i => Ideal.Quotient.mk_surjective (b.repr (Submodule.mkQ _ m) i)
    have e : Submodule.mkQ (maximalIdeal R • (⊤ : Submodule R M)) (m - f a) = 0 := by
      rw [map_sub, hf, sub_eq_zero]
      simp only [ha]; exact (b.sum_repr _).symm
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at e
    exact Submodule.mem_sup.mpr ⟨f a, ⟨a, rfl⟩, _, e, by abel⟩
  · have z := hf a
    rw [LinearMap.mem_ker.mp ha, map_zero] at z
    have c := Fintype.linearIndependent_iff.mp b.linearIndependent _ z.symm
    have : a = ∑ i, a i • Pi.single i (1 : R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (Ideal.Quotient.eq_zero_iff_mem.mp (c i)) trivial

/-- The finitely generated modules, as the states of the construction. -/
structure Stage (R : Type u) [CommRing R] where
  N : ModuleCat.{u} R
  fin : Module.Finite R N

section Construction
variable [IsNoetherianRing R]

noncomputable def rank (s : Stage R) : ℕ := have := s.fin; (cover (R := R) (M := s.N)).choose

noncomputable def map (s : Stage R) : (Fin (rank s) → R) →ₗ[R] s.N :=
  have := s.fin; (cover (R := R) (M := s.N)).choose_spec.choose

omit [IsNoetherianRing R] in
lemma map_surj (s : Stage R) : Function.Surjective (map s) :=
  have := s.fin; (cover (R := R) (M := s.N)).choose_spec.choose_spec.1

omit [IsNoetherianRing R] in
lemma map_ker (s : Stage R) :
    LinearMap.ker (map s) ≤ maximalIdeal R • (⊤ : Submodule R (Fin (rank s) → R)) :=
  have := s.fin; (cover (R := R) (M := s.N)).choose_spec.choose_spec.2

/-- The kernel of the cover is finitely generated, because `R` is Noetherian. -/
noncomputable def next (s : Stage R) : Stage R := ⟨ModuleCat.of R (LinearMap.ker (map s)), inferInstance⟩

noncomputable def stage (s : Stage R) : ℕ → Stage R
  | 0 => s
  | i + 1 => next (stage s i)

/-- Step 1. Continue with the kernel. -/
noncomputable def resolution (s : Stage R) : Res R s.N where
  X i := ModuleCat.of R (Fin (rank (stage s i)) → R)
  d i := (LinearMap.ker (map (stage s i))).subtype ∘ₗ map (stage s (i + 1))
  ε := map s
  surj := map_surj s
  exact₀ x := by
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := map_surj (stage s 1) ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩; exact (map (stage s 1) y).2
  exact i x := by
    have z : (LinearMap.ker (map (stage s i))).subtype (map (stage s (i + 1)) x) = 0 ↔
        map (stage s (i + 1)) x = 0 := Submodule.coe_eq_zero
    refine z.trans ⟨fun hx => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := map_surj (stage s (i + 2)) ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩; exact (map (stage s (i + 2)) y).2
  proj i := inferInstanceAs (Module.Projective R (Fin _ → R))

end Construction

/-- Step 1, the first half of (a): there is a minimal resolution. -/
theorem existsMinimal [IsNoetherianRing R] [Module.Finite R M] : ∃ F : Res R M, IsMinimal F :=
  let s : Stage R := ⟨ModuleCat.of R M, ‹_›⟩
  ⟨resolution s, {
    free := fun i => inferInstanceAs (Module.Free R (Fin (rank (stage s i)) → R))
    finite := fun i => inferInstanceAs (Module.Finite R (Fin (rank (stage s i)) → R))
    small := fun i => by
      rintro _ ⟨x, rfl⟩
      exact map_ker (stage s i) (map (stage s (i + 1)) x).2 }⟩

-- Step 1. All maps of `F ⊗ k` are zero.
lemma tensor_zero {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (h : LinearMap.range f ≤ maximalIdeal R • (⊤ : Submodule R B)) :
    f.rTensor (ResidueField R) = 0 := by
  refine TensorProduct.ext' fun a c => ?_
  have hb : ∀ b ∈ maximalIdeal R • (⊤ : Submodule R B), b ⊗ₜ[R] c = 0 := fun b hb => by
    induction hb using Submodule.smul_induction_on' with
    | smul r hr n _ =>
      have : r • c = 0 := by
        rw [Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff r).mpr hr, zero_mul]
      rw [smul_tmul, this, tmul_zero]
    | add x _ y _ hx hy => rw [add_tmul, hx, hy, add_zero]
  exact hb _ (h ⟨a, rfl⟩)

/-- Step 1, the second half of (a): `Tor_i(M, k) ≅ k^r` with the rank `r` of `F_i`. -/
theorem torOfMinimal (F : Res R M) (hF : IsMinimal F) (i : ℕ) :
    Nonempty (tor R i M (ResidueField R) ≃ₗ[R] (Fin (Module.finrank R (F.X i)) → ResidueField R)) := by
  have := hF.free i
  have := hF.finite i
  obtain ⟨e⟩ := F.tor_of_zero (ResidueField R) (fun j => tensor_zero _ (hF.small j)) i
  exact ⟨e ≪≫ₗ TensorProduct.comm _ _ _ ≪≫ₗ
    (Module.finBasis R (F.X i)).equivFun.lTensor (ResidueField R) ≪≫ₗ
      TensorProduct.piScalarRight R R (ResidueField R) _⟩

/-- The rank of `F_i` is the dimension of `Tor_i(M, k)` over `k`, for the only structure of a
vector space on it that is compatible with the action of `R`. -/
theorem rankOfMinimal (F : Res R M) (hF : IsMinimal F) (i : ℕ)
    [Module (ResidueField R) (tor R i M (ResidueField R))]
    [IsScalarTower R (ResidueField R) (tor R i M (ResidueField R))] :
    Module.finrank (ResidueField R) (tor R i M (ResidueField R)) = Module.finrank R (F.X i) := by
  obtain ⟨e⟩ := torOfMinimal F hF i
  rw [(e.extendScalarsOfSurjective residue_surjective).finrank_eq]
  simp

-- Step 2. `Tor_i(M, k) = 0` means `F_i = 0`.
lemma tor_zero_iff_term (F : Res R M) (hF : IsMinimal F) (i : ℕ) :
    Subsingleton (tor R i M (ResidueField R)) ↔ Subsingleton (F.X i) := by
  have := hF.free i
  have := hF.finite i
  obtain ⟨e⟩ := torOfMinimal F hF i
  rw [e.toEquiv.subsingleton_congr, (Module.finBasis R (F.X i)).equivFun.toEquiv.subsingleton_congr]
  rcases Nat.eq_zero_or_pos (Module.finrank R (F.X i)) with h | h
  · rw [h]; exact ⟨fun _ => inferInstance, fun _ => inferInstance⟩
  · have : Nonempty (Fin (Module.finrank R (F.X i))) := ⟨⟨0, h⟩⟩
    exact iff_of_false (not_subsingleton _) (not_subsingleton _)

/-- ring.depth.minimal (b), step 2: `pd M ≤ n`, `Tor_{n+1}(M, k) = 0` and `F_{n+1} = 0` are
equivalent, for each minimal resolution. -/
theorem dimensionByTor (F : Res R M) (hF : IsMinimal F) (n : ℕ) :
    (pd R M ≤ n ↔ Subsingleton (tor R (n + 1) M (ResidueField R))) ∧
      (pd R M ≤ n ↔ Subsingleton (F.X (n + 1))) := by
  have one : pd R M ≤ n → Subsingleton (tor R (n + 1) M (ResidueField R)) := fun h =>
    (F.tor_zero_iff _ n).mpr (F.exact_of_pd _ n h)
  have two := tor_zero_iff_term F hF (n + 1)
  have three := F.pd_le n
  exact ⟨⟨one, fun h => three (two.mp h)⟩, ⟨fun h => two.mp (one h), three⟩⟩

/-- ring.depth.minimal (b), the last sentence: the case `n = 0`. -/
theorem freeOfProjective [IsNoetherianRing R] [Module.Finite R M] [Module.Projective R M] :
    Module.Free R M := by
  obtain ⟨F, hF⟩ := existsMinimal (R := R) (M := M)
  have h : Subsingleton (F.X 1) := (dimensionByTor F hF 0).2.mp (pd_zero.mpr inferInstance)
  have := hF.free 0
  have inj : Function.Injective F.ε := (injective_iff_map_eq_zero _).mpr fun x hx => by
    obtain ⟨y, rfl⟩ := (F.exact₀ x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  exact .of_equiv (LinearEquiv.ofBijective F.ε ⟨inj, F.surj⟩)

omit [IsLocalRing R] in
-- Step 3. One shift along `0 → K → P → N → 0` with `P` projective.
lemma shift_right (F : Res R M) {P N : Type u} [AddCommGroup P] [Module R P] [AddCommGroup N]
    [Module R N] [Module.Projective R P] (p : P →ₗ[R] N) (hp : Function.Surjective p) (j : ℕ)
    (h : Function.Exact ((F.d (j + 1)).rTensor (LinearMap.ker p))
      ((F.d j).rTensor (LinearMap.ker p))) :
    Function.Exact ((F.d (j + 2)).rTensor N) ((F.d (j + 1)).rTensor N) := by
  have := F.proj j
  have e : Function.Exact ((F.d (j + 2)).rTensor P) ((F.d (j + 1)).rTensor P) :=
    Module.Flat.rTensor_exact P (F.exact (j + 1))
  have inj : Function.Injective ((LinearMap.ker p).subtype.lTensor (F.X j)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (LinearMap.ker p).injective_subtype
  exact exact_second _ _ (F.d j) (LinearMap.ker p).subtype p hp
    (LinearMap.exact_subtype_ker_map p) (F.exact j).linearMap_comp_eq_zero
    (F.exact (j + 1)).linearMap_comp_eq_zero e h inj

omit [IsLocalRing R] in
/-- Step 3. The symmetry of `Tor`, in the form that is used: if `N` has a projective resolution of
length `n`, then `F ⊗ N` is exact in the degrees above `n`. -/
lemma exact_of_pd_right (F : Res R M) (N : Type u) [AddCommGroup N] [Module R N] (n : ℕ)
    (h : pd R N ≤ n) (i : ℕ) (hi : n ≤ i) :
    Function.Exact ((F.d (i + 1)).rTensor N) ((F.d i).rTensor N) := by
  induction n generalizing N i with
  | zero => have := pd_zero.mp h; exact Module.Flat.rTensor_exact N (F.exact i)
  | succ n ih =>
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    let p : (N →₀ R) →ₗ[R] N := Finsupp.linearCombination R id
    have hp : Function.Surjective p := Finsupp.linearCombination_id_surjective R N
    exact shift_right F p hp j (ih _ ((pd_ker p hp n).mp h) j (by omega))

/-- ring.depth.minimal (c), step 3. -/
theorem dimensionOfResidueField [IsNoetherianRing R] [Module.Finite R M] :
    pd R M ≤ pd R (ResidueField R) := by
  refine pd_mono (fun h => (not_subsingleton (ResidueField R) h).elim) fun n h => ?_
  obtain ⟨F, hF⟩ := existsMinimal (R := R) (M := M)
  exact (dimensionByTor F hF n).1.mpr
    ((F.tor_zero_iff _ n).mpr (exact_of_pd_right F (ResidueField R) n h n le_rfl))

section Quotient
omit [IsLocalRing R]
variable (x : R)

/-- `M/xM` as a module over `R/(x)`. -/
abbrev Bar (M : Type u) [AddCommGroup M] [Module R M] : Type u :=
  M ⧸ (Ideal.span {x} • (⊤ : Submodule R M))

variable {x}

lemma timesInjective (hx : IsSMulRegular M x) :
    Function.Injective ((LinearMap.lsmul R R x).lTensor M) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  have key : ∀ z : M ⊗[R] R, TensorProduct.rid R M ((LinearMap.lsmul R R x).lTensor M z)
      = x • TensorProduct.rid R M z := fun z => by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
    | tmul m r => simp [mul_smul]
  have := key z
  rw [hz, map_zero] at this
  exact (TensorProduct.rid R M).injective ((hx.right_eq_zero_of_smul this.symm).trans (map_zero _).symm)

lemma timesExact : Function.Exact (LinearMap.lsmul R R x) (Submodule.mkQ (Ideal.span {x})) := by
  intro r
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

/-- Step 4. `F ⊗ R/(x)` is a resolution of `M ⊗ R/(x)` over `R/(x)`. The exactness in the degrees
`i ≥ 1` is the long exact sequence of `0 → R → R → R/(x) → 0`, whose first map is
multiplication by `x`. -/
noncomputable def reduce (F : Res R M) (hR : IsSMulRegular R x) (hM : IsSMulRegular M x) :
    Res (R ⧸ Ideal.span {x}) ((R ⧸ Ideal.span {x}) ⊗[R] M) where
  X i := ModuleCat.of _ ((R ⧸ Ideal.span {x}) ⊗[R] F.X i)
  d i := (F.d i).baseChange _
  ε := F.ε.baseChange _
  surj := LinearMap.lTensor_surjective _ F.surj
  exact₀ := lTensor_exact _ F.exact₀ F.surj
  exact i := by
    change Function.Exact ((F.d (i + 1)).lTensor _) ((F.d i).lTensor _)
    rw [← LinearMap.rTensor_exact_iff_lTensor_exact]
    have flat (i : ℕ) : Function.Exact ((F.d (i + 1)).rTensor R) ((F.d i).rTensor R) :=
      Module.Flat.rTensor_exact R (F.exact i)
    cases i with
    | zero =>
      exact exact_second _ _ F.ε _ _ (Submodule.mkQ_surjective _) timesExact
        F.exact₀.linearMap_comp_eq_zero (F.exact 0).linearMap_comp_eq_zero (flat 0)
        (Module.Flat.rTensor_exact R F.exact₀) (timesInjective hM)
    | succ i =>
      have := F.proj i
      exact exact_second _ _ (F.d i) _ _ (Submodule.mkQ_surjective _) timesExact
        (F.exact i).linearMap_comp_eq_zero (F.exact (i + 1)).linearMap_comp_eq_zero (flat _)
        (flat i) (Module.Flat.lTensor_preserves_injective_linearMap _ hR)
  proj i := by
    have := F.proj i
    exact inferInstanceAs (Module.Projective (R ⧸ Ideal.span {x}) (_ ⊗[R] F.X i))

lemma barEquiv : Nonempty (((R ⧸ Ideal.span {x}) ⊗[R] M) ≃ₗ[R ⧸ Ideal.span {x}] Bar x M) :=
  ⟨(TensorProduct.quotTensorEquivQuotSMul M (Ideal.span {x})).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective⟩

end Quotient

/-- ring.depth.minimal (d), step 4. -/
theorem dimensionOfQuotient [IsNoetherianRing R] [Module.Finite R M] {x : R}
    (_ : x ∈ maximalIdeal R) (hR : IsSMulRegular R x) (hM : IsSMulRegular M x) :
    pd (R ⧸ Ideal.span {x}) (Bar x M) ≤ pd R M := by
  refine pd_mono (fun _ => inferInstance) fun n h => ?_
  obtain ⟨F, hF⟩ := existsMinimal (R := R) (M := M)
  have : Subsingleton (F.X (n + 1)) := (dimensionByTor F hF n).2.mp h
  obtain ⟨e⟩ := barEquiv (x := x) (M := M)
  rw [← pd_congr e]
  exact (reduce F hR hM).pd_le n
    (inferInstanceAs (Subsingleton ((R ⧸ Ideal.span {x}) ⊗[R] F.X (n + 1))))

/-- ring.depth.minimal.proof, all parts. (a) A minimal resolution exists, and for each of them the
rank of `F_i` is the dimension of `Tor_i(M, k)`; (b) the three conditions for `pd M ≤ n`, and
projective modules are free; (c) `pd M ≤ pd k`; (d) `pd M/xM ≤ pd M`, on the left over `R/(x)`. -/
theorem minimal [IsNoetherianRing R] [Module.Finite R M] :
    ((∃ F : Res R M, IsMinimal F) ∧ ∀ F : Res R M, IsMinimal F → ∀ i,
      Nonempty (tor R i M (ResidueField R) ≃ₗ[R]
        (Fin (Module.finrank R (F.X i)) → ResidueField R)) ∧
      ∀ [Module (ResidueField R) (tor R i M (ResidueField R))]
        [IsScalarTower R (ResidueField R) (tor R i M (ResidueField R))],
        Module.finrank (ResidueField R) (tor R i M (ResidueField R)) =
          Module.finrank R (F.X i)) ∧
    ((∀ n : ℕ, (pd R M ≤ n ↔ Subsingleton (tor R (n + 1) M (ResidueField R))) ∧
      ∀ F : Res R M, IsMinimal F → (pd R M ≤ n ↔ Subsingleton (F.X (n + 1)))) ∧
      (Module.Projective R M → Module.Free R M)) ∧
    pd R M ≤ pd R (ResidueField R) ∧
    ∀ x ∈ maximalIdeal R, IsSMulRegular R x → IsSMulRegular M x →
      pd (R ⧸ Ideal.span {x}) (Bar x M) ≤ pd R M := by
  refine ⟨⟨existsMinimal, fun F hF i => ⟨torOfMinimal F hF i, rankOfMinimal F hF i⟩⟩,
    ⟨fun n => ⟨?_, fun F hF => (dimensionByTor F hF n).2⟩, fun _ => freeOfProjective⟩,
    dimensionOfResidueField, fun x hx => dimensionOfQuotient hx⟩
  obtain ⟨F, hF⟩ := existsMinimal (R := R) (M := M)
  exact (dimensionByTor F hF n).1

end Arche.Lessons.Depth.Minimal
