import Arche.Lessons.ModularRepresentations.PGroups
import Arche.Lessons.ModularRepresentations.Relative

namespace Arche.Lessons.ModularRepresentations.FiniteType

open MonoidAlgebra Module Shared Relative Polynomial
open scoped DirectSum
noncomputable section
universe u v w

/-! ### Step 1: modules of a cyclic p-group -/
section Cyclic
variable (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p] {P : Type v} [Group P] [Finite P]
  (g : P)

/-- The map `x ↦ g - 1` from `K[x]` to `K[P]`. -/
def θ : K[X] →ₐ[K] MonoidAlgebra K P := aeval (single g 1 - 1)

variable {g} (hg : ∀ x, x ∈ Subgroup.zpowers g)

include hg in
omit [Finite P] in
/-- The powers of `g - 1` span `K[P]`. -/
theorem θ_surjective [Finite P] : Function.Surjective (θ K g) := by
  intro x
  change x ∈ (θ K g).range
  have hx : (single g 1 : MonoidAlgebra K P) ∈ (θ K g).range := ⟨X + 1, by simp [θ]⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | single h a =>
    obtain ⟨n, rfl⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg h)
    have e : (single (g ^ n) a : MonoidAlgebra K P) = a • single g 1 ^ n := by
      rw [single_pow, one_pow, smul_single, smul_eq_mul, mul_one]
    change single (g ^ n) a ∈ _
    rw [e]
    exact Subalgebra.smul_mem _ (pow_mem hx n) a

variable (g) in
/-- `(g - 1)^q = g^q - 1 = 0`. -/
theorem θ_X_pow (hP : IsPGroup p P) : θ K g (X ^ Nat.card P) = 0 := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
  have : CharP (MonoidAlgebra K P) p :=
    charP_of_injective_algebraMap (algebraMap K (MonoidAlgebra K P)).injective p
  rw [map_pow, θ, aeval_X, hn, sub_pow_char_pow_of_commute (p := p) (h := Commute.one_right _),
    single_pow, one_pow, one_pow, ← hn, pow_card_eq_one', one_def, sub_self]

/-- `K[x]/(x^j)`. -/
abbrev Q (j : ℕ) := K[X] ⧸ Ideal.span {(X : K[X]) ^ j}

theorem finrank_Q (j : ℕ) : finrank K (Q K j) = j := by
  rw [finrank_quotient_span_eq_natDegree, natDegree_X_pow]

instance (j : ℕ) : FiniteDimensional K (Q K j) :=
  (Polynomial.monic_X_pow j).finite_quotient

include hg in
/-- The isomorphism `K[x]/(x^q) ≅ K[P]`: the dimensions are equal. So each `K[x]/(x^j)` with
`j ≤ q` is a quotient of `K[P]`, in which `g - 1` becomes `x`. -/
theorem exists_quot (hP : IsPGroup p P) : ∃ ψ : ∀ j : Fin (Nat.card P + 1), MonoidAlgebra K P →ₐ[K] Q K j,
    ∀ j f, ψ j (θ K g f) = Ideal.Quotient.mk _ f := by
  let q := Nat.card P
  let e : Q K q →ₐ[K] MonoidAlgebra K P := Ideal.Quotient.liftₐ _ (θ K g) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, θ_X_pow p K g hP, mul_zero]
  have he (f) : e (Ideal.Quotient.mk _ f) = θ K g f := rfl
  have sur : Function.Surjective e := fun y => by
    obtain ⟨f, rfl⟩ := θ_surjective K hg y
    exact ⟨_, he f⟩
  have dim : finrank K (Q K q) = finrank K (MonoidAlgebra K P) := by
    have := Fintype.ofFinite P
    rw [finrank_Q, (MonoidAlgebra.coeffLinearEquiv K).finrank_eq, finrank_finsupp_self,
      ← Nat.card_eq_fintype_card]
  have inj : Function.Injective e :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := e.toLinearMap) dim).mpr sur
  let E := AlgEquiv.ofBijective e ⟨inj, sur⟩
  have le (j : Fin (q + 1)) : Ideal.span {(X : K[X]) ^ q} ≤ Ideal.span {(X : K[X]) ^ j.val} :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow X (Nat.lt_succ_iff.mp j.2))
  refine ⟨fun j => (Ideal.Quotient.factorₐ K (le j)).comp E.symm.toAlgHom, fun j f => ?_⟩
  have : E.symm (θ K g f) = Ideal.Quotient.mk _ f := by
    rw [AlgEquiv.symm_apply_eq]; exact (he f).symm
  change Ideal.Quotient.factorₐ K (le j) (E.symm _) = _
  rw [this]
  rfl

/-- An algebra `B` as a module over `A` through a homomorphism `A → B`. -/
def Via {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B] (_ : A →ₐ[K] B) := B

section Via
variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B] (ψ : A →ₐ[K] B)
instance : AddCommGroup (Via ψ) := inferInstanceAs (AddCommGroup B)
instance : Module K (Via ψ) := inferInstanceAs (Module K B)
instance : Module A (Via ψ) := Module.compHom B ψ.toRingHom
instance : IsScalarTower K A (Via ψ) := ⟨fun c a (x : B) =>
  show (ψ (c • a) * x : B) = c • (ψ a * x : B) by rw [map_smul, smul_mul_assoc]⟩
instance [h : FiniteDimensional K B] : FiniteDimensional K (Via ψ) := h
end Via

include hg in
/-- Step 1: a module of finite dimension is a direct sum of modules `N_j = K[x]/(x^j)`, `j ≤ q`,
where `g - 1` acts as `x`. -/
theorem jordan (hP : IsPGroup p P)
    (ψ : ∀ j : Fin (Nat.card P + 1), MonoidAlgebra K P →ₐ[K] Q K j)
    (hψ : ∀ j f, ψ j (θ K g f) = Ideal.Quotient.mk _ f)
    (V : Type*) [AddCommGroup V] [Module (MonoidAlgebra K P) V] [Module K V]
    [IsScalarTower K (MonoidAlgebra K P) V] [FiniteDimensional K V] :
    ∃ (d : ℕ) (k : Fin d → Fin (Nat.card P + 1)),
      Nonempty (V ≃ₗ[MonoidAlgebra K P] ∀ i, Via (ψ (k i))) := by
  classical
  let : Module K[X] V := Module.compHom V (θ K g).toRingHom
  have act (f : K[X]) (v : V) : f • v = θ K g f • v := rfl
  have : IsScalarTower K K[X] V := ⟨fun c f v => by
    rw [act, act, map_smul, smul_assoc]⟩
  have : Module.Finite K[X] V := Module.Finite.of_restrictScalars_finite K K[X] V
  have kill (v : V) : (X ^ Nat.card P : K[X]) • v = 0 := by rw [act, θ_X_pow p K g hP, zero_smul]
  obtain ⟨d, k, ⟨e⟩⟩ := Module.torsion_by_prime_power_decomposition (R := K[X]) (M := V)
    (p := X) irreducible_X (fun {v} => ⟨⟨X ^ Nat.card P, _, rfl⟩, kill v⟩)
  -- `x^q` acts as 0, so the exponents are at most `q`
  have le (i : Fin d) : k i ≤ Nat.card P := by
    let u := DirectSum.lof K[X] (Fin d) (fun i => K[X] ⧸ K[X] ∙ (X : K[X]) ^ k i) i
      (Submodule.Quotient.mk 1)
    have h0 : (X ^ Nat.card P : K[X]) • u = 0 := e.symm.injective (by
      rw [map_smul, kill, map_zero])
    have h1 := congrArg (DirectSum.component K[X] (Fin d) _ i) h0
    rw [map_smul, DirectSum.component.lof_self, map_zero, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one, Submodule.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    exact (pow_dvd_pow_iff X_ne_zero not_isUnit_X).mp ⟨c, by rw [← hc, smul_eq_mul, mul_comm]⟩
  refine ⟨d, fun i => ⟨k i, Nat.lt_succ_of_le (le i)⟩, ⟨?_⟩⟩
  let E := e.trans (DirectSum.linearEquivFunOnFintype K[X] (Fin d) _)
  exact { toFun := fun v i => E v i
          invFun := fun x => E.symm x
          left_inv := fun v => E.symm_apply_apply v
          right_inv := fun x => E.apply_symm_apply x
          map_add' := fun v w => E.map_add v w
          map_smul' := fun a v => by
            obtain ⟨f, rfl⟩ := θ_surjective K hg a
            rw [← act, RingHom.id_apply]
            funext i
            change E (f • v) i = ψ _ (θ K g f) * (E v i : Q K (k i))
            rw [hψ, map_smul]
            exact Algebra.smul_def (A := Q K (k i)) f (E v i) }

end Cyclic

/-! ### Step 2: summands of induced modules -/
section Step2
variable {k : Type*} [CommRing k] {G : Type*} [Group G] {H : Subgroup G}
  {V W U : Type*} [AddCommGroup V] [Module k[H] V] [AddCommGroup W] [Module k[H] W]
  [AddCommGroup U] [Module k[H] U]

/-- The map of induced modules `x ⊗ n ↦ x ⊗ f(n)`. -/
def indMap (f : V →ₗ[k[H]] W) : Ind k H V →ₗ[k[G]] Ind k H W := Ind.lift k H (one W ∘ₗ f)

theorem indMap_tmul (f : V →ₗ[k[H]] W) (x : k[G]) (n : V) :
    indMap f (Ind.tmul k H x n) = Ind.tmul k H x (f n) := by
  change x • Ind.tmul k H 1 (f n) = _
  rw [Ind.smul_tmul, mul_one]

/-- The tensor product commutes with finite direct sums. -/
theorem indMap_sum {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module k[H] (W i)] (α : ∀ i, V →ₗ[k[H]] W i) (β : ∀ i, W i →ₗ[k[H]] V)
    (h : ∑ i, β i ∘ₗ α i = LinearMap.id) :
    ∑ i, indMap (β i) ∘ₗ indMap (α i) = (LinearMap.id : Ind k H V →ₗ[k[G]] Ind k H V) := by
  ext z
  rw [LinearMap.sum_apply, LinearMap.id_apply]
  induction z using Ind.induction with
  | t x n =>
    simp only [LinearMap.comp_apply, indMap_tmul]
    have hn := LinearMap.congr_fun h n
    rw [LinearMap.sum_apply] at hn
    let T : V →+ Ind k H V := ⟨⟨Ind.tmul k H x, Ind.tmul_zero k H x⟩,
      Ind.tmul_add k H x⟩
    exact (map_sum T _ _).symm.trans (congrArg T hn)
  | add a b ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]

end Step2

/-! ### Step 3: indecomposable summands of a direct sum -/
section Step3
variable {A : Type*} [Ring A] {M : Type*} [AddCommGroup M] [Module A M] [IsNoetherian A M]
  [IsArtinian A M]

/-- Fitting: a linear map of an indecomposable module is nilpotent or bijective. -/
theorem nilpotent_or_unit (hM : Indecomposable A M) (φ : End A M) : IsNilpotent φ ∨ IsUnit φ := by
  obtain ⟨n, hn, h1⟩ := (φ.eventually_isCompl_ker_pow_range_pow.and
    (Filter.eventually_ge_atTop 1)).exists
  rcases hM.2 _ _ hn with h | h
  · right
    rw [h] at hn
    have b : Function.Bijective (φ ^ n) :=
      ⟨LinearMap.ker_eq_bot.mp h, LinearMap.range_eq_top.mp (by simpa using hn.sup_eq_top)⟩
    have u : IsUnit (φ ^ n) := (Module.End.isUnit_iff _).mpr b
    exact (isUnit_pow_iff (by omega)).mp u
  · exact .inl ⟨n, LinearMap.range_eq_bot.mp h⟩

omit [IsNoetherian A M] in
/-- If `ψ φ` is bijective, so is `φ`, because `M` has finite length. -/
theorem unit_of_mul (ψ φ : End A M) (h : IsUnit (ψ * φ)) : IsUnit φ := by
  have b := (Module.End.isUnit_iff _).mp h
  have i : Function.Injective φ := Function.Injective.of_comp (f := ψ) b.1
  exact (Module.End.isUnit_iff _).mpr ⟨i, IsArtinian.surjective_of_injective_endomorphism φ i⟩

/-- If `φ + φ'` is bijective, one of `φ` and `φ'` is. -/
theorem unit_of_add (hM : Indecomposable A M) (φ φ' : End A M) (h : IsUnit (φ + φ')) :
    IsUnit φ ∨ IsUnit φ' := by
  by_contra! hn
  obtain ⟨u, hu⟩ := h
  let ψ : End A M := (u⁻¹ : (End A M)ˣ)
  have e : ψ * φ' = 1 - ψ * φ := by
    have : ψ * (φ + φ') = 1 := by rw [← hu]; exact u.inv_mul
    rw [mul_add] at this
    exact eq_sub_of_add_eq' this
  have nil := (nilpotent_or_unit hM (ψ * φ)).resolve_right fun h => hn.1 (unit_of_mul ψ φ h)
  exact hn.2 (unit_of_mul ψ φ' (by rw [e]; exact nil.isUnit_one_sub))

theorem unit_of_sum (hM : Indecomposable A M) {ι : Type*} (s : Finset ι) (φ : ι → End A M)
    (h : IsUnit (∑ i ∈ s, φ i)) : ∃ i ∈ s, IsUnit (φ i) := by
  classical
  have := hM.1
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty] at h; exact absurd h not_isUnit_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi] at h
    rcases unit_of_add hM _ _ h with h | h
    · exact ⟨i, Finset.mem_insert_self i s, h⟩
    · obtain ⟨j, hj, h⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, h⟩

/-- Step 3: an indecomposable direct summand of a finite direct sum, given by the components of the
inclusion and the projection, is a direct summand of one of the terms. -/
theorem summand_of_sum (hM : Indecomposable A M) {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module A (Y i)] (a : ∀ i, M →ₗ[A] Y i) (b : ∀ i, Y i →ₗ[A] M)
    (h : ∑ i, b i ∘ₗ a i = LinearMap.id) : ∃ i, IsSummand A M (Y i) := by
  obtain ⟨i, -, u, hu⟩ := unit_of_sum hM Finset.univ (fun i => b i ∘ₗ a i)
    (by rw [h]; exact isUnit_one)
  refine ⟨i, isSummand_iff.mpr ⟨a i, (u⁻¹ : (End A M)ˣ).val ∘ₗ b i, ?_⟩⟩
  rw [LinearMap.comp_assoc, ← hu]
  exact u.inv_mul

omit [IsNoetherian A M] [IsArtinian A M] in
/-- A nonzero direct summand of an indecomposable module is all of it. -/
theorem iso_of_summand (hM : Indecomposable A M) {Y : Type*} [AddCommGroup Y] [Module A Y]
    (hY : Indecomposable A Y) (h : IsSummand A M Y) : Nonempty (Y ≃ₗ[A] M) := by
  obtain ⟨S, T, c, ⟨e⟩⟩ := h
  have := hM.1
  rcases hY.2 S T c with h | h
  · subst h
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact absurd (e.injective (Subsingleton.elim (e x) (e 0))) hx
  · have : S = ⊤ := by simpa [h] using c.sup_eq_top
    exact ⟨(LinearEquiv.ofTop S this).symm.trans e.symm⟩

end Step3

/-! ### Step 4 -/
theorem finite_sub (K : Type*) {A X : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module A X] [Module K X] [IsScalarTower K A X] [FiniteDimensional K X]
    (S : Submodule A X) : FiniteDimensional K S :=
  inferInstanceAs (FiniteDimensional K (S.restrictScalars K))

/-- A module of finite dimension is a direct sum of indecomposable submodules `Y i`; the sum is
given by the projections. -/
theorem exists_decomposition (K : Type*) {A X : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module A X] [Module K X] [IsScalarTower K A X] [FiniteDimensional K X]
    (n : ℕ) : ∀ S : Submodule A X, finrank K S ≤ n →
      ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Submodule A X) (π : ∀ i, S →ₗ[A] Y i),
        (∀ i, Indecomposable A (Y i)) ∧ ∑ i, (Y i).subtype ∘ₗ π i = S.subtype := by
  induction n with
  | zero =>
    intro S hS
    have := finite_sub K S
    have : Subsingleton S := finrank_zero_iff.mp (Nat.le_zero.mp hS)
    exact ⟨Empty, inferInstance, nofun, nofun, nofun, by
      ext x; rw [Subsingleton.elim x 0]; simp⟩
  | succ n ih =>
    intro S hS
    have := finite_sub K S
    by_cases hz : Subsingleton S
    · exact ih S (by rw [finrank_zero_of_subsingleton]; exact Nat.zero_le n)
    by_cases hi : Indecomposable A S
    · exact ⟨Unit, inferInstance, fun _ => S, fun _ => LinearMap.id, fun _ => hi, by simp⟩
    · have : Nontrivial S := not_subsingleton_iff_nontrivial.mp hz
      have : ∃ U V : Submodule A S, IsCompl U V ∧ U ≠ ⊥ ∧ V ≠ ⊥ := by
        by_contra! h
        exact hi ⟨this, fun U V c => or_iff_not_imp_left.mpr (h U V c)⟩
      obtain ⟨U, V, c, hU, hV⟩ := this
      have small (U V : Submodule A S) (c : IsCompl U V) (hV : V ≠ ⊥) :
          finrank K (U.map S.subtype) ≤ n := by
        have := finite_sub K U
        have := finite_sub K V
        have e := ((Submodule.equivMapOfInjective S.subtype S.subtype_injective U).restrictScalars
          K).finrank_eq
        have s := (((Submodule.prodEquivOfIsCompl U V c).restrictScalars K).finrank_eq).symm
        rw [finrank_prod] at s
        have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
        have : 0 < finrank K V := finrank_pos
        change finrank K U = finrank K (U.map S.subtype) at e
        omega
      obtain ⟨ι, _, Y, π, hY, h1⟩ := ih _ (small U V c hV)
      obtain ⟨κ, _, Z, ρ, hZ, h2⟩ := ih _ (small V U c.symm hU)
      let a := (Submodule.equivMapOfInjective S.subtype S.subtype_injective U).toLinearMap ∘ₗ
        U.projectionOnto V c
      let b := (Submodule.equivMapOfInjective S.subtype S.subtype_injective V).toLinearMap ∘ₗ
        V.projectionOnto U c.symm
      refine ⟨ι ⊕ κ, inferInstance, Sum.elim Y Z, fun i => match i with
        | .inl i => π i ∘ₗ a
        | .inr i => ρ i ∘ₗ b, ?_, ?_⟩
      · rintro (i | i)
        exacts [hY i, hZ i]
      · rw [Fintype.sum_sum_type]
        ext s
        have e1 := LinearMap.congr_fun h1 (a s)
        have e2 := LinearMap.congr_fun h2 (b s)
        rw [LinearMap.sum_apply] at e1 e2
        rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
        refine (congrArg₂ (· + ·) e1 e2).trans ?_
        have h := Submodule.projection_add_projection_eq_self c s
        exact congrArg Subtype.val h

/-- The dimension of `K[G] ⊗ N` is at most `[G : H] dim N`. -/
theorem finrank_ind (K : Type*) [Field K] {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (N : Type*) [AddCommGroup N] [Module K[H] N] [Module K N] [IsScalarTower K K[H] N]
    [FiniteDimensional K N] [Module K (Ind K H N)] [IsScalarTower K K[G] (Ind K H N)] :
    FiniteDimensional K (Ind K H N) ∧ finrank K (Ind K H N) ≤ H.index * finrank K N := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  let f : (G ⧸ H → N) →ₗ[K] Ind K H N :=
    { toFun := fun n => ∑ c : G ⧸ H, Ind.tmul K H (single c.out 1) (n c)
      map_add' := fun n m => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => Ind.tmul_add K H _ _ _
      map_smul' := fun a n => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have h1 : (a • n) c = (single 1 a : K[H]) • n c :=
          (PGroups.single_one_smul K a (n c)).symm
        have h2 (z : Ind K H N) : a • z = (single 1 a : K[G]) • z :=
          (PGroups.single_one_smul K a z).symm
        rw [h1, h2, ← Ind.balanced, Ind.smul_tmul]
        simp [incl, single_mul_single] }
  have sf : Function.Surjective f := by
    intro z
    change z ∈ LinearMap.range f
    induction z using Ind.induction with
    | add a b ha hb => exact add_mem ha hb
    | t x n =>
      induction x using MonoidAlgebra.induction_linear with
      | zero =>
        rw [Ind.zero_tmul]; exact zero_mem _
      | add x y hx hy => rw [Ind.add_tmul]; exact add_mem hx hy
      | single g a =>
        have h : (g : G ⧸ H).out⁻¹ * g ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
        refine ⟨Pi.single (g : G ⧸ H) ((single ⟨_, h⟩ a : K[H]) • n), ?_⟩
        change ∑ c : G ⧸ H, _ = _
        rw [Finset.sum_eq_single (g : G ⧸ H)]
        · rw [Pi.single_eq_same, ← Ind.balanced]
          simp [incl, single_mul_single]
        · intro c _ hc
          rw [Pi.single_eq_of_ne hc]
          exact Ind.tmul_zero K H _
        · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨Module.Finite.of_surjective f sf, (LinearMap.finrank_le_finrank_of_surjective sf).trans ?_⟩
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, Subgroup.index,
    Nat.card_eq_fintype_card]

/-- grp.modular-representations.finite-type.proof (D. Higman): if the Sylow `p`-subgroups are
cyclic, there is a finite list of indecomposable `K[G]`-modules such that every indecomposable
module of finite dimension is isomorphic to a member, and its dimension is at most `|G|`. -/
theorem finiteType (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p] (G : Type v) [Group G]
    [Finite G] (cyc : ∀ P : Sylow p G, IsCyclic P) :
    ∃ (n : ℕ) (Y : Fin n → Type (max u v)) (_ : ∀ i, AddCommGroup (Y i)) (_ : ∀ i, Module K[G] (Y i)),
      (∀ i, Indecomposable K[G] (Y i)) ∧
      ∀ (M : Type w) [AddCommGroup M] [Module K[G] M] [Module K M] [IsScalarTower K K[G] M],
        FiniteDimensional K M → Indecomposable K[G] M →
          (∃ i, Nonempty (Y i ≃ₗ[K[G]] M)) ∧ finrank K M ≤ Nat.card G := by
  classical
  let P : Sylow p G := default
  let H : Subgroup G := P
  obtain ⟨g, hg⟩ := (cyc P).exists_generator
  obtain ⟨ψ, hψ⟩ := exists_quot p K hg P.isPGroup
  let q := Nat.card P
  -- the modules `X_j`
  let X' (j : Fin (q + 1)) := Ind K H (Via (ψ j))
  let modK (j) : Module K (X' j) := Module.compHom _ (algebraMap K K[G])
  have tow (j) : IsScalarTower K K[G] (X' j) := IsScalarTower.of_compHom K K[G] (X' j)
  have dimX (j) := finrank_ind K H (Via (ψ j))
  have fd (j) : FiniteDimensional K (X' j) := (dimX j).1
  have bound (j) : finrank K (X' j) ≤ Nat.card G := by
    refine (dimX j).2.trans ?_
    have : finrank K (Via (ψ j)) = j := finrank_Q K j
    rw [this, ← H.index_mul_card]
    exact Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp j.2)
  -- each is a direct sum of indecomposable modules
  choose ι fι Y π hY hπ using fun j => exists_decomposition K (A := K[G]) (X := X' j) _ ⊤ le_rfl
  let I := Σ j, ι j
  let ν := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i => Y (ν i).1 (ν i).2, inferInstance, inferInstance,
    fun i => hY _ _, ?_⟩
  intro M _ _ _ _ _ hM
  let : Module K[H] M := Module.compHom M (incl K H)
  have tower : IsScalarTower K[H] K[G] M := isScalarTower_res K H M
  have towerK : IsScalarTower K K[H] M := isScalarTower_base K H M
  -- `M` is a direct summand of `K[G] ⊗ M`
  have one' : IsTrace K H M := isTrace_sylow (K := K) p P M
  obtain ⟨i, r, hr⟩ := isSummand_iff.mp (isSummand_of_splits (splits_of_isTrace one'))
  obtain ⟨d, t, ⟨e⟩⟩ := jordan p K hg P.isPGroup ψ hψ M
  let α (l : Fin d) : M →ₗ[K[H]] Via (ψ (t l)) := LinearMap.proj l ∘ₗ e.toLinearMap
  let β (l : Fin d) : Via (ψ (t l)) →ₗ[K[H]] M :=
    e.symm.toLinearMap ∘ₗ LinearMap.single K[H] (fun l => Via (ψ (t l))) l
  have hαβ : ∑ l, β l ∘ₗ α l = LinearMap.id := by
    ext m
    rw [LinearMap.sum_apply, LinearMap.id_apply]
    change ∑ l, e.symm (Pi.single l (e m l)) = m
    rw [← map_sum, Finset.univ_sum_single, e.symm_apply_apply]
  have hind := indMap_sum (G := G) α β hαβ
  -- the components of `M` in the indecomposable modules
  let a (z : Σ l : Fin d, ι (t l)) : M →ₗ[K[G]] Y (t z.1) z.2 :=
    π (t z.1) z.2 ∘ₗ (Submodule.topEquiv.symm.toLinearMap ∘ₗ indMap (α z.1) ∘ₗ i)
  let b (z : Σ l : Fin d, ι (t l)) : Y (t z.1) z.2 →ₗ[K[G]] M :=
    r ∘ₗ indMap (β z.1) ∘ₗ (Y (t z.1) z.2).subtype
  have hab : ∑ z, b z ∘ₗ a z = LinearMap.id := by
    ext m
    rw [LinearMap.sum_apply, Fintype.sum_sigma, LinearMap.id_apply]
    have h1 (l : Fin d) : ∑ s, (b ⟨l, s⟩ ∘ₗ a ⟨l, s⟩) m = r (indMap (β l) (indMap (α l) (i m))) := by
      have h := LinearMap.congr_fun (hπ (t l)) (Submodule.topEquiv.symm (indMap (α l) (i m)))
      rw [LinearMap.sum_apply] at h
      change ∑ s, r (indMap (β l) (((Y (t l) s).subtype ∘ₗ π (t l) s) _)) = _
      rw [← map_sum, ← map_sum]
      exact congrArg (fun x => r (indMap (β l) x)) h
    simp only [h1]
    rw [← map_sum]
    have h2 := LinearMap.congr_fun hind (i m)
    rw [LinearMap.sum_apply] at h2
    exact (congrArg r h2).trans (LinearMap.congr_fun hr m)
  have : IsNoetherian K[G] M := isNoetherian_of_tower K inferInstance
  have : IsArtinian K[G] M := isArtinian_of_tower K inferInstance
  obtain ⟨⟨l, s⟩, hs⟩ := summand_of_sum hM a b hab
  obtain ⟨E⟩ := iso_of_summand hM (hY (t l) s) hs
  refine ⟨⟨ν.symm ⟨t l, s⟩, ?_⟩, ?_⟩
  · have h (z : I) (hz : z = ⟨t l, s⟩) : Nonempty (Y z.1 z.2 ≃ₗ[K[G]] M) := by
      subst hz
      exact ⟨E⟩
    exact h _ (ν.apply_symm_apply _)
  · rw [← (E.restrictScalars K).finrank_eq]
    exact (Submodule.finrank_le ((Y (t l) s).restrictScalars K)).trans (bound _)

end
end Arche.Lessons.ModularRepresentations.FiniteType
