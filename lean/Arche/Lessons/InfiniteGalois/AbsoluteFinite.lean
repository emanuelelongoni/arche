import Arche.Lessons.InfiniteGalois.Profinite
import Arche.Lessons.Galois.FiniteFields
import Mathlib.Topology.Instances.ZMod
namespace Arche.Lessons.InfiniteGalois.AbsoluteFinite
open IntermediateField Module Topology Polynomial
set_option linter.unusedSectionVars false

theorem q_gt (F : Type*) [Field F] [Fintype F] : 1 < Fintype.card F := Fintype.one_lt_card
theorem algClosed (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] :
    IsAlgClosed Ω := IsAlgClosure.isAlgClosed F

variable (F Ω : Type*) [Field F] [Fintype F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
local notation "q" => Fintype.card F


instance algebraic : Algebra.IsAlgebraic F Ω := IsAlgClosure.isAlgebraic

/-- The map `φ(x) = x^q`. -/
noncomputable def φ : Ω ≃ₐ[F] Ω := FiniteField.frobeniusAlgEquivOfAlgebraic F Ω

theorem φ_apply (x : Ω) : φ F Ω x = x ^ q := rfl
theorem φ_pow (n : ℕ) (x : Ω) : (φ F Ω ^ n) x = x ^ q ^ n := by
  rw [AlgEquiv.coe_pow]
  exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate F Ω n) x

/-! ### Steps 1 and 2: the finite layers -/

/-- The set of the fixed points of `φ^n` is a field. -/
noncomputable def Fn (n : ℕ) : IntermediateField F Ω where
  carrier := {x | (φ F Ω ^ n) x = x}
  mul_mem' {x y} hx hy := (map_mul _ x y).trans (congrArg₂ _ hx hy)
  add_mem' {x y} hx hy := (map_add _ x y).trans (congrArg₂ _ hx hy)
  algebraMap_mem' := (φ F Ω ^ n).commutes
  inv_mem' x hx := (map_inv₀ _ x).trans (congrArg _ hx)

theorem mem_Fn {n : ℕ} {x : Ω} : x ∈ Fn F Ω n ↔ x ^ q ^ n = x := by
  rw [← φ_pow]; rfl

/-- `X^(q^n) - X` has `q^n` different roots, since its derivative is `-1`. -/
theorem card_Fn {n : ℕ} (hn : 1 ≤ n) : Nat.card (Fn F Ω n) = q ^ n := by
  have := algClosed F Ω
  obtain ⟨p, _⟩ := CharP.exists F
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have div : p ∣ q ^ n := dvd_pow ((CharP.cast_eq_zero_iff F p q).mp (Nat.cast_card_eq_zero F))
    (by omega)
  have lt : 1 < q ^ n := one_lt_pow₀ (q_gt F) (by omega)
  let f : Polynomial Ω := X ^ q ^ n - X
  have deg : f.natDegree = q ^ n := natDegree_X_pow_sub_X lt
  have nz : f ≠ 0 := X_pow_sub_X_ne_zero lt
  have cnt : Fintype.card (f.rootSet Ω) = f.natDegree :=
    card_rootSet_eq_natDegree (galois_poly_separable p _ div) (IsAlgClosed.splits _)
  rw [← deg, ← cnt, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  rw [mem_rootSet_of_ne nz]
  exact (mem_Fn F Ω).trans (by simp [f, sub_eq_zero])

theorem finrank_Fn {n : ℕ} (hn : 1 ≤ n) : finrank F (Fn F Ω n) = n := by
  have : Finite (Fn F Ω n) := Nat.finite_of_card_ne_zero (by
    rw [card_Fn F Ω hn]; exact (pow_pos (q_gt F).le _).ne')
  have h := Module.natCard_eq_pow_finrank (K := F) (V := Fn F Ω n)
  rw [card_Fn F Ω hn, Nat.card_eq_fintype_card] at h
  exact (Nat.pow_right_injective (q_gt F) h).symm

theorem finite_Fn {n : ℕ} (hn : 1 ≤ n) : FiniteDimensional F (Fn F Ω n) :=
  Module.finite_of_finrank_pos (by rw [finrank_Fn F Ω hn]; exact hn)

/-- Step 1, uniqueness: a field of degree `n` has `q^n` elements, which are fixed by `φ^n`. -/
theorem eq_Fn (E : IntermediateField F Ω) [FiniteDimensional F E] : E = Fn F Ω (finrank F E) := by
  have fin := finite_Fn F Ω (n := finrank F E) finrank_pos
  have : Finite E := Module.finite_of_finite F
  have := Fintype.ofFinite E
  refine eq_of_le_of_finrank_eq (fun x hx => (mem_Fn F Ω).mpr ?_) (finrank_Fn F Ω finrank_pos).symm
  have h := FiniteField.pow_card (⟨x, hx⟩ : E)
  rw [Module.card_eq_pow_finrank (K := F)] at h
  exact congrArg Subtype.val h

theorem one_le (E : IntermediateField F Ω) [FiniteDimensional F E] : 1 ≤ finrank F E := finrank_pos

/-- Step 2. -/
theorem Fn_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : Fn F Ω m ≤ Fn F Ω n ↔ m ∣ n := by
  constructor
  · intro h
    let M : IntermediateField F (Fn F Ω n) := (Fn F Ω m).restrict h
    have e : finrank F M = m :=
      (restrictAlgEquiv h).toLinearEquiv.finrank_eq.symm.trans (finrank_Fn F Ω hm)
    have : Module.Free M (Fn F Ω n) := Module.Free.of_divisionRing M _
    have t := finrank_mul_finrank F M (Fn F Ω n)
    rw [e, finrank_Fn F Ω hn] at t
    exact ⟨_, t.symm⟩
  · rintro ⟨k, rfl⟩ x hx
    change (φ F Ω ^ (m * k)) x = x
    rw [pow_mul]
    -- apply `φ^m` in total `k` times
    induction k with
    | zero => rfl
    | succ k ih =>
      have fix : (φ F Ω ^ m) x = x := hx
      rw [pow_succ, AlgEquiv.mul_apply, fix]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rfl
      · exact ih (Nat.mul_pos hm hk)

/-! ### Step 3: the Galois group -/

theorem cover (x : Ω) : ∃ n, 1 ≤ n ∧ x ∈ Fn F Ω n := by
  have := adjoin.finiteDimensional ((algebraic F Ω).isIntegral.isIntegral x)
  exact ⟨finrank F F⟮x⟯, one_le F Ω _, eq_Fn F Ω F⟮x⟯ ▸ mem_adjoin_simple_self F x⟩

/-- `Ω/F` is Galois: every element is a root of some `X^(q^n) - X`, which has simple roots. -/
instance galois : IsGalois F Ω := by
  rw [Layers.definition]
  intro x
  have := algClosed F Ω
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨n, hn, hx⟩ := cover F Ω x
  have div : p ∣ q ^ n := dvd_pow ((CharP.cast_eq_zero_iff F p q).mp (Nat.cast_card_eq_zero F))
    (by omega)
  refine ⟨Algebra.IsAlgebraic.isAlgebraic x, (galois_poly_separable p _ div).of_dvd
    (minpoly.dvd F x (p := X ^ q ^ n - X) ?_), IsAlgClosed.splits _⟩
  simp [(mem_Fn F Ω).mp hx]

instance (n : ℕ+) : FiniteDimensional F (Fn F Ω n) := finite_Fn F Ω n.pos

/-- `F_n/F` is Galois, since every `x ↦ σ x` maps the only field of degree `n` onto itself. -/
instance galoisLayer (n : ℕ+) : IsGalois F (Fn F Ω n) := Krull.galois_of_stable _ fun σ => by
  have e := (equivMap (Fn F Ω n) σ.toAlgHom).toLinearEquiv
  have := e.finiteDimensional
  rw [eq_Fn F Ω ((Fn F Ω n).map σ.toAlgHom), ← e.finrank_eq, finrank_Fn F Ω n.pos]

/-- The restriction of `φ` generates the group of `F_n`, by fld.frobenius.finite. -/
theorem powers (n : ℕ+) : orderOf (Layers.res (Fn F Ω n) (φ F Ω)) = n ∧
    ∀ s : Fn F Ω n ≃ₐ[F] Fn F Ω n, ∃ k : ℕ, Layers.res (Fn F Ω n) (φ F Ω) ^ k = s := by
  obtain ⟨ψ, h, ord, bij⟩ := Galois.FiniteFields.powers F (Fn F Ω n)
  have e : ψ = Layers.res (Fn F Ω n) (φ F Ω) := AlgEquiv.ext fun x => Subtype.ext (by
    rw [h, Layers.res_apply, φ_apply]; rfl)
  rw [← e]
  refine ⟨ord.trans (finrank_Fn F Ω n.pos), fun s => ?_⟩
  obtain ⟨k, hk⟩ := bij.2 s
  exact ⟨k, hk⟩

/-- Two powers of `φ` agree on `F_n` exactly when the exponents agree modulo `n`. -/
theorem agree (n : ℕ+) (a b : ℕ) :
    (∀ x ∈ Fn F Ω n, (φ F Ω ^ a) x = (φ F Ω ^ b) x) ↔ (a : ZMod n) = b := by
  have key := pow_eq_pow_iff_modEq (x := Layers.res (Fn F Ω n) (φ F Ω)) (m := b) (n := a)
  rw [(powers F Ω n).1] at key
  rw [ZMod.natCast_eq_natCast_iff, ← key, ← map_pow, ← map_pow]
  exact ⟨fun h => AlgEquiv.ext fun x => Subtype.ext (h x x.2),
    fun h x hx => congrArg Subtype.val (DFunLike.congr_fun h (⟨x, hx⟩ : Fn F Ω n))⟩

/-- The group of all compatible systems of residues, a subspace of the product. -/
def Zhat : AddSubgroup (∀ n : ℕ+, ZMod n) where
  carrier := {a | ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), ZMod.castHom h (ZMod m) (a n) = a m}
  zero_mem' _ _ _ := map_zero _
  add_mem' ha hb m n h := (map_add _ _ _).trans (congrArg₂ _ (ha m n h) (hb m n h))
  neg_mem' ha m n h := (map_neg _ _).trans (congrArg _ (ha m n h))

theorem exponent (σ : Ω ≃ₐ[F] Ω) (n : ℕ+) :
    ∃ k : ℕ, ∀ x ∈ Fn F Ω n, σ x = (φ F Ω ^ k) x := by
  obtain ⟨k, h⟩ := (powers F Ω n).2 (Layers.res (Fn F Ω n) σ)
  rw [← map_pow] at h
  exact ⟨k, fun x hx => congrArg Subtype.val (DFunLike.congr_fun h.symm (⟨x, hx⟩ : Fn F Ω n))⟩

/-- The system of the exponents of an automorphism. -/
noncomputable def read (σ : Ω ≃ₐ[F] Ω) : Zhat :=
  ⟨fun n => ((exponent F Ω σ n).choose : ZMod n), fun m n h => by
    rw [map_natCast, ← agree F Ω]
    intro x hx
    rw [← (exponent F Ω σ m).choose_spec x hx,
      ← (exponent F Ω σ n).choose_spec x ((Fn_le F Ω m.pos n.pos).mpr h hx)]⟩

/-- The exponent at `n` is `k` exactly when `σ = φ^k` on `F_n`. -/
theorem read_iff (σ : Ω ≃ₐ[F] Ω) (n : ℕ+) (k : ℕ) :
    (read F Ω σ).1 n = k ↔ ∀ x ∈ Fn F Ω n, σ x = (φ F Ω ^ k) x := by
  change ((exponent F Ω σ n).choose : ZMod n) = k ↔ _
  rw [← agree F Ω]
  exact forall₂_congr fun x hx => by rw [(exponent F Ω σ n).choose_spec x hx]

theorem read_val (σ : Ω ≃ₐ[F] Ω) (n : ℕ+) {x : Ω} (hx : x ∈ Fn F Ω n) :
    σ x = (φ F Ω ^ ((read F Ω σ).1 n).val) x :=
  (read_iff F Ω σ n _).mp (ZMod.natCast_zmod_val _).symm x hx

theorem same (σ τ : Ω ≃ₐ[F] Ω) (n : ℕ+) :
    (read F Ω σ).1 n = (read F Ω τ).1 n ↔ ∀ x ∈ Fn F Ω n, σ x = τ x := by
  conv_lhs => rw [← ZMod.natCast_zmod_val ((read F Ω τ).1 n)]
  rw [read_iff]
  exact forall₂_congr fun x hx => by rw [read_val F Ω τ n hx]

theorem read_injective : Function.Injective (read F Ω) := fun σ τ h => by
  ext1 x
  obtain ⟨n, hn, hx⟩ := cover F Ω x
  exact (same F Ω σ τ ⟨n, hn⟩).mp (by rw [h]) x hx

theorem read_mul (σ τ : Ω ≃ₐ[F] Ω) : read F Ω (σ * τ) = read F Ω σ + read F Ω τ := by
  refine Subtype.ext (funext fun n => ?_)
  change _ = (read F Ω σ).1 n + (read F Ω τ).1 n
  rw [← ZMod.natCast_zmod_val ((read F Ω σ).1 n), ← ZMod.natCast_zmod_val ((read F Ω τ).1 n),
    ← Nat.cast_add, read_iff]
  intro x hx
  rw [pow_add, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← read_val F Ω τ n hx]
  exact read_val F Ω σ n (Layers.stable _ τ.toAlgHom hx)

/-- The finite Galois layers are the `F_n`. So a system of residues is a compatible family, and
fld.infinite-galois.profinite gives an automorphism. -/
theorem read_surjective : Function.Surjective (read F Ω) := by
  intro a
  let deg (E : Profinite.Layer F Ω) : ℕ+ := ⟨finrank F E.1, finrank_pos⟩
  have eq (E : Profinite.Layer F Ω) : E.1 = Fn F Ω (deg E) := eq_Fn F Ω E.1
  let s : Profinite.Limit F Ω := ⟨fun E => Layers.res E.1 (φ F Ω ^ (a.1 (deg E)).val), by
    intro E E' h x
    change (φ F Ω ^ (a.1 (deg E')).val) x = (φ F Ω ^ (a.1 (deg E)).val) x
    have div : (deg E : ℕ) ∣ deg E' :=
      (Fn_le F Ω (deg E).pos (deg E').pos).mp (by rw [← eq, ← eq]; exact h)
    refine (agree F Ω (deg E) _ _).mpr ?_ x (eq E ▸ x.2)
    have := a.2 (deg E) (deg E') div
    rw [← ZMod.natCast_zmod_val (a.1 (deg E')), map_natCast] at this
    rw [this, ZMod.natCast_zmod_val]⟩
  obtain ⟨σ, h⟩ := Profinite.surjective s
  refine ⟨σ, Subtype.ext (funext fun n => ?_)⟩
  let E : Profinite.Layer F Ω := ⟨Fn F Ω n, inferInstance, inferInstance⟩
  have hd : deg E = n := PNat.eq (finrank_Fn F Ω n.pos)
  rw [← ZMod.natCast_zmod_val (a.1 n), read_iff]
  intro x hx
  have := congrArg Subtype.val (DFunLike.congr_fun (congrFun (congrArg Subtype.val h) E)
    (⟨x, hx⟩ : Fn F Ω n))
  change σ x = (φ F Ω ^ (a.1 (deg E)).val) x at this
  rwa [hd] at this

/-- Reading the exponents is a homomorphism. -/
noncomputable def readHom : (Ω ≃ₐ[F] Ω) →* Multiplicative Zhat where
  toFun σ := Multiplicative.ofAdd (read F Ω σ)
  map_one' := by
    have h := read_mul F Ω 1 1
    rw [one_mul] at h
    exact congrArg Multiplicative.ofAdd (left_eq_add.mp h)
  map_mul' σ τ := congrArg Multiplicative.ofAdd (read_mul F Ω σ τ)

/-- The inverse of `a ↦ φ^a`. A basis at `σ` is given by the condition on one `F_n`, which is a
condition on one coordinate. -/
noncomputable def readEquiv : (Ω ≃ₐ[F] Ω) ≃ₜ* Multiplicative Zhat :=
  { toMulEquiv := MulEquiv.ofBijective (readHom F Ω) ⟨read_injective F Ω, read_surjective F Ω⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (continuous_pi fun n => ?_) _
      refine continuous_iff_continuousAt.mpr fun σ A hA => (Krull.mem_nhds σ _).mpr
        ⟨Fn F Ω n, inferInstance, inferInstance, fun τ hτ => ?_⟩
      change (read F Ω τ).1 n ∈ A
      rw [(same F Ω τ σ n).mpr ((Krull.mem_coset _ σ τ).mp hτ)]
      exact mem_of_mem_nhds hA
    continuous_invFun := by
      let e := Equiv.ofBijective (read F Ω) ⟨read_injective F Ω, read_surjective F Ω⟩
      change Continuous e.symm
      refine continuous_iff_continuousAt.mpr fun a A hA => ?_
      obtain ⟨E, _, _, h⟩ := (Krull.mem_nhds _ A).mp hA
      let n : ℕ+ := ⟨finrank F E, finrank_pos⟩
      have cont : Continuous fun b : Zhat => b.1 n :=
        (continuous_apply n).comp continuous_subtypeVal
      have nh : {b : Zhat | b.1 n = a.1 n} ∈ 𝓝 a :=
        ((isOpen_discrete {a.1 n}).preimage cont).mem_nhds rfl
      refine Filter.mem_map.mpr (Filter.mem_of_superset nh fun b hb =>
        h ((Krull.mem_coset _ _ _).mpr ?_))
      have hn : E = Fn F Ω n := eq_Fn F Ω E
      rw [hn, ← same F Ω]
      change (e (e.symm b)).1 n = (e (e.symm a)).1 n
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hb }

/-- The isomorphism `a ↦ φ^a`. -/
noncomputable def power : Multiplicative Zhat ≃ₜ* (Ω ≃ₐ[F] Ω) := (readEquiv F Ω).symm

theorem read_power (a : Zhat) : read F Ω (power F Ω (Multiplicative.ofAdd a)) = a :=
  congrArg Multiplicative.toAdd ((readEquiv F Ω).apply_symm_apply (Multiplicative.ofAdd a))

/-! ### Steps 4 and 5: the powers of `φ` -/

/-- Step 4. The fixed field of the powers of `φ` is `F_1 = F`. -/
theorem fixed_powers : fixedField (Subgroup.zpowers (φ F Ω)) = ⊥ := by
  have one : Fn F Ω 1 = ⊥ := finrank_eq_one_iff.mp (finrank_Fn F Ω le_rfl)
  rw [eq_bot_iff, ← one]
  intro x hx
  have := (mem_fixedField_iff _ x).mp hx _ (Subgroup.mem_zpowers (φ F Ω))
  change (φ F Ω ^ 1) x = x
  rwa [pow_one]

/-- Step 4. The powers are dense. -/
theorem dense_powers : Dense (Subgroup.zpowers (φ F Ω) : Set (Ω ≃ₐ[F] Ω)) := by
  rw [dense_iff_closure_eq, Krull.closure_eq, fixed_powers, fixingSubgroup_bot]
  rfl

/-- Step 5. The residue that is `0` modulo the power of two and `1` modulo the odd part. -/
theorem crt (n : ℕ+) : ∃ a : ℕ, a ≡ 0 [MOD ordProj[2] (n : ℕ)] ∧ a ≡ 1 [MOD ordCompl[2] (n : ℕ)] :=
  let c := Nat.chineseRemainder (Nat.coprime_ordCompl Nat.prime_two n.ne_zero |>.pow_left _) 0 1
  ⟨c, c.2⟩

/-- Step 5. The system `a`. -/
theorem special : ∃ a : Zhat, (∀ j : ℕ, a.1 ⟨2 ^ j, by positivity⟩ = 0) ∧ a.1 3 = 1 := by
  choose a h0 h1 using crt
  refine ⟨⟨fun n => (a n : ZMod n), fun m n h => ?_⟩, fun j => ?_, ?_⟩
  · rw [map_natCast, ZMod.natCast_eq_natCast_iff]
    have cop := (Nat.coprime_ordCompl Nat.prime_two m.ne_zero).pow_left ((m : ℕ).factorization 2)
    have two := ((h0 n).of_dvd (Nat.ordProj_dvd_ordProj_of_dvd n.ne_zero h 2)).trans (h0 m).symm
    have odd := ((h1 n).of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd h 2)).trans (h1 m).symm
    have := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨two, odd⟩
    rwa [Nat.ordProj_mul_ordCompl_eq_self] at this
  · have := h0 ⟨2 ^ j, by positivity⟩
    rw [PNat.mk_coe, Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at this
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr this).trans Nat.cast_zero
  · have := h1 3
    rw [show ((3 : ℕ+) : ℕ) = 3 from rfl, Nat.factorization_eq_zero_of_not_dvd (by decide),
      pow_zero, Nat.div_one] at this
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr this).trans Nat.cast_one

theorem read_φ (n : ℕ+) : (read F Ω (φ F Ω)).1 n = 1 := by
  have := (read_iff F Ω (φ F Ω) n 1).mpr fun x _ => by rw [pow_one]
  rwa [Nat.cast_one] at this

theorem read_zpow (n : ℕ+) (k : ℤ) : (read F Ω (φ F Ω ^ k)).1 n = k := by
  have h : read F Ω (φ F Ω ^ k) = k • read F Ω (φ F Ω) :=
    congrArg Multiplicative.toAdd (map_zpow (readHom F Ω) (φ F Ω) k)
  rw [h]
  change k • (read F Ω (φ F Ω)).1 n = _
  rw [read_φ, zsmul_one]

/-- Step 5. `φ^a` is not a power of `φ`. -/
theorem not_all : Subgroup.zpowers (φ F Ω) ≠ ⊤ := by
  intro top
  obtain ⟨a, h0, h1⟩ := special
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (top ▸ Subgroup.mem_top (power F Ω (Multiplicative.ofAdd a)))
  have res (n : ℕ+) : (k : ZMod n) = a.1 n := by
    rw [← read_zpow F Ω, hk, read_power]
  have zero : k = 0 := by
    have dv : ((2 ^ k.natAbs : ℕ) : ℤ) ∣ k :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((res ⟨2 ^ k.natAbs, by positivity⟩).trans (h0 _))
    by_contra ne
    have := Int.natAbs_le_of_dvd_ne_zero dv ne
    rw [Int.natAbs_natCast] at this
    exact absurd Nat.lt_two_pow_self this.not_gt
  have := (res 3).trans h1
  rw [zero, Int.cast_zero] at this
  exact absurd this (by decide)

/-- fld.infinite-galois.absolute-finite.proof. -/
theorem absoluteFinite :
    -- (a)
    (∀ n : ℕ, 1 ≤ n → ∃ M : IntermediateField F Ω, finrank F M = n ∧
      (∀ x, x ∈ M ↔ x ^ q ^ n = x) ∧ ∀ M' : IntermediateField F Ω, finrank F M' = n → M' = M) ∧
    (∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ M N : IntermediateField F Ω, finrank F M = m →
      finrank F N = n → (M ≤ N ↔ m ∣ n)) ∧
    -- (b)
    IsGalois F Ω ∧
    (∀ a : Zhat, ∃! σ : Ω ≃ₐ[F] Ω, ∀ n : ℕ+, ∀ k : ℤ, (k : ZMod n) = a.1 n →
      ∀ x ∈ Fn F Ω n, σ x = (φ F Ω ^ k) x) ∧
    (∃ e : Multiplicative Zhat ≃ₜ* (Ω ≃ₐ[F] Ω), ∀ a : Zhat, ∀ n : ℕ+, ∀ k : ℤ,
      (k : ZMod n) = a.1 n → ∀ x ∈ Fn F Ω n, e (Multiplicative.ofAdd a) x = (φ F Ω ^ k) x) ∧
    -- (c)
    Dense (Subgroup.zpowers (φ F Ω) : Set (Ω ≃ₐ[F] Ω)) ∧ Subgroup.zpowers (φ F Ω) ≠ ⊤ ∧
      fixedField (Subgroup.zpowers (φ F Ω)) = ⊥ := by
  have uniq {n : ℕ} (hn : 1 ≤ n) (M : IntermediateField F Ω) (h : finrank F M = n) :
      M = Fn F Ω n := by
    have : FiniteDimensional F M := Module.finite_of_finrank_pos (by omega)
    rw [← h]
    exact eq_Fn F Ω M
  have spec (a : Zhat) (n : ℕ+) (k : ℤ) (hk : (k : ZMod n) = a.1 n) :
      ∀ x ∈ Fn F Ω n, power F Ω (Multiplicative.ofAdd a) x = (φ F Ω ^ k) x :=
    (same F Ω _ _ n).mp (by rw [read_power, read_zpow, hk])
  refine ⟨fun n hn => ⟨Fn F Ω n, finrank_Fn F Ω hn, fun _ => mem_Fn F Ω, uniq hn⟩,
    fun m n hm hn M N hM hN => ?_, inferInstance, fun a => ⟨_, spec a, fun σ hσ => ?_⟩,
    ⟨power F Ω, spec⟩, dense_powers F Ω, not_all F Ω, fixed_powers F Ω⟩
  · rw [uniq hm M hM, uniq hn N hN]
    exact Fn_le F Ω hm hn
  · apply read_injective F Ω
    rw [read_power]
    refine Subtype.ext (funext fun n => ?_)
    have h := hσ n ((a.1 n).val : ℤ) (by simp)
    simp only [zpow_natCast] at h
    rw [(read_iff F Ω σ n _).mpr h, ZMod.natCast_zmod_val]

end Arche.Lessons.InfiniteGalois.AbsoluteFinite
