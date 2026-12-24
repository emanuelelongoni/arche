import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic
import Arche.Lessons.InfiniteGalois.HilbertNinety
import Arche.Lessons.InfiniteGalois.SharedCharacters

/-!
Kummer theory for abelian extensions of exponent `n` and of any degree. Mathlib's Kummer extensions
are not used; the inputs are Hilbert's theorem 90 for continuous families, the duality of finite
abelian groups, and the fixed fields of the infinite Galois correspondence.
-/

namespace Arche.Lessons.InfiniteGalois.Kummer

open IntermediateField Polynomial SharedCharacters

variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]

variable (K) in
/-- The group of the `n`-th powers in `K^*`. -/
def powers (n : ℕ) : Subgroup Kˣ := (powMonoidHom n).range

variable (Ω) in
/-- The field `L_Δ`, generated over `K` by all `α` with `α ^ n ∈ Δ`. -/
def radicalField (n : ℕ) (Δ : Subgroup Kˣ) : IntermediateField K Ω :=
  adjoin K {α | ∃ a ∈ Δ, α ^ n = algebraMap K Ω (a : K)}

/-- The group `Δ(L)` of all `a ∈ K^*` that are `n`-th powers in `L`. -/
def radicands (n : ℕ) (L : IntermediateField K Ω) : Subgroup Kˣ where
  carrier := {a | ∃ β : L, β ^ n = algebraMap K L (a : K)}
  mul_mem' := by
    rintro a b ⟨β, hβ⟩ ⟨γ, hγ⟩
    exact ⟨β * γ, by rw [mul_pow, hβ, hγ, Units.val_mul, map_mul]⟩
  one_mem' := ⟨1, by simp⟩
  inv_mem' := by
    rintro a ⟨β, hβ⟩
    exact ⟨β⁻¹, by rw [inv_pow, hβ, Units.val_inv_eq_inv_val, map_inv₀]⟩

/-- `L/K` is Galois, its group is abelian, and `σ ^ n = 1` for all `σ`. -/
def HasExponent (n : ℕ) (L : IntermediateField K Ω) : Prop :=
  IsGalois K L ∧ (∀ s t : Gal(L/K), s * t = t * s) ∧ ∀ s : Gal(L/K), s ^ n = 1

section character
variable {n : ℕ} {L : Type*} [Field L] [Algebra K L]

/-- `χ` is the character `σ ↦ σ(α)/α` of the root `α`. -/
def Belongs (χ : Gal(L/K) →* rootsOfUnity n K) (α : L) : Prop :=
  ∀ s, s α = algebraMap K L ((χ s : Kˣ) : K) * α

theorem root_ne_zero (hn : 1 ≤ n) {α : L} {a : Kˣ}
    (h : α ^ n = algebraMap K L (a : K)) : α ≠ 0 := by
  rintro rfl
  rw [zero_pow (by omega)] at h
  exact a.ne_zero ((map_eq_zero _).mp h.symm)

/-- Step 1. The roots of `x ^ n - α ^ n` are `ζ α` with `ζ ∈ μ_n`. -/
theorem other_root (hn : 1 ≤ n) (roots : Nat.card (rootsOfUnity n K) = n) {x α : L} (hα : α ≠ 0)
    (h : x ^ n = α ^ n) : ∃ ζ : rootsOfUnity n K, x = algebraMap K L ((ζ : Kˣ) : K) * α := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨z, hz⟩ := card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp roots
  obtain ⟨i, -, hi⟩ := (hz.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one
    (ξ := x / α) (by rw [div_pow, h, div_self (pow_ne_zero n hα)])
  have zi : (z ^ i) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  refine ⟨rootsOfUnity.mkOfPowEq (z ^ i) zi, ?_⟩
  rw [rootsOfUnity.val_mkOfPowEq_coe, map_pow, hi, div_mul_cancel₀ _ hα]

theorem scalar_injective {α : L} (hα : α ≠ 0) {ζ ξ : rootsOfUnity n K}
    (h : algebraMap K L ((ζ : Kˣ) : K) * α = algebraMap K L ((ξ : Kˣ) : K) * α) : ζ = ξ :=
  Subtype.val_injective (Units.val_injective
    ((algebraMap K L).injective (mul_right_cancel₀ hα h)))

theorem Belongs.unique {χ ψ : Gal(L/K) →* rootsOfUnity n K} {α : L} (hα : α ≠ 0)
    (h : Belongs χ α) (k : Belongs ψ α) : χ = ψ :=
  MonoidHom.ext fun s => scalar_injective hα ((h s).symm.trans (k s))

/-- Step 1. The quotient `σ(α)/α` defines a homomorphism to `μ_n`. -/
theorem exists_character (hn : 1 ≤ n) (roots : Nat.card (rootsOfUnity n K) = n) {α : L} {a : Kˣ}
    (h : α ^ n = algebraMap K L (a : K)) : ∃ χ : Gal(L/K) →* rootsOfUnity n K, Belongs χ α := by
  have hα := root_ne_zero hn h
  have ex (s : Gal(L/K)) := other_root hn roots hα (show s α ^ n = α ^ n by
    rw [← map_pow, h, s.commutes])
  choose c hc using ex
  refine ⟨MonoidHom.mk' c fun s t => scalar_injective hα ?_, hc⟩
  rw [← hc, AlgEquiv.mul_apply, hc t, map_mul, s.commutes, hc s]
  simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
  ring

/-- Step 1. The character does not depend on the chosen root of `a`. -/
theorem Belongs.other (hn : 1 ≤ n) (roots : Nat.card (rootsOfUnity n K) = n) {α β : L}
    (hα : α ≠ 0) {χ : Gal(L/K) →* rootsOfUnity n K} (h : Belongs χ α) (e : β ^ n = α ^ n) :
    Belongs χ β := by
  obtain ⟨ζ, rfl⟩ := other_root hn roots hα e
  intro s
  rw [map_mul, s.commutes, h s]; ring

/-- Step 1. The character is continuous, since it depends only on the image of `α`. -/
theorem Belongs.continuous [Algebra.IsIntegral K L] {χ : Gal(L/K) →* rootsOfUnity n K} {α : L}
    (hα : α ≠ 0) (h : Belongs χ α) : χ ∈ characters K L (rootsOfUnity n K) :=
  (mem_characters χ).mpr (locallyConstant_of_orbit _ α fun s t e =>
    scalar_injective hα (by rw [← h s, ← h t, e]))

theorem Belongs.mul {χ ψ : Gal(L/K) →* rootsOfUnity n K} {α β : L}
    (h : Belongs χ α) (k : Belongs ψ β) : Belongs (χ * ψ) (α * β) := by
  intro s
  rw [map_mul, h s, k s, MonoidHom.mul_apply, Subgroup.coe_mul, Units.val_mul, map_mul]; ring

theorem Belongs.inv {χ : Gal(L/K) →* rootsOfUnity n K} {α : L}
    (h : Belongs χ α) : Belongs χ⁻¹ α⁻¹ := by
  intro s
  rw [map_inv₀, h s, MonoidHom.inv_apply, Subgroup.coe_inv, Units.val_inv_eq_inv_val, map_inv₀,
    mul_inv]

theorem belongs_one : Belongs (1 : Gal(L/K) →* rootsOfUnity n K) (1 : L) := fun s => by simp

/-- Step 1. The character is `1` only if `α ∈ K`, and then `a` is an `n`-th power in `K`. -/
theorem Belongs.base [IsGalois K L] {α : L} (hn : 1 ≤ n) {a : Kˣ}
    (h : α ^ n = algebraMap K L (a : K)) (k : Belongs (1 : Gal(L/K) →* rootsOfUnity n K) α) :
    a ∈ powers K n := by
  obtain ⟨c, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed α).mpr fun s => by
    simpa using k s
  have c0 : c ≠ 0 := by rintro rfl; exact root_ne_zero hn h (map_zero _)
  refine ⟨Units.mk0 c c0, Units.ext ?_⟩
  exact (algebraMap K L).injective (by simpa using h)

/-- Step 2. Every continuous homomorphism to `μ_n` belongs to a root, by Hilbert's theorem 90. -/
theorem every_character [IsGalois K L] (χ : Gal(L/K) →* rootsOfUnity n K)
    (hχ : χ ∈ characters K L (rootsOfUnity n K)) :
    ∃ (α : L) (a : Kˣ), α ^ n = algebraMap K L (a : K) ∧ Belongs χ α := by
  let c : Gal(L/K) → L := fun s => algebraMap K L ((χ s : Kˣ) : K)
  obtain ⟨b, hb, h⟩ := HilbertNinety.multiplicative c (fun s => by simp [c])
    (((mem_characters χ).mp hχ).comp fun ζ => algebraMap K L ((ζ : Kˣ) : K))
    (fun s t => by simp [c])
  have bel : Belongs χ b⁻¹ := by
    intro s
    have hs : s b ≠ 0 := (map_ne_zero s).mpr hb
    rw [map_inv₀]
    change _ = c s * _
    rw [h s]; field_simp
  have fixed (s : Gal(L/K)) : s (b⁻¹ ^ n) = b⁻¹ ^ n := by
    have pow : (((χ s : Kˣ) : K)) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity n _).mp (χ s).2, Units.val_one]
    rw [map_pow, bel s, mul_pow, ← map_pow, pow, map_one, one_mul]
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fixed
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact pow_ne_zero n (inv_ne_zero hb) ha.symm
  exact ⟨b⁻¹, Units.mk0 a a0, ha.symm, bel⟩

end character

variable [IsAlgClosure K Ω] {n : ℕ}

/-- Step 1. A field generated by `n`-th roots of elements of `K^*` is Galois of exponent `n`. -/
theorem adjoin_roots (hn : 1 ≤ n) (char : (n : K) ≠ 0) (roots : Nat.card (rootsOfUnity n K) = n)
    (S : Set Ω) (hS : ∀ α ∈ S, ∃ a : Kˣ, α ^ n = algebraMap K Ω (a : K)) :
    HasExponent n (adjoin K S) := by
  have gal : IsGalois K (adjoin K S) := by
    apply galois_adjoin
    · intro α hα
      obtain ⟨a, ha⟩ := hS α hα
      exact (separable_X_pow_sub_C (a : K) char a.ne_zero).of_dvd
        (minpoly.dvd K α (by simp [ha]))
    · intro α hα s
      obtain ⟨a, ha⟩ := hS α hα
      obtain ⟨ζ, hζ⟩ := other_root (K := K) hn roots (root_ne_zero hn ha)
        (show s α ^ n = α ^ n by rw [← map_pow, ha, s.commutes])
      rw [hζ]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin K S hα)
  have value (α : Ω) (hα : α ∈ S) : ∃ χ : Gal(adjoin K S/K) →* rootsOfUnity n K,
      Belongs χ (⟨α, subset_adjoin K S hα⟩ : adjoin K S) := by
    obtain ⟨a, ha⟩ := hS α hα
    exact exists_character hn roots (a := a) (Subtype.val_injective ha)
  refine ⟨gal, fun s t => ext_adjoin fun α hα => ?_, fun s => ext_adjoin fun α hα => ?_⟩
  · obtain ⟨χ, h⟩ := value α hα
    rw [h, h, map_mul, map_mul, mul_comm (χ s)]
  · obtain ⟨χ, h⟩ := value α hα
    have : χ s ^ n = 1 := Subtype.val_injective ((mem_rootsOfUnity n _).mp (χ s).2)
    rw [h, map_pow, this, AlgEquiv.one_apply]
    simp

/-- Step 1, assertion (a). -/
theorem radicalField_hasExponent (hn : 1 ≤ n) (char : (n : K) ≠ 0)
    (roots : Nat.card (rootsOfUnity n K) = n) (Δ : Subgroup Kˣ) :
    HasExponent n (radicalField Ω n Δ) :=
  adjoin_roots hn char roots _ fun _ ⟨a, _, h⟩ => ⟨a, h⟩

omit [IsAlgClosure K Ω] in
/-- Step 3. An extension of exponent `n` is generated by its roots. -/
theorem radicalField_radicands (hn : 1 ≤ n) (roots : Nat.card (rootsOfUnity n K) = n)
    (L : IntermediateField K Ω) (hL : HasExponent n L) : radicalField Ω n (radicands n L) = L := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨gal, comm, exp⟩ := hL
  apply le_antisymm
  · refine adjoin_le_iff.mpr ?_
    rintro α ⟨a, ⟨β, hβ⟩, hα⟩
    have hβ' : (β : Ω) ^ n = algebraMap K Ω (a : K) := congrArg Subtype.val hβ
    obtain ⟨ζ, rfl⟩ := other_root (K := K) hn roots (root_ne_zero hn hβ') (hα.trans hβ'.symm)
    exact mul_mem (IntermediateField.algebraMap_mem L _) β.2
  · intro x hx
    refine all_mem_of_fixing ((radicalField Ω n (radicands n L)).comap L.val) ?_ ⟨x, hx⟩
    intro s hs
    refine trivial_of_killed hn roots comm exp s fun χ hχ => ?_
    obtain ⟨α, a, ha, bel⟩ := every_character χ hχ
    have mem : α ∈ (radicalField Ω n (radicands n L)).comap L.val :=
      subset_adjoin K _ ⟨a, ⟨α, ha⟩, congrArg Subtype.val ha⟩
    refine scalar_injective (root_ne_zero hn ha) ?_
    rw [← bel s, hs α mem]
    simp

/-- Step 4. The group is recovered from the field. -/
theorem radicands_radicalField (hn : 1 ≤ n) (char : (n : K) ≠ 0)
    (roots : Nat.card (rootsOfUnity n K) = n) (Δ : Subgroup Kˣ) (hΔ : powers K n ≤ Δ) :
    radicands n (radicalField Ω n Δ) = Δ := by
  have : NeZero n := ⟨by omega⟩
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  apply le_antisymm
  · rintro b ⟨⟨β, hβ⟩, h⟩
    replace h : β ^ n = algebraMap K Ω (b : K) := congrArg Subtype.val h
    -- `β` is in a field generated by finitely many roots
    obtain ⟨T, hT, hβT⟩ := exists_finset_of_mem_adjoin hβ
    let E := adjoin K (T : Set Ω)
    obtain ⟨gal, comm, exp⟩ : HasExponent n E :=
      adjoin_roots hn char roots _ fun α hα => let ⟨a, _, h⟩ := hT hα; ⟨a, h⟩
    have fin : FiniteDimensional K E := finiteDimensional_adjoin fun x _ =>
      ((IsAlgClosure.isAlgebraic (R := K)).isAlgebraic x).isIntegral
    let _ : CommGroup Gal(E/K) := { mul_comm := comm }
    -- the group generated by the characters of these roots is everything
    let B : Subgroup (Gal(E/K) →* rootsOfUnity n K) :=
      Subgroup.closure {χ | ∃ α : E, (α : Ω) ∈ T ∧ Belongs χ α}
    have full : B = ⊤ := by
      refine (Duality.duality n hn (rootsOfUnity n K) Gal(E/K) roots exp).2 B fun s hs => ?_
      refine ext_adjoin fun α hα => ?_
      obtain ⟨a, _, ha⟩ := hT hα
      obtain ⟨χ, hχ⟩ := exists_character (K := K) (L := E) (α := ⟨α, subset_adjoin K _ hα⟩) hn
        roots (a := a) (Subtype.val_injective ha)
      rw [hχ s, hs χ (Subgroup.subset_closure ⟨_, hα, hχ⟩)]
      simp
    -- so `χ_b` is `χ_a` for a product `a` of powers of the generators
    have products (χ) (hχ : χ ∈ B) : ∃ a ∈ Δ, ∃ α : E, α ^ n = algebraMap K E (a : K) ∧
        Belongs χ α := by
      refine Subgroup.closure_induction (p := fun χ _ => ∃ a ∈ Δ, ∃ α : E,
        α ^ n = algebraMap K E (a : K) ∧ Belongs χ α) ?_ ?_ ?_ ?_ hχ
      · rintro χ ⟨α, hα, bel⟩
        obtain ⟨a, haΔ, ha⟩ := hT hα
        exact ⟨a, haΔ, α, Subtype.val_injective ha, bel⟩
      · exact ⟨1, one_mem _, 1, by simp, belongs_one⟩
      · rintro χ ψ - - ⟨a, ha, α, h, k⟩ ⟨a', ha', α', h', k'⟩
        exact ⟨a * a', mul_mem ha ha', α * α', by
          rw [mul_pow, h, h', Units.val_mul, map_mul], k.mul k'⟩
      · rintro χ - ⟨a, ha, α, h, k⟩
        exact ⟨a⁻¹, inv_mem ha, α⁻¹, by
          rw [inv_pow, h, Units.val_inv_eq_inv_val, map_inv₀], k.inv⟩
    have hb : (⟨β, hβT⟩ : E) ^ n = algebraMap K E (b : K) := Subtype.val_injective h
    obtain ⟨χ, hχ⟩ := exists_character hn roots hb
    obtain ⟨a, haΔ, α, ha, k⟩ := products χ (full ▸ Subgroup.mem_top χ)
    -- and `b / a` is an `n`-th power in `K`
    have quot : b * a⁻¹ ∈ powers K n := by
      refine Belongs.base (L := E) (α := ⟨β, hβT⟩ * α⁻¹) hn ?_ ?_
      · rw [mul_pow, hb, inv_pow, ha, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
      · simpa using hχ.mul k.inv
    simpa using mul_mem (hΔ quot) haΔ
  · intro a ha
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (a : K)) (by omega : 0 < n)
    exact ⟨⟨α, subset_adjoin K _ ⟨a, ha, hα⟩⟩, Subtype.val_injective hα⟩

/-- Step 5, assertion (c). -/
theorem characterIso (hn : 1 ≤ n) (char : (n : K) ≠ 0)
    (roots : Nat.card (rootsOfUnity n K) = n) (Δ : Subgroup Kˣ) (hΔ : powers K n ≤ Δ) :
    ∃ Φ : Δ ⧸ (powers K n).subgroupOf Δ ≃*
        characters K (radicalField Ω n Δ) (rootsOfUnity n K),
      ∀ (a : Δ) (α : radicalField Ω n Δ), α ^ n = algebraMap K (radicalField Ω n Δ) (a : Kˣ) →
        ∀ s, algebraMap K (radicalField Ω n Δ) (((Φ a).1 s : Kˣ) : K) = s α / α := by
  have gal := (radicalField_hasExponent (Ω := Ω) hn char roots Δ).1
  have same := radicands_radicalField (Ω := Ω) hn char roots Δ hΔ
  have root (a : Δ) : ∃ α : radicalField Ω n Δ,
      α ^ n = algebraMap K (radicalField Ω n Δ) (a : Kˣ) := by
    have : (a : Kˣ) ∈ radicands n (radicalField Ω n Δ) := same.symm ▸ a.2
    exact this
  -- the character `χ_a`, for all roots of `a` at once
  have ex (a : Δ) : ∃ χ : characters K (radicalField Ω n Δ) (rootsOfUnity n K),
      ∀ α : radicalField Ω n Δ, α ^ n = algebraMap K (radicalField Ω n Δ) (a : Kˣ) →
        Belongs χ.1 α := by
    obtain ⟨α, hα⟩ := root a
    obtain ⟨χ, h⟩ := exists_character hn roots hα
    have hα0 := root_ne_zero hn hα
    exact ⟨⟨χ, h.continuous hα0⟩, fun β hβ => h.other hn roots hα0 (hβ.trans hα.symm)⟩
  choose c hc using ex
  let φ : Δ →* characters K (radicalField Ω n Δ) (rootsOfUnity n K) :=
    MonoidHom.mk' c fun a a' => by
      obtain ⟨α, hα⟩ := root a
      obtain ⟨α', hα'⟩ := root a'
      have h : (α * α') ^ n = algebraMap K (radicalField Ω n Δ) ((a * a' : Δ) : Kˣ) := by
        rw [mul_pow, hα, hα', Subgroup.coe_mul, Units.val_mul, map_mul]
      exact Subtype.val_injective ((hc _ _ h).unique (root_ne_zero hn h)
        ((hc _ _ hα).mul (hc _ _ hα')))
  have ker : (powers K n).subgroupOf Δ = φ.ker := by
    ext a
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    obtain ⟨α, hα⟩ := root a
    constructor
    · rintro ⟨k, hk⟩
      have hk' : algebraMap K (radicalField Ω n Δ) (k : K) ^ n =
          algebraMap K (radicalField Ω n Δ) (a : Kˣ) := by
        rw [← map_pow, ← hk]; rfl
      refine Subtype.val_injective ((hc a _ hk').unique (root_ne_zero hn hk') fun s => ?_)
      simp
    · intro h
      refine Belongs.base hn hα ?_
      have := hc a α hα
      rwa [show c a = 1 from h] at this
  have surj : Function.Surjective φ := by
    rintro ⟨χ, hχ⟩
    obtain ⟨α, a, ha, bel⟩ := every_character χ hχ
    have mem : a ∈ Δ := same ▸ (⟨α, ha⟩ : a ∈ radicands n (radicalField Ω n Δ))
    exact ⟨⟨a, mem⟩, Subtype.val_injective ((hc _ α ha).unique (root_ne_zero hn ha) bel)⟩
  refine ⟨QuotientGroup.liftEquiv _ surj ker, fun a α hα s => ?_⟩
  rw [eq_div_iff (root_ne_zero hn hα)]
  exact (hc a α hα s).symm

/-- Step 5, assertion (d). -/
theorem degree (hn : 1 ≤ n) (char : (n : K) ≠ 0)
    (roots : Nat.card (rootsOfUnity n K) = n) (Δ : Subgroup Kˣ) (hΔ : powers K n ≤ Δ)
    (fin : Finite (Δ ⧸ (powers K n).subgroupOf Δ)) :
    Module.finrank K (radicalField Ω n Δ) = Nat.card (Δ ⧸ (powers K n).subgroupOf Δ) := by
  have : NeZero n := ⟨by omega⟩
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  obtain ⟨gal, comm, exp⟩ := radicalField_hasExponent (Ω := Ω) hn char roots Δ
  -- finitely many roots generate the field
  have ex (q : Δ ⧸ (powers K n).subgroupOf Δ) :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω ((q.out : Kˣ) : K)) (by omega : 0 < n)
  choose r hr using ex
  have gen : radicalField Ω n Δ = adjoin K (Set.range r) := by
    apply le_antisymm
    · refine adjoin_le_iff.mpr ?_
      rintro α ⟨a, ha, hα⟩
      let q : Δ ⧸ (powers K n).subgroupOf Δ := ((⟨a, ha⟩ : Δ) : _)
      obtain ⟨k, hk⟩ : (q.out⁻¹ * ⟨a, ha⟩ : Δ) ∈ (powers K n).subgroupOf Δ :=
        QuotientGroup.eq.mp (Quotient.out_eq' q)
      have hk' : a = q.out * k ^ n := by
        rw [show k ^ n = _ from hk]; simp
      have k0 : algebraMap K Ω (k : K) * r q ≠ 0 :=
        mul_ne_zero ((_root_.map_ne_zero _).mpr k.ne_zero) (root_ne_zero hn (hr q))
      obtain ⟨ζ, rfl⟩ := other_root (K := K) hn roots k0 (x := α) (by
        rw [hα, mul_pow, hr, hk', ← map_pow, ← map_mul, Units.val_mul, Units.val_pow_eq_pow_val,
          mul_comm])
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (mul_mem (IntermediateField.algebraMap_mem _ _)
        (subset_adjoin K _ ⟨q, rfl⟩))
    · refine adjoin_le_iff.mpr ?_
      rintro _ ⟨q, rfl⟩
      exact subset_adjoin K _ ⟨_, q.out.2, hr q⟩
  have : FiniteDimensional K (radicalField Ω n Δ) := by
    rw [gen]
    exact finiteDimensional_adjoin fun x _ =>
      ((IsAlgClosure.isAlgebraic (R := K)).isAlgebraic x).isIntegral
  obtain ⟨Φ, -⟩ := characterIso (Ω := Ω) hn char roots Δ hΔ
  rw [Nat.card_congr Φ.toEquiv, card_characters hn roots comm exp]

/-- fld.infinite-galois.kummer.proof. All four assertions, for `Δ` finite or infinite over the
`n`-th powers. In (c) continuity is meant for the Krull topology and the discrete topology. -/
theorem kummer (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (n : ℕ)
    (hn : 1 ≤ n) (char : (n : K) ≠ 0) (roots : Nat.card (rootsOfUnity n K) = n) :
    (∀ Δ : Subgroup Kˣ, powers K n ≤ Δ → HasExponent n (radicalField Ω n Δ)) ∧
    (∃ e : {Δ : Subgroup Kˣ // powers K n ≤ Δ} ≃ {L : IntermediateField K Ω // HasExponent n L},
      (∀ Δ, (e Δ).1 = radicalField Ω n Δ.1) ∧ ∀ L, (e.symm L).1 = radicands n L.1) ∧
    (∀ Δ : Subgroup Kˣ, powers K n ≤ Δ →
      (∀ a ∈ Δ, ∃ α : radicalField Ω n Δ, α ^ n = algebraMap K (radicalField Ω n Δ) (a : K)) ∧
      ∃ Φ : Δ ⧸ (powers K n).subgroupOf Δ ≃*
          characters K (radicalField Ω n Δ) (rootsOfUnity n K),
        ∀ (a : Δ) (α : radicalField Ω n Δ), α ^ n = algebraMap K (radicalField Ω n Δ) (a : Kˣ) →
          ∀ s, algebraMap K (radicalField Ω n Δ) (((Φ a).1 s : Kˣ) : K) = s α / α) ∧
    (∀ Δ : Subgroup Kˣ, powers K n ≤ Δ → Finite (Δ ⧸ (powers K n).subgroupOf Δ) →
      Module.finrank K (radicalField Ω n Δ) = Nat.card (Δ ⧸ (powers K n).subgroupOf Δ)) := by
  refine ⟨fun Δ _ => radicalField_hasExponent (Ω := Ω) hn char roots Δ, ?_, fun Δ hΔ => ⟨fun a ha => ?_,
    characterIso hn char roots Δ hΔ⟩, degree hn char roots⟩
  · have low (L : IntermediateField K Ω) : powers K n ≤ radicands n L := by
      rintro _ ⟨k, rfl⟩
      exact ⟨algebraMap K L (k : K), by simp⟩
    exact ⟨{ toFun := fun Δ => ⟨radicalField Ω n Δ.1, radicalField_hasExponent hn char roots Δ.1⟩
             invFun := fun L => ⟨radicands n L.1, low L.1⟩
             left_inv := fun Δ => Subtype.ext (radicands_radicalField hn char roots Δ.1 Δ.2)
             right_inv := fun L => Subtype.ext (radicalField_radicands hn roots L.1 L.2) },
      fun _ => rfl, fun _ => rfl⟩
  · have : a ∈ radicands n (radicalField Ω n Δ) :=
      (radicands_radicalField (Ω := Ω) hn char roots Δ hΔ).symm ▸ ha
    exact this

end Arche.Lessons.InfiniteGalois.Kummer
