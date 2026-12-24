import Arche.Lessons.LocalFields.Norm
import Arche.Lessons.LocalFields.Units
import Mathlib.FieldTheory.Galois.NormalBasis
import Arche.Lessons.Galois.Theorem90
import Mathlib.Data.ZMod.QuotientGroup

/-!
# The index of the norms in a cyclic extension

Certificate for `nt.lcf.norm-index.proof`. For a cyclic group with generator `σ` acting on a
commutative group `A` the cohomology groups `H²` and `H¹` are used in the explicit form `A^G / N A`
and `{N x = 1} / {σ y / y}`; their orders are the indices `h2` and `h1` below.
-/
set_option linter.unusedSectionVars false

universe u

namespace Arche.Lessons.LocalClassFields.NormIndex

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Extension
  Arche.Lessons.LocalFields.Norm Arche.Lessons.LocalFields.Units Module

/-! ### The two quotients of a group with two maps `N` and `D` -/

section Groups

variable {A : Type*} [CommGroup A] (N D : A →* A)

/-- The order of `H²(G, U) = U^G / N U`, where `D y = σ y / y`. -/
noncomputable def h2 (U : Subgroup A) : ℕ := (U.map N).relIndex (D.ker ⊓ U)

/-- The order of `H¹(G, U) = {x : N x = 1} / {σ y / y}`. -/
noncomputable def h1 (U : Subgroup A) : ℕ := (U.map D).relIndex (N.ker ⊓ U)

variable {N D}

/-- The elements whose image in `Q = U / V` is killed by `D` are the products of an element of `U`
killed by `D` and an element of `V`, when `V` has no cohomology. -/
theorem fixed_quotient {U V : Subgroup A} (hVU : V ≤ U) (hND : ∀ x, N (D x) = 1)
    (hDV : V.map D ≤ V) (h1V : N.ker ⊓ V ≤ V.map D) : U ⊓ V.comap D = (D.ker ⊓ U) ⊔ V := by
  apply le_antisymm
  · rintro x ⟨hxU, hx⟩
    obtain ⟨y, hy, hxy⟩ := h1V ⟨hND x, hx⟩
    refine Subgroup.mem_sup.2 ⟨x * y⁻¹, ⟨?_, U.mul_mem hxU (U.inv_mem (hVU hy))⟩, y, hy, by group⟩
    change D _ = 1
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  · refine sup_le (fun x hx => ⟨hx.2, ?_⟩) fun x hx => ⟨hVU hx, hDV ⟨x, hx, rfl⟩⟩
    change D x ∈ V
    rw [MonoidHom.mem_ker.1 hx.1]; exact V.one_mem

/-- `H²(G, U) ≅ H²(G, U / V)` when `V` has no cohomology: both quotients have the same order. -/
theorem h2_quotient {U V : Subgroup A} (hDN : ∀ x, D (N x) = 1) (hVU : V ≤ U) (hNU : U.map N ≤ U)
    (h2V : D.ker ⊓ V ≤ V.map N) : h2 N D U = (U.map N ⊔ V).relIndex ((D.ker ⊓ U) ⊔ V) := by
  have hle : U.map N ≤ D.ker ⊓ U := le_inf (by rintro _ ⟨x, -, rfl⟩; exact hDN x) hNU
  have e : (D.ker ⊓ U) ⊔ V = (D.ker ⊓ U) ⊔ (U.map N ⊔ V) := by
    rw [← sup_assoc, sup_eq_left.2 hle]
  have e2 : (U.map N ⊔ V) ⊓ (D.ker ⊓ U) = U.map N := by
    refine le_antisymm ?_ (le_inf le_sup_left hle)
    rintro x ⟨hx, hx', -⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.1 hx
    refine Subgroup.mul_mem _ hy (Subgroup.map_mono hVU (h2V ⟨?_, hz⟩))
    have h : D y = 1 := (hle hy).1
    change D (y * z) = 1 at hx'
    change D z = 1
    rwa [map_mul, h, one_mul] at hx'
  rw [e, Subgroup.relIndex_sup_right, ← Subgroup.inf_relIndex_right, e2, h2]

/-- Step 2, the count in the finite group `Q = U / V`:
`|Q| = |Q^G| |{σ y / y}| = |{N x = 1}| |N Q|`. So `H¹(G, U)` and `H²(G, U)` are finite and have the
same order. -/
theorem h1_eq_h2 {U V : Subgroup A} (hVU : V ≤ U) (hfin : V.relIndex U ≠ 0)
    (hND : ∀ x, N (D x) = 1) (hDN : ∀ x, D (N x) = 1)
    (hNU : U.map N ≤ U) (hDU : U.map D ≤ U) (hNV : V.map N ≤ V) (hDV : V.map D ≤ V)
    (h1V : N.ker ⊓ V ≤ V.map D) (h2V : D.ker ⊓ V ≤ V.map N) :
    h1 N D U = h2 N D U ∧ h2 N D U ≠ 0 := by
  -- the homomorphism `f` of `Q` has a kernel and an image
  have count (f : A →* A) (hf : V.map f ≤ V) :
      V.relIndex (U ⊓ V.comap f) * V.relIndex (U.map f ⊔ V) = V.relIndex U := by
    rw [Subgroup.relIndex_sup_right, ← Subgroup.relIndex_comap,
      ← Subgroup.inf_relIndex_left U (V.comap f)]
    exact Subgroup.relIndex_mul_relIndex _ _ _
      (le_inf hVU (Subgroup.map_le_iff_le_comap.1 hf)) inf_le_left
  have hD := count D hDV
  have hN := count N hNV
  rw [fixed_quotient hVU hND hDV h1V] at hD
  rw [fixed_quotient hVU hDN hNV h2V] at hN
  have hle2 : U.map N ⊔ V ≤ (D.ker ⊓ U) ⊔ V :=
    sup_le_sup_right (le_inf (by rintro _ ⟨x, -, rfl⟩; exact hDN x) hNU) _
  have hle1 : U.map D ⊔ V ≤ (N.ker ⊓ U) ⊔ V :=
    sup_le_sup_right (le_inf (by rintro _ ⟨x, -, rfl⟩; exact hND x) hDU) _
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ le_sup_right hle2,
    ← h2_quotient hDN hVU hNU h2V] at hD
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ le_sup_right hle1,
    ← h2_quotient hND hVU hDU h1V] at hN
  change _ * h1 N D U * _ = _ at hN
  have h0 := hfin
  rw [← hD] at h0
  have ha := right_ne_zero_of_mul h0
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  refine ⟨?_, right_ne_zero_of_mul (left_ne_zero_of_mul h0)⟩
  have h3 := hN.trans hD.symm
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero ha hb)) ?_
  linarith

/-- Step 3. The exact sequence `1 → H²(U) → H²(A) → ℤ/n → H³(U) → 1` for `1 → U → A → ℤ → 0`, as a
count, when `H¹(A)` is trivial and `N` is the multiplication by `n` on `ℤ`. -/
theorem index_of_valuation {U : Subgroup A} (w : A →* Multiplicative ℤ) (hw : Function.Surjective w)
    (hU : w.ker = U) {n : ℕ} (hn : 0 < n) (hwN : ∀ x, w (N x) = w x ^ n) (hwD : ∀ x, w (D x) = 1)
    (hDN : ∀ x, D (N x) = 1) (hND : ∀ x, N (D x) = 1) (h90 : ∀ x, N x = 1 → ∃ y, D y = x)
    (heq : h1 N D U = h2 N D U) (hne : h2 N D U ≠ 0) : N.range.relIndex D.ker = n := by
  have hNle : N.range ≤ D.ker := by rintro _ ⟨x, rfl⟩; exact hDN x
  have hDker : N.ker ⊓ U = (⊤ : Subgroup A).map D := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := h90 x hx.1; exact ⟨y, trivial, hy⟩
    · rintro ⟨y, -, rfl⟩; exact ⟨hND y, hU ▸ hwD y⟩
  -- `H¹(U)` is the cokernel of `H⁰(A) → ℤ`
  have e1 : h1 N D U = (U ⊔ D.ker).index := by
    rw [h1, hDker, ← Subgroup.relIndex_comap, Subgroup.comap_map_eq, Subgroup.relIndex_top_right]
  -- the norms have the values in `n ℤ`
  have e2 : (U ⊔ N.range).index = n := by
    have h : U ⊔ N.range = (AddSubgroup.zmultiples (n : ℤ)).toSubgroup.comap w := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, _, ⟨z, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 hx
        rw [← hU] at hy
        rw [Subgroup.mem_comap, map_mul, MonoidHom.mem_ker.1 hy, one_mul, hwN]
        exact ⟨Multiplicative.toAdd (w z), by simp [mul_comm]⟩
      · rintro ⟨k, hk⟩
        obtain ⟨z, hz⟩ := hw (Multiplicative.ofAdd k)
        refine Subgroup.mem_sup.2 ⟨x * (N z)⁻¹, ?_, N z, ⟨z, rfl⟩, by group⟩
        rw [← hU, MonoidHom.mem_ker, map_mul, map_inv, hwN, hz, mul_inv_eq_one]
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd]
        refine Eq.trans hk.symm ?_
        simp [mul_comm]
    rw [h, Subgroup.index_comap_of_surjective _ hw]
    exact (Int.index_zmultiples _).trans (Int.natAbs_natCast n)
  -- `H²(U)` is the kernel of `H²(A) → ℤ / n`
  have e3 : N.range.relIndex (N.range ⊔ (D.ker ⊓ U)) = h2 N D U := by
    have : N.range ⊓ (D.ker ⊓ U) = U.map N := by
      ext x
      constructor
      · rintro ⟨⟨y, rfl⟩, -, hy⟩
        refine ⟨y, ?_, rfl⟩
        subst hU
        change w (N y) = 1 at hy
        rw [hwN] at hy
        exact (pow_eq_one_iff_left hn.ne').1 hy
      · rintro ⟨y, hy, rfl⟩
        refine ⟨⟨y, rfl⟩, hDN y, ?_⟩
        subst hU
        change w y = 1 at hy
        change w (N y) = 1
        rw [hwN, hy, one_pow]
    rw [Subgroup.relIndex_sup_left, ← Subgroup.inf_relIndex_right, this, h2]
  have e4 : (N.range ⊔ (D.ker ⊓ U)).relIndex D.ker = (U ⊔ N.range).relIndex (U ⊔ D.ker) := by
    have h : (U ⊔ N.range) ⊓ D.ker = N.range ⊔ (D.ker ⊓ U) := by
      rw [sup_comm, sup_inf_assoc_of_le _ hNle, inf_comm]
    rw [← h, Subgroup.inf_relIndex_right]
    rw [show U ⊔ D.ker = D.ker ⊔ (U ⊔ N.range) by
      rw [sup_comm U N.range, ← sup_assoc, sup_eq_left.2 hNle, sup_comm]]
    rw [Subgroup.relIndex_sup_right]
  have e5 := Subgroup.relIndex_mul_index (sup_le_sup_left hNle U)
  rw [← e1, e2, heq, ← e4] at e5
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ le_sup_left (sup_le hNle inf_le_left), e3, mul_comm]
  exact e5

end Groups

/-! ### Step 1: units without cohomology -/

section Lattice

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
variable {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]

/-- A normal basis that consists of integers: the conjugates of one integer. -/
theorem exists_basis [IsGalois K L] (hv : IsLocalField v) :
    ∃ b : Basis (L ≃ₐ[K] L) K L, (∀ g, b g = g (b 1)) ∧ 0 ≤ extVal L hv (b 1) := by
  obtain ⟨π, hπ⟩ := hv.exists_unif
  let b0 := IsGalois.normalBasis K L
  obtain ⟨m, hm⟩ := exists_le_val (v := extVal L hv) (b0 1)
  have hp : π ^ m.natAbs ≠ 0 := pow_ne_zero _ hπ.ne_zero
  refine ⟨Basis.isUnitSMul b0 (w := fun _ => π ^ m.natAbs) fun _ => hp.isUnit, fun g => ?_, ?_⟩
  · rw [Basis.isUnitSMul_apply, Basis.isUnitSMul_apply, map_smul]
    exact congrArg _ (IsGalois.normalBasis_apply g)
  · rw [Basis.isUnitSMul_apply, Algebra.smul_def, (extVal L hv).map_mul]
    have h1 : ((m.natAbs : ℤ) : WithTop ℤ) ≤ extVal L hv (algebraMap K L (π ^ m.natAbs)) := by
      rw [val_algebraMap, hπ.val_pow]
      have := ramIdx_pos (L := L) hv
      rw [← WithTop.coe_nsmul]
      refine WithTop.coe_le_coe.2 ?_
      rw [nsmul_eq_mul]; exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast this)
    refine le_trans (WithTop.coe_le_coe.2 (by omega : (0 : ℤ) ≤ m.natAbs + m)) ?_
    rw [WithTop.coe_add]; exact add_le_add h1 hm

variable (b : Basis (L ≃ₐ[K] L) K L)

/-- `x ∈ π^i M`, where `M` is the set of the combinations of the basis with integral coefficients. -/
def Near (v : AddValuation K (WithTop ℤ)) (i : ℤ) (x : L) : Prop :=
  ∀ g, (i : WithTop ℤ) ≤ v (b.repr x g)

variable {b}

theorem Near.zero (i : ℤ) : Near b v i 0 := fun g => by simp

theorem Near.add {i : ℤ} {x y : L} (hx : Near b v i x) (hy : Near b v i y) : Near b v i (x + y) :=
  fun g => by rw [map_add]; exact v.map_le_add (hx g) (hy g)

theorem Near.neg {i : ℤ} {x : L} (hx : Near b v i x) : Near b v i (-x) :=
  fun g => by rw [map_neg, neg_apply, v.map_neg]; exact hx g

theorem Near.sub {i : ℤ} {x y : L} (hx : Near b v i x) (hy : Near b v i y) : Near b v i (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem Near.sum {ι : Type*} (s : Finset ι) {i : ℤ} {x : ι → L} (hx : ∀ j ∈ s, Near b v i (x j)) :
    Near b v i (∑ j ∈ s, x j) :=
  Finset.sum_induction _ (Near b v i) (fun _ _ => Near.add) (Near.zero i) hx

theorem Near.mono {i j : ℤ} (h : i ≤ j) {x : L} (hx : Near b v j x) : Near b v i x :=
  fun g => le_trans (WithTop.coe_le_coe.2 h) (hx g)

theorem Near.smul {i j : ℤ} {a : K} (ha : (i : WithTop ℤ) ≤ v a) {x : L} (hx : Near b v j x) :
    Near b v (i + j) (a • x) :=
  fun g => by rw [map_smul, smul_apply, smul_eq_mul]; exact coe_add_le v ha (hx g)

theorem near_basis (g : L ≃ₐ[K] L) : Near b v 0 (b g) := fun g' => by
  classical
  rw [b.repr_self, Finsupp.single_apply]; split <;> simp

/-- The group permutes the basis. -/
theorem repr_apply (hb : ∀ g, b g = g (b 1)) (σ : L ≃ₐ[K] L) (x : L) (g : L ≃ₐ[K] L) :
    b.repr (σ x) g = b.repr x (σ⁻¹ * g) := by
  classical
  have h : σ x = ∑ g, b.repr x (σ⁻¹ * g) • b g := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun g => ?_
    rw [map_smul, hb g, Equiv.coe_mulLeft, inv_mul_cancel_left, hb (σ * g)]; rfl
  rw [h, b.repr_sum_self]

theorem Near.map (hb : ∀ g, b g = g (b 1)) (σ : L ≃ₐ[K] L) {i : ℤ} {x : L} (hx : Near b v i x) :
    Near b v i (σ x) := fun g => by rw [repr_apply hb]; exact hx _

variable (hv : IsLocalField v)
include hv

/-- `π^i M ⊆ π^i 𝒪_L`. -/
theorem Near.val (hb : ∀ g, b g = g (b 1)) (h1 : 0 ≤ extVal L hv (b 1)) {i : ℕ} {x : L}
    (hx : Near b v i x) : ((i : ℤ) : WithTop ℤ) ≤ extVal L hv x := by
  rw [← b.sum_repr x]
  refine AddValuation.map_le_sum _ fun g _ => ?_
  rw [Algebra.smul_def, (extVal L hv).map_mul, hb g, extVal_algEquiv, val_algebraMap]
  have h2 : ((i : ℤ) : WithTop ℤ) ≤ ramIdx L hv • v (b.repr x g) := by
    obtain ⟨e, he⟩ : ∃ e, ramIdx L hv = e + 1 :=
      Nat.exists_eq_succ_of_ne_zero (ramIdx_pos (L := L) hv).ne'
    rw [he, succ_nsmul]
    refine (hx g).trans (le_add_of_nonneg_left (nsmul_nonneg (le_trans ?_ (hx g)) _))
    exact WithTop.coe_le_coe.2 (by positivity)
  simpa using add_le_add h2 h1

/-- `π^i 𝒪_L ⊆ π^(i-c) M` for one number `c`. -/
theorem exists_const (b : Basis (L ≃ₐ[K] L) K L) :
    ∃ c : ℕ, ∀ x, 0 ≤ extVal L hv x → Near b v (-c) x := by
  classical
  obtain ⟨c, hc⟩ := Arche.Lessons.LocalFields.ExtensionNorm.exists_coord_bound b hv
  exact ⟨c, fun x hx g => hc x (by rw [val_norm hv]; exact nsmul_nonneg hx _) g⟩

theorem near_of_val {c : ℕ} (hc : ∀ x, 0 ≤ extVal L hv x → Near b v (-c) x) {i : ℕ} {x : L}
    (hx : ((ramIdx L hv * i : ℕ) : ℤ) ≤ extVal L hv x) : Near b v (i - c) x := by
  obtain ⟨π, hπ⟩ := hv.exists_unif
  have hp : π ^ i ≠ 0 := pow_ne_zero _ hπ.ne_zero
  have h1 : 0 ≤ extVal L hv ((π ^ i)⁻¹ • x) := by
    rw [Algebra.smul_def, (extVal L hv).map_mul, val_algebraMap, ← zpow_natCast, ← zpow_neg,
      hπ.val_zpow, ← WithTop.coe_nsmul]
    have h0 : (0 : WithTop ℤ) = ((ramIdx L hv • (-(i : ℤ)) : ℤ) : WithTop ℤ) +
        (((ramIdx L hv * i : ℕ) : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add, nsmul_eq_mul, ← WithTop.coe_zero]
      congr 1; push_cast; ring
    rw [h0]; exact add_le_add le_rfl hx
  have h2 := (hc _ h1).smul (hπ.val_pow i).ge
  rwa [smul_smul, mul_inv_cancel₀ hp, one_smul, ← sub_eq_add_neg] at h2

theorem Near.mul (hb : ∀ g, b g = g (b 1)) (h1 : 0 ≤ extVal L hv (b 1)) {c : ℕ}
    (hc : ∀ x, 0 ≤ extVal L hv x → Near b v (-c) x) {i j : ℕ} {x y : L} (hx : Near b v i x)
    (hy : Near b v j y) : Near b v (i + j - c) (x * y) := by
  obtain ⟨π, hπ⟩ := hv.exists_unif
  have key {i : ℕ} {x : L} (hx : Near b v i x) : ∃ m, 0 ≤ extVal L hv m ∧ x = π ^ i • m := by
    refine ⟨(π ^ i)⁻¹ • x, ?_, ?_⟩
    · have h := hx.smul (a := (π ^ i)⁻¹) (i := -i) (by
        rw [← zpow_natCast, ← zpow_neg, hπ.val_zpow])
      rw [neg_add_cancel] at h
      exact h.val (i := 0) hv hb h1
    · rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hπ.ne_zero), one_smul]
  obtain ⟨m, hm, rfl⟩ := key hx
  obtain ⟨m', hm', rfl⟩ := key hy
  have h3 := (hc (m * m') (by rw [(extVal L hv).map_mul]; exact add_nonneg hm hm')).smul
    (hπ.val_pow (i + j)).ge
  rw [smul_mul_smul_comm, ← pow_add]
  refine h3.mono (by push_cast; omega)

/-- **The group `V_s = 1 + π^s M`** for `s > c`. -/
def V (hb : ∀ g, b g = g (b 1)) (h1 : 0 ≤ extVal L hv (b 1)) {c : ℕ}
    (hc : ∀ x, 0 ≤ extVal L hv x → Near b v (-c) x) (s : ℕ) (hs : c < s) : Subgroup Lˣ where
  carrier := {u | Near b v s ((u : L) - 1)}
  one_mem' := by simpa using Near.zero _
  mul_mem' {x y} hx hy := by
    have h := (Near.add hx hy).add ((Near.mul hv hb h1 hc hx hy).mono (i := s) (by omega))
    change Near b v s _
    rw [Units.val_mul]
    convert h using 1; ring
  inv_mem' {u} hu := by
    -- the geometric series
    set a : L := 1 - u
    have ha : Near b v s a := by simpa [a] using hu.neg
    have hv1 : extVal L hv (u : L) = 0 := val_of_near
      (le_trans (WithTop.coe_le_coe.2 (by omega)) (hu.val hv hb h1))
    have hpow (r : ℕ) : Near b v s (a ^ (r + 1)) := by
      induction r with
      | zero => simpa using ha
      | succ r ih => rw [pow_succ]; exact (Near.mul hv hb h1 hc ih ha).mono (by omega)
    obtain ⟨r, hr⟩ : ∃ r, ramIdx L hv * (s + c) = r + 1 :=
      Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (ramIdx_pos hv).ne' (by omega))
    have hlast : Near b v s (a ^ (r + 1) * (u : L)⁻¹) := by
      refine (near_of_val hv hc (i := s + c) ?_).mono (by push_cast; omega)
      rw [hr, (extVal L hv).map_mul, AddValuation.map_inv, hv1]
      have h2 := coe_mul_le_pow (v := extVal L hv) (hu.neg.val hv hb h1) (r + 1)
      rw [neg_sub] at h2
      have h3 : ((r + 1 : ℕ) : ℤ) ≤ (s : ℤ) * (r + 1 : ℕ) :=
        le_mul_of_one_le_left (by positivity) (by omega)
      rw [neg_zero, add_zero]
      exact le_trans (WithTop.coe_le_coe.2 (by rw [mul_comm]; exact h3)) h2
    have e : ((u⁻¹ : Lˣ) : L) - 1 = ∑ i ∈ Finset.range r, a ^ (i + 1) + a ^ (r + 1) * (u : L)⁻¹ := by
      have h4 := mul_neg_geom_sum a (r + 1)
      rw [show 1 - a = u by simp [a]] at h4
      have h5 : ∑ i ∈ Finset.range (r + 1), a ^ i = (1 - a ^ (r + 1)) * (u : L)⁻¹ := by
        rw [← h4]; field_simp [u.ne_zero]
      rw [Finset.sum_range_succ', pow_zero] at h5
      rw [Units.val_inv_eq_inv_val, eq_sub_of_add_eq h5]; ring
    change Near b v s _
    rw [e]
    exact (Near.sum _ fun i _ => hpow i).add hlast

variable (hb : ∀ g, b g = g (b 1)) (h1 : 0 ≤ extVal L hv (b 1)) {c : ℕ}
  (hc : ∀ x, 0 ≤ extVal L hv x → Near b v (-c) x)

omit hv in
theorem mem_V {hv : IsLocalField v} {h1 : 0 ≤ extVal L hv (b 1)}
    {hc : ∀ x, 0 ≤ extVal L hv x → Near b v (-c) x} {s : ℕ} {hs : c < s} {u : Lˣ} :
    u ∈ V hv hb h1 hc s hs ↔ Near b v s ((u : L) - 1) := Iff.rfl

/-- `V_s` is described by differences: `x / y ∈ V_s` for `x, y ∈ V_r` if `x - y ∈ π^s M`. -/
theorem mul_near {r s : ℕ} (hr : c < r) (_ : c < s) {x : L} {y : Lˣ} (hx : Near b v s x)
    (hy : y ∈ V hv hb h1 hc r hr) : Near b v s (x * y) := by
  have h := hx.add ((Near.mul hv hb h1 hc hx hy).mono (i := s) (by omega))
  convert h using 1; ring

include hb h1 hc in
theorem prod_near {s : ℕ} (hs : c < s) {ι : Type*} (t : Finset ι) {z : ι → L}
    (hz : ∀ i ∈ t, Near b v s (z i)) :
    Near b v (s + 1) (∏ i ∈ t, (1 + z i) - 1 - ∑ i ∈ t, z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Near.zero _
  | insert a t ha ih =>
    have h2 := ih fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have h3 : Near b v s (∏ i ∈ t, (1 + z i) - 1) := by
      have := (h2.mono (i := s) (by omega)).add
        (Near.sum t fun i hi => hz i (Finset.mem_insert_of_mem hi))
      simpa using this
    have h4 := h2.add ((Near.mul hv hb h1 hc (hz a (Finset.mem_insert_self _ _)) h3).mono
      (i := s + 1) (by omega))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    convert h4 using 1; ring

/-- The norm, as a homomorphism of `Lˣ`. -/
noncomputable def Nm (K L : Type*) [Field K] [Field L] [Algebra K L] : Lˣ →* Lˣ :=
  (Units.map (algebraMap K L : K →* L)).comp (normHom K L)

/-- The homomorphism `y ↦ σ y / y` of `Lˣ`. -/
noncomputable def Df (σ : L ≃ₐ[K] L) : Lˣ →* Lˣ := Units.map (σ : L →* L) / MonoidHom.id _

omit hv in
theorem coe_Nm [IsGalois K L] (u : Lˣ) : (Nm K L u : L) = ∏ g : L ≃ₐ[K] L, g u :=
  Algebra.norm_eq_prod_automorphisms K (u : L)

omit hv in
theorem coe_Df (σ : L ≃ₐ[K] L) (u : Lˣ) : (Df σ u : L) = σ u / u := by
  simp [Df]

omit hv in
theorem Df_eq_one {σ : L ≃ₐ[K] L} {u : Lˣ} : Df σ u = 1 ↔ σ (u : L) = u := by
  rw [Units.ext_iff, coe_Df, Units.val_one, div_eq_one_iff_eq u.ne_zero]

variable [IsGalois K L] {σ : L ≃ₐ[K] L} (hσ : ∀ g, g ∈ Subgroup.zpowers σ)

omit hv in
theorem fixed_iff (hσ : ∀ g, g ∈ Subgroup.zpowers σ) {x : L} : σ x = x ↔ ∀ g : L ≃ₐ[K] L, g x = x := by
  refine ⟨fun h g => ?_, fun h => h σ⟩
  have : σ ∈ MulAction.stabilizer (L ≃ₐ[K] L) x := h
  exact Subgroup.zpowers_le.2 this (hσ g)

theorem map_V (g : L ≃ₐ[K] L) {s : ℕ} (hs : c < s) {u : Lˣ} (hu : u ∈ V hv hb h1 hc s hs) :
    Units.map (g : L →* L) u ∈ V hv hb h1 hc s hs := by
  have h := Near.map hb g hu
  rw [map_sub, map_one] at h; exact h

theorem Df_V {s : ℕ} (hs : c < s) {u : Lˣ} (hu : u ∈ V hv hb h1 hc s hs) :
    Df σ u ∈ V hv hb h1 hc s hs := by
  change Units.map _ u / u ∈ _
  exact Subgroup.div_mem _ (map_V hv hb h1 hc σ hs hu) hu

omit hv in
theorem Nm_eq (u : Lˣ) : Nm K L u = ∏ g : L ≃ₐ[K] L, Units.map (g : L →* L) u :=
  Units.ext (by rw [coe_Nm]; simp)

theorem Nm_V {s : ℕ} (hs : c < s) {u : Lˣ} (hu : u ∈ V hv hb h1 hc s hs) :
    Nm K L u ∈ V hv hb h1 hc s hs := by
  rw [Nm_eq]; exact Subgroup.prod_mem _ fun g _ => map_V hv hb h1 hc g hs hu

/-- An invariant element of `V_s` is a norm up to an element of `V_(s+1)`: in `M / πM` an invariant
`∑ a_g g(w)` has all `a_g` equal, so it is the norm (the sum of the conjugates) of `a w`. -/
theorem step_norm {s : ℕ} (hs : c < s) {u : Lˣ} (hu : u ∈ V hv hb h1 hc s hs)
    (hfix : ∀ g : L ≃ₐ[K] L, g (u : L) = u) :
    ∃ y ∈ V hv hb h1 hc s hs, u * (Nm K L y)⁻¹ ∈ V hv hb h1 hc (s + 1) (by omega) := by
  set m : L := u - 1
  have hm (g : L ≃ₐ[K] L) : b.repr m g = b.repr m 1 := by
    have h : g m = m := by simp only [m, map_sub, map_one, hfix]
    have h2 := repr_apply hb g m g
    rwa [h, inv_mul_cancel] at h2
  set a : K := b.repr m 1
  have hz : Near b v s (a • b 1) := by
    have h := (near_basis (v := v) (b := b) 1).smul (hu 1)
    rwa [add_zero] at h
  have hsum : ∑ g : L ≃ₐ[K] L, g (a • b 1) = m := by
    conv_rhs => rw [← b.sum_repr m]
    exact Finset.sum_congr rfl fun g _ => by rw [map_smul, ← hb, hm]
  have hy0 : 1 + a • b 1 ≠ 0 := fun h0 => by
    have h2 : extVal L hv (1 + a • b 1) = 0 := val_of_near (by
      rw [add_sub_cancel_left]
      exact le_trans (WithTop.coe_le_coe.2 (by omega)) (hz.val hv hb h1))
    rw [h0, AddValuation.map_zero] at h2; exact absurd h2 (by simp)
  let y : Lˣ := Units.mk0 _ hy0
  have hy : y ∈ V hv hb h1 hc s hs := by
    change Near b v s ((1 + a • b 1) - 1)
    rwa [add_sub_cancel_left]
  refine ⟨y, hy, ?_⟩
  have h3 := prod_near hv hb h1 hc hs Finset.univ (z := fun g : L ≃ₐ[K] L => g (a • b 1))
    fun g _ => Near.map hb g hz
  have h4 : Near b v ((s + 1 : ℕ) : ℤ) ((u : L) - Nm K L y) := by
    have h5 := h3.neg
    rw [hsum] at h5
    push_cast
    convert h5 using 1
    rw [coe_Nm]
    simp only [y, Units.val_mk0, map_add, map_one, m]
    ring
  have h6 := mul_near hv hb h1 hc hs (by omega) h4
    ((V hv hb h1 hc s hs).inv_mem (Nm_V hv hb h1 hc hs hy))
  change Near b v _ _
  convert h6 using 1
  push_cast
  have := (Nm K L y).ne_zero
  field_simp

include hb hσ in
/-- The conjugates of `w` differ from `w` by elements `σ t - t` with `t ∈ M`. -/
theorem exists_diff (g : L ≃ₐ[K] L) : ∃ t, Near b v 0 t ∧ b g - b 1 = σ t - t := by
  obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hσ g)
  dsimp only
  induction k with
  | zero => exact ⟨0, Near.zero 0, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht, h⟩ := ih
    refine ⟨t + b (σ ^ k), ht.add (near_basis _), ?_⟩
    rw [map_add, hb (σ ^ (k + 1)), hb (σ ^ k), pow_succ', AlgEquiv.mul_apply, ← hb (σ ^ k)]
    linear_combination h

include hσ in
/-- An element of `V_s` with the norm `1` is `σ y / y` up to an element of `V_(s+1)`: in `M / πM` the
sum of its coefficients is `0`, and the differences `g(w) - w` span these elements. -/
theorem step_diff {s : ℕ} (hs : c < s) {u : Lˣ} (hu : u ∈ V hv hb h1 hc s hs)
    (hN : Nm K L u = 1) :
    ∃ y ∈ V hv hb h1 hc s hs, u * (Df σ y)⁻¹ ∈ V hv hb h1 hc (s + 1) (by omega) := by
  set m : L := u - 1
  have hum : (u : L) = 1 + m := by simp [m]
  have hmem : Near b v s m := hu
  -- the sum of the coefficients
  have h3 := prod_near hv hb h1 hc hs Finset.univ (z := fun g : L ≃ₐ[K] L => g m)
    fun g _ => Near.map hb g hu
  have h4 : ∏ g : L ≃ₐ[K] L, (1 + g m) = 1 := by
    have h := congrArg Units.val hN
    rw [coe_Nm, hum] at h
    simpa using h
  rw [h4, sub_self, zero_sub] at h3
  set S : K := ∑ g, b.repr m g
  have hS : ((s + 1 : ℤ) : WithTop ℤ) ≤ v S := by
    have h5 := h3.neg 1
    rw [neg_neg, map_sum, sum_apply] at h5
    refine h5.trans (le_of_eq (congrArg v ?_))
    simp only [repr_apply hb, mul_one]
    exact Fintype.sum_equiv (Equiv.inv _) _ _ fun g => rfl
  choose t ht htd using exists_diff hv hb hσ
  let z : L := ∑ g, b.repr m g • t g
  have hz : Near b v s z := Near.sum _ fun g _ => by simpa using (ht g).smul (hmem g)
  have hmz : m = σ z - z + S • b 1 := by
    conv_lhs => rw [← b.sum_repr m]
    simp only [z, S, map_sum, map_smul, Finset.sum_smul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← smul_sub, ← htd, smul_sub]; abel
  have hy0 : 1 + z ≠ 0 := fun h0 => by
    have h2 : extVal L hv (1 + z) = 0 := val_of_near (by
      rw [add_sub_cancel_left]
      exact le_trans (WithTop.coe_le_coe.2 (by omega)) (hz.val hv hb h1))
    rw [h0, AddValuation.map_zero] at h2; exact absurd h2 (by simp)
  let y : Lˣ := Units.mk0 _ hy0
  have hy : y ∈ V hv hb h1 hc s hs := by
    change Near b v s ((1 + z) - 1)
    rwa [add_sub_cancel_left]
  refine ⟨y, hy, ?_⟩
  have h5 : Near b v ((s + 1 : ℕ) : ℤ) ((u : L) * y - σ y) := by
    have h6 := ((near_basis (v := v) (b := b) 1).smul hS).add
      ((Near.mul hv hb h1 hc hmem hz).mono (i := s + 1 + 0) (by omega))
    rw [add_zero] at h6
    push_cast
    convert h6 using 1
    simp only [y, Units.val_mk0, map_add, map_one, hum]
    linear_combination hmz
  have h7 := mul_near hv hb h1 hc hs (by omega) h5
    ((V hv hb h1 hc s hs).inv_mem (map_V hv hb h1 hc σ hs hy))
  change Near b v _ _
  convert h7 using 1
  have h8 := y.ne_zero
  have h9 : σ (y : L) ≠ 0 := (map_ne_zero σ).2 h8
  rw [Units.val_mul, Units.val_inv_eq_inv_val, coe_Df, Units.val_inv_eq_inv_val, Units.coe_map]
  simp only [MonoidHom.coe_ofClass]
  field_simp

omit [IsGalois K L] in
/-- **Successive approximation.** If every element of `V_s ∩ X` is in the image of `Φ` up to an element
of the next group, then it is in the image. The solution is an infinite product. -/
theorem solve (Φ : Lˣ →* Lˣ) (X : Subgroup Lˣ) (hX : ∀ y, Φ y ∈ X)
    (hΦ : ∀ s (hs : c < s), ∀ y ∈ V hv hb h1 hc s hs, Φ y ∈ V hv hb h1 hc s hs)
    (hstep : ∀ s (hs : c < s), ∀ u ∈ V hv hb h1 hc s hs, u ∈ X →
      ∃ y ∈ V hv hb h1 hc s hs, u * (Φ y)⁻¹ ∈ V hv hb h1 hc (s + 1) (by omega))
    {s : ℕ} (hs : c < s) {u : Lˣ} (hu : u ∈ V hv hb h1 hc s hs) (huX : u ∈ X) :
    ∃ y ∈ V hv hb h1 hc s hs, Φ y = u := by
  let S (j : ℕ) := {z : Lˣ // z ∈ V hv hb h1 hc s hs ∧
    u * (Φ z)⁻¹ ∈ V hv hb h1 hc (s + j) (by omega)}
  have hVle {i j : ℕ} (hi : c < i) (hij : i ≤ j) : V hv hb h1 hc j (by omega) ≤ V hv hb h1 hc i hi :=
    fun x hx => Near.mono (by omega) hx
  have hnxt (j : ℕ) (z : S j) : ∃ z' : S (j + 1), z'.1 * z.1⁻¹ ∈ V hv hb h1 hc (s + j) (by omega) := by
    obtain ⟨y, hy, h⟩ := hstep _ (by omega) _ z.2.2 (X.mul_mem huX (X.inv_mem (hX _)))
    refine ⟨⟨z.1 * y, Subgroup.mul_mem _ z.2.1 (hVle hs (by omega) hy), ?_⟩, ?_⟩
    · rw [map_mul, mul_inv, ← mul_assoc]; exact h
    · rwa [mul_inv_cancel_comm]
  choose nxt hnxt using hnxt
  let z (j : ℕ) : S j := Nat.rec ⟨1, Subgroup.one_mem _, by simpa using hu⟩ nxt j
  have hz (j : ℕ) : Near b v (s + j) (((z (j + 1)).1 : L) - (z j).1) := by
    have h := mul_near hv hb h1 hc hs (by omega) (hnxt j (z j)) (z j).2.1
    push_cast at h
    convert h using 1
    have := (z j).1.ne_zero
    change ((nxt j (z j)).1 : L) - _ = _
    field_simp
  obtain ⟨Z, hZ, -⟩ := (isLocalField_ext (L := L) hv).exists_limit (x := fun j => ((z j).1 : L))
    fun j => le_trans (WithTop.coe_le_coe.2 (by push_cast; omega))
      ((show Near b v ((s + j : ℕ) : ℤ) _ by exact_mod_cast hz j).val hv hb h1)
  have hdiff (j k : ℕ) : Near b v (s + j) (((z (j + k)).1 : L) - (z j).1) := by
    induction k with
    | zero => simpa using Near.zero _
    | succ k ih =>
      have h := ((hz (j + k)).mono (i := s + j) (by push_cast; omega)).add ih
      rwa [sub_add_sub_cancel] at h
  -- the limit, compared with the partial products
  have hlim (j : ℕ) : Near b v (s + j) (Z - (z j).1) := by
    obtain ⟨M, hM⟩ := hZ ((ramIdx L hv * (s + j + c) : ℕ) : ℤ)
    have h := (near_of_val hv hc (hM (j + M) (by omega))).mono (i := s + j) (by push_cast; omega)
    simpa using h.add (hdiff j M)
  have hZ0 : Z ≠ 0 := by
    rintro rfl
    have h2 : Near b v s (-1 : L) := by simpa [z] using hlim 0
    have h3 := h2.val hv hb h1
    rw [AddValuation.map_neg, AddValuation.map_one] at h3
    exact absurd h3 (not_le.2 (WithTop.coe_lt_coe.2 (by omega : (0 : ℤ) < s)))
  let Y : Lˣ := Units.mk0 Z hZ0
  have hY (j : ℕ) : Y * (z j).1⁻¹ ∈ V hv hb h1 hc (s + j) (by omega) := by
    have h := mul_near hv hb h1 hc hs (s := s + j) (by omega) (by push_cast; exact hlim j)
      ((V hv hb h1 hc s hs).inv_mem (z j).2.1)
    change Near b v _ _
    convert h using 1
    have := (z j).1.ne_zero
    simp only [Y, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
    field_simp
  refine ⟨Y, by simpa [z] using hY 0, ?_⟩
  have hall (j : ℕ) : u * (Φ Y)⁻¹ ∈ V hv hb h1 hc (s + j) (by omega) := by
    have h := Subgroup.mul_mem _ (z j).2.2 (Subgroup.inv_mem _ (hΦ _ _ _ (hY j)))
    convert h using 1
    rw [map_mul, map_inv]; group
  have h1' : u * (Φ Y)⁻¹ = 1 := by
    refine Units.ext (sub_eq_zero.1 (eq_zero_of_forall (extVal L hv) fun m => ?_))
    exact le_trans (WithTop.coe_le_coe.2 (by push_cast; omega))
      (Near.val hv hb h1 (hall m.toNat))
  exact (mul_inv_eq_one.1 h1').symm

end Lattice

/-! ### Steps 1 and 2 for the units of `L` -/

section Field

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- `U_m` has a finite index in the group of units. -/
theorem relIndex_U (hv : IsLocalField v) (m : ℕ) : (U v m).relIndex (U v 0) ≠ 0 := by
  have := Arche.Lessons.LocalFields.Expansion.finite_quotient hv m
  let f : U v 0 →* (𝒪 v ⧸ 𝔭 v ^ m) :=
    { toFun := fun u => Ideal.Quotient.mk _ ⟨(u : Kˣ), u.2.1.ge⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h : (U v m).subgroupOf (U v 0) = f.toHomUnits.ker := by
    ext u
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, Units.ext_iff]
    change _ ↔ Ideal.Quotient.mk (𝔭 v ^ m) ⟨(u : Kˣ), u.2.1.ge⟩ = Ideal.Quotient.mk (𝔭 v ^ m) 1
    rw [Ideal.Quotient.eq, hv.mem_𝔭_pow]
    exact ⟨fun h => h.2, fun h => ⟨u.2.1, h⟩⟩
  rw [Subgroup.relIndex, h, Subgroup.index_ker]
  exact Nat.card_pos.ne'

variable {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **Steps 1 and 2.** `H¹(G, U_L)` and `H²(G, U_L)` are finite and have the same order. -/
theorem units_count [IsGalois K L] (hv : IsLocalField v) {σ : L ≃ₐ[K] L}
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    h1 (Nm K L) (Df σ) (U (extVal L hv) 0) = h2 (Nm K L) (Df σ) (U (extVal L hv) 0) ∧
      h2 (Nm K L) (Df σ) (U (extVal L hv) 0) ≠ 0 := by
  obtain ⟨b, hb, hw⟩ := exists_basis (L := L) hv
  obtain ⟨c, hc⟩ := exists_const hv b
  have hs : c < c + 1 := Nat.lt_succ_self c
  have hle : V hv hb hw hc (c + 1) hs ≤ U (extVal L hv) 0 := fun u hu => by
    have h := Near.val hv hb hw hu
    have h0 : extVal L hv (u : L) = 0 :=
      val_of_near (le_trans (WithTop.coe_le_coe.2 (by omega)) h)
    exact ⟨h0, le_trans (WithTop.coe_le_coe.2 (by omega)) h⟩
  have hge : U (extVal L hv) (ramIdx L hv * (c + 1 + c)) ≤ V hv hb hw hc (c + 1) hs := fun u hu => by
    exact (near_of_val hv hc hu.2).mono (by push_cast; omega)
  have hval (g : L ≃ₐ[K] L) (u : Lˣ) (hu : u ∈ U (extVal L hv) 0) :
      Units.map (g : L →* L) u ∈ U (extVal L hv) 0 := by
    refine ⟨(extVal_algEquiv hv g _).trans hu.1, ?_⟩
    have h : ((Units.map (g : L →* L) u : Lˣ) : L) - 1 = g ((u : L) - 1) := by simp
    rw [h, extVal_algEquiv]; exact hu.2
  have hDN (x : Lˣ) : Df σ (Nm K L x) = 1 := Df_eq_one.2 (σ.commutes _)
  have hND (x : Lˣ) : Nm K L (Df σ x) = 1 := by
    apply Units.ext
    rw [coe_Nm, coe_Df]
    simp only [map_div₀, Finset.prod_div_distrib]
    have h : ∏ g : L ≃ₐ[K] L, g (σ (x : L)) = ∏ g : L ≃ₐ[K] L, g (x : L) :=
      Fintype.prod_equiv (Equiv.mulRight σ) _ _ fun g => rfl
    rw [h, div_self (Finset.prod_ne_zero_iff.2 fun g _ => (map_ne_zero g).2 x.ne_zero), Units.val_one]
  refine h1_eq_h2 hle (fun h => relIndex_U (isLocalField_ext hv) _
    (Subgroup.relIndex_eq_zero_of_le_left hge h)) hND hDN ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    rw [Nm_eq]; exact Subgroup.prod_mem _ fun g _ => hval g u hu
  · rintro _ ⟨u, hu, rfl⟩
    exact Subgroup.div_mem _ (hval σ u hu) hu
  · rintro _ ⟨u, hu, rfl⟩; exact Nm_V hv hb hw hc hs hu
  · rintro _ ⟨u, hu, rfl⟩; exact Df_V hv hb hw hc hs hu
  · rintro u ⟨h, hu⟩
    exact solve hv hb hw hc (Df σ) (Nm K L).ker hND (fun s hs y hy => Df_V hv hb hw hc hs hy)
      (fun s hs u hu h => step_diff hv hb hw hc hσ hs hu h) hs hu h
  · rintro u ⟨h, hu⟩
    exact solve hv hb hw hc (Nm K L) (Df σ).ker hDN (fun s hs y hy => Nm_V hv hb hw hc hs hy)
      (fun s hs u hu h => step_norm hv hb hw hc hs hu ((fixed_iff hσ).1 (Df_eq_one.1 h))) hs hu h

/-- Hilbert's Theorem 90 with the quotient `σ y / y`. -/
theorem hilbert90 [IsGalois K L] {σ : L ≃ₐ[K] L} (hσ : ∀ g, g ∈ Subgroup.zpowers σ) {x : L}
    (hx : Algebra.norm K x = 1) : ∃ y : Lˣ, x = σ y / y := by
  obtain ⟨y, hy0, hy⟩ := Arche.Lessons.Galois.Theorem90.hilbert σ hσ x (by
    rw [← Algebra.norm_eq_prod_automorphisms, hx, map_one])
  have h2 : σ y ≠ 0 := (map_ne_zero σ).2 hy0
  exact ⟨Units.mk0 y⁻¹ (inv_ne_zero hy0), by rw [hy, Units.val_mk0, map_inv₀]; field_simp⟩

/-- **Step 3**: for a cyclic group the index of the norms is the degree. -/
theorem index_cyclic [IsGalois K L] (hv : IsLocalField v) [IsCyclic (L ≃ₐ[K] L)] :
    (normHom K L).range.index = finrank K L := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
  obtain ⟨heq, hne⟩ := units_count hv hσ
  let w : Lˣ →* Multiplicative ℤ :=
    { toFun := fun u => Multiplicative.ofAdd (ord (extVal L hv) (u : L))
      map_one' := by rw [Units.val_one, ord_eq (extVal L hv) (m := 0) (by simp)]; rfl
      map_mul' := fun x y => by rw [Units.val_mul, ord_mul _ x.ne_zero y.ne_zero]; rfl }
  have hsurj : Function.Surjective w := fun m => by
    obtain ⟨π, hπ⟩ := exists_unif_ext (L := L) hv
    refine ⟨Units.mk0 π hπ.ne_zero ^ Multiplicative.toAdd m, ?_⟩
    change Multiplicative.ofAdd (ord _ _) = m
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ord_zpow _ hπ.ne_zero, hπ.ord_eq_one, mul_one]
    rfl
  have hker : w.ker = U (extVal L hv) 0 := by
    ext u
    have h : u ∈ U (extVal L hv) 0 ↔ extVal L hv (u : L) = 0 := by
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      exact (extVal L hv).map_le_sub h.ge (by simp)
    rw [h, ← coe_ord _ u.ne_zero]
    change Multiplicative.ofAdd _ = 1 ↔ _
    rw [ofAdd_eq_one]; exact WithTop.coe_eq_zero.symm
  have hDN (x : Lˣ) : Df σ (Nm K L x) = 1 := Df_eq_one.2 (σ.commutes _)
  have hg (g : L ≃ₐ[K] L) (x : L) : ord (extVal L hv) (g x) = ord (extVal L hv) x := by
    rw [ord, ord, extVal_algEquiv]
  have hND (x : Lˣ) : Nm K L (Df σ x) = 1 := by
    apply Units.ext
    rw [coe_Nm, coe_Df]
    simp only [map_div₀, Finset.prod_div_distrib]
    have h : ∏ g : L ≃ₐ[K] L, g (σ (x : L)) = ∏ g : L ≃ₐ[K] L, g (x : L) :=
      Fintype.prod_equiv (Equiv.mulRight σ) _ _ fun g => rfl
    rw [h, div_self (Finset.prod_ne_zero_iff.2 fun g _ => (map_ne_zero g).2 x.ne_zero), Units.val_one]
  have hwg (g : L ≃ₐ[K] L) (x : Lˣ) : w (Units.map (g : L →* L) x) = w x :=
    congrArg Multiplicative.ofAdd (hg g x)
  have h := index_of_valuation (N := Nm K L) (D := Df σ) w hsurj hker (n := finrank K L) finrank_pos
    (fun x => by
      rw [Nm_eq, map_prod, Finset.prod_congr rfl fun g _ => hwg g x, Finset.prod_const,
        Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank])
    (fun x => by
      change w (Units.map _ x / x) = 1
      rw [map_div, hwg, div_self'])
    hDN hND (fun x hx => by
      have h1 : Algebra.norm K (x : L) = 1 := (algebraMap K L).injective
        (by rw [map_one]; exact congrArg Units.val hx)
      obtain ⟨y, hy⟩ := hilbert90 hσ h1
      exact ⟨y, Units.ext (by rw [coe_Df, hy])⟩) heq hne
  -- the invariant elements are those of `K`
  let i : Kˣ →* Lˣ := Units.map (algebraMap K L : K →* L)
  have hi : Function.Injective i := Units.map_injective (algebraMap K L).injective
  have h3 : (Df σ).ker = (⊤ : Subgroup Kˣ).map i := by
    ext u
    constructor
    · intro hu
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1
        ((IsGalois.mem_bot_iff_fixed (F := K) (E := L) (u : L)).2 ((fixed_iff hσ).1 (Df_eq_one.1 hu)))
      have ha0 : a ≠ 0 := by rintro rfl; exact u.ne_zero (by rw [← ha, map_zero])
      exact ⟨Units.mk0 a ha0, trivial, Units.ext ha⟩
    · rintro ⟨a, -, rfl⟩
      exact Df_eq_one.2 (σ.commutes _)
  have h4 : (Nm K L).range = (normHom K L).range.map i := by
    rw [MonoidHom.map_range]; rfl
  rwa [h3, h4, Subgroup.relIndex_map_map_of_injective _ _ hi, Subgroup.relIndex_top_right] at h

/-- For a nontrivial finite abelian group there is a proper subgroup with a cyclic quotient. -/
theorem exists_cyclic_quotient (G : Type*) [Group G] [Finite G] [Nontrivial G]
    (hG : ∀ a b : G, a * b = b * a) :
    ∃ (H : Subgroup G) (_ : H.Normal), H ≠ ⊤ ∧ IsCyclic (G ⧸ H) := by
  obtain ⟨H, hH, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
  have hn : H.Normal := ⟨fun a ha g => by rwa [hG g a, mul_inv_cancel_right]⟩
  refine ⟨H, hn, hH.1, ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra! h; exact hH.1 (eq_top_iff.2 fun g _ => h g)
  refine ⟨(g : G ⧸ H), fun q => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  have h : a ∈ H ⊔ Subgroup.zpowers g := by
    rw [hH.2 _ (lt_of_le_of_ne le_sup_left fun h => hg (h ▸ Subgroup.mem_sup_right
      (Subgroup.mem_zpowers g)))]
    trivial
  rw [← SetLike.mem_coe, Subgroup.normal_mul] at h
  obtain ⟨x, hx, _, ⟨k, rfl⟩, rfl⟩ := h
  refine ⟨k, ?_⟩
  change ((g : G ⧸ H)) ^ k = _
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff x).2 hx, one_mul]; rfl

/-- **Step 4**, one step of the induction: `M / K` is cyclic, and the bound holds for `L / M`. -/
theorem index_tower [IsGalois K L] (hv : IsLocalField v) (M : IntermediateField K L) [IsGalois K M]
    [IsCyclic (M ≃ₐ[K] M)] (h0 : (normHom M L).range.index ≠ 0)
    (hM : (normHom M L).range.index ≤ finrank M L) :
    (normHom K L).range.index ≠ 0 ∧ (normHom K L).range.index ≤ finrank K L := by
  have e : (normHom K L).range = (normHom M L).range.map (normHom K M) := by
    rw [MonoidHom.map_range]
    congr 1
    ext x
    exact (Algebra.norm_norm (R := K) (S := M) (a := (x : L))).symm
  have h1 : (normHom K L).range ≤ (normHom K M).range := by
    rw [e]; rintro _ ⟨y, -, rfl⟩; exact ⟨y, rfl⟩
  have h2 : (normHom K L).range.relIndex (normHom K M).range ∣ (normHom M L).range.index := by
    rw [e, MonoidHom.range_eq_map (normHom K M), Subgroup.relIndex_map_map, top_sup_eq,
      Subgroup.relIndex_top_right]
    exact Subgroup.index_dvd_of_le le_sup_left
  have h3 := Subgroup.relIndex_mul_index h1
  rw [index_cyclic hv] at h3
  have h4 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h2
  rw [← h3, ← finrank_mul_finrank K M L, mul_comm (finrank K M)]
  exact ⟨mul_ne_zero (ne_zero_of_dvd_ne_zero h0 h2) finrank_pos.ne',
    Nat.mul_le_mul_right _ (h4.trans hM)⟩

/-- The field `M ≠ K` with a cyclic group. -/
theorem exists_cyclic_field [IsGalois K L] (hG : ∀ a b : L ≃ₐ[K] L, a * b = b * a)
    (h1 : 1 < finrank K L) : ∃ (M : IntermediateField K L) (_ : IsGalois K M),
      IsCyclic (M ≃ₐ[K] M) ∧ 1 < finrank K M := by
  have : Nontrivial (L ≃ₐ[K] L) := by
    rw [← Finite.one_lt_card_iff_nontrivial, IsGalois.card_aut_eq_finrank]; exact h1
  obtain ⟨H, hn, hH, hc⟩ := exists_cyclic_quotient _ hG
  have e := IsGalois.normalAutEquivQuotient H
  have hgal : IsGalois K (IntermediateField.fixedField H) := inferInstance
  refine ⟨_, hgal, e.isCyclic.1 hc, ?_⟩
  rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr e.toEquiv]
  have h2 : H.index ≠ 1 := fun h => hH (Subgroup.index_eq_one.1 h)
  have h3 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  change 1 < H.index
  omega

theorem comm_top (M : IntermediateField K L) (hG : ∀ a b : L ≃ₐ[K] L, a * b = b * a)
    (a b : L ≃ₐ[M] L) : a * b = b * a :=
  AlgEquiv.ext fun x => DFunLike.congr_fun (hG (a.restrictScalars K) (b.restrictScalars K)) x

theorem index_one (h1 : finrank K L = 1) : (normHom K L).range.index = 1 := by
  rw [Subgroup.index_eq_one, eq_top_iff]
  intro x _
  refine ⟨Units.map (algebraMap K L : K →* L) x, Units.ext ?_⟩
  change Algebra.norm K (algebraMap K L (x : K)) = x
  rw [Algebra.norm_algebraMap, h1, pow_one]

/-- The induction of Step 4, for fields in one universe. -/
theorem index_abelian_aux (n : ℕ) : ∀ {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {v : AddValuation K (WithTop ℤ)} (_ : IsLocalField v)
    (_ : ∀ a b : L ≃ₐ[K] L, a * b = b * a) (_ : finrank K L = n),
    (normHom K L).range.index ≠ 0 ∧ (normHom K L).range.index ≤ finrank K L := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K L _ _ _ _ _ v hv hG hn
    by_cases h1 : finrank K L = 1
    · rw [index_one h1, h1]; exact ⟨one_ne_zero, le_rfl⟩
    · have hpos : 0 < finrank K L := finrank_pos
      obtain ⟨M, _, _, hM⟩ := exists_cyclic_field hG (by omega)
      have h2 := finrank_mul_finrank K M L
      have h3 : 0 < finrank M L := finrank_pos
      obtain ⟨h4, h5⟩ := ih (finrank M L) (by nlinarith) (isLocalField_ext (L := M) hv)
        (comm_top M hG) rfl
      exact index_tower hv M h4 h5

/-- **Step 4**: for an abelian group the index is at most the degree. -/
theorem index_abelian [IsGalois K L] (hv : IsLocalField v)
    (hG : ∀ a b : L ≃ₐ[K] L, a * b = b * a) :
    (normHom K L).range.index ≠ 0 ∧ (normHom K L).range.index ≤ finrank K L := by
  by_cases h1 : finrank K L = 1
  · rw [index_one h1, h1]; exact ⟨one_ne_zero, le_rfl⟩
  · have hpos : 0 < finrank K L := finrank_pos
    obtain ⟨M, _, _, hM⟩ := exists_cyclic_field hG (by omega)
    obtain ⟨h4, h5⟩ := index_abelian_aux _ (isLocalField_ext (L := M) hv) (comm_top M hG) rfl
    exact index_tower hv M h4 h5

/-- **Step 5**: units of norm one in an unramified extension. -/
theorem unit_quotient [IsGalois K L] (hv : IsLocalField v) (hL : IsUnramified L hv)
    {σ : L ≃ₐ[K] L} (hσ : ∀ g, g ∈ Subgroup.zpowers σ) {x : L} (hx : Algebra.norm K x = 1) :
    ∃ y : L, extVal L hv y = 0 ∧ x = σ y / y := by
  obtain ⟨z, hz⟩ := hilbert90 hσ hx
  obtain ⟨π, hπ⟩ := hv.exists_unif
  have hπL : IsUnif (extVal L hv) (algebraMap K L π) := (val_coe hv hL π).trans hπ
  obtain ⟨y, hy, hzy⟩ := hπL.exists_unit z.ne_zero
  refine ⟨y, hy, ?_⟩
  have h1 : algebraMap K L π ^ ord (extVal L hv) (z : L) ≠ 0 := zpow_ne_zero _ hπL.ne_zero
  rw [hz, hzy, map_mul, map_zpow₀, σ.commutes, mul_div_mul_left _ _ h1]

/-! ### The statement -/

/-- **The index of the norms** (`nt.lcf.norm-index.proof`), parts (a), (b) and (c), for a finite
Galois extension `L / K` of a local field. The group `N L^×` is `(normHom K L).range`. The index
in Lean is `0` for infinite index, so (b) also says that the index is finite. -/
theorem normIndex [IsGalois K L] (hv : IsLocalField v) :
    -- (a)
    (IsCyclic (L ≃ₐ[K] L) → (normHom K L).range.index = finrank K L) ∧
    -- (b)
    ((∀ a b : L ≃ₐ[K] L, a * b = b * a) →
      (normHom K L).range.index ≠ 0 ∧ (normHom K L).range.index ≤ finrank K L) ∧
    -- (c)
    (IsUnramified L hv → ∀ σ : L ≃ₐ[K] L, (∀ g, g ∈ Subgroup.zpowers σ) →
      ∀ x : (𝒪 (extVal L hv))ˣ, Algebra.norm K ((x : 𝒪 (extVal L hv)) : L) = 1 →
        ∃ y : (𝒪 (extVal L hv))ˣ, ((x : 𝒪 (extVal L hv)) : L) =
          σ ((y : 𝒪 (extVal L hv)) : L) / ((y : 𝒪 (extVal L hv)) : L)) :=
  ⟨fun _ => index_cyclic hv, index_abelian hv, fun hL σ hσ x hx => by
    obtain ⟨y, hy, h⟩ := unit_quotient hv hL hσ hx
    exact ⟨((isUnit_iff _ (x := ⟨y, hy.ge⟩)).2 hy).unit, h⟩⟩

end Field

end Arche.Lessons.LocalClassFields.NormIndex

