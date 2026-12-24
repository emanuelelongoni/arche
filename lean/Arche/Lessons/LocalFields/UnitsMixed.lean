import Arche.Lessons.LocalFields.Logarithm
import Arche.Lessons.LocalFields.Classification
import Arche.Lessons.LocalFields.Units
import Arche.Lessons.LocalFields.UnitsEqual
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.IntegralDomain

/-!
# Principal units in characteristic zero

Certificate for `nt.local-fields.units-mixed.proof`. The field `ℚ_p` is embedded in `K` by
`Classification.padicHom hv`, and `deg hv` is the degree of `K` over it. The group `U_1` is a module
over `ℤ_p` by `Units.unitsModule hv`. The logarithm is in `Logarithm.lean`.
-/
namespace Arche.Lessons.LocalFields.UnitsMixed

open Basic Arche.Lessons.LocalFields.Units Classification Shared Module Logarithm

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} [CharZero K]
variable (hv : IsLocalField v) [hp : Fact (resChar v).Prime]

/-! ### The field `ℚ_p` in `K` -/

/-- The degree `n = [K : ℚ_p]`. -/
noncomputable def deg : ℕ := letI := (padicHom hv).toAlgebra; finrank ℚ_[resChar v] K

/-- The ring `ℤ_p` in `K`. -/
noncomputable def intHom : ℤ_[resChar v] →+* K := (padicHom hv).comp PadicInt.Coe.ringHom

/-- `K` as an algebra over `ℤ_p`. -/
@[reducible] noncomputable def intAlg : Algebra ℤ_[resChar v] K := (intHom hv).toAlgebra

theorem val_intHom (c : ℤ_[resChar v]) : 0 ≤ v (intHom hv c) :=
  val_padicHom_nonneg hv (intEquiv.symm c).2

/-- `K` is finite over `ℚ_p`, and `n = e f` with `e = v(p)` and `q = p^f`. -/
theorem deg_props : (letI := (padicHom hv).toAlgebra; FiniteDimensional ℚ_[resChar v] K) ∧
    ∃ f : ℕ, (deg hv : ℤ) = ord v (resChar v : K) * f ∧ resCard v = resChar v ^ f := by
  have : CharP (Res v) (resChar v) := ringChar.charP _
  let _ : Algebra (ZMod (resChar v)) (Res v) := ZMod.algebra _ _
  obtain ⟨φ, h1, h2⟩ := characteristic_zero hv
  have h3 : φ = padicHom hv := RingHom.ext fun x => by
    obtain ⟨s, hs⟩ := exists_rat x
    refine Conv.unique (v := v) (x := fun n => (s n : K)) (fun m => ?_) (image_conv hv hs)
    obtain ⟨e, e0, he⟩ := val_p hv
    obtain ⟨N, hN⟩ := hs (max m 0)
    refine ⟨N, fun n hn => ?_⟩
    beta_reduce
    rw [← map_ratCast φ, ← map_sub]
    by_cases h : x - s n = 0
    · simp [h]
    rw [le_iff_ord v ((map_ne_zero φ).2 h), h1 _ h, ord_eq v he]
    have h4 := (le_iff_ord _ h).1 (hN n hn)
    have := le_max_left m 0
    have := le_max_right m 0
    have : (1 : ℤ) ≤ e := by exact_mod_cast e0
    nlinarith
  subst h3
  refine ⟨h2.1, _, h2.2, ?_⟩
  have := hv.finite_res
  have : Module.Finite (ZMod (resChar v)) (Res v) := Module.Finite.of_finite
  have := Module.natCard_eq_pow_finrank (K := ZMod (resChar v)) (V := Res v)
  rwa [Nat.card_zmod] at this

/-- `𝔭^s = π^s 𝒪` is isomorphic to `ℤ_p^n`. -/
theorem exists_param {π : K} (hπ : IsUnif v π) (s : ℕ) :
    letI := intAlg hv
    ∃ G : (Fin (deg hv) → ℤ_[resChar v]) →ₗ[ℤ_[resChar v]] K, Function.Injective G ∧
      ∀ x, (∃ c, G c = x) ↔ ((s : ℤ) : WithTop ℤ) ≤ v x := by
  let _ := intAlg hv
  let _ := (padicHom hv).toAlgebra
  have hfin : FiniteDimensional ℚ_[resChar v] K := (deg_props hv).1
  have hQ := isLocalField_padic (p := resChar v)
  have hvv : v = Extension.extVal K hQ :=
    Extension.extVal_unique hQ hv.exists_one fun x hx => val_padicHom_nonneg hv hx
  obtain ⟨B, B', hB⟩ := Extension.exists_basis K hQ
  have hvv' (x : K) : v x = Extension.extVal K hQ x :=
    congrArg (fun w : AddValuation K (WithTop ℤ) => w x) hvv
  have hB0 (i) : 0 ≤ v (B' i) := by rw [hB, hvv']; exact (B i).2
  have hπ0 := pow_ne_zero s hπ.ne_zero
  let G : (Fin (deg hv) → ℤ_[resChar v]) →ₗ[ℤ_[resChar v]] K :=
    { toFun c := π ^ s * ∑ i, (c i : ℚ_[resChar v]) • B' i
      map_add' c d := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        simp [add_smul]
      map_smul' a c := by
        change _ = padicHom hv a * _
        rw [mul_left_comm (padicHom hv a), Finset.mul_sum (a := padicHom hv a)]
        refine congrArg (π ^ s * ·) (Finset.sum_congr rfl fun i _ => ?_)
        change padicHom hv _ * _ = padicHom hv _ * (padicHom hv _ * _)
        simp [mul_assoc] }
  have hG (c) : G c = π ^ s * ∑ i, (c i : ℚ_[resChar v]) • B' i := rfl
  refine ⟨G, (injective_iff_map_eq_zero G).2 fun c hc => ?_, fun x => ⟨?_, fun hx => ?_⟩⟩
  · rw [hG] at hc
    have := Fintype.linearIndependent_iff.1 B'.linearIndependent (fun i => (c i : ℚ_[resChar v]))
      ((mul_eq_zero.1 hc).resolve_left hπ0)
    exact funext fun i => Subtype.ext (this i)
  · rintro ⟨c, rfl⟩
    rw [hG]
    have h1 : 0 ≤ v (∑ i, (c i : ℚ_[resChar v]) • B' i) := v.map_le_sum fun i _ => by
      rw [Algebra.smul_def, v.map_mul]
      exact add_nonneg (val_intHom hv (c i)) (hB0 i)
    simpa using coe_add_le v (n := 0) (hπ.val_pow s).ge h1
  · have hy : π ^ (-(s : ℤ)) * x ∈ 𝒪 (Extension.extVal K hQ) := by
      rw [mem_𝒪, ← hvv']; exact hπ.le_iff.1 hx
    refine ⟨fun i => intEquiv (B.repr ⟨_, hy⟩ i), ?_⟩
    have h1 := congrArg (𝒪 (Extension.extVal K hQ)).subtype (B.sum_repr ⟨_, hy⟩)
    rw [map_sum] at h1
    have h2 : ∑ i, ((B.repr ⟨_, hy⟩ i : 𝒪 (vp (resChar v))) : ℚ_[resChar v]) • B' i =
        π ^ (-(s : ℤ)) * x := by
      refine Eq.trans ?_ h1
      exact Finset.sum_congr rfl fun i _ => by rw [hB]; rfl
    rw [hG]
    change π ^ s * ∑ i, ((B.repr ⟨_, hy⟩ i : 𝒪 (vp (resChar v))) : ℚ_[resChar v]) • B' i = x
    rw [h2, zpow_neg, zpow_natCast, mul_inv_cancel_left₀ hπ0]

/-! ### Step 1: a free subgroup of finite index -/

omit [CharZero K] in
/-- `U_s` as a submodule of `U_1`, for `s ≥ 1`. -/
def Us (s : ℕ) (hs : 1 ≤ s) :
    @Submodule ℤ_[resChar v] (Additive (U v 1)) _ _ (unitsModule hv) :=
  letI := unitsModule hv
  { carrier := {u | (u.toMul : Kˣ) ∈ U v s}
    add_mem' := fun ha hb => (U v s).mul_mem ha hb
    zero_mem' := (U v s).one_mem
    smul_mem' := fun c _ hu => UnitsEqual.pw_mem hv hs hu c }

/-- The logarithm is an isomorphism of `ℤ_p`-modules from `U_s` to `𝔭^s`. -/
theorem exists_log {e s : ℕ} (he : v (resChar v : K) = ((e : ℤ) : WithTop ℤ)) (e0 : 0 < e)
    (hs : e < s * (resChar v - 1)) (hs1 : 1 ≤ s) :
    letI := unitsModule hv
    letI := intAlg hv
    ∃ l : Us hv s hs1 →ₗ[ℤ_[resChar v]] K, (∀ u, l u = lg v (resChar v) ((u.1.toMul : Kˣ) : K)) ∧
      Function.Injective l ∧ ∀ x, (∃ u, l u = x) ↔ ((s : ℤ) : WithTop ℤ) ≤ v x := by
  let _ := unitsModule hv
  let _ := intAlg hv
  have P := hp.out
  have near {t : ℕ} {u : Kˣ} (hu : u ∈ U v t) : ((t : ℤ) : WithTop ℤ) ≤ v ((u : K) - 1) := hu.2
  let L : U v s →* Multiplicative K :=
    { toFun u := Multiplicative.ofAdd (lg v (resChar v) ((u : Kˣ) : K))
      map_one' := by
        have := val_lg P he e0 hs hv (u := 1) (by simp)
        rw [sub_self, v.map_zero] at this
        exact congrArg Multiplicative.ofAdd ((v.top_iff).1 this)
      map_mul' a b := congrArg Multiplicative.ofAdd (lg_mul P he e0 hs hv (near a.2) (near b.2)) }
  have zpow (u : U v s) (a : ℤ) : lg v (resChar v) (((u ^ a : U v s) : Kˣ) : K) =
      a * lg v (resChar v) ((u : Kˣ) : K) := by
    have := congrArg Multiplicative.toAdd (map_zpow L u a)
    rw [toAdd_zpow, zsmul_eq_mul] at this
    exact this
  let l : Us hv s hs1 →ₗ[ℤ_[resChar v]] K :=
    { toFun u := lg v (resChar v) ((u.1.toMul : Kˣ) : K)
      map_add' a b := lg_mul P he e0 hs hv (near a.2) (near b.2)
      map_smul' c u := by
        -- first for integers, then for limits
        obtain ⟨u, hu⟩ := u
        have hu : (u.toMul : Kˣ) ∈ U v s := hu
        change lg v (resChar v) ((pw hv u.toMul c : Kˣ) : K) =
          intHom hv c * lg v (resChar v) ((u.toMul : Kˣ) : K)
        refine sub_eq_zero.1 (eq_zero_of_forall v fun m => ?_)
        let t := max s m.toNat
        obtain ⟨a, d, had⟩ := exists_approx c t
        have ha : (resChar v : ℤ_[resChar v]) ^ t ∣ c - a := ⟨d, had⟩
        have h1 := pw_spec hv u.toMul ha
        rw [← QuotientGroup.mk_zpow, eq_comm, QuotientGroup.eq] at h1
        set w : Kˣ := ((u.toMul : Kˣ) ^ a)⁻¹ * (pw hv u.toMul c : Kˣ)
        have h2 : ((t + 1 : ℕ) : ℤ) ≤ v ((w : K) - 1) := near h1
        have h2s : ((s : ℤ) : WithTop ℤ) ≤ v ((w : K) - 1) :=
          le_trans (WithTop.coe_le_coe.2 (by have := le_max_left s m.toNat; push_cast; omega)) h2
        have h3 := lg_mul P he e0 hs hv (near ((U v s).zpow_mem hu a)) h2s
        rw [← Units.val_mul, mul_inv_cancel_left] at h3
        have h4 := zpow ⟨_, hu⟩ a
        have h5 : intHom hv c = a + (resChar v : K) ^ t * intHom hv d := by
          rw [← map_natCast (intHom hv), ← map_pow, ← map_mul, ← had, map_sub, map_intCast]; ring
        rw [h3, show lg v (resChar v) (((u.toMul : Kˣ) ^ a : Kˣ) : K) = _ from h4, h5,
          show a * lg v (resChar v) ((u.toMul : Kˣ) : K) + lg v (resChar v) w -
            (a + (resChar v : K) ^ t * intHom hv d) * lg v (resChar v) ((u.toMul : Kˣ) : K) =
            lg v (resChar v) w - (resChar v : K) ^ t * (intHom hv d *
              lg v (resChar v) ((u.toMul : Kˣ) : K)) by ring]
        have hmt : m ≤ t := by have := le_max_right s m.toNat; omega
        refine v.map_le_sub ?_ ?_
        · rw [val_lg P he e0 hs hv h2s]
          exact le_trans (WithTop.coe_le_coe.2 (by push_cast; omega)) h2
        · have h6 : 0 ≤ v (lg v (resChar v) ((u.toMul : Kˣ) : K)) := by
            rw [val_lg P he e0 hs hv (near hu)]
            exact le_trans (WithTop.coe_le_coe.2 (by omega : (0 : ℤ) ≤ s)) (near hu)
          have h7 := coe_mul_le_pow v he.ge t
          have h8 : 0 ≤ v (intHom hv d * lg v (resChar v) ((u.toMul : Kˣ) : K)) := by
            rw [v.map_mul]; exact add_nonneg (val_intHom hv d) h6
          refine le_trans (WithTop.coe_le_coe.2 ?_) (coe_add_le v (n := 0) h7 h8)
          have : (t : ℤ) ≤ t * e := by nlinarith
          omega }
  have hl (u) : l u = lg v (resChar v) ((u.1.toMul : Kˣ) : K) := rfl
  have hL : Function.Injective L := (injective_iff_map_eq_one L).2 fun u hu => by
    have h1 := val_lg P he e0 hs hv (near u.2)
    rw [show lg v (resChar v) ((u : Kˣ) : K) = 0 from congrArg Multiplicative.toAdd hu, v.map_zero] at h1
    exact Subtype.ext (Units.ext (sub_eq_zero.1 ((v.top_iff).1 h1.symm)))
  refine ⟨l, hl, fun u w h => ?_, fun x => ⟨?_, fun hx => ?_⟩⟩
  · have h1 : L ⟨(u.1.toMul : Kˣ), u.2⟩ = L ⟨(w.1.toMul : Kˣ), w.2⟩ := congrArg Multiplicative.ofAdd h
    have h2 := congrArg Subtype.val (hL h1)
    exact Subtype.ext (congrArg Additive.ofMul (Subtype.ext h2 : u.1.toMul = w.1.toMul))
  · rintro ⟨u, rfl⟩
    rw [hl, val_lg P he e0 hs hv (near u.2)]; exact near u.2
  · obtain ⟨u, hu, hux⟩ := exists_lg P he e0 hs hv hx
    have h1 : ((1 : ℤ) : WithTop ℤ) ≤ v (u - 1) := le_trans (WithTop.coe_le_coe.2 (by omega)) hu
    have h0 : v u = 0 := val_of_near h1
    let u' : Kˣ := Units.mk0 u (ne_zero_of_eq v (m := 0) h0)
    exact ⟨⟨Additive.ofMul ⟨u', h0, h1⟩, h0, hu⟩, hux⟩

/-- **Step 1.** For large `s` the module `U_s` is isomorphic to `ℤ_p^n`, and `U_1 / U_s` is finite. -/
theorem step_one : letI := unitsModule hv
    ∃ (s : ℕ) (hs : 1 ≤ s), Nonempty (Us hv s hs ≃ₗ[ℤ_[resChar v]] (Fin (deg hv) → ℤ_[resChar v])) ∧
      Finite (Additive (U v 1) ⧸ Us hv s hs) := by
  let _ := unitsModule hv
  let _ := intAlg hv
  obtain ⟨e, e0, he⟩ := val_p hv
  obtain ⟨π, hπ⟩ := hv.exists_unif
  have hs : e < (e + 1) * (resChar v - 1) :=
    lt_of_lt_of_le e.lt_succ_self (Nat.le_mul_of_pos_right _ (by have := hp.out.two_le; omega))
  obtain ⟨l, -, l1, l2⟩ := exists_log hv he e0 hs (by omega)
  obtain ⟨G, g1, g2⟩ := exists_param hv hπ (e + 1)
  have hr : LinearMap.range l = LinearMap.range G := by
    ext x; exact (l2 x).trans (g2 x).symm
  refine ⟨e + 1, by omega, ⟨(LinearEquiv.ofInjective l l1).trans
    ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective G g1).symm)⟩, ?_⟩
  have := Expansion.finite_quotient hv (e + 1)
  let f (u : Additive (U v 1)) : 𝒪 v ⧸ 𝔭 v ^ (e + 1) :=
    Ideal.Quotient.mk _ ⟨((u.toMul : Kˣ) : K), u.toMul.2.1.ge⟩
  refine Finite.of_injective (fun c : Additive (U v 1) ⧸ Us hv (e + 1) (by omega) => f c.out)
    fun c d h => ?_
  have h1 := (hv.mem_𝔭_pow).1 (Ideal.Quotient.eq.1 h)
  have h2 := (div_mem_U (n := e + 1) c.out.toMul.2.1 d.out.toMul.2.1).2 h1
  rw [← Quotient.out_eq c, ← Quotient.out_eq d]
  exact (Submodule.Quotient.eq _).2 h2

/-! ### Step 2: the structure of the principal units -/

omit [CharZero K] hp in
/-- The group of the roots of unity of `p`-power order in `K`. -/
def pTor (v : AddValuation K (WithTop ℤ)) : Subgroup Kˣ where
  carrier := {x | ∃ t : ℕ, x ^ resChar v ^ t = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' := by
    rintro x y ⟨t, hx⟩ ⟨r, hy⟩
    exact ⟨t + r, by rw [mul_pow, pow_add, pow_mul, hx, one_pow, one_mul, mul_comm (_ ^ t), pow_mul, hy,
      one_pow]⟩
  inv_mem' := by
    rintro x ⟨t, hx⟩; exact ⟨t, by rw [inv_pow, hx, inv_one]⟩

omit [CharZero K] in
include hv hp in
/-- A root of unity of `p`-power order is in `U_1`: its factor in `μ_{q-1}` is `1`. -/
theorem pTor_le : pTor v ≤ U v 1 := by
  rintro x ⟨t, hx⟩
  obtain ⟨π, hπ⟩ := hv.exists_unif
  obtain ⟨⟨m, ζ, u⟩, rfl⟩ := (decompEquiv hv hπ).surjective x
  rw [← map_pow, ← map_one (decompEquiv hv hπ), (decompEquiv hv hπ).injective.eq_iff] at hx
  simp only [Prod.pow_mk, Prod.mk_eq_one] at hx
  obtain ⟨h1, h2, -⟩ := hx
  have hm : m = 1 := by
    have h3 : (resChar v ^ t : ℕ) • m.toAdd = 0 := congrArg Multiplicative.toAdd h1
    exact congrArg Multiplicative.ofAdd ((smul_eq_zero.1 h3).resolve_left (pow_pos hp.out.pos t).ne')
  have hζ : ζ = 1 := by
    have h4 : ζ ^ (resCard v - 1) = 1 := Subtype.ext ζ.2
    have hc : Nat.Coprime (resChar v ^ t) (resCard v - 1) :=
      ((hp.out.coprime_iff_not_dvd).2 (not_dvd hv)).pow_left t
    have := pow_gcd_eq_one.2 ⟨h2, h4⟩
    rwa [hc.gcd_eq_one, pow_one] at this
  have h5 : decompEquiv hv hπ (m, ζ, u) = (u : Kˣ) := by
    rw [hm, hζ]
    exact (decompHom_apply hπ 0 1 u).trans (by simp)
  rw [h5]; exact u.2

omit [CharZero K] in
/-- The torsion of the `ℤ_p`-module `U_1` consists of the roots of unity of `p`-power order. -/
theorem mem_torsion_iff (u : Additive (U v 1)) : letI := unitsModule hv
    u ∈ Submodule.torsion ℤ_[resChar v] (Additive (U v 1)) ↔ (u.toMul : Kˣ) ∈ pTor v := by
  let _ := unitsModule hv
  have key (t : ℕ) : ((resChar v : ℤ_[resChar v]) ^ t) • u = Additive.ofMul (u.toMul ^ resChar v ^ t) := by
    have := UnitsEqual.pw_nat hv u.toMul (resChar v ^ t)
    rw [Nat.cast_pow] at this
    exact congrArg Additive.ofMul this
  constructor
  · rintro ⟨⟨c, hc⟩, hu⟩
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    have h1 : c • u = 0 := hu
    rw [PadicInt.unitCoeff_spec hc0, mul_smul] at h1
    have h2 : ((resChar v : ℤ_[resChar v]) ^ c.valuation) • u = 0 := by
      have := congrArg (((PadicInt.unitCoeff hc0)⁻¹ : ℤ_[resChar v]ˣ).val • ·) h1
      simpa [← mul_smul] using this
    rw [key] at h2
    exact ⟨_, congrArg (fun z => ((Additive.toMul z : U v 1) : Kˣ)) h2⟩
  · rintro ⟨t, ht⟩
    refine ⟨⟨(resChar v : ℤ_[resChar v]) ^ t, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (by
      exact_mod_cast hp.out.ne_zero))⟩, ?_⟩
    change ((resChar v : ℤ_[resChar v]) ^ t) • u = 0
    rw [key]
    exact congrArg Additive.ofMul (Subtype.ext ht)

theorem card_quot (p : ℕ) [Fact p.Prime] (a : ℕ) :
    Nonempty ((ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ a}) ≃+* ZMod (p ^ a)) :=
  ⟨(Ideal.quotEquivOfEq (PadicInt.ker_toZModPow a).symm).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (PadicInt.toZModPow a)))⟩

/-- A module `M` over `ℤ_p` with a submodule `N ≅ ℤ_p^n` of finite index is the product of its finite
torsion and `ℤ_p^n`: the ranks of `N`, of `M` and of `M` modulo torsion agree. -/
theorem split {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    (N : Submodule ℤ_[p] M) {n : ℕ} (E : N ≃ₗ[ℤ_[p]] (Fin n → ℤ_[p])) [Finite (M ⧸ N)] :
    Finite (Submodule.torsion ℤ_[p] M) ∧
      Nonempty (M ≃ₗ[ℤ_[p]] Submodule.torsion ℤ_[p] M × (Fin n → ℤ_[p])) := by
  let T := Submodule.torsion ℤ_[p] M
  have f1 : Module.Finite ℤ_[p] N := Module.Finite.equiv E.symm
  have f2 : Module.Finite ℤ_[p] (M ⧸ N) := Module.Finite.of_finite
  have f3 : Module.Finite ℤ_[p] M := Module.Finite.of_submodule_quotient N
  have f4 : Module.Finite ℤ_[p] T := Module.Finite.of_fg (IsNoetherian.noetherian T)
  -- the torsion meets `N` in `0`, so it is finite
  have hT : Finite T := by
    refine Finite.of_injective (fun x : T => N.mkQ x.1) fun x y h => ?_
    have h1 : x.1 - y.1 ∈ N := (Submodule.Quotient.eq _).1 h
    obtain ⟨c, hc⟩ := (T.sub_mem x.2 y.2)
    have h2 : (c : ℤ_[p]) • (⟨_, h1⟩ : N) = 0 := Subtype.ext hc
    have h3 := congrArg E h2
    rw [map_smul, map_zero] at h3
    have h4 := (smul_eq_zero.1 h3).resolve_left (nonZeroDivisors.ne_zero c.2)
    have h5 := congrArg Subtype.val ((map_eq_zero_iff E E.injective).1 h4)
    exact Subtype.ext (sub_eq_zero.1 h5)
  -- the ranks
  have r1 : finrank ℤ_[p] M = n := by
    have h1 := Submodule.finrank_quotient_add_finrank N
    have h2 : finrank ℤ_[p] (M ⧸ N) = 0 := by
      rw [Module.finrank_eq_zero_iff_isTorsion]
      intro x
      refine ⟨⟨(Nat.card (M ⧸ N) : ℤ_[p]), mem_nonZeroDivisors_of_ne_zero (by
        exact_mod_cast Nat.card_pos.ne')⟩, ?_⟩
      change (Nat.card (M ⧸ N) : ℤ_[p]) • x = 0
      rw [Nat.cast_smul_eq_nsmul]; exact card_nsmul_eq_zero'
    rw [h2, zero_add, E.finrank_eq, finrank_fin_fun] at h1
    exact h1.symm
  have r2 : finrank ℤ_[p] (M ⧸ T) = n := by
    have h1 := Submodule.finrank_quotient_add_finrank T
    have h2 : finrank ℤ_[p] T = 0 := by
      rw [Module.finrank_eq_zero_iff_isTorsion]; exact Submodule.torsion_isTorsion
    omega
  -- the splitting
  have free : Module.Free ℤ_[p] (M ⧸ T) := Module.free_of_finite_type_torsion_free'
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property _ LinearMap.id T.mkQ_surjective
  let S := (lequivProdOfRightSplitExact T.injective_subtype
    (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) hσ).symm
  exact ⟨hT, ⟨S.trans ((LinearEquiv.refl _ _).prodCongr (Module.finBasisOfFinrankEq _ _ r2).equivFun)⟩⟩

/-- A module over `ℤ_p` with `p^a` elements that is a cyclic group is `ℤ/p^a`. -/
theorem cyclic_module {p : ℕ} [Fact p.Prime] {T : Type*} [AddCommGroup T] [Module ℤ_[p] T] [Finite T]
    (g : T) (hg : ∀ x : T, ∃ k : ℤ, (k : ℤ_[p]) • g = x) {a : ℕ} (ha : Nat.card T = p ^ a) :
    Nonempty (T ≃ₗ[ℤ_[p]] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ a})) := by
  let φ : ℤ_[p] →ₗ[ℤ_[p]] T := LinearMap.toSpanSingleton _ _ g
  have hφ : Ideal.span {(p : ℤ_[p]) ^ a} ≤ LinearMap.ker φ := by
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
      ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← ha]
    exact card_nsmul_eq_zero'
  let ψ := Submodule.liftQ _ φ hφ
  obtain ⟨cq⟩ := card_quot p a
  have hc : Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ a}) = p ^ a := by
    rw [Nat.card_congr cq.toEquiv, Nat.card_zmod]
  have : Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ a}) := Nat.finite_of_card_ne_zero (by
    rw [hc]; exact (pow_pos (Fact.out : p.Prime).pos a).ne')
  have hψ : Function.Surjective ψ := fun x => by
    obtain ⟨k, rfl⟩ := hg x
    exact ⟨Submodule.Quotient.mk (k : ℤ_[p]), rfl⟩
  exact ⟨(LinearEquiv.ofBijective ψ (hψ.bijective_of_nat_card_le (by rw [hc, ha]))).symm⟩

/-- **Step 2.** The roots of unity of `p`-power order form a finite cyclic group of order `p^a`, and
`U_1 ≅ ℤ/p^a × ℤ_p^n` as a module over `ℤ_p`. -/
theorem step_two : letI := unitsModule hv
    ∃ a : ℕ, Finite (pTor v) ∧ IsCyclic (pTor v) ∧ Nat.card (pTor v) = resChar v ^ a ∧
      Nonempty (Additive (U v 1) ≃ₗ[ℤ_[resChar v]]
        (ℤ_[resChar v] ⧸ Ideal.span {(resChar v : ℤ_[resChar v]) ^ a}) ×
          (Fin (deg hv) → ℤ_[resChar v])) := by
  let _ := unitsModule hv
  obtain ⟨s, hs, ⟨E⟩, hfin⟩ := step_one hv
  obtain ⟨hT, ⟨S⟩⟩ := split (Us hv s hs) E
  let T := Submodule.torsion ℤ_[resChar v] (Additive (U v 1))
  let j : pTor v → T := fun x => ⟨Additive.ofMul ⟨x.1, pTor_le hv x.2⟩, (mem_torsion_iff hv _).2 x.2⟩
  have hj : Function.Bijective j := by
    constructor
    · intro x y h
      exact Subtype.ext (congrArg (fun z : T => ((z.1.toMul : U v 1) : Kˣ)) h)
    · rintro ⟨x, hx⟩; exact ⟨⟨_, (mem_torsion_iff hv x).1 hx⟩, rfl⟩
  have hjz (x : pTor v) (k : ℤ) : (k : ℤ_[resChar v]) • j x = j (x ^ k) := by
    have h : (k : ℤ_[resChar v]) • j x = k • j x := Int.cast_smul_eq_zsmul ℤ_[resChar v] k (j x)
    exact h
  have t1 : Finite (pTor v) := Finite.of_injective j hj.1
  have t2 : IsCyclic (pTor v) :=
    isCyclic_of_injective_ringHom ((Units.coeHom K).comp (pTor v).subtype) fun x y h =>
      Subtype.ext (Units.ext h)
  have t3 : IsPGroup (resChar v) (pTor v) := fun x => by
    obtain ⟨t, ht⟩ := x.2; exact ⟨t, Subtype.ext ht⟩
  obtain ⟨a, ha⟩ := (IsPGroup.iff_card).1 t3
  obtain ⟨g, hg⟩ := t2.exists_generator
  obtain ⟨C⟩ := cyclic_module (p := resChar v) (j g) (fun x => by
    obtain ⟨y, rfl⟩ := hj.2 x
    obtain ⟨k, rfl⟩ := hg y
    exact ⟨k, hjz g k⟩) (a := a) (by rw [← ha, Nat.card_congr (Equiv.ofBijective j hj)])
  exact ⟨a, t1, t2, ha, ⟨S.trans (C.prodCongr (LinearEquiv.refl _ _))⟩⟩

/-! ### Step 3: the index of the powers -/

section Index

variable {G H : Type*} [CommGroup G] [CommGroup H]

/-- The index of the group of `m`-th powers. -/
noncomputable def idx (G : Type*) [CommGroup G] (m : ℕ) : ℕ := (powMonoidHom m : G →* G).range.index

/-- The number of the elements with `x^m = 1`. -/
noncomputable def cnt (G : Type*) [CommGroup G] (m : ℕ) : ℕ := Nat.card {x : G // x ^ m = 1}

theorem idx_congr (E : G ≃* H) (m : ℕ) : idx G m = idx H m := by
  have h : (powMonoidHom m : H →* H).range = (powMonoidHom m : G →* G).range.map E.toMonoidHom := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨E.symm x ^ m, ⟨_, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨E x, by simp⟩
  rw [idx, idx, h]
  exact (Subgroup.index_map_equiv _ E).symm

theorem cnt_congr (E : G ≃* H) (m : ℕ) : cnt G m = cnt H m :=
  Nat.card_congr (E.toEquiv.subtypeEquiv fun x => by
    change _ ↔ E x ^ m = 1
    rw [← map_pow, map_eq_one_iff E E.injective])

theorem idx_prod (m : ℕ) : idx (G × H) m = idx G m * idx H m := by
  rw [idx, idx, idx, ← Subgroup.index_prod]
  congr 1
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨a, b⟩, h⟩; exact ⟨⟨a, congrArg Prod.fst h⟩, ⟨b, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨(a, b), Prod.ext ha hb⟩

theorem cnt_prod (m : ℕ) : cnt (G × H) m = cnt G m * cnt H m := by
  rw [cnt, cnt, cnt, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun x := (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      invFun x := ⟨(x.1.1, x.2.1), Prod.ext x.1.2 x.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- For a finite group the index is the number of the elements with `x^m = 1`, because `x ↦ x^m` is
a homomorphism. -/
theorem idx_finite [Finite G] (m : ℕ) : idx G m = cnt G m := by
  have h1 := (powMonoidHom m : G →* G).range.index_mul_card
  have h2 := (powMonoidHom m : G →* G).ker.index_mul_card
  rw [Subgroup.index_ker, mul_comm] at h2
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)

theorem cnt_torsionfree {m : ℕ} (h : ∀ x : G, x ^ m = 1 → x = 1) : cnt G m = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => Subtype.ext ((h _ x.2).trans (h _ y.2).symm)⟩,
    ⟨⟨1, one_pow m⟩⟩⟩

theorem idx_int (m : ℕ) : idx (Multiplicative ℤ) m = m := by
  have h : (powMonoidHom m : Multiplicative ℤ →* Multiplicative ℤ).range =
      (AddSubgroup.zmultiples (m : ℤ)).toSubgroup := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y.toAdd, by simp [mul_comm]⟩
    · rintro ⟨k, hk⟩
      refine ⟨Multiplicative.ofAdd k, ?_⟩
      have h2 : k * (m : ℤ) = x.toAdd := by simpa using hk
      exact congrArg Multiplicative.ofAdd (show m • k = x.toAdd by rw [← h2]; simp [mul_comm])
  rw [idx, h]
  change (AddSubgroup.zmultiples (m : ℤ)).index = m
  rw [Int.index_zmultiples]; simp

/-- For `ℤ_p^n` and `m = p^t b` with `p ∤ b` the index is `p^{t n}`. -/
theorem idx_padic {p : ℕ} [hp : Fact p.Prime] (n t b : ℕ) (hb : ¬ p ∣ b) :
    idx (Multiplicative (Fin n → ℤ_[p])) (p ^ t * b) = p ^ (t * n) := by
  let f : (Fin n → ℤ_[p]) →+ (Fin n → ZMod (p ^ t)) :=
    { toFun x i := PadicInt.toZModPow t (x i)
      map_zero' := by ext; simp
      map_add' x y := by ext; simp }
  have hf : Function.Surjective f := fun y => by
    choose x hx using fun i => ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) t) (y i)
    exact ⟨x, funext hx⟩
  have hbu : IsUnit (b : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (hp.out.coprime_iff_not_dvd).2 hb
  obtain ⟨c, hc⟩ := hbu.exists_right_inv
  have h : (powMonoidHom (p ^ t * b) : Multiplicative (Fin n → ℤ_[p]) →* _).range =
      f.ker.toSubgroup := by
    ext x
    have h1 : x ∈ f.ker.toSubgroup ↔ ∀ i, (p : ℤ_[p]) ^ t ∣ x.toAdd i := by
      change f x.toAdd = 0 ↔ _
      rw [funext_iff]
      refine forall_congr' fun i => ?_
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]; rfl
    rw [h1]
    constructor
    · rintro ⟨y, rfl⟩ i
      refine ⟨b * y.toAdd i, ?_⟩
      change ((p ^ t * b) • y.toAdd) i = _
      rw [Pi.smul_apply, nsmul_eq_mul]; push_cast; ring
    · intro h2
      choose z hz using h2
      refine ⟨Multiplicative.ofAdd fun i => c * z i, ?_⟩
      change Multiplicative.ofAdd ((p ^ t * b) • fun i => c * z i) = x
      refine congrArg Multiplicative.ofAdd (?_ : _ = x.toAdd)
      funext i
      rw [Pi.smul_apply, nsmul_eq_mul, hz]; push_cast
      linear_combination (p : ℤ_[p]) ^ t * z i * hc
  rw [idx, h]
  change f.ker.index = _
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hf, AddSubgroup.card_top, Nat.card_fun,
    Nat.card_zmod, Nat.card_fin, ← pow_mul]

end Index

/-! ### The statement -/

/-- **Principal units in characteristic zero** (`nt.local-fields.units-mixed.proof`), parts (a) and
(b). Here `deg hv` is the degree `n` of `K` over `ℚ_p`, `pTor v` is the group of the roots of unity of
`p`-power order, and `ℤ/p^a` is `ℤ_p / p^a ℤ_p` as a module. The instance `Fact (resChar v).Prime` is no
assumption, by `IsLocalField.prime_resChar`. -/
theorem unitsMixed :
    -- (a)
    (∃ a : ℕ, Finite (pTor v) ∧ IsCyclic (pTor v) ∧ Nat.card (pTor v) = resChar v ^ a ∧
      (letI := unitsModule hv;
        Nonempty (Additive (U v 1) ≃ₗ[ℤ_[resChar v]]
          (ℤ_[resChar v] ⧸ Ideal.span {(resChar v : ℤ_[resChar v]) ^ a}) ×
            (Fin (deg hv) → ℤ_[resChar v]))) ∧
      Nonempty (Kˣ ≃* Multiplicative ℤ × Multiplicative (ZMod (resCard v - 1)) ×
        Multiplicative (ZMod (resChar v ^ a)) × Multiplicative (Fin (deg hv) → ℤ_[resChar v]))) ∧
    -- (b)
    ∀ m : ℕ, 1 ≤ m → ∃ w : ℕ, v (m : K) = ((w : ℤ) : WithTop ℤ) ∧
      (powMonoidHom m : Kˣ →* Kˣ).range.index = m * Nat.card {x : K // x ^ m = 1} * resCard v ^ w := by
  obtain ⟨π, hπ⟩ := hv.exists_unif
  have P := hp.out
  obtain ⟨a, t1, t2, t3, ht⟩ := step_two hv
  obtain ⟨D⟩ := (units hv hπ).1.2
  obtain ⟨cq⟩ := card_quot (resChar v) a
  have hK : Nonempty (Kˣ ≃* Multiplicative ℤ × Multiplicative (ZMod (resCard v - 1)) ×
      Multiplicative (ZMod (resChar v ^ a)) × Multiplicative (Fin (deg hv) → ℤ_[resChar v])) := by
    let _ := unitsModule hv
    obtain ⟨S⟩ := ht
    let S1 : Additive (U v 1) ≃+ ZMod (resChar v ^ a) × (Fin (deg hv) → ℤ_[resChar v]) :=
      S.toAddEquiv.trans (cq.toAddEquiv.prodCongr (AddEquiv.refl _))
    let S2 : U v 1 ≃* Multiplicative (ZMod (resChar v ^ a)) ×
        Multiplicative (Fin (deg hv) → ℤ_[resChar v]) :=
      (MulEquiv.refl (U v 1) : U v 1 ≃* Multiplicative (Additive (U v 1))).trans
        ((AddEquiv.toMultiplicative S1).trans (MulEquiv.prodMultiplicative _ _))
    exact ⟨D.trans ((MulEquiv.refl _).prodCongr ((MulEquiv.refl _).prodCongr S2))⟩
  refine ⟨⟨a, t1, t2, t3, ht, hK⟩, fun m hm => ?_⟩
  obtain ⟨E⟩ := hK
  obtain ⟨t, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m) (by omega) (resChar v) P.ne_one
  obtain ⟨e, e0, he⟩ := val_p hv
  obtain ⟨-, f, hf1, hf2⟩ := deg_props hv
  rw [ord_eq v he] at hf1
  have hf1 : deg hv = e * f := by exact_mod_cast hf1
  have hm0 : resChar v ^ t * b ≠ 0 := by omega
  refine ⟨t * e, ?_, ?_⟩
  · have hb0 : v (b : K) = 0 := by
      have h := val_int (v := v) (a := (b : ℤ)) (by exact_mod_cast hb)
      rwa [Int.cast_natCast] at h
    rw [Nat.cast_mul, Nat.cast_pow, v.map_mul, hb0, add_zero, v.map_pow, he]
    rw [← WithTop.coe_nsmul, nsmul_eq_mul]; norm_cast
  · have hc : Nat.card {x : K // x ^ (resChar v ^ t * b) = 1} = cnt Kˣ (resChar v ^ t * b) :=
      Nat.card_congr
        { toFun x := ⟨Units.mk0 x.1 (by
            rintro h
            have := x.2
            rw [h, zero_pow hm0] at this
            exact zero_ne_one this), Units.ext x.2⟩
          invFun x := ⟨x.1, congrArg Units.val x.2⟩
          left_inv _ := rfl
          right_inv _ := Subtype.ext (Units.ext rfl) }
    have : NeZero (resCard v - 1) := ⟨by have := hv.one_lt_resCard; omega⟩
    have : NeZero (resChar v ^ a) := ⟨(pow_pos P.pos a).ne'⟩
    have c1 : cnt (Multiplicative ℤ) (resChar v ^ t * b) = 1 := cnt_torsionfree fun x hx => by
      have : (resChar v ^ t * b) • x.toAdd = 0 := congrArg Multiplicative.toAdd hx
      exact congrArg Multiplicative.ofAdd ((smul_eq_zero.1 this).resolve_left hm0)
    have c2 : cnt (Multiplicative (Fin (deg hv) → ℤ_[resChar v])) (resChar v ^ t * b) = 1 :=
      cnt_torsionfree fun x hx => by
        have : (resChar v ^ t * b) • x.toAdd = 0 := congrArg Multiplicative.toAdd hx
        exact congrArg Multiplicative.ofAdd ((smul_eq_zero.1 this).resolve_left hm0)
    change idx Kˣ _ = _
    rw [hc, idx_congr E, cnt_congr E]
    simp only [idx_prod, cnt_prod]
    rw [idx_int, idx_finite, idx_finite, idx_padic _ _ _ hb, c1, c2, hf2, hf1, ← pow_mul]
    ring

/-- The number of the square roots of `1` in `ℚ_p` is `2`. -/
theorem card_sqrt_one (p : ℕ) [Fact p.Prime] : Nat.card {x : ℚ_[p] // x ^ 2 = 1} = 2 := by
  have h : {x : ℚ_[p] | x ^ 2 = 1} = {1, -1} := by ext x; simp
  change Nat.card ({x : ℚ_[p] | x ^ 2 = 1} : Set _) = 2
  rw [h, Nat.card_coe_set_eq, Set.ncard_pair]
  intro h1
  have h2 : (2 : ℚ_[p]) = 0 := by linear_combination h1
  exact two_ne_zero h2

/-- The examples of `nt.local-fields.units-mixed`: `ℚ_2` has `8` classes of nonzero elements modulo
squares. -/
theorem squares_two : (powMonoidHom 2 : ℚ_[2]ˣ →* ℚ_[2]ˣ).range.index = 8 := by
  have hv := isLocalField_padic (p := 2)
  have : Fact (resChar (vp 2)).Prime := ⟨hv.prime_resChar⟩
  obtain ⟨w, hw, h⟩ := (unitsMixed hv).2 2 (by norm_num)
  have h1 : vp 2 ((2 : ℕ) : ℚ_[2]) = ((1 : ℤ) : WithTop ℤ) := vp_p (p := 2)
  have h2 : (w : ℤ) = 1 := WithTop.coe_injective (hw.symm.trans h1)
  have h3 : w = 1 := by exact_mod_cast h2
  rw [h, card_sqrt_one, resCard_padic, h3]; norm_num

/-- For an odd `p` the field `ℚ_p` has `4` classes of nonzero elements modulo squares. -/
theorem squares_odd (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) :
    (powMonoidHom 2 : ℚ_[p]ˣ →* ℚ_[p]ˣ).range.index = 4 := by
  have hv := isLocalField_padic (p := p)
  have : Fact (resChar (vp p)).Prime := ⟨hv.prime_resChar⟩
  obtain ⟨w, hw, h⟩ := (unitsMixed hv).2 2 (by norm_num)
  have hn : ((2 : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast (two_ne_zero : (2 : ℚ_[p]) ≠ 0)
  have h1 : (w : ℤ) = 0 := by
    have h3 : (((2 : ℕ) : ℚ_[p]).valuation : WithTop ℤ) = ((w : ℤ) : WithTop ℤ) :=
      (vp_apply hn).symm.trans hw
    rw [← WithTop.coe_injective h3, Padic.valuation_natCast,
      multiplicity_eq_zero_of_not_dvd fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 hd)]
    rfl
  have h3 : w = 0 := by exact_mod_cast h1
  rw [h, card_sqrt_one, h3]; norm_num

end Arche.Lessons.LocalFields.UnitsMixed
