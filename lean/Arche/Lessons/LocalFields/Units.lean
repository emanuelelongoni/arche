import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Arche.Lessons.LocalFields.Hensel

/-!
# The multiplicative group of a local field

`U v m` is the group `1 + 𝔭^m` of units of the field `K` (for `m = 0` all units of `𝒪`).
Powers with exponents in `ℤ_p` are written `pw hv u c`.
-/

namespace Arche.Lessons.LocalFields.Units

open Basic Hensel Filter Topology

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {π : K}

/-! ### The groups `U_m` -/

lemma val_mul_zero {x y : K} (hx : v x = 0) (hy : v y = 0) : v (x * y) = 0 := by
  rw [v.map_mul, hx, hy, add_zero]

lemma val_inv_zero {x : K} (hx : v x = 0) : v x⁻¹ = 0 := by
  have h0 : x ≠ 0 := ne_zero_of_eq v (m := 0) hx
  rw [← coe_ord v (inv_ne_zero h0), ord_inv v h0, ord_eq v (m := 0) hx]; rfl

/-- The group `U_m = 1 + 𝔭^m`; its elements have the value `0`. -/
def U (v : AddValuation K (WithTop ℤ)) (m : ℕ) : Subgroup Kˣ where
  carrier := {u | v (u : K) = 0 ∧ ((m : ℤ) : WithTop ℤ) ≤ v ((u : K) - 1)}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    refine ⟨by rw [Units.val_mul]; exact val_mul_zero hx.1 hy.1, ?_⟩
    have h := coe_add_le v (m := 0) hx.1.ge hy.2
    rw [zero_add] at h
    have := v.map_le_add h hx.2
    convert this using 2; push_cast; ring
  inv_mem' {x} hx := by
    -- `1/(1+x) - 1 = -x/(1+x)`
    refine ⟨by rw [Units.val_inv_eq_inv_val]; exact val_inv_zero hx.1, ?_⟩
    have h := coe_add_le v (m := 0) (val_inv_zero hx.1).ge hx.2
    rw [zero_add, ← v.map_neg] at h
    convert h using 2
    have := x.ne_zero
    push_cast; field_simp; ring

lemma mem_U {m : ℕ} {u : Kˣ} :
    u ∈ U v m ↔ v (u : K) = 0 ∧ ((m : ℤ) : WithTop ℤ) ≤ v ((u : K) - 1) := Iff.rfl

lemma val_of_near {x : K} (h : ((1 : ℤ) : WithTop ℤ) ≤ v (x - 1)) : v x = 0 := by
  have : v (1 + (x - 1)) = v 1 := map_add_of_lt v (by rw [v.map_one]; exact pos_of_one_le h)
  rwa [add_sub_cancel, v.map_one] at this

/-- For `m ≥ 1` the group `U_m` consists of the `u` with `u - 1 ∈ 𝔭^m`. -/
lemma mem_U_iff {m : ℕ} (hm : 1 ≤ m) {u : Kˣ} :
    u ∈ U v m ↔ ((m : ℤ) : WithTop ℤ) ≤ v ((u : K) - 1) :=
  ⟨And.right, fun h => ⟨val_of_near (le_trans (WithTop.coe_le_coe.2 (by omega)) h), h⟩⟩

lemma U_anti {m n : ℕ} (h : m ≤ n) : U v n ≤ U v m := fun _ hu =>
  ⟨hu.1, le_trans (WithTop.coe_le_coe.2 (by omega)) hu.2⟩

lemma div_mem_U {n : ℕ} {x y : Kˣ} (hx : v (x : K) = 0) (hy : v (y : K) = 0) :
    x / y ∈ U v n ↔ ((n : ℤ) : WithTop ℤ) ≤ v ((x : K) - y) := by
  have e : ((x / y : Kˣ) : K) - 1 = ((x : K) - y) * (y : K)⁻¹ := by
    have := y.ne_zero
    push_cast; field_simp
  rw [mem_U, e, v.map_mul, val_inv_zero hy, add_zero, div_eq_mul_inv, Units.val_mul,
    Units.val_inv_eq_inv_val]
  exact and_iff_right (val_mul_zero hx (val_inv_zero hy))

lemma eq_one_of_all {u : Kˣ} (h : ∀ n, u ∈ U v n) : u = 1 := by
  apply Units.ext
  refine sub_eq_zero.1 (eq_zero_of_forall v fun m => ?_)
  exact le_trans (WithTop.coe_le_coe.2 (by omega : m ≤ ((m.toNat : ℕ) : ℤ))) (h m.toNat).2

lemma eq_of_all {x y : Kˣ}
    (h : ∀ n, (x : Kˣ ⧸ U v (n + 1)) = y) : x = y :=
  div_eq_one.1 (eq_one_of_all (v := v) fun n =>
    U_anti (Nat.le_succ n) (QuotientGroup.eq_iff_div_mem.1 (h n)))

/-! ### Step 1: the decomposition -/

/-- The uniformiser as a unit of the field `K`. -/
def unif (hπ : IsUnif v π) : Kˣ := Units.mk0 π hπ.ne_zero

/-- Step 1. `x = π^m ζ u` in exactly one way. -/
theorem existsUnique_decomp (hv : IsLocalField v) (hπ : IsUnif v π) (x : Kˣ) :
    ∃! t : ℤ × mu v × U v 1, x = unif hπ ^ t.1 * t.2.1 * t.2.2 := by
  have vmu (ζ : mu v) : v ((ζ : Kˣ) : K) = 0 :=
    val_eq_zero_of_pow (Nat.sub_pos_of_lt hv.one_lt_resCard).ne'
      (by have := ζ.2; rw [mem_mu, ← Units.val_inj] at this; simpa using this)
  have vpi (m : ℤ) : v ((unif hπ ^ m : Kˣ) : K) = m := by
    rw [Units.val_zpow_eq_zpow_val]; exact hπ.val_zpow m
  -- the class of `π^{-m} x` contains exactly one root of unity
  let m := ord v (x : K)
  let y : Kˣ := unif hπ ^ (-m) * x
  have vy : v (y : K) = 0 := by
    rw [Units.val_mul, v.map_mul, vpi, ← coe_ord v x.ne_zero, ← WithTop.coe_add]
    simp [m]
  obtain ⟨b, ⟨hbT, hb⟩, huni⟩ := existsUnique_teich hv ⟨y, vy.ge⟩
  have vb : v (b : K) = 0 := by
    have : v ((y : K) + (b - y)) = v (y : K) := map_add_of_lt v (by
      rw [vy]; exact pos_of_one_le hb)
    rwa [add_sub_cancel, vy] at this
  let z : Kˣ := Units.mk0 b (ne_zero_of_eq v (m := 0) vb)
  have hz : z ∈ mu v := (mem_mu_iff hv).2 hbT
  have hu : z⁻¹ * y ∈ U v 1 := by
    rw [mul_comm, ← div_eq_mul_inv, div_mem_U vy vb]
    rw [v.map_sub_swap]; exact hb
  refine ⟨(m, ⟨z, hz⟩, ⟨_, hu⟩), ?_, ?_⟩
  · simp only [y]; rw [zpow_neg]; group
  · rintro ⟨n, ζ, u⟩ h
    simp only at h
    have hn : n = m := by
      have := congrArg (fun t : Kˣ => v (t : K)) h
      simp only [Units.val_mul, v.map_mul, vpi, vmu, u.2.1, add_zero] at this
      rw [← coe_ord v x.ne_zero, WithTop.coe_eq_coe] at this
      exact this.symm
    subst hn
    have hy : y = ζ * u := by simp only [y]; rw [h, zpow_neg]; group
    have hζ : (ζ : Kˣ) = z := by
      have := huni ⟨(ζ : Kˣ), (vmu ζ).ge⟩ ⟨(mem_mu_iff hv).1 ζ.2, by
        rw [mem_𝔭]
        change _ ≤ v (((ζ : Kˣ) : K) - y)
        rw [v.map_sub_swap]
        refine (div_mem_U (n := 1) vy (vmu ζ)).1 ?_
        rw [hy, mul_div_cancel_left]; exact u.2⟩
      exact Units.ext (congrArg Subtype.val this)
    have e : (u : Kˣ) = z⁻¹ * y := by rw [hy, hζ]; group
    exact Prod.ext rfl (Prod.ext (Subtype.ext hζ) (Subtype.ext e))

/-- Step 1. The map `(m, ζ, u) ↦ π^m ζ u` is a homomorphism. -/
noncomputable def decompHom (hπ : IsUnif v π) : Multiplicative ℤ × mu v × U v 1 →* Kˣ :=
  (zpowersHom Kˣ (unif hπ)).coprod ((mu v).subtype.coprod (U v 1).subtype)

lemma decompHom_apply (hπ : IsUnif v π) (m : ℤ) (ζ : mu v) (u : U v 1) :
    decompHom hπ (Multiplicative.ofAdd m, ζ, u) = unif hπ ^ m * ζ * u := by
  simp [decompHom, mul_assoc]

noncomputable def decompEquiv (hv : IsLocalField v) (hπ : IsUnif v π) :
    Multiplicative ℤ × mu v × U v 1 ≃* Kˣ :=
  MulEquiv.ofBijective (decompHom hπ) (Function.bijective_iff_existsUnique _ |>.2 fun x => by
    obtain ⟨⟨m, ζ, u⟩, h, uni⟩ := existsUnique_decomp hv hπ x
    refine ⟨(Multiplicative.ofAdd m, ζ, u), (decompHom_apply hπ m ζ u).trans h.symm, ?_⟩
    rintro ⟨n, ζ', u'⟩ h'
    have := uni (n.toAdd, ζ', u') (h'.symm.trans (decompHom_apply hπ n.toAdd ζ' u'))
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.1, this.2⟩)

/-! ### Step 2: the quotients -/

/-- The digit `a` of `u = 1 + a π^m`. -/
noncomputable def lead (hπ : IsUnif v π) (m : ℕ) (u : U v m) : 𝒪 v :=
  ⟨π ^ (-(m : ℤ)) * (((u : Kˣ) : K) - 1), hπ.le_iff.1 u.2.2⟩

lemma lead_spec (hπ : IsUnif v π) (m : ℕ) (u : U v m) :
    ((u : Kˣ) : K) = 1 + lead hπ m u * π ^ m := by
  have := hπ.ne_zero
  simp only [lead, zpow_neg, zpow_natCast]; field_simp; ring

lemma lead_unique (hπ : IsUnif v π) {m : ℕ} {u : U v m} {a : 𝒪 v}
    (h : ((u : Kˣ) : K) = 1 + a * π ^ m) : lead hπ m u = a := by
  have e := (lead_spec hπ m u).symm.trans h
  exact Subtype.ext (mul_right_cancel₀ (pow_ne_zero m hπ.ne_zero) (add_left_cancel e))

/-- For `m ≥ 1` each `a ∈ 𝒪` gives the element `1 + a π^m` of `U_m`. -/
lemma exists_lead (hπ : IsUnif v π) {m : ℕ} (hm : 1 ≤ m) (a : 𝒪 v) :
    ∃ u : U v m, ((u : Kˣ) : K) = 1 + a * π ^ m := by
  have h : ((m : ℤ) : WithTop ℤ) ≤ v ((1 + a * π ^ m : K) - 1) := by
    rw [add_sub_cancel_left]
    simpa using coe_add_le v (m := 0) a.2 (hπ.val_pow m).ge
  have h0 := val_of_near (le_trans (WithTop.coe_le_coe.2 (by omega)) h)
  exact ⟨⟨Units.mk0 _ (ne_zero_of_eq v (m := 0) h0), h0, h⟩, rfl⟩

/-- Step 2. The map `1 + a π^m ↦ a` modulo `𝔭` is a homomorphism. -/
noncomputable def leadHom (hπ : IsUnif v π) (m : ℕ) (hm : 1 ≤ m) :
    U v m →* Multiplicative (Res v) where
  toFun u := Multiplicative.ofAdd (red v (lead hπ m u))
  map_one' := by
    rw [lead_unique hπ (a := 0) (by simp)]; simp
  map_mul' x y := by
    let p : 𝒪 v := ⟨π, hπ.mem_𝒪⟩
    have hp : red v p = 0 := (red_eq_zero v).2 ((mem_𝔭 v).2 hπ.ge)
    -- `(1 + aπ^m)(1 + bπ^m) = 1 + (a + b + abπ^m)π^m`
    have := lead_unique hπ (u := x * y)
      (a := lead hπ m x + lead hπ m y + lead hπ m x * lead hπ m y * p ^ m) (by
        rw [Subgroup.coe_mul, Units.val_mul, lead_spec hπ m x, lead_spec hπ m y]
        push_cast; simp only [p]; ring)
    rw [this, map_add (red v), map_add (red v), map_mul (red v), map_pow (red v), hp,
      zero_pow (by omega), mul_zero, add_zero, ofAdd_add]

lemma leadHom_surjective (hπ : IsUnif v π) (m : ℕ) (hm : 1 ≤ m) :
    Function.Surjective (leadHom hπ m hm) := by
  intro c
  obtain ⟨a, ha⟩ := red_surjective v c.toAdd
  obtain ⟨u, hu⟩ := exists_lead hπ hm a
  exact ⟨u, by change Multiplicative.ofAdd (red v (lead hπ m u)) = c; rw [lead_unique hπ hu, ha]; rfl⟩

lemma leadHom_ker (hπ : IsUnif v π) (m : ℕ) (hm : 1 ≤ m) :
    (leadHom hπ m hm).ker = (U v (m + 1)).subgroupOf (U v m) := by
  ext u
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_U_iff (by omega)]
  change red v (lead hπ m u) = 0 ↔ _
  rw [red_eq_zero, mem_𝔭, hπ.le_iff, hπ.le_iff, lead, ← mul_assoc, ← zpow_add₀ hπ.ne_zero]
  push_cast; ring_nf

/-- Step 2. `U_m / U_{m+1} ≅ k`. -/
noncomputable def levelEquiv (hπ : IsUnif v π) (m : ℕ) (hm : 1 ≤ m) :
    U v m ⧸ (U v (m + 1)).subgroupOf (U v m) ≃* Multiplicative (Res v) :=
  (QuotientGroup.quotientMulEquivOfEq (leadHom_ker hπ m hm).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (leadHom_surjective hπ m hm))

lemma levelEquiv_apply (hπ : IsUnif v π) (m : ℕ) (hm : 1 ≤ m) (u : U v m) (a : 𝒪 v)
    (h : ((u : Kˣ) : K) = 1 + a * π ^ m) :
    levelEquiv hπ m hm (QuotientGroup.mk u) = Multiplicative.ofAdd (red v a) := by
  rw [← lead_unique hπ h]; rfl

/-- Step 2. `u^p ∈ U_{m+1}` for `u ∈ U_m`. -/
theorem pow_mem (hv : IsLocalField v) {m : ℕ} (hm : 1 ≤ m) {u : Kˣ} (hu : u ∈ U v m) :
    u ^ resChar v ∈ U v (m + 1) := by
  obtain ⟨π, hπ⟩ := hv.exists_unif
  have : CharP (Res v) (resChar v) := ringChar.charP _
  have k : (⟨u, hu⟩ : U v m) ^ resChar v ∈ (leadHom hπ m hm).ker := by
    rw [MonoidHom.mem_ker, map_pow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]; rfl
  rw [leadHom_ker, Subgroup.mem_subgroupOf] at k
  exact k

/-! ### Step 3: powers with exponents in `ℤ_p` -/

/-- `u^{p^s} ∈ U_{s+1}`. -/
lemma pow_pow_mem (hv : IsLocalField v) {u : Kˣ} (hu : u ∈ U v 1) (s : ℕ) :
    u ^ resChar v ^ s ∈ U v (s + 1) := by
  induction s with
  | zero => simpa using hu
  | succ s ih => rw [pow_succ, pow_mul]; exact pow_mem hv (by omega) ih

/-- If `a ≡ b` modulo `p^s`, then `u^a ≡ u^b` modulo `U_{s+1}`. -/
lemma zpow_congr (hv : IsLocalField v) {u : Kˣ} (hu : u ∈ U v 1) {s : ℕ} {a b : ℤ}
    (h : ((resChar v ^ s : ℕ) : ℤ) ∣ a - b) :
    (u : Kˣ ⧸ U v (s + 1)) ^ a = (u : Kˣ ⧸ U v (s + 1)) ^ b := by
  obtain ⟨c, hc⟩ := h
  rw [← QuotientGroup.mk_zpow, ← QuotientGroup.mk_zpow, QuotientGroup.eq_iff_div_mem,
    div_eq_mul_inv, ← zpow_sub, hc, zpow_mul, zpow_natCast]
  exact Subgroup.zpow_mem _ (pow_pow_mem hv hu s) c

variable [hp : Fact (resChar v).Prime]

lemma int_dvd {c : ℤ_[resChar v]} {s : ℕ} {a b : ℤ} (ha : (resChar v : ℤ_[resChar v]) ^ s ∣ c - a)
    (hb : (resChar v : ℤ_[resChar v]) ^ s ∣ c - b) : ((resChar v ^ s : ℕ) : ℤ) ∣ a - b := by
  have := dvd_sub hb ha
  rw [sub_sub_sub_cancel_left, ← Int.cast_sub] at this
  exact_mod_cast (PadicInt.pow_p_dvd_int_iff s _).1 this

lemma exists_approx (c : ℤ_[resChar v]) (s : ℕ) :
    ∃ a : ℤ, (resChar v : ℤ_[resChar v]) ^ s ∣ c - a :=
  ⟨c.appr s, by simpa using Ideal.mem_span_singleton.1 (PadicInt.appr_spec s c)⟩

/-- Step 3. The powers of `u` with integral exponents near `c` converge. -/
lemma exists_pw (hv : IsLocalField v) (u : U v 1) (c : ℤ_[resChar v]) :
    ∃ w : U v 1, ∀ (s : ℕ) (a : ℤ), (resChar v : ℤ_[resChar v]) ^ s ∣ c - a →
      ((w : Kˣ) : Kˣ ⧸ U v (s + 1)) = ((u : Kˣ) : Kˣ ⧸ U v (s + 1)) ^ a := by
  choose a ha using exists_approx c
  have val (n : ℤ) : v (((u : Kˣ) ^ n : Kˣ) : K) = 0 := ((U v 1).zpow_mem u.2 n).1
  obtain ⟨y, -, hy⟩ := hv.exists_limit (x := fun n => (((u : Kˣ) ^ a n : Kˣ) : K)) fun n => by
    refine le_trans (WithTop.coe_le_coe.2 (by omega))
      ((div_mem_U (n := n + 1) (val _) (val _)).1 (QuotientGroup.eq_iff_div_mem.1 ?_))
    rw [QuotientGroup.mk_zpow, QuotientGroup.mk_zpow]
    exact zpow_congr hv u.2 (int_dvd ((pow_dvd_pow _ (Nat.le_succ n)).trans (ha _)) (ha n))
  have near : ((1 : ℤ) : WithTop ℤ) ≤ v (y - 1) := by
    have := v.map_le_add (hy 1) ((U v 1).zpow_mem u.2 (a 1)).2
    simpa using this
  have vy := val_of_near near
  refine ⟨⟨Units.mk0 y (ne_zero_of_eq v (m := 0) vy), vy, near⟩, fun s b hb => ?_⟩
  have h1 : ((Units.mk0 y (ne_zero_of_eq v (m := 0) vy) : Kˣ) : Kˣ ⧸ U v (s + 1)) =
      ((u : Kˣ) ^ a (s + 1) : Kˣ) :=
    QuotientGroup.eq_iff_div_mem.2 ((div_mem_U vy (val _)).2 (hy (s + 1)))
  rw [h1, QuotientGroup.mk_zpow]
  exact zpow_congr hv u.2 (int_dvd ((pow_dvd_pow _ (Nat.le_succ s)).trans (ha _)) hb)

/-- The power `u^c` with `c ∈ ℤ_p`. -/
noncomputable def pw (hv : IsLocalField v) (u : U v 1) (c : ℤ_[resChar v]) : U v 1 :=
  (exists_pw hv u c).choose

lemma pw_spec (hv : IsLocalField v) (u : U v 1) {c : ℤ_[resChar v]} {s : ℕ} {a : ℤ}
    (h : (resChar v : ℤ_[resChar v]) ^ s ∣ c - a) :
    ((pw hv u c : Kˣ) : Kˣ ⧸ U v (s + 1)) = ((u : Kˣ) : Kˣ ⧸ U v (s + 1)) ^ a :=
  (exists_pw hv u c).choose_spec s a h

lemma pw_ext (hv : IsLocalField v) {u w : U v 1} {c : ℤ_[resChar v]}
    (h : ∀ s : ℕ, ∃ a : ℤ, (resChar v : ℤ_[resChar v]) ^ s ∣ c - a ∧
      ((w : Kˣ) : Kˣ ⧸ U v (s + 1)) = ((u : Kˣ) : Kˣ ⧸ U v (s + 1)) ^ a) : pw hv u c = w :=
  Subtype.ext (eq_of_all fun s => by
    obtain ⟨a, ha, e⟩ := h s
    rw [pw_spec hv u ha, e])

lemma pw_int (hv : IsLocalField v) (u : U v 1) (a : ℤ) : pw hv u a = u ^ a :=
  pw_ext hv fun s => ⟨a, by simp, by simp⟩

lemma pw_add (hv : IsLocalField v) (u : U v 1) (c d : ℤ_[resChar v]) :
    pw hv u (c + d) = pw hv u c * pw hv u d :=
  pw_ext hv fun s => by
    obtain ⟨a, ha⟩ := exists_approx c s
    obtain ⟨b, hb⟩ := exists_approx d s
    refine ⟨a + b, ?_, ?_⟩
    · have := dvd_add ha hb
      convert this using 1; push_cast; ring
    · rw [Subgroup.coe_mul, QuotientGroup.mk_mul, pw_spec hv u ha, pw_spec hv u hb, zpow_add]

lemma approx_mul {c d : ℤ_[resChar v]} {s : ℕ} {a b : ℤ}
    (ha : (resChar v : ℤ_[resChar v]) ^ s ∣ c - a) (hb : (resChar v : ℤ_[resChar v]) ^ s ∣ d - b) :
    (resChar v : ℤ_[resChar v]) ^ s ∣ c * d - ((a * b : ℤ) : ℤ_[resChar v]) := by
  have := dvd_add (ha.mul_right d) (hb.mul_left (a : ℤ_[resChar v]))
  convert this using 1; push_cast; ring

lemma pw_mul (hv : IsLocalField v) (u : U v 1) (c d : ℤ_[resChar v]) :
    pw hv u (c * d) = pw hv (pw hv u c) d :=
  pw_ext hv fun s => by
    obtain ⟨a, ha⟩ := exists_approx c s
    obtain ⟨b, hb⟩ := exists_approx d s
    exact ⟨a * b, approx_mul ha hb, by
      rw [pw_spec hv _ hb, pw_spec hv u ha]; exact (zpow_mul ((u : Kˣ) : Kˣ ⧸ U v (s + 1)) a b).symm⟩

lemma mul_pw (hv : IsLocalField v) (u w : U v 1) (c : ℤ_[resChar v]) :
    pw hv (u * w) c = pw hv u c * pw hv w c :=
  pw_ext hv fun s => by
    obtain ⟨a, ha⟩ := exists_approx c s
    refine ⟨a, ha, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      pw_spec hv u ha, pw_spec hv w ha]
    exact (mul_zpow ((u : Kˣ) : Kˣ ⧸ U v (s + 1)) ((w : Kˣ) : Kˣ ⧸ U v (s + 1)) a).symm

/-- Step 3. `U_1` is a module over `ℤ_p`; the group is written additively here. -/
@[reducible] noncomputable def unitsModule (hv : IsLocalField v) :
    Module ℤ_[resChar v] (Additive (U v 1)) where
  smul c u := Additive.ofMul (pw hv u.toMul c)
  one_smul u := by
    have := pw_int hv u.toMul 1
    rw [Int.cast_one, zpow_one] at this; exact this
  mul_smul c d u := by
    change Additive.ofMul (pw hv _ _) = Additive.ofMul (pw hv (pw hv _ _) _)
    rw [mul_comm c d, pw_mul]
  smul_zero c := pw_ext hv fun s => by
    obtain ⟨a, ha⟩ := exists_approx c s
    exact ⟨a, ha, by
      change ((1 : Kˣ) : Kˣ ⧸ U v (s + 1)) = ((1 : Kˣ) : Kˣ ⧸ U v (s + 1)) ^ a
      rw [QuotientGroup.mk_one, one_zpow]⟩
  smul_add c u w := mul_pw hv _ _ c
  add_smul c d u := pw_add hv _ c d
  zero_smul u := by
    have := pw_int hv u.toMul 0
    rw [Int.cast_zero, zpow_zero] at this; exact this

/-- Step 3. For integers `c_j → c` in `ℤ_p` the powers `u^{c_j}` converge to `u^c`. -/
theorem conv_pw (hv : IsLocalField v) (u : U v 1) {c : ℤ_[resChar v]} {a : ℕ → ℤ}
    (h : Tendsto (fun j => (a j : ℤ_[resChar v])) atTop (𝓝 c)) :
    Conv v (fun j => (((u : Kˣ) ^ a j : Kˣ) : K)) ((pw hv u c : Kˣ) : K) := by
  intro m
  have ev := (Metric.tendsto_atTop.1 h) ((resChar v : ℝ) ^ (-(m.toNat : ℤ)))
    (zpow_pos (by exact_mod_cast hp.out.pos) _)
  obtain ⟨N, hN⟩ := ev
  refine ⟨N, fun n hn => ?_⟩
  have d : (resChar v : ℤ_[resChar v]) ^ m.toNat ∣ c - a n := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    have := (hN n hn).le
    rwa [dist_comm, dist_eq_norm] at this
  have := pw_spec hv u d
  rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_iff_div_mem,
    div_mem_U (pw hv u c).2.1 ((U v 1).zpow_mem u.2 _).1] at this
  exact le_trans (WithTop.coe_le_coe.2 (by omega)) this

/-! ### Step 4: roots of unity -/

lemma eq_one_of_pow (hv : IsLocalField v) {u : U v 1} {r : ℕ} (hr : ¬ resChar v ∣ r)
    (h : u ^ r = 1) : u = 1 := by
  -- `r` has an inverse `c` in `ℤ_p`, and `u = (u^r)^c = 1`
  have ru : IsUnit (r : ℤ_[resChar v]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun lt => hr ?_)
    have := PadicInt.norm_int_lt_one_iff_dvd (p := resChar v) (r : ℤ)
    exact_mod_cast this.1 (by exact_mod_cast lt)
  obtain ⟨c, hc⟩ := ru.exists_right_inv
  have e := pw_mul hv u r c
  have r' := pw_int hv u r
  rw [zpow_natCast, h, Int.cast_natCast] at r'
  have one := pw_int hv u 1
  rw [Int.cast_one, zpow_one] at one
  rw [hc, r', one] at e
  rw [e]; exact pw_ext hv fun s => by
    obtain ⟨a, ha⟩ := exists_approx c s
    exact ⟨a, ha, by simp⟩

/-- Step 4. A root of unity in `U_1` has `p`-power order. -/
theorem order_principal (hv : IsLocalField v) {u : Kˣ} (hu : u ∈ U v 1) (fin : IsOfFinOrder u) :
    ∃ s, orderOf u = resChar v ^ s := by
  obtain ⟨s, r, hr, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd fin.orderOf_pos.ne' (resChar v)
    hp.out.ne_one
  have := eq_one_of_pow hv (u := ⟨u, hu⟩ ^ resChar v ^ s) hr (by
    rw [← pow_mul, ← e]; exact Subtype.ext (pow_orderOf_eq_one u))
  have d := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val this : u ^ resChar v ^ s = 1)
  exact ((Nat.dvd_prime_pow hp.out).1 d).imp fun _ h => h.2

lemma not_dvd (hv : IsLocalField v) : ¬ resChar v ∣ resCard v - 1 := by
  intro h
  obtain ⟨n, hn, e⟩ := exists_resCard_eq_pow hv
  have h2 : resChar v ∣ resCard v := by rw [e]; exact dvd_pow_self _ hn.ne'
  have := (Nat.dvd_sub_iff_right hv.resCard_pos h2).1 h
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)

/-- Step 4. The roots of unity of an order prime to `p` are the elements of `μ_{q-1}`. -/
theorem order_prime (hv : IsLocalField v) (x : Kˣ) :
    (IsOfFinOrder x ∧ ¬ resChar v ∣ orderOf x) ↔ x ∈ mu v := by
  constructor
  · rintro ⟨fin, hr⟩
    obtain ⟨π, hπ⟩ := hv.exists_unif
    obtain ⟨⟨m, ζ, u⟩, h, -⟩ := existsUnique_decomp hv hπ x
    simp only at h
    have hζ : (ζ : Kˣ) ^ (resCard v - 1) = 1 := ζ.2
    have hx : (x : K) ^ orderOf x = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    have vx : v (x : K) = 0 := val_eq_zero_of_pow fin.orderOf_pos.ne' hx
    have vζ : v ((ζ : Kˣ) : K) = 0 :=
      val_eq_zero_of_pow (Nat.sub_pos_of_lt hv.one_lt_resCard).ne'
        (by rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one])
    have m0 : m = 0 := by
      have e : v (x : K) = m := by
        rw [h, Units.val_mul, Units.val_mul, v.map_mul, v.map_mul, vζ, u.2.1, add_zero, add_zero,
          Units.val_zpow_eq_zpow_val]
        exact hπ.val_zpow m
      rw [vx] at e; exact_mod_cast e.symm
    rw [m0, zpow_zero, one_mul] at h
    have u1 : u = 1 := by
      refine eq_one_of_pow hv (r := orderOf x * (resCard v - 1))
        (fun d => (hp.out.dvd_mul.1 d).elim hr (not_dvd hv)) (Subtype.ext ?_)
      have e : (u : Kˣ) = x * (ζ : Kˣ)⁻¹ := by rw [h, mul_comm, inv_mul_cancel_left]
      rw [Subgroup.coe_pow, e, mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul,
        mul_comm (orderOf x), pow_mul, inv_pow, hζ, inv_one, one_pow]; rfl
    rw [h, u1]; simp
  · intro h
    have h' : x ^ (resCard v - 1) = 1 := h
    exact ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.sub_pos_of_lt hv.one_lt_resCard, h'⟩,
      fun d => not_dvd hv (d.trans (orderOf_dvd_of_pow_eq_one h'))⟩

/-! ### The statement -/

/-- **The multiplicative group of a local field** (`nt.local-fields.units.proof`), parts (a) to (d).
The instance `Fact (resChar v).Prime` is no assumption: see `IsLocalField.prime_resChar`. -/
theorem units (hv : IsLocalField v) (hπ : IsUnif v π) :
    -- (a)
    ((∀ x : Kˣ, ∃! t : ℤ × mu v × U v 1, x = unif hπ ^ t.1 * t.2.1 * t.2.2) ∧
      Nonempty (Kˣ ≃* Multiplicative ℤ × Multiplicative (ZMod (resCard v - 1)) × U v 1)) ∧
    -- (b)
    (∀ m : ℕ, 1 ≤ m →
      (∀ a : 𝒪 v, ∃ u : U v m, ((u : Kˣ) : K) = 1 + a * π ^ m) ∧
      (∃ e : U v m ⧸ (U v (m + 1)).subgroupOf (U v m) ≃* Multiplicative (Res v),
        ∀ (u : U v m) (a : 𝒪 v), ((u : Kˣ) : K) = 1 + a * π ^ m →
          e (QuotientGroup.mk u) = Multiplicative.ofAdd (red v a)) ∧
      ∀ u ∈ U v m, u ^ resChar v ∈ U v (m + 1)) ∧
    -- (c)
    (∃ M : Module ℤ_[resChar v] (Additive (U v 1)), ∀ (u : U v 1) (c : ℤ_[resChar v]) (a : ℕ → ℤ),
      Tendsto (fun j => (a j : ℤ_[resChar v])) atTop (𝓝 c) →
        Conv v (fun j => (((u : Kˣ) ^ a j : Kˣ) : K))
          (((M.smul c (Additive.ofMul u)).toMul : Kˣ) : K)) ∧
    -- (d)
    (∀ u ∈ U v 1, IsOfFinOrder u → ∃ s, orderOf u = resChar v ^ s) ∧
    ∀ x : Kˣ, (IsOfFinOrder x ∧ ¬ resChar v ∣ orderOf x) ↔ x ∈ mu v := by
  refine ⟨⟨existsUnique_decomp hv hπ, ?_⟩, fun m hm => ⟨exists_lead hπ hm,
    ⟨levelEquiv hπ m hm, levelEquiv_apply hπ m hm⟩, fun u => pow_mem hv hm⟩,
    ⟨unitsModule hv, fun u c a => conv_pw hv u⟩, fun u => order_principal hv, order_prime hv⟩
  have := isCyclic_mu hv
  have e : mu v ≃* Multiplicative (ZMod (resCard v - 1)) := by
    rw [← card_mu hv]; exact (zmodCyclicMulEquiv this).symm
  exact ⟨(decompEquiv hv hπ).symm.trans
    ((MulEquiv.refl _).prodCongr (e.prodCongr (MulEquiv.refl _)))⟩

end Arche.Lessons.LocalFields.Units
