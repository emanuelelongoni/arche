import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Noetherian.Basic
import Arche.Lessons.LocalFields.Units
import Arche.Lessons.LocalFields.Shared

/-!
# Principal units in characteristic `p`

The product of a family is the map `Φ` below, which is linear over `ℤ_p`.
-/

namespace Arche.Lessons.LocalFields.UnitsEqual

open Basic Hensel Arche.Lessons.LocalFields.Units Module

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {π : K}

/-! ### Infinite products -/

/-- The product of the family `x` converges to `P`: for each `n` all finite products over
sufficiently large sets agree with `P` modulo `U_n`. -/
def HasProdU (v : AddValuation K (WithTop ℤ)) {J : Type*} (x : J → Kˣ) (P : Kˣ) : Prop :=
  ∀ n, ∃ S₀ : Finset J, ∀ S, S₀ ⊆ S → P / ∏ i ∈ S, x i ∈ U v n

section Products
variable {J : Type*}

lemma HasProdU.unique {x : J → Kˣ} {P Q : Kˣ} (h : HasProdU v x P) (h' : HasProdU v x Q) :
    P = Q := by
  classical
  refine div_eq_one.1 (eq_one_of_all (v := v) fun n => ?_)
  obtain ⟨S, hS⟩ := h n
  obtain ⟨S', hS'⟩ := h' n
  have := (U v n).div_mem (hS (S ∪ S') Finset.subset_union_left)
    (hS' (S ∪ S') Finset.subset_union_right)
  rwa [div_div_div_cancel_right] at this

lemma HasProdU.mul {x y : J → Kˣ} {P Q : Kˣ} (h : HasProdU v x P) (h' : HasProdU v y Q) :
    HasProdU v (fun i => x i * y i) (P * Q) := by
  classical
  intro n
  obtain ⟨S, hS⟩ := h n
  obtain ⟨S', hS'⟩ := h' n
  refine ⟨S ∪ S', fun W hW => ?_⟩
  have := (U v n).mul_mem (hS W (Finset.subset_union_left.trans hW))
    (hS' W (Finset.subset_union_right.trans hW))
  rwa [div_mul_div_comm, ← Finset.prod_mul_distrib] at this

lemma HasProdU.mem {x : J → Kˣ} {P : Kˣ} (h : HasProdU v x P) {n : ℕ} (hx : ∀ i, x i ∈ U v n) :
    P ∈ U v n := by
  obtain ⟨S, hS⟩ := h n
  have := (U v n).mul_mem (hS S subset_rfl) ((U v n).prod_mem fun i (_ : i ∈ S) => hx i)
  rwa [div_mul_cancel] at this

/-- If only finitely many factors matter modulo each `U_n`, the product converges. -/
lemma exists_hasProdU (hv : IsLocalField v) {x : J → Kˣ} (h1 : ∀ i, x i ∈ U v 1)
    (fin : ∀ n, {i | x i ∉ U v n}.Finite) : ∃ P ∈ U v 1, HasProdU v x P := by
  classical
  let S (n : ℕ) : Finset J := (fin n).toFinset
  have out {n : ℕ} {i : J} (h : i ∉ S n) : x i ∈ U v n := by
    by_contra k; exact h ((fin n).mem_toFinset.2 k)
  have quot {n : ℕ} {W : Finset J} (h : S n ⊆ W) :
      (∏ i ∈ W, x i) / ∏ i ∈ S n, x i ∈ U v n := by
    rw [← Finset.prod_sdiff h, mul_div_cancel_right]
    exact (U v n).prod_mem fun i hi => out (Finset.mem_sdiff.1 hi).2
  have mono (n : ℕ) : S n ⊆ S (n + 1) := fun i hi => (fin _).mem_toFinset.2 fun k =>
    (fin n).mem_toFinset.1 hi (U_anti (Nat.le_succ n) k)
  have one (W : Finset J) : ∏ i ∈ W, x i ∈ U v 1 := (U v 1).prod_mem fun i _ => h1 i
  obtain ⟨y, -, hy⟩ := hv.exists_limit (x := fun n => ((∏ i ∈ S n, x i : Kˣ) : K)) fun n =>
    (div_mem_U (one _).1 (one _).1).1 (quot (mono n))
  have near : ((1 : ℤ) : WithTop ℤ) ≤ v (y - 1) := by
    have := v.map_le_add (hy 1) (one (S 1)).2
    simpa using this
  have vy := val_of_near near
  refine ⟨Units.mk0 y (ne_zero_of_eq v (m := 0) vy), ⟨vy, near⟩, fun n => ⟨S n, fun W hW => ?_⟩⟩
  have := (U v n).div_mem ((div_mem_U (x := Units.mk0 y (ne_zero_of_eq v (m := 0) vy)) vy
    (one (S n)).1).2 (hy n)) (quot hW)
  rwa [div_div_div_cancel_right] at this

end Products

/-! ### Leading terms -/

/-- `u = 1 + a π^N` with `a` in the class `t`. -/
def IsLead (hπ : IsUnif v π) (N : ℕ) (u : Kˣ) (t : Res v) : Prop :=
  ∃ h : u ∈ U v N, red v (lead hπ N ⟨u, h⟩) = t

section Leading
variable {hπ : IsUnif v π} {N : ℕ}

lemma IsLead.mul (hN : 1 ≤ N) {u w : Kˣ} {t s : Res v} (hu : IsLead hπ N u t)
    (hw : IsLead hπ N w s) : IsLead hπ N (u * w) (t + s) := by
  obtain ⟨hu, rfl⟩ := hu
  obtain ⟨hw, rfl⟩ := hw
  exact ⟨(U v N).mul_mem hu hw,
    congrArg Multiplicative.toAdd ((leadHom hπ N hN).map_mul ⟨u, hu⟩ ⟨w, hw⟩)⟩

lemma isLead_zero (hN : 1 ≤ N) {u : Kˣ} : IsLead hπ N u 0 ↔ u ∈ U v (N + 1) := by
  have key (h : u ∈ U v N) : red v (lead hπ N ⟨u, h⟩) = 0 ↔ u ∈ U v (N + 1) := by
    have := congrArg (⟨u, h⟩ ∈ ·) (leadHom_ker hπ N hN)
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, eq_iff_iff] at this
    exact this
  exact ⟨fun ⟨h, e⟩ => (key h).1 e, fun h => ⟨U_anti (Nat.le_succ N) h,
    (key (U_anti (Nat.le_succ N) h)).2 h⟩⟩

lemma IsLead.pow (hN : 1 ≤ N) {u : Kˣ} {t : Res v} (hu : IsLead hπ N u t) (r : ℕ) :
    IsLead hπ N (u ^ r) (r * t) := by
  induction r with
  | zero => simpa using (isLead_zero hN).2 (U v (N + 1)).one_mem
  | succ r ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul hN hu

lemma IsLead.unique {u : Kˣ} {t s : Res v} (h : IsLead hπ N u t) (h' : IsLead hπ N u s) :
    t = s := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

lemma IsLead.prod (hN : 1 ≤ N) {ι : Type*} (S : Finset ι) {u : ι → Kˣ} {t : ι → Res v}
    (h : ∀ i, IsLead hπ N (u i) (t i)) : IsLead hπ N (∏ i ∈ S, u i) (∑ i ∈ S, t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (isLead_zero hN).2 (U v (N + 1)).one_mem
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact (h a).mul hN ih

end Leading

variable [hp : Fact (resChar v).Prime]

/-- If `u ∈ U_n`, then `u^c ∈ U_n` for `c ∈ ℤ_p`. -/
lemma pw_mem (hv : IsLocalField v) {u : U v 1} {n : ℕ} (hn : 1 ≤ n) (hu : (u : Kˣ) ∈ U v n)
    (c : ℤ_[resChar v]) : (pw hv u c : Kˣ) ∈ U v n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, ha⟩ := exists_approx c k
  have := pw_spec hv u ha
  rw [(QuotientGroup.eq_one_iff _).2 hu] at this
  exact (QuotientGroup.eq_one_iff _).1 (this.trans (one_zpow a))

lemma pw_nat (hv : IsLocalField v) (u : U v 1) (n : ℕ) : pw hv u n = u ^ n := by
  have := pw_int hv u n
  rwa [Int.cast_natCast, zpow_natCast] at this

/-- The set `J` of all pairs `(m, j)` with `m ≥ 1` and `p ∤ m`. -/
abbrev J (p : ℕ) (ι : Type*) := {m : ℕ // 1 ≤ m ∧ ¬ p ∣ m} × ι

variable {ι : Type*} [Fintype ι] (hv : IsLocalField v) (hπ : IsUnif v π)
  [CharP K (resChar v)] [Module (ZMod (resChar v)) (teichField hv)]
  (ω : Basis ι (ZMod (resChar v)) (teichField hv))

/-- The class of `ω_j` in the residue field. -/
noncomputable def cl (j : ι) : Res v := teichEquiv hv (ω j)

omit [Fintype ι] in
include hπ in
lemma exists_gen (x : J (resChar v) ι) : ∃ u : U v 1,
    ((u : Kˣ) : K) = 1 + (ω x.2 : K) * π ^ x.1.1 := by
  obtain ⟨u, hu⟩ := exists_lead hπ x.1.2.1 ⟨ω x.2, teich_subset hv (ω x.2).2⟩
  exact ⟨⟨u, U_anti x.1.2.1 u.2⟩, hu⟩

/-- The generator `1 + ω_j π^m`. -/
noncomputable def gen (x : J (resChar v) ι) : U v 1 := (exists_gen hv hπ ω x).choose

omit [Fintype ι] in
lemma gen_coe (x : J (resChar v) ι) :
    ((gen hv hπ ω x : Kˣ) : K) = 1 + (ω x.2 : K) * π ^ x.1.1 := (exists_gen hv hπ ω x).choose_spec

omit [Fintype ι] in
/-- In characteristic `p`: `(1 + ω π^m)^{p^s} = 1 + ω^{p^s} π^{m p^s}`. -/
lemma gen_pow (x : J (resChar v) ι) (s : ℕ) : IsLead hπ (x.1.1 * resChar v ^ s)
    ((gen hv hπ ω x : Kˣ) ^ resChar v ^ s) (cl hv ω x.2 ^ resChar v ^ s) := by
  let a : 𝒪 v := ⟨ω x.2, teich_subset hv (ω x.2).2⟩
  have e : (((gen hv hπ ω x : Kˣ) ^ resChar v ^ s : Kˣ) : K) =
      1 + (a ^ resChar v ^ s : 𝒪 v) * π ^ (x.1.1 * resChar v ^ s) := by
    rw [Units.val_pow_eq_pow_val, gen_coe, add_pow_char_pow, one_pow, mul_pow, ← pow_mul]; rfl
  obtain ⟨u, hu⟩ := exists_lead hπ (Nat.mul_pos x.1.2.1 (pow_pos hp.out.pos s))
    (a ^ resChar v ^ s)
  have eq : (gen hv hπ ω x : Kˣ) ^ resChar v ^ s = u := Units.ext (e.trans hu.symm)
  rw [eq]
  refine ⟨u.2, ?_⟩
  rw [lead_unique hπ hu, map_pow]; rfl

omit [Fintype ι] in
/-- Step 1. The leading term of `(1 + ω π^m)^c` with `c = p^s c'`; `r` represents the class of `c'`
in `𝔽_p`. It is `r ω^{p^s} π^{m p^s}`. -/
theorem leading (x : J (resChar v) ι) (s : ℕ) (c' : ℤ_[resChar v]) (r : ℕ)
    (hr : (resChar v : ℤ_[resChar v]) ∣ c' - r) :
    IsLead hπ (x.1.1 * resChar v ^ s) (pw hv (gen hv hπ ω x) (resChar v ^ s * c'))
      (r * cl hv ω x.2 ^ resChar v ^ s) := by
  have hN : 1 ≤ x.1.1 * resChar v ^ s := Nat.mul_pos x.1.2.1 (pow_pos hp.out.pos s)
  have h1 := gen_pow hv hπ ω x s
  let z : U v 1 := gen hv hπ ω x ^ resChar v ^ s
  have hz : (z : Kˣ) ∈ U v (x.1.1 * resChar v ^ s) := h1.1
  have e1 : pw hv (gen hv hπ ω x) (resChar v ^ s * c') = pw hv z c' := by
    rw [pw_mul, ← Nat.cast_pow, pw_nat]
  obtain ⟨d, hd⟩ := hr
  -- the factor with the exponent `c' - r`, which is divisible by `p`
  have e2 : pw hv z c' = z ^ r * pw hv (z ^ resChar v) d := by
    rw [← pw_nat hv z r, ← pw_nat hv z (resChar v), ← pw_mul, ← pw_add, ← hd, add_sub_cancel]
  have small : (pw hv (z ^ resChar v) d : Kˣ) ∈ U v (x.1.1 * resChar v ^ s + 1) :=
    pw_mem hv (by omega) (pow_mem hv hN hz) d
  rw [e1, e2, Subgroup.coe_mul]
  have := (h1.pow hN r).mul hN ((isLead_zero hN).2 small)
  rwa [add_zero] at this

omit [Fintype ι] in
lemma factor_mem (x : J (resChar v) ι) (s : ℕ) {c : ℤ_[resChar v]}
    (h : (resChar v : ℤ_[resChar v]) ^ s ∣ c) :
    (pw hv (gen hv hπ ω x) c : Kˣ) ∈ U v (x.1.1 * resChar v ^ s) := by
  obtain ⟨d, rfl⟩ := h
  rw [pw_mul, ← Nat.cast_pow, pw_nat]
  exact pw_mem hv (Nat.mul_pos x.1.2.1 (pow_pos hp.out.pos s)) (gen_pow hv hπ ω x s).1 d

/-- The products converge, because the factors with a given `m` are in `U_m`. -/
theorem exists_prod (c : J (resChar v) ι → ℤ_[resChar v]) :
    ∃ P ∈ U v 1, HasProdU v (fun x => (pw hv (gen hv hπ ω x) (c x) : Kˣ)) P := by
  refine exists_hasProdU hv (fun x => (pw hv _ _).2) fun n => ?_
  have inj : Function.Injective fun x : J (resChar v) ι => (x.1.1, x.2) := fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (Subtype.ext h.1) h.2
  refine Set.Finite.subset (((Finset.range n ×ˢ Finset.univ : Finset (ℕ × ι)).finite_toSet).preimage
    inj.injOn) fun x hx => ?_
  simp only [Set.mem_preimage, Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio,
    Finset.coe_univ, Set.mem_univ, and_true]
  by_contra h
  refine hx (U_anti (not_lt.1 h) ?_)
  have := factor_mem hv hπ ω x 0 (c := c x) (by simp)
  rwa [pow_zero, mul_one] at this

/-- The product of a family, as a linear map over `ℤ_p`. -/
noncomputable def Φ : letI := unitsModule hv
    (J (resChar v) ι → ℤ_[resChar v]) →ₗ[ℤ_[resChar v]] Additive (U v 1) :=
  letI := unitsModule hv
  { toFun := fun c => Additive.ofMul
      ⟨(exists_prod hv hπ ω c).choose, (exists_prod hv hπ ω c).choose_spec.1⟩
    map_add' := fun c d => by
      apply Additive.toMul.injective
      refine Subtype.ext (HasProdU.unique (v := v) (exists_prod hv hπ ω (c + d)).choose_spec.2 ?_)
      have := (exists_prod hv hπ ω c).choose_spec.2.mul (exists_prod hv hπ ω d).choose_spec.2
      have e : (fun x => (pw hv (gen hv hπ ω x) (c x) : Kˣ) * (pw hv (gen hv hπ ω x) (d x) : Kˣ)) =
          fun x => (pw hv (gen hv hπ ω x) ((c + d) x) : Kˣ) := by
        funext x; rw [Pi.add_apply, pw_add]; rfl
      rw [e] at this
      exact this
    map_smul' := fun a c => by
      apply Additive.toMul.injective
      refine Subtype.ext (HasProdU.unique (v := v) (exists_prod hv hπ ω (a • c)).choose_spec.2 ?_)
      intro n
      obtain ⟨S, hS⟩ := (exists_prod hv hπ ω c).choose_spec.2 (n + 1)
      refine ⟨S, fun W hW => ?_⟩
      -- `u ↦ u^a` is a homomorphism that preserves `U_n`
      let h : U v 1 →* U v 1 := ⟨⟨fun u => pw hv u a, by
        have := smul_zero (A := Additive (U v 1)) a; exact this⟩, fun u w => mul_pw hv u w a⟩
      let P : U v 1 := ⟨(exists_prod hv hπ ω c).choose, (exists_prod hv hπ ω c).choose_spec.1⟩
      have m := pw_mem hv (n := n + 1) (u := P / ∏ x ∈ W, pw hv (gen hv hπ ω x) (c x)) (by omega)
        (by rw [Subgroup.coe_div, Subgroup.val_finsetProd]; exact hS W hW) a
      have e : pw hv (P / ∏ x ∈ W, pw hv (gen hv hπ ω x) (c x)) a =
          pw hv P a / ∏ x ∈ W, pw hv (gen hv hπ ω x) ((a • c) x) := by
        change h _ = h P / _
        rw [map_div, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun x _ => ?_
        change pw hv (pw hv _ _) a = _
        rw [← pw_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [e, Subgroup.coe_div, Subgroup.val_finsetProd] at m
      exact U_anti (Nat.le_succ n) m }

/-- The product as an element of the group. -/
noncomputable def P (c : J (resChar v) ι → ℤ_[resChar v]) : Kˣ := ((Φ hv hπ ω c).toMul : U v 1)

lemma P_spec (c : J (resChar v) ι → ℤ_[resChar v]) :
    HasProdU v (fun x => (pw hv (gen hv hπ ω x) (c x) : Kˣ)) (P hv hπ ω c) :=
  (exists_prod hv hπ ω c).choose_spec.2

lemma P_add (c d : J (resChar v) ι → ℤ_[resChar v]) :
    P hv hπ ω (c + d) = P hv hπ ω c * P hv hπ ω d := by
  let _ := unitsModule hv
  simp only [P, map_add]; rfl

lemma P_zero : P hv hπ ω 0 = 1 := by
  let _ := unitsModule hv
  simp only [P, map_zero]; rfl

lemma P_sub (c d : J (resChar v) ι → ℤ_[resChar v]) :
    P hv hπ ω (c - d) = P hv hπ ω c / P hv hπ ω d := by
  rw [eq_div_iff_mul_eq', ← P_add, sub_add_cancel]

lemma P_single [DecidableEq ι] (x : J (resChar v) ι) (c : ℤ_[resChar v]) :
    P hv hπ ω (Pi.single x c) = pw hv (gen hv hπ ω x) c := by
  refine (P_spec hv hπ ω _).unique fun n => ⟨{x}, fun S hS => ?_⟩
  rw [Finset.prod_eq_single_of_mem x (hS (Finset.mem_singleton_self x)) fun y _ hy => by
    rw [Pi.single_eq_of_ne hy]
    have := pw_nat hv (gen hv hπ ω y) 0
    rw [Nat.cast_zero, pow_zero] at this; rw [this]; rfl]
  rw [Pi.single_eq_same, div_self']; exact (U v n).one_mem

/-- The product of the finitely many factors with a given `m`. -/
lemma P_level [DecidableEq ι] (m : {m : ℕ // 1 ≤ m ∧ ¬ resChar v ∣ m}) (S : Finset ι)
    (c : ι → ℤ_[resChar v]) : P hv hπ ω (∑ j ∈ S, Pi.single (m, j) (c j)) =
      ∏ j ∈ S, (pw hv (gen hv hπ ω (m, j)) (c j) : Kˣ) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, P_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, P_add, ih, P_single]

/-- The families whose factors are visibly in `U_N`. -/
def Deep (v : AddValuation K (WithTop ℤ)) [Fact (resChar v).Prime] {ι : Type*} (N : ℕ)
    (c : J (resChar v) ι → ℤ_[resChar v]) : Prop :=
  ∀ x, ∃ s, N ≤ x.1.1 * resChar v ^ s ∧ (resChar v : ℤ_[resChar v]) ^ s ∣ c x

lemma P_mem {N : ℕ} {c : J (resChar v) ι → ℤ_[resChar v]} (h : Deep v N c) :
    P hv hπ ω c ∈ U v N := (P_spec hv hπ ω c).mem fun x => by
  obtain ⟨s, hs, hd⟩ := h x
  exact U_anti hs (factor_mem hv hπ ω x s hd)

omit [Fintype ι] [CharP K (resChar v)] in
lemma Deep.add {N : ℕ} {c d : J (resChar v) ι → ℤ_[resChar v]} (hc : Deep v N c)
    (hd : Deep v N d) : Deep v N (c + d) := fun x => by
  obtain ⟨s, hs, ha⟩ := hc x
  obtain ⟨t, ht, hb⟩ := hd x
  refine ⟨min s t, ?_, dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans ha)
    ((pow_dvd_pow _ (min_le_right _ _)).trans hb)⟩
  rcases min_choice s t with h | h <;> rw [h] <;> assumption

omit [Fintype ι] [CharP K (resChar v)] in
lemma Deep.zero (N : ℕ) : Deep v (ι := ι) N 0 := fun x =>
  ⟨N, (Nat.lt_pow_self hp.out.one_lt).le.trans (Nat.le_mul_of_pos_left _ x.1.2.1), dvd_zero _⟩

/-! ### Step 2: every principal unit is a product -/

/-- The powers `ω_j^{p^s}` generate the residue field over `𝔽_p`. -/
lemma cl_span (s : ℕ) (t : Res v) :
    ∃ b : ι → ℕ, t = ∑ j, (b j : Res v) * cl hv ω j ^ resChar v ^ s := by
  have : CharP (Res v) (resChar v) := ringChar.charP _
  have := hv.finite_res
  obtain ⟨w, rfl⟩ := Finite.surjective_of_injective
    (iterateFrobenius (Res v) (resChar v) s).injective t
  let y := (teichEquiv hv).symm w
  refine ⟨fun j => (ω.repr y j).val, ?_⟩
  have e : w = ∑ j, ((ω.repr y j).val : Res v) * cl hv ω j := by
    have h := congrArg (teichEquiv hv) (ω.sum_repr y).symm
    rw [RingEquiv.apply_symm_apply, map_sum] at h
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    conv_lhs => rw [← ZMod.natCast_zmod_val (ω.repr y j), Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    rw [map_mul, map_natCast]; rfl
  conv_lhs => rw [e]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_natCast, iterateFrobenius_def]

/-- The powers `ω_j^{p^s}` are independent over `𝔽_p`. -/
lemma cl_indep (s : ℕ) (b : ι → ℕ)
    (h : ∑ j, (b j : Res v) * cl hv ω j ^ resChar v ^ s = 0) (j : ι) : resChar v ∣ b j := by
  have : CharP (Res v) (resChar v) := ringChar.charP _
  have h1 : iterateFrobenius (Res v) (resChar v) s (∑ j, (b j : Res v) * cl hv ω j) = 0 := by
    rw [map_sum, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_natCast, iterateFrobenius_def]
  have h2 : ∑ j, (b j : ZMod (resChar v)) • ω j = 0 := by
    apply (teichEquiv hv).injective
    rw [map_sum, map_zero, ← (map_eq_zero_iff _ (RingHom.injective _)).1 h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, map_mul, map_natCast]; rfl
  exact (ZMod.natCast_eq_zero_iff _ _).1
    (Fintype.linearIndependent_iff.1 ω.linearIndependent _ h2 j)

/-- One level: `u_N ∈ U_N` is moved to `U_{N+1}` by factors with exponents `p^s b_j`. -/
lemma step (N : ℕ) (hN : 1 ≤ N) {u : Kˣ} (hu : u ∈ U v N) :
    ∃ δ : J (resChar v) ι → ℤ_[resChar v], Deep v N δ ∧ u / P hv hπ ω δ ∈ U v (N + 1) := by
  classical
  obtain ⟨s, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : N ≠ 0) (resChar v)
    hp.out.ne_one
  have m1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  rw [mul_comm] at e
  subst e
  obtain ⟨b, hb⟩ := cl_span hv ω s (red v (lead hπ _ ⟨u, hu⟩))
  let δ : J (resChar v) ι → ℤ_[resChar v] :=
    ∑ j, Pi.single (⟨m, m1, hm⟩, j) ((resChar v : ℤ_[resChar v]) ^ s * (b j : ℤ_[resChar v]))
  refine ⟨δ, ?_, ?_⟩
  · refine Finset.sum_induction _ (Deep v _) (fun _ _ => Deep.add) (Deep.zero _) fun j _ x => ?_
    by_cases hx : x = (⟨m, m1, hm⟩, j)
    · subst hx; exact ⟨s, le_rfl, by rw [Pi.single_eq_same]; exact dvd_mul_right _ _⟩
    · obtain ⟨t, ht, -⟩ := Deep.zero (v := v) (ι := ι) (m * resChar v ^ s) x
      exact ⟨t, ht, by rw [Pi.single_eq_of_ne hx]; exact dvd_zero _⟩
  · have l : IsLead hπ (m * resChar v ^ s) (P hv hπ ω δ) (red v (lead hπ _ ⟨u, hu⟩)) := by
      rw [hb, P_level]
      exact IsLead.prod hN _ fun j => leading hv hπ ω (⟨m, m1, hm⟩, j) s _ (b j) (by simp)
    have q := (U v (m * resChar v ^ s)).div_mem hu l.1
    have : IsLead hπ (m * resChar v ^ s) (u / P hv hπ ω δ) 0 := by
      refine ⟨q, ?_⟩
      have l1 : IsLead hπ (m * resChar v ^ s) (u / P hv hπ ω δ) _ := ⟨q, rfl⟩
      have := (l1.mul hN l).unique (s := red v (lead hπ _ ⟨u, hu⟩)) (by
        rw [div_mul_cancel]; exact ⟨hu, rfl⟩)
      exact add_eq_right.1 this
    exact (isLead_zero hN).1 this

/-- Step 2. Every `u ∈ U_1` is a product. -/
theorem surjective {u : Kˣ} (hu : u ∈ U v 1) : ∃ c, P hv hπ ω c = u := by
  have st : ∀ (N : ℕ) (u : Kˣ), 1 ≤ N → u ∈ U v N →
      ∃ δ : J (resChar v) ι → ℤ_[resChar v], Deep v N δ ∧ u / P hv hπ ω δ ∈ U v (N + 1) :=
    fun N _ hN hu => step hv hπ ω N hN hu
  choose! δ hδ hstep using st
  -- `u_N` and the sum `d N` of the exponents that were used before level `N`
  let w : ℕ → Kˣ := fun n => Nat.rec u (fun n x => x / P hv hπ ω (δ (n + 1) x)) n
  have hw (n : ℕ) : w n ∈ U v (n + 1) := by
    induction n with
    | zero => exact hu
    | succ n ih => exact hstep (n + 1) _ (by omega) ih
  let d : ℕ → J (resChar v) ι → ℤ_[resChar v] := fun n => ∑ i ∈ Finset.range n, δ (i + 1) (w i)
  have hd (n : ℕ) : u / P hv hπ ω (d n) = w n := by
    induction n with
    | zero => simp only [d, Finset.sum_range_zero, P_zero, div_one]; rfl
    | succ n ih =>
      simp only [d, Finset.sum_range_succ] at ih ⊢
      rw [P_add, ← div_div, ih]
  have far (n m : ℕ) (h : n ≤ m) : Deep v (n + 1) (d m - d n) := by
    induction m, h using Nat.le_induction with
    | base => rw [sub_self]; exact Deep.zero _
    | succ m h ih =>
      have e : d (m + 1) - d n = (d m - d n) + δ (m + 1) (w m) := by
        simp only [d, Finset.sum_range_succ]; abel
      rw [e]
      refine ih.add fun x => ?_
      obtain ⟨s, hs, k⟩ := hδ (m + 1) _ (by omega) (hw m) x
      exact ⟨s, by omega, k⟩
  -- for each pair the exponents converge
  have lim (x : J (resChar v) ι) : ∃ c, ∀ S : ℕ,
      (resChar v : ℤ_[resChar v]) ^ S ∣ c - d (x.1.1 * resChar v ^ S) x := by
    refine Shared.exists_padic_limit fun S S' hS => ?_
    obtain ⟨s, hs, k⟩ := far _ _ (Nat.mul_le_mul_left x.1.1
      (Nat.pow_le_pow_right hp.out.pos hS)) x
    refine (pow_dvd_pow _ ?_).trans k
    by_contra lt
    have := Nat.mul_le_mul_left x.1.1 (Nat.pow_le_pow_right hp.out.pos (not_le.1 lt).le)
    omega
  choose c hc using lim
  have near (n : ℕ) : Deep v (n + 1) (c - d n) := fun x => by
    have big : n + 1 ≤ x.1.1 * resChar v ^ (n + 1) :=
      (Nat.lt_pow_self hp.out.one_lt).le.trans (Nat.le_mul_of_pos_left _ x.1.2.1)
    obtain ⟨s, hs, k⟩ := far n (x.1.1 * resChar v ^ (n + 1)) (by omega) x
    refine ⟨min s (n + 1), ?_, ?_⟩
    · rcases min_choice s (n + 1) with h | h <;> rw [h] <;> assumption
    · have := dvd_add ((pow_dvd_pow _ (min_le_right s (n + 1))).trans (hc x (n + 1)))
        ((pow_dvd_pow _ (min_le_left s (n + 1))).trans k)
      rwa [Pi.sub_apply, sub_add_sub_cancel] at this
  refine ⟨c, (div_eq_one.1 (eq_one_of_all (v := v) fun n => U_anti (Nat.le_succ n) ?_)).symm⟩
  have := (U v (n + 1)).div_mem ((hd n).symm ▸ hw n) (P_mem hv hπ ω (near n))
  rwa [P_sub, div_div_div_cancel_right] at this

/-! ### Step 3: the family is unique -/

omit [CharP K (resChar v)] [Module (ZMod (resChar v)) (teichField hv)] in
/-- `m` is determined by `N = m p^s` with `p ∤ m`. -/
lemma eq_of_mul_pow {p : ℕ} {m m' s s' : ℕ} (hm : ¬ p ∣ m) (hm' : ¬ p ∣ m')
    (hp : 0 < p) (h : m * p ^ s = m' * p ^ s') : m = m' := by
  wlog hs : s ≤ s' generalizing m m' s s'
  · exact (this hm' hm h.symm (by omega)).symm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  have : m = m' * p ^ t := Nat.eq_of_mul_eq_mul_right (pow_pos hp s) (by rw [h, pow_add]; ring)
  cases t with
  | zero => simpa using this
  | succ t => exact absurd ⟨m' * p ^ t, by rw [this, pow_succ]; ring⟩ hm

/-- Step 3. A family that is not `0` has a product that is not `1`. -/
theorem injective {c : J (resChar v) ι → ℤ_[resChar v]} (hc : P hv hπ ω c = 1) : c = 0 := by
  classical
  by_contra h0
  -- the smallest number `N = m p^{v_p(c)}`
  have ex : ∃ N, ∃ x, c x ≠ 0 ∧ N = x.1.1 * resChar v ^ (c x).valuation := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨⟨m, j₀⟩, hx, hN⟩ := Nat.find_spec ex
  have min (y : J (resChar v) ι) (hy : c y ≠ 0) :
      Nat.find ex ≤ y.1.1 * resChar v ^ (c y).valuation := Nat.find_min' ex ⟨y, hy, rfl⟩
  rw [hN] at min
  set s := (c (m, j₀)).valuation with hs
  have hN1 : 1 ≤ m.1 * resChar v ^ s := Nat.mul_pos m.2.1 (pow_pos hp.out.pos s)
  have pdvd {y : ℤ_[resChar v]} (hy : y ≠ 0) (n : ℕ) :
      (resChar v : ℤ_[resChar v]) ^ n ∣ y ↔ n ≤ y.valuation := by
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation y hy]
  -- the factors with this `m`
  have div (j : ι) : (resChar v : ℤ_[resChar v]) ^ s ∣ c (m, j) := by
    by_cases hj : c (m, j) = 0
    · rw [hj]; exact dvd_zero _
    · refine (pdvd hj s).2 ((Nat.pow_le_pow_iff_right hp.out.one_lt).1 ?_)
      exact Nat.le_of_mul_le_mul_left (min _ hj) m.2.1
  choose c' hc' using div
  have rep (j : ι) : ∃ r : ℕ, (resChar v : ℤ_[resChar v]) ∣ c' j - r :=
    ⟨(c' j).appr 1, by simpa using Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 (c' j))⟩
  choose b hb using rep
  let l : J (resChar v) ι → ℤ_[resChar v] := ∑ j, Pi.single (m, j) (c (m, j))
  have hl : IsLead hπ (m.1 * resChar v ^ s) (P hv hπ ω l)
      (∑ j, (b j : Res v) * cl hv ω j ^ resChar v ^ s) := by
    rw [P_level]
    exact IsLead.prod hN1 _ fun j => by
      rw [hc' j]; exact leading hv hπ ω (m, j) s (c' j) (b j) (hb j)
  -- the other factors are in `U_{N+1}`
  have hr : Deep v (m.1 * resChar v ^ s + 1) (c - l) := by
    rintro ⟨n, j⟩
    have lv : l (n, j) = if n = m then c (m, j) else 0 := by
      simp only [l, Finset.sum_apply, Pi.single_apply, Prod.mk.injEq]
      split_ifs with h <;> simp [h]
    obtain ⟨t, ht, -⟩ := Deep.zero (v := v) (ι := ι) (m.1 * resChar v ^ s + 1) (n, j)
    by_cases h : n = m
    · exact ⟨t, ht, by rw [Pi.sub_apply, lv, h]; simp⟩
    by_cases hz : c (n, j) = 0
    · exact ⟨t, ht, by rw [Pi.sub_apply, lv, hz]; simp [h]⟩
    refine ⟨(c (n, j)).valuation, ?_, by
      rw [Pi.sub_apply, lv, ite_eq_right h, sub_zero]; exact (pdvd hz _).2 le_rfl⟩
    exact lt_of_le_of_ne (min _ hz) fun e =>
      h (Subtype.ext (eq_of_mul_pow m.2.2 n.2.2 hp.out.pos e).symm)
  have tot := hl.mul hN1 ((isLead_zero hN1).2 (P_mem hv hπ ω hr))
  rw [← P_add, add_sub_cancel, hc, add_zero] at tot
  have zero := tot.unique ((isLead_zero hN1).2 (U v _).one_mem)
  -- so all `b_j` are `0`, against the choice of `j₀`
  have b0 := cl_indep hv ω s b zero j₀
  have c0 : (resChar v : ℤ_[resChar v]) ∣ c' j₀ := by
    have := dvd_add (hb j₀) (Nat.cast_dvd_cast (α := ℤ_[resChar v]) b0)
    rwa [sub_add_cancel] at this
  have : (resChar v : ℤ_[resChar v]) ^ (s + 1) ∣ c (m, j₀) := by
    rw [hc' j₀, pow_succ]; exact mul_dvd_mul_left _ c0
  have := (pdvd hx _).1 this
  omega

/-- The isomorphism of `ℤ_p`-modules between the families and `U_1`. -/
noncomputable def equiv : letI := unitsModule hv
    (J (resChar v) ι → ℤ_[resChar v]) ≃ₗ[ℤ_[resChar v]] Additive (U v 1) :=
  letI := unitsModule hv
  LinearEquiv.ofBijective (Φ hv hπ ω) ⟨(injective_iff_map_eq_zero _).2 fun c hc =>
      UnitsEqual.injective hv hπ ω (by simp only [P, hc]; rfl),
    fun u => (UnitsEqual.surjective hv hπ ω u.toMul.2).imp fun c hc => by
      apply Additive.toMul.injective; exact Subtype.ext hc⟩

omit [Fintype ι] [CharP K (resChar v)] in
lemma infinite_J [Nonempty ι] : Infinite (J (resChar v) ι) := by
  have : Infinite {m : ℕ // 1 ≤ m ∧ ¬ resChar v ∣ m} := by
    refine Infinite.of_injective (fun n : ℕ => ⟨resChar v * n + 1, by omega, ?_⟩) fun a b h => ?_
    · rw [Nat.dvd_add_right (dvd_mul_right _ n)]; simpa using hp.out.ne_one
    · have := congrArg Subtype.val h
      simp only [Nat.add_right_cancel_iff] at this
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos this
  infer_instance

/-- **Principal units in characteristic `p`** (`nt.local-fields.units-equal.proof`). -/
theorem unitsEqual :
    -- the generators
    (∀ x : J (resChar v) ι, ((gen hv hπ ω x : Kˣ) : K) = 1 + (ω x.2 : K) * π ^ x.1.1) ∧
    -- the products converge, and every element of `U_1` is a product for exactly one family
    (∀ c : J (resChar v) ι → ℤ_[resChar v],
      ∃ u ∈ U v 1, HasProdU v (fun x => (pw hv (gen hv hπ ω x) (c x) : Kˣ)) u) ∧
    (∀ u ∈ U v 1, ∃! c : J (resChar v) ι → ℤ_[resChar v],
      HasProdU v (fun x => (pw hv (gen hv hπ ω x) (c x) : Kˣ)) u) ∧
    -- the isomorphism with the group of all families, a product of infinitely many copies of `ℤ_p`
    Infinite (J (resChar v) ι) ∧
    (letI := unitsModule hv;
      Nonempty (Additive (U v 1) ≃ₗ[ℤ_[resChar v]] (J (resChar v) ι → ℤ_[resChar v]))) ∧
    -- no torsion, and not finitely generated
    (∀ u ∈ U v 1, IsOfFinOrder u → u = 1) ∧
    (letI := unitsModule hv;
      ¬ Module.Finite ℤ_[resChar v] (Additive (U v 1))) := by
  let _ := unitsModule hv
  have ne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := ω.repr.toEquiv.subsingleton
    exact one_ne_zero (Subsingleton.elim (1 : teichField hv) 0)
  have inf := infinite_J (v := v) (ι := ι)
  refine ⟨gen_coe hv hπ ω, exists_prod hv hπ ω, fun u hu => ?_, inf, ⟨(equiv hv hπ ω).symm⟩,
    fun u hu fin => ?_, fun fg => ?_⟩
  · obtain ⟨c, rfl⟩ := UnitsEqual.surjective hv hπ ω hu
    refine ⟨c, P_spec hv hπ ω c, fun d hd => ?_⟩
    have := (P_spec hv hπ ω d).unique hd
    exact sub_eq_zero.1 (UnitsEqual.injective hv hπ ω (by rw [P_sub, this, div_self']))
  · obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 fin
    have e : n • (equiv hv hπ ω).symm (Additive.ofMul ⟨u, hu⟩) = 0 := by
      rw [← map_nsmul, ← ofMul_pow]
      have : (⟨u, hu⟩ : U v 1) ^ n = 1 := Subtype.ext h
      rw [this, ofMul_one, map_zero]
    have z : (equiv hv hπ ω).symm (Additive.ofMul ⟨u, hu⟩) = 0 := by
      funext x
      have := congrFun e x
      rw [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hn.ne')
    have := (equiv hv hπ ω).symm.map_eq_zero_iff.1 z
    exact congrArg (fun t => ((Additive.toMul t : U v 1) : Kˣ)) this
  · classical
    have := Module.Finite.equiv (equiv hv hπ ω).symm
    have li := Pi.linearIndependent_single_one (J (resChar v) ι) ℤ_[resChar v]
    exact inf.not_finite li.finite_of_isNoetherian

end Arche.Lessons.LocalFields.UnitsEqual
