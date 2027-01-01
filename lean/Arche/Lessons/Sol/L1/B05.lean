import Mathlib

/-!
# Certificates for witnesses of false claims (foundations), lane 1, batch 5

One theorem for each witness atom: the named object has the properties the atom asserts of it,
and the refuted claim is false.
-/

namespace Arche.Lessons.Sol.L1.B05

open scoped Pointwise

set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 200000

/-! ## Infinite proper subgroups -/

/-- `μ_{2^∞}`: the complex roots of unity of order a power of `2`. -/
def muTwo : Subgroup ℂˣ where
  carrier := {z | ∃ k : ℕ, z ^ 2 ^ k = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    have h1 : a ^ 2 ^ (i + j) = 1 := by rw [pow_add, pow_mul, hi, one_pow]
    have h2 : b ^ 2 ^ (i + j) = 1 := by rw [add_comm, pow_add, pow_mul, hj, one_pow]
    rw [mul_pow, h1, h2, one_mul]
  inv_mem' := by
    rintro a ⟨i, hi⟩
    exact ⟨i, by rw [inv_pow, hi, inv_one]⟩

theorem mem_zpowers_of_orderOf {z w : ℂˣ} {m : ℕ} (hz : orderOf z = 2 ^ m)
    (hw : w ^ 2 ^ m = 1) : w ∈ Subgroup.zpowers z := by
  have hp : IsPrimitiveRoot (z : ℂ) (2 ^ m) := by
    rw [← hz, ← orderOf_units]
    exact IsPrimitiveRoot.orderOf _
  have : NeZero (2 ^ m) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hw' : (w : ℂ) ^ 2 ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, hw, Units.val_one]
  obtain ⟨i, _, hi⟩ := hp.eq_pow_of_pow_eq_one hw'
  have : z ^ i = w := Units.ext (by rw [Units.val_pow_eq_pow_val, hi])
  exact this ▸ pow_mem (Subgroup.mem_zpowers z) i

theorem exists_orderOf_two_pow {z : ℂˣ} {k : ℕ} (h : z ^ 2 ^ k = 1) :
    ∃ m, orderOf z = 2 ^ m := by
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one h)
  exact ⟨m, hm⟩

theorem exists_primitive_two_pow (k : ℕ) : ∃ z : ℂˣ, orderOf z = 2 ^ k := by
  have h := Complex.isPrimitiveRoot_exp (2 ^ k) (pow_ne_zero _ two_ne_zero)
  have hu := h.isUnit (pow_ne_zero _ two_ne_zero)
  refine ⟨hu.unit, ?_⟩
  rw [← orderOf_units, hu.unit_spec]
  exact h.eq_orderOf.symm

theorem muTwo_finite (k : ℕ) : {z : ℂˣ | z ^ 2 ^ k = 1}.Finite := by
  obtain ⟨ζ, hζ⟩ := exists_primitive_two_pow k
  have : IsOfFinOrder ζ := orderOf_pos_iff.1 (hζ ▸ pow_pos two_pos k)
  have hfin : (Subgroup.zpowers ζ : Set ℂˣ).Finite := by
    have := this.finite_zpowers
    exact Set.toFinite _
  exact hfin.subset fun z hz => mem_zpowers_of_orderOf hζ hz

theorem muTwo_proper_classification (H : Subgroup ℂˣ) (hH : H ≤ muTwo) (hne : H ≠ muTwo) :
    ∃ k : ℕ, (H : Set ℂˣ) = {z | z ^ 2 ^ k = 1} := by
  obtain ⟨w, hwP, hwH⟩ := not_le_iff_exists_mem_notMem.1 (fun h => hne (le_antisymm hH h))
  obtain ⟨n, hn⟩ := hwP
  -- orders in `H` are bounded by `2 ^ n`
  have bound : ∀ h ∈ H, h ^ 2 ^ n = 1 := by
    intro h hh
    obtain ⟨i, hi⟩ := hH hh
    obtain ⟨m, hm⟩ := exists_orderOf_two_pow hi
    rcases le_total m n with hmn | hnm
    · apply orderOf_dvd_iff_pow_eq_one.1
      rw [hm]; exact pow_dvd_pow 2 hmn
    · exfalso
      apply hwH
      have : w ^ 2 ^ m = 1 := by
        apply orderOf_dvd_iff_pow_eq_one.1
        exact (orderOf_dvd_of_pow_eq_one hn).trans (pow_dvd_pow 2 hnm)
      exact Subgroup.zpowers_le.2 hh (mem_zpowers_of_orderOf hm this)
  have hfin : (H : Set ℂˣ).Finite := (muTwo_finite n).subset bound
  obtain ⟨z, hzH, hmax⟩ := Set.exists_max_image (H : Set ℂˣ) orderOf hfin ⟨1, H.one_mem⟩
  obtain ⟨k, hk⟩ := exists_orderOf_two_pow (bound z hzH)
  refine ⟨k, Set.Subset.antisymm (fun h hh => ?_) (fun h hh => ?_)⟩
  · obtain ⟨m, hm⟩ := exists_orderOf_two_pow (bound h hh)
    have hle := hmax h hh
    rw [hm, hk] at hle
    have hmk : m ≤ k := (Nat.pow_le_pow_iff_right one_lt_two).1 hle
    show h ^ 2 ^ k = 1
    apply orderOf_dvd_iff_pow_eq_one.1
    rw [hm]; exact pow_dvd_pow 2 hmk
  · exact Subgroup.zpowers_le.2 hzH (mem_zpowers_of_orderOf hk hh)

/-- `grp.foundations.false-infinite-group-infinite-proper-subgroup.witness` -/
theorem infinite_group_without_infinite_proper_subgroup :
    Infinite muTwo ∧
    (∀ H : Subgroup ℂˣ, H ≤ muTwo →
      (H ≠ muTwo ↔ ∃ k : ℕ, (H : Set ℂˣ) = {z | z ^ 2 ^ k = 1})) ∧
    (∀ k : ℕ, {z : ℂˣ | z ^ 2 ^ k = 1}.Finite) ∧
    (∀ z ∈ muTwo, (∃ m : ℕ, orderOf z = 2 ^ m) ∧ (Subgroup.zpowers z : Set ℂˣ).Finite) ∧
    ¬ (∀ (G : Type) [Group G], Infinite G → ∃ H : Subgroup G, H ≠ ⊤ ∧ Infinite H) := by
  have hinf : (muTwo : Set ℂˣ).Infinite := by
    choose f hf using exists_primitive_two_pow
    have hinj : Function.Injective f := fun a b h => by
      have : 2 ^ a = 2 ^ b := by rw [← hf a, ← hf b, h]
      exact Nat.pow_right_injective le_rfl this
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨k, by rw [← hf k]; exact pow_orderOf_eq_one _⟩
  have hI : Infinite muTwo := hinf.to_subtype
  have cls : ∀ H : Subgroup ℂˣ, H ≤ muTwo →
      (H ≠ muTwo ↔ ∃ k : ℕ, (H : Set ℂˣ) = {z | z ^ 2 ^ k = 1}) := by
    intro H hH
    refine ⟨muTwo_proper_classification H hH, ?_⟩
    rintro ⟨k, hk⟩ h
    subst h
    exact hinf (hk ▸ muTwo_finite k)
  refine ⟨hI, cls, muTwo_finite, ?_, ?_⟩
  · rintro z ⟨k, hk⟩
    refine ⟨exists_orderOf_two_pow hk, ?_⟩
    have : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.2 ⟨2 ^ k, pow_pos two_pos _, hk⟩
    have := this.finite_zpowers
    exact Set.toFinite _
  · intro claim
    obtain ⟨H, hne, hHinf⟩ := claim muTwo hI
    have hle : H.map muTwo.subtype ≤ muTwo := Subgroup.map_subtype_le H
    have hne' : H.map muTwo.subtype ≠ muTwo := by
      intro h
      apply hne
      rw [eq_top_iff]
      intro x _
      have hx : (x : ℂˣ) ∈ H.map muTwo.subtype := by rw [h]; exact x.2
      obtain ⟨y, hy, hxy⟩ := hx
      exact (Subtype.ext hxy : y = x) ▸ hy
    obtain ⟨k, hk⟩ := (cls _ hle).1 hne'
    have h1 : (H.map muTwo.subtype : Set ℂˣ).Finite := hk ▸ muTwo_finite k
    rw [Subgroup.coe_map] at h1
    have h2 : (H : Set muTwo).Finite :=
      h1.of_finite_image (Subgroup.subtype_injective _).injOn
    exact (Set.infinite_coe_iff.1 hHinf) h2

/-! ## An element of infinite order need not generate -/

/-- `grp.foundations.false-infinite-order-element-generates.witness` -/
theorem infinite_order_element_need_not_generate :
    (∀ x : ℚ, x ≠ 0 → addOrderOf x = 0) ∧ ¬ IsAddCyclic ℚ ∧
    AddSubgroup.zmultiples (1 : ℤ) = ⊤ ∧ addOrderOf (2 : ℤ) = 0 ∧
    AddSubgroup.zmultiples (2 : ℤ) ≠ ⊤ ∧
    Nonempty (ℤ ≃ AddSubgroup.zmultiples (2 : ℤ)) ∧
    ¬ (∀ (G : Type) [Group G], Infinite G → (∃ g : G, orderOf g = 0) → IsCyclic G) := by
  have hQ : ∀ x : ℚ, x ≠ 0 → addOrderOf x = 0 := by
    intro x hx
    rw [addOrderOf_eq_zero_iff']
    intro n hn h
    rw [nsmul_eq_mul, mul_eq_zero] at h
    rcases h with h | h
    · exact (Nat.cast_ne_zero.2 hn.ne') h
    · exact hx h
  have hnc : ¬ IsAddCyclic ℚ := by
    rintro ⟨g, hg⟩
    obtain ⟨n, hn⟩ := hg (g / 2)
    have hn' : (n : ℚ) * g = g / 2 := by rw [← zsmul_eq_mul]; exact hn
    by_cases h0 : g = 0
    · obtain ⟨m, hm⟩ := hg 1
      have hm' : (m : ℚ) * g = 1 := by rw [← zsmul_eq_mul]; exact hm
      rw [h0, mul_zero] at hm'
      exact zero_ne_one hm'
    · have h2 : (2 * (n : ℚ) - 1) * g = 0 := by linear_combination 2 * hn'
      rcases mul_eq_zero.1 h2 with h | h
      · have : (2 * n : ℤ) = 1 := by
          have : (2 * (n : ℚ)) = 1 := by linear_combination h
          exact_mod_cast this
        omega
      · exact h0 h
  refine ⟨hQ, hnc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨x, by simp⟩
  · rw [addOrderOf_eq_zero_iff']
    intro n hn h
    rw [nsmul_eq_mul] at h
    omega
  · intro h
    have : (1 : ℤ) ∈ AddSubgroup.zmultiples (2 : ℤ) := h ▸ AddSubgroup.mem_top _
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 this
    rw [zsmul_eq_mul, Int.cast_id] at hn
    omega
  · refine ⟨Equiv.ofBijective (fun n => ⟨n * 2, AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp⟩⟩)
      ⟨fun a b h => ?_, fun ⟨x, hx⟩ => ?_⟩⟩
    · have := congrArg Subtype.val h
      simp only at this
      omega
    · obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      exact ⟨n, Subtype.ext (by simpa using hn)⟩
  · intro claim
    have h := claim (Multiplicative ℚ) inferInstance
      ⟨Multiplicative.ofAdd (1 : ℚ), by
        rw [orderOf_ofAdd_eq_addOrderOf]; exact hQ 1 one_ne_zero⟩
    exact hnc (isCyclic_multiplicative_iff.1 h)

/-! ## The inverse of a product -/

/-- `grp.foundations.false-inverse-of-product-keeps-the-order.witness` -/
theorem inverse_of_product_reverses_order :
    (let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
     let c : Equiv.Perm (Fin 3) := finRotate 3
     a * b = c ∧ (a * b)⁻¹ = c * c ∧ c * c ≠ c ∧ a⁻¹ * b⁻¹ = a * b ∧
       (a * b)⁻¹ ≠ a⁻¹ * b⁻¹) ∧
    (∀ (G : Type*) [Group G] (a b : G), (a * b)⁻¹ = b⁻¹ * a⁻¹) ∧
    (∀ (G : Type*) [Group G] (a b : G), (a * b)⁻¹ = a⁻¹ * b⁻¹ ↔ a * b = b * a) ∧
    ¬ (∀ (G : Type) [Group G] (a b : G), (a * b)⁻¹ = a⁻¹ * b⁻¹) := by
  refine ⟨by decide, fun G _ a b => mul_inv_rev a b, fun G _ a b => ?_, ?_⟩
  · rw [← mul_inv_rev b a, inv_inj]
  · intro claim
    have := claim (Equiv.Perm (Fin 3)) (Equiv.swap 0 1) (Equiv.swap 1 2)
    revert this
    decide

/-! ## Two inverses without associativity -/

/-- The table on `e = 0`, `u = 1`, `v = 2`. -/
def twoInv (x y : Fin 3) : Fin 3 := if x = 0 then y else if y = 0 then x else 0

/-- `grp.foundations.false-inverses-agree-without-associativity.witness` -/
theorem two_inverses_without_associativity :
    (∀ x, twoInv 0 x = x ∧ twoInv x 0 = x) ∧
    twoInv 1 1 = 0 ∧ twoInv 1 2 = 0 ∧ twoInv 2 1 = 0 ∧ (1 : Fin 3) ≠ 2 ∧
    twoInv 2 (twoInv 1 1) = 2 ∧ twoInv (twoInv 2 1) 1 = 1 ∧
    ¬ (∀ (M : Type) (op : M → M → M) (e : M), (∀ x, op e x = x ∧ op x e = x) →
        ∀ x y z, op x y = e → op y x = e → op x z = e → op z x = e → y = z) := by
  have hid : ∀ x, twoInv 0 x = x ∧ twoInv x 0 = x := by decide
  refine ⟨hid, by decide, by decide, by decide, by decide, by decide, by decide, fun claim => ?_⟩
  have := claim (Fin 3) twoInv 0 hid 1 1 2 (by decide) (by decide) (by decide) (by decide)
  exact absurd this (by decide)

/-! ## Involutions need not commute -/

/-- `grp.foundations.false-involutions-commute.witness` -/
theorem involutions_need_not_commute :
    (let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     let u : Equiv.Perm (Fin 3) := Equiv.swap 0 2
     let c : Equiv.Perm (Fin 3) := finRotate 3
     orderOf t = 2 ∧ orderOf u = 2 ∧ t * u = c * c ∧ u * t = c ∧ t * u ≠ u * t ∧
       orderOf (t * u) = 3 ∧ (t * u)⁻¹ = c ∧ (t * u)⁻¹ ≠ t * u ∧ (t * u)⁻¹ = u⁻¹ * t⁻¹ ∧
       u⁻¹ * t⁻¹ = u * t) ∧
    ¬ (∀ (G : Type) [Group G] (t u : G), orderOf t = 2 → orderOf u = 2 → t * u = u * t) := by
  have h2 : ∀ x : Equiv.Perm (Fin 3), x ^ 2 = 1 → x ≠ 1 → orderOf x = 2 :=
    fun x h h' => orderOf_eq_prime h h'
  have ht := h2 (Equiv.swap 0 1) (by decide) (by decide)
  have hu := h2 (Equiv.swap 0 2) (by decide) (by decide)
  have h3 : orderOf (Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  refine ⟨⟨ht, hu, by decide, by decide, by decide, h3, by decide, by decide, by decide,
    by decide⟩, fun claim => ?_⟩
  exact absurd (claim (Equiv.Perm (Fin 3)) _ _ ht hu) (by decide)

/-! ## Irredundant generating sets -/

/-- `S` generates, and no proper subset of `S` does. -/
def Irred {A : Type*} [AddGroup A] (S : Set A) : Prop :=
  AddSubgroup.closure S = ⊤ ∧ ∀ T, T ⊂ S → AddSubgroup.closure T ≠ ⊤

theorem irred_of_erase {A : Type*} [AddGroup A] (S : Set A)
    (h : AddSubgroup.closure S = ⊤) (h' : ∀ x ∈ S, AddSubgroup.closure (S \ {x}) ≠ ⊤) :
    Irred S := by
  refine ⟨h, fun T hT hTt => ?_⟩
  obtain ⟨x, hxS, hxT⟩ := Set.exists_of_ssubset hT
  apply h' x hxS
  rw [eq_top_iff, ← hTt]
  exact AddSubgroup.closure_mono fun y hy => ⟨hT.1 hy, fun e => hxT (e ▸ hy)⟩

/-- In a finite group, generation can be tested on finite sets closed under addition. -/
def Gen {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A] (S : Finset A) : Prop :=
  ∀ T : Finset A, (0 ∈ T ∧ S ⊆ T ∧ ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T) → T = Finset.univ

instance {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A] (S : Finset A) :
    Decidable (Gen S) := by unfold Gen; infer_instance

theorem gen_iff {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A] (S : Finset A) :
    AddSubgroup.closure (S : Set A) = ⊤ ↔ Gen S := by
  classical
  constructor
  · rintro h T ⟨h0, hS, hadd⟩
    let M : AddSubmonoid A :=
      { carrier := T, zero_mem' := h0, add_mem' := fun ha hb => hadd _ ha _ hb }
    have hle : AddSubmonoid.closure (S : Set A) ≤ M := AddSubmonoid.closure_le.2 hS
    rw [← AddSubgroup.closure_toAddSubmonoid_of_finite, h] at hle
    exact Finset.eq_univ_iff_forall.2 fun x => hle (show x ∈ (⊤ : AddSubgroup A) from trivial)
  · intro h
    let K := AddSubgroup.closure (S : Set A)
    have := h (Finset.univ.filter (· ∈ K)) ⟨by simp, fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact AddSubgroup.subset_closure hx, fun a ha b hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
        exact add_mem ha hb⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Finset.univ.filter (· ∈ K) := by rw [this]; exact Finset.mem_univ x
    exact (Finset.mem_filter.1 hx).2

theorem sameSize {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A]
    (h : ∀ S T : Finset A, (Gen S ∧ ∀ U ∈ S.powerset, Gen U → U = S) →
      (Gen T ∧ ∀ U ∈ T.powerset, Gen U → U = T) → S.card = T.card)
    (S T : Set A) (hS : Irred S) (hT : Irred T) : S.ncard = T.ncard := by
  classical
  have key : ∀ S : Set A, Irred S → ∃ F : Finset A, (F : Set A) = S ∧
      (Gen F ∧ ∀ U ∈ F.powerset, Gen U → U = F) := by
    intro S hS
    refine ⟨S.toFinite.toFinset, by simp, ?_, fun U hU hg => ?_⟩
    · rw [← gen_iff]; simpa using hS.1
    · by_contra hne
      have hss : (U : Set A) ⊂ S := by
        have := Finset.coe_ssubset.2 ((Finset.mem_powerset.1 hU).ssubset_of_ne hne)
        simpa using this
      exact hS.2 _ hss ((gen_iff U).2 hg)
  obtain ⟨F, rfl, hF⟩ := key S hS
  obtain ⟨F', rfl, hF'⟩ := key T hT
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact h F F' hF hF'

theorem closure_eq_top_of_one_int (S : Set ℤ) (h : (1 : ℤ) ∈ AddSubgroup.closure S) :
    AddSubgroup.closure S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have := AddSubgroup.zsmul_mem _ h x
  simpa using this

theorem closure_ne_top_of_dvd (S : Set ℤ) (d : ℤ) (hd : ¬ d ∣ 1) (h : ∀ x ∈ S, d ∣ x) :
    AddSubgroup.closure S ≠ ⊤ := by
  intro ht
  have hle : AddSubgroup.closure S ≤ AddSubgroup.zmultiples d :=
    (AddSubgroup.closure_le _).2 fun x hx => Int.mem_zmultiples_iff.2 (h x hx)
  rw [ht] at hle
  exact hd (Int.mem_zmultiples_iff.1 (hle (AddSubgroup.mem_top 1)))

/-- `grp.foundations.false-irredundant-sets-same-size.witness` -/
theorem irredundant_generating_sets_of_different_sizes :
    (Irred ({1} : Set (ZMod 6)) ∧ Irred ({2, 3} : Set (ZMod 6)) ∧
      ({1} : Set (ZMod 6)).ncard = 1 ∧ ({2, 3} : Set (ZMod 6)).ncard = 2) ∧
    ((3 : ZMod 6) - 2 = 1 ∧
      (AddSubgroup.zmultiples (2 : ZMod 6) : Set (ZMod 6)) = {0, 2, 4} ∧
      (AddSubgroup.zmultiples (3 : ZMod 6) : Set (ZMod 6)) = {0, 3} ∧
      (1 : ZMod 6) ∉ AddSubgroup.zmultiples (2 : ZMod 6) ∧
      (1 : ZMod 6) ∉ AddSubgroup.zmultiples (3 : ZMod 6) ∧
      3 • (2 : ZMod 6) = 0 ∧ 2 • (3 : ZMod 6) = 0) ∧
    (Irred ({1} : Set ℤ) ∧ Irred ({6, 10, 15} : Set ℤ) ∧
      ({1} : Set ℤ).ncard = 1 ∧ ({6, 10, 15} : Set ℤ).ncard = 3) ∧
    (∀ n ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ∀ S T : Set (ZMod n), Irred S → Irred T →
      S.ncard = T.ncard) ∧
    (∀ S T : Set (ZMod 2 × ZMod 2), Irred S → Irred T → S.ncard = T.ncard) ∧
    ¬ (∀ (A : Type) [AddGroup A] (S T : Set A), Irred S → Irred T → S.ncard = T.ncard) := by
  have mem2 : (AddSubgroup.zmultiples (2 : ZMod 6) : Set (ZMod 6)) = {0, 2, 4} := by
    ext x
    rw [SetLike.mem_coe, ← mem_multiples_iff_mem_zmultiples, mem_multiples_iff_mem_range_addOrderOf]
    rw [show addOrderOf (2 : ZMod 6) = 3 from addOrderOf_eq_prime (by decide) (by decide)]
    revert x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have mem3 : (AddSubgroup.zmultiples (3 : ZMod 6) : Set (ZMod 6)) = {0, 3} := by
    ext x
    rw [SetLike.mem_coe, ← mem_multiples_iff_mem_zmultiples, mem_multiples_iff_mem_range_addOrderOf]
    rw [show addOrderOf (3 : ZMod 6) = 2 from addOrderOf_eq_prime (by decide) (by decide)]
    revert x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have n2 : (1 : ZMod 6) ∉ AddSubgroup.zmultiples (2 : ZMod 6) := by
    rw [← SetLike.mem_coe, mem2]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have n3 : (1 : ZMod 6) ∉ AddSubgroup.zmultiples (3 : ZMod 6) := by
    rw [← SetLike.mem_coe, mem3]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have bot6 : AddSubgroup.closure (∅ : Set (ZMod 6)) ≠ ⊤ := by
    rw [AddSubgroup.closure_empty]
    intro h
    have : (1 : ZMod 6) ∈ (⊥ : AddSubgroup (ZMod 6)) := h ▸ AddSubgroup.mem_top _
    exact absurd (AddSubgroup.mem_bot.1 this) (by decide)
  have i1 : Irred ({1} : Set (ZMod 6)) := by
    refine irred_of_erase _ ?_ ?_
    · have h := (gen_iff ({1} : Finset (ZMod 6))).2 (by decide)
      simpa using h
    · rintro x rfl
      rw [Set.sdiff_self]; exact bot6
  have i23 : Irred ({2, 3} : Set (ZMod 6)) := by
    refine irred_of_erase _ ?_ ?_
    · have h := (gen_iff ({2, 3} : Finset (ZMod 6))).2 (by decide)
      simpa using h
    · intro x hx h
      rcases hx with rfl | hx
      · have hs : ({2, 3} : Set (ZMod 6)) \ {2} ⊆ {3} := by
          rintro y ⟨rfl | hy, hy'⟩
          · exact absurd rfl hy'
          · exact hy
        have := AddSubgroup.closure_mono hs
        rw [h, ← AddSubgroup.zmultiples_eq_closure] at this
        exact n3 (this (AddSubgroup.mem_top 1))
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        have hs : ({2, 3} : Set (ZMod 6)) \ {3} ⊆ {2} := by
          rintro y ⟨rfl | hy, hy'⟩
          · rfl
          · exact absurd hy hy'
        have := AddSubgroup.closure_mono hs
        rw [h, ← AddSubgroup.zmultiples_eq_closure] at this
        exact n2 (this (AddSubgroup.mem_top 1))
  have c1 : ({1} : Set (ZMod 6)).ncard = 1 := Set.ncard_singleton _
  have c23 : ({2, 3} : Set (ZMod 6)).ncard = 2 := Set.ncard_pair (by decide)
  have z1 : Irred ({1} : Set ℤ) := by
    refine irred_of_erase _ (closure_eq_top_of_one_int _ (AddSubgroup.subset_closure rfl)) ?_
    rintro x rfl
    rw [Set.sdiff_self]
    exact closure_ne_top_of_dvd _ 0 (by norm_num) (by simp)
  have z3 : Irred ({6, 10, 15} : Set ℤ) := by
    refine irred_of_erase _ (closure_eq_top_of_one_int _ ?_) ?_
    · have h6 : (6 : ℤ) ∈ AddSubgroup.closure ({6, 10, 15} : Set ℤ) :=
        AddSubgroup.subset_closure (by simp)
      have h10 : (10 : ℤ) ∈ AddSubgroup.closure ({6, 10, 15} : Set ℤ) :=
        AddSubgroup.subset_closure (by simp)
      have h15 : (15 : ℤ) ∈ AddSubgroup.closure ({6, 10, 15} : Set ℤ) :=
        AddSubgroup.subset_closure (by simp)
      have := add_mem h15 (add_mem (AddSubgroup.zsmul_mem _ h6 1)
        (AddSubgroup.zsmul_mem _ h10 (-2)))
      simpa using this
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · refine closure_ne_top_of_dvd _ 5 (by norm_num) ?_
        rintro y ⟨rfl | rfl | rfl, hy⟩
        · exact absurd rfl hy
        · norm_num
        · norm_num
      · refine closure_ne_top_of_dvd _ 3 (by norm_num) ?_
        rintro y ⟨rfl | rfl | rfl, hy⟩
        · norm_num
        · exact absurd rfl hy
        · norm_num
      · refine closure_ne_top_of_dvd _ 2 (by norm_num) ?_
        rintro y ⟨rfl | rfl | rfl, hy⟩
        · norm_num
        · norm_num
        · exact absurd rfl hy
  refine ⟨⟨i1, i23, c1, c23⟩, ⟨by decide, mem2, mem3, n2, n3, by decide, by decide⟩,
    ⟨z1, z3, Set.ncard_singleton _, ?_⟩, ?_, ?_, ?_⟩
  · rw [Set.ncard_insert_of_notMem (by norm_num), Set.ncard_pair (by norm_num)]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact sameSize (A := ZMod 1) (by decide)
    · exact sameSize (A := ZMod 2) (by decide)
    · exact sameSize (A := ZMod 3) (by decide)
    · exact sameSize (A := ZMod 4) (by decide)
    · exact sameSize (A := ZMod 5) (by decide)
  · exact sameSize (A := ZMod 2 × ZMod 2) (by decide)
  · intro claim
    have := claim (ZMod 6) _ _ i1 i23
    rw [c1, c23] at this
    omega

/-! ## The join of two subgroups -/

theorem join_eq_mul_of_commute_sets {G : Type*} [Group G] (H K : Subgroup G)
    (h : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) := by
  let M : Subgroup G :=
    { carrier := (H : Set G) * (K : Set G)
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
        have : b * c ∈ (H : Set G) * (K : Set G) := h ▸ Set.mul_mem_mul hb hc
        obtain ⟨x, hx, y, hy, hxy⟩ := this
        refine ⟨a * x, H.mul_mem ha hx, y * d, K.mul_mem hy hd, ?_⟩
        calc a * x * (y * d) = a * (x * y) * d := by group
          _ = a * (b * c) * d := by rw [show x * y = b * c from hxy]
          _ = a * b * (c * d) := by group
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [h]
        exact ⟨b⁻¹, K.inv_mem hb, a⁻¹, H.inv_mem ha, (mul_inv_rev a b).symm⟩ }
  apply Set.Subset.antisymm
  · have : H ⊔ K ≤ M := sup_le (fun x hx => ⟨x, hx, 1, K.one_mem, mul_one x⟩)
      (fun x hx => ⟨1, H.one_mem, x, hx, one_mul x⟩)
    exact this
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)

theorem mem_zpowers_inv2 {G : Type*} [Group G] (a x : G) (ha : a * a = 1) :
    x ∈ Subgroup.zpowers a ↔ x = 1 ∨ x = a := by
  constructor
  · rintro ⟨n, rfl⟩
    have h2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two, ha]
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
    · left; show a ^ (2 * k) = 1
      rw [zpow_mul, h2, one_zpow]
    · right; show a ^ (2 * k + 1) = a
      rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

/-- `grp.foundations.false-join-is-product-set.witness` -/
theorem join_need_not_be_product_set :
    (let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     let b : Equiv.Perm (Fin 3) := Equiv.swap 0 2
     let H := Subgroup.zpowers a
     let K := Subgroup.zpowers b
     let c : Equiv.Perm (Fin 3) := finRotate 3
     (H : Set (Equiv.Perm (Fin 3))) = {1, a} ∧ (K : Set (Equiv.Perm (Fin 3))) = {1, b} ∧
     (H : Set (Equiv.Perm (Fin 3))) * (K : Set _) = {1, a, b, a * b} ∧ a * b = c * c ∧
     ((H : Set (Equiv.Perm (Fin 3))) * (K : Set _)).ncard = 4 ∧
     b * a = c ∧ b * a ∈ H ⊔ K ∧ b * a ∉ (H : Set (Equiv.Perm (Fin 3))) * (K : Set _) ∧
     H ⊔ K = ⊤) ∧
    (let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
     let P : Set (Equiv.Perm (Fin 3)) := {x | ∃ i j : ℤ, x = a ^ i * b ^ j ∨ x = b ^ j * a ^ i}
     a * b ≠ b * a ∧ (∀ i : ℤ, a ^ i = 1 ∨ a ^ i = a) ∧ (∀ j : ℤ, b ^ j = 1 ∨ b ^ j = b) ∧
     P = {1, a, b, a * b, b * a} ∧ P.ncard = 5 ∧ a * b * a = Equiv.swap 0 2 ∧
     a * b * a ∉ P ∧ Subgroup.closure {a, b} = ⊤) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) →
      ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G)) ∧
    ¬ (∀ (G : Type) [Group G] (H K : Subgroup G),
      ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G)) := by
  have zp : ∀ a : Equiv.Perm (Fin 3), a * a = 1 →
      (Subgroup.zpowers a : Set (Equiv.Perm (Fin 3))) = {1, a} := by
    intro a ha
    ext x
    exact mem_zpowers_inv2 a x ha
  have hA := zp (Equiv.swap 0 1) (by decide)
  have hB := zp (Equiv.swap 0 2) (by decide)
  have hprod : (Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) *
      (Subgroup.zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 0 2} := by
    rw [hA, hB]
    ext x
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, one_mul, mul_one]
    constructor
    · rintro ((h | h) | (h | h)) <;> subst h <;> simp
    · rintro (h | h | h | h) <;> subst h <;> simp
  have hba : (Equiv.swap 0 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ∈
      Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ⊔
      Subgroup.zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) :=
    mul_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
      (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
  have hnot : (Equiv.swap 0 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ∉
      (Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) *
      (Subgroup.zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) := by
    rw [hprod]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have htop : Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ⊔
      Subgroup.zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have ha : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ∈
        Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ⊔
        Subgroup.zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) :=
      Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
    have hb : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) ∈
        Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ⊔
        Subgroup.zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) :=
      Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    have : ∀ x : Equiv.Perm (Fin 3), x = 1 ∨ x = Equiv.swap 0 1 ∨ x = Equiv.swap 0 2 ∨
        x = Equiv.swap 0 1 * Equiv.swap 0 2 ∨ x = Equiv.swap 0 2 * Equiv.swap 0 1 ∨
        x = Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 1 := by decide
    rcases this x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact ha
    · exact hb
    · exact mul_mem ha hb
    · exact mul_mem hb ha
    · exact mul_mem (mul_mem ha hb) ha
  refine ⟨⟨hA, hB, hprod, by decide, ?_, by decide, hba, hnot, htop⟩, ?_,
    fun G _ H K h => join_eq_mul_of_commute_sets H K h, fun claim => ?_⟩
  · rw [hprod, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · decide
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  · intro a b P
    have pa : ∀ i : ℤ, a ^ i = 1 ∨ a ^ i = a := fun i =>
      (mem_zpowers_inv2 a (a ^ i) (by decide)).1 ⟨i, rfl⟩
    have pb : ∀ j : ℤ, b ^ j = 1 ∨ b ^ j = b := fun j =>
      (mem_zpowers_inv2 b (b ^ j) (by decide)).1 ⟨j, rfl⟩
    have hP : P = {1, a, b, a * b, b * a} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, j, h | h⟩ <;> rcases pa i with hi | hi <;> rcases pb j with hj | hj <;>
          rw [hi, hj] at h <;> simp [h]
      · rintro (h | h | h | h | h)
        · exact ⟨0, 0, Or.inl (by simp [h])⟩
        · exact ⟨1, 0, Or.inl (by simp [h])⟩
        · exact ⟨0, 1, Or.inl (by simp [h])⟩
        · exact ⟨1, 1, Or.inl (by simp [h])⟩
        · exact ⟨1, 1, Or.inr (by simp [h])⟩
    refine ⟨by decide, pa, pb, hP, ?_, by decide, ?_, ?_⟩
    · rw [hP, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
        Set.ncard_insert_of_notMem, Set.ncard_pair]
      · decide
      all_goals (simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
    · rw [hP]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    · rw [eq_top_iff]
      intro x _
      have ha : a ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (by simp)
      have hb : b ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (by simp)
      have : ∀ x : Equiv.Perm (Fin 3), x = 1 ∨ x = a ∨ x = b ∨ x = a * b ∨ x = b * a ∨
          x = a * b * a := by decide
      rcases this x with rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact ha
      · exact hb
      · exact mul_mem ha hb
      · exact mul_mem hb ha
      · exact mul_mem (mul_mem ha hb) ha
  · have h := claim (Equiv.Perm (Fin 3)) (Subgroup.zpowers (Equiv.swap 0 1))
      (Subgroup.zpowers (Equiv.swap 0 2))
    exact hnot (h ▸ hba)

/-! ## `g ^ k = 1` does not give the order -/

/-- `grp.foundations.false-kth-power-trivial-means-order-k.witness` -/
theorem trivial_power_does_not_give_order :
    (12 • (6 : ZMod 12) = 0 ∧ addOrderOf (6 : ZMod 12) = 2) ∧
    (∀ (G : Type*) [Group G], (∀ k : ℕ, (1 : G) ^ k = 1) ∧ orderOf (1 : G) = 1) ∧
    (∀ (G : Type*) [Group G] (g : G) (k : ℕ), 1 ≤ k → g ^ k = 1 →
      IsOfFinOrder g ∧ orderOf g ∣ k) ∧
    (∀ (G : Type*) [Group G] (g : G) (k : ℕ), 1 ≤ k → g ^ k = 1 →
      (∀ p : ℕ, p.Prime → p ∣ k → g ^ (k / p) ≠ 1) → orderOf g = k) ∧
    (∀ (G : Type*) [Group G] (g : G) (k : ℕ), 1 ≤ k → orderOf g = k →
      ∀ p : ℕ, p.Prime → p ∣ k → g ^ (k / p) ≠ 1) ∧
    (∀ k d : ℕ, d ∣ k → d ≠ k → ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ d ∣ k / p) ∧
    ¬ (∀ (G : Type) [Group G] (g : G) (k : ℕ), 1 ≤ k → g ^ k = 1 → orderOf g = k) := by
  have h6 : addOrderOf (6 : ZMod 12) = 2 := addOrderOf_eq_prime (by decide) (by decide)
  refine ⟨⟨by decide, h6⟩, fun G _ => ⟨one_pow, orderOf_one⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ g k hk h
    exact ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, h⟩, orderOf_dvd_of_pow_eq_one h⟩
  · intro G _ g k hk h hp
    exact orderOf_eq_of_pow_and_pow_div_prime h hp
  · intro G _ g k hk h p hp hpk
    subst h
    exact pow_ne_one_of_lt_orderOf (Nat.div_pos (Nat.le_of_dvd hk hpk) hp.pos).ne'
      (Nat.div_lt_self hk hp.one_lt)
  · intro k d hd hne
    obtain ⟨m, rfl⟩ := hd
    have hm : m ≠ 1 := fun h => hne (by rw [h, mul_one])
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm
    refine ⟨p, hp, hpm.mul_left d, ?_⟩
    rw [Nat.mul_div_assoc d hpm]
    exact dvd_mul_right _ _
  · intro claim
    have h := claim (Multiplicative (ZMod 12)) (Multiplicative.ofAdd 6) 12 (by norm_num) (by decide)
    rw [orderOf_ofAdd_eq_addOrderOf, h6] at h
    omega

/-! ## Order-isomorphic subgroup lattices -/

/-- The order of the lattice with a bottom, four incomparable middle elements and a top. -/
def Diamond (i j : Fin 6) : Prop := i = 0 ∨ j = 5 ∨ i = j

theorem diamond_lattice {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (F : Fin 6 → Finset G)
    (hF : ∀ i, (1 : G) ∈ F i ∧ (∀ a ∈ F i, ∀ b ∈ F i, a * b ∈ F i) ∧ ∀ a ∈ F i, a⁻¹ ∈ F i)
    (hle : ∀ i j, F i ⊆ F j ↔ (i = 0 ∨ j = 5 ∨ i = j))
    (hall : ∀ T : Finset G, ((1 : G) ∈ T ∧ ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) → ∃ i, T = F i) :
    ∃ e : Fin 6 → Subgroup G, Function.Bijective e ∧ (∀ i, (e i : Set G) = F i) ∧
      ∀ i j, e i ≤ e j ↔ Diamond i j := by
  classical
  let e : Fin 6 → Subgroup G := fun i =>
    { carrier := F i
      one_mem' := (hF i).1
      mul_mem' := fun ha hb => (hF i).2.1 _ ha _ hb
      inv_mem' := fun ha => (hF i).2.2 _ ha }
  have hcoe : ∀ i, (e i : Set G) = F i := fun i => rfl
  have le : ∀ i j, e i ≤ e j ↔ Diamond i j := by
    intro i j
    rw [← SetLike.coe_subset_coe, hcoe, hcoe, Finset.coe_subset]
    exact hle i j
  have anti : ∀ i j : Fin 6, (i = 0 ∨ j = 5 ∨ i = j) → (j = 0 ∨ i = 5 ∨ j = i) → i = j := by
    decide
  refine ⟨e, ⟨fun i j h => ?_, fun H => ?_⟩, hcoe, le⟩
  · exact anti i j ((le i j).1 h.le) ((le j i).1 h.ge)
  · obtain ⟨i, hi⟩ := hall (Finset.univ.filter (· ∈ H)) ⟨by simp, fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
      exact mul_mem ha hb⟩
    refine ⟨i, SetLike.coe_injective ?_⟩
    rw [hcoe, ← hi]
    ext x
    simp

theorem iso_of_diamonds {α β : Type*} [Preorder α] [Preorder β] (e : Fin 6 → α) (f : Fin 6 → β)
    (he : Function.Bijective e) (hf : Function.Bijective f)
    (hle : ∀ i j, e i ≤ e j ↔ Diamond i j) (hlf : ∀ i j, f i ≤ f j ↔ Diamond i j) :
    Nonempty (α ≃o β) := by
  refine ⟨{ (Equiv.ofBijective e he).symm.trans (Equiv.ofBijective f hf) with
    map_rel_iff' := ?_ }⟩
  intro a b
  obtain ⟨i, rfl⟩ := he.2 a
  obtain ⟨j, rfl⟩ := he.2 b
  have h : ∀ k, (Equiv.ofBijective e he).symm (e k) = k :=
    fun k => (Equiv.ofBijective e he).symm_apply_apply k
  simp only [Equiv.trans_apply, h, Equiv.ofBijective_apply]
  rw [hlf, hle]

/-- The six subgroups of `S₃`. -/
def S3sub : Fin 6 → Finset (Equiv.Perm (Fin 3)) :=
  ![{1}, {1, Equiv.swap 0 1}, {1, Equiv.swap 0 2}, {1, Equiv.swap 1 2},
    {1, finRotate 3, finRotate 3 * finRotate 3}, Finset.univ]

/-- `C₃ × C₃`, written multiplicatively. -/
abbrev C33 := Multiplicative (ZMod 3 × ZMod 3)

/-- The six subgroups of `C₃ × C₃`. -/
def C33sub : Fin 6 → Finset C33 :=
  ![{1},
    {1, Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (2, 0)},
    {1, Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (0, 2)},
    {1, Multiplicative.ofAdd (1, 1), Multiplicative.ofAdd (2, 2)},
    {1, Multiplicative.ofAdd (1, 2), Multiplicative.ofAdd (2, 1)},
    Finset.univ]

set_option maxRecDepth 20000 in
theorem S3_all : ∀ T : Finset (Equiv.Perm (Fin 3)),
    ((1 : Equiv.Perm (Fin 3)) ∈ T ∧ ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) → ∃ i, T = S3sub i := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem C33_all : ∀ T : Finset C33,
    ((1 : C33) ∈ T ∧ ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) → ∃ i, T = C33sub i := by
  decide +kernel

/-- `grp.foundations.false-lattice-determines-group.witness` -/
theorem lattice_does_not_determine_group :
    (let A := Multiplicative (ZMod 2)
     let B := Multiplicative (ZMod 3)
     (∀ H : Subgroup A, H = ⊥ ∨ H = ⊤) ∧ (⊥ : Subgroup A) ≠ ⊤ ∧
     (∀ H : Subgroup B, H = ⊥ ∨ H = ⊤) ∧ (⊥ : Subgroup B) ≠ ⊤ ∧
     Nonempty (Subgroup A ≃o Subgroup B) ∧ Nat.card A ≠ Nat.card B) ∧
    (∃ e : Fin 6 → Subgroup (Equiv.Perm (Fin 3)), ∃ f : Fin 6 → Subgroup C33,
      Function.Bijective e ∧ Function.Bijective f ∧
      (∀ i j, e i ≤ e j ↔ Diamond i j) ∧ (∀ i j, f i ≤ f j ↔ Diamond i j) ∧
      (∀ i, Nat.card (e i) = (![1, 2, 2, 2, 3, 6] : Fin 6 → ℕ) i) ∧
      (∀ i, Nat.card (f i) = (![1, 3, 3, 3, 3, 9] : Fin 6 → ℕ) i)) ∧
    (∀ v : C33, v ≠ 1 → orderOf v = 3) ∧
    Nonempty (Subgroup (Equiv.Perm (Fin 3)) ≃o Subgroup C33) ∧
    Nat.card (Equiv.Perm (Fin 3)) = 6 ∧ Nat.card C33 = 9 ∧
    ¬ (∀ (G H : Type) [Group G] [Group H], Nonempty (Subgroup G ≃o Subgroup H) →
      Nonempty (G ≃* H)) := by
  have simple : ∀ p : ℕ, p.Prime → ∀ H : Subgroup (Multiplicative (ZMod p)), H = ⊥ ∨ H = ⊤ := by
    intro p hp H
    have : Fact p.Prime := ⟨hp⟩
    have : Fact (Nat.card (Multiplicative (ZMod p))).Prime := ⟨by simpa using hp⟩
    exact Subgroup.eq_bot_or_eq_top_of_prime_card H
  have ne : ∀ p : ℕ, p.Prime → (⊥ : Subgroup (Multiplicative (ZMod p))) ≠ ⊤ := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    exact bot_ne_top
  have small : Nonempty (Subgroup (Multiplicative (ZMod 2)) ≃o
      Subgroup (Multiplicative (ZMod 3))) := by
    classical
    have s2 : IsSimpleOrder (Subgroup (Multiplicative (ZMod 2))) :=
      { exists_pair_ne := ⟨⊥, ⊤, ne 2 Nat.prime_two⟩
        eq_bot_or_eq_top := simple 2 Nat.prime_two }
    have s3 : IsSimpleOrder (Subgroup (Multiplicative (ZMod 3))) :=
      { exists_pair_ne := ⟨⊥, ⊤, ne 3 Nat.prime_three⟩
        eq_bot_or_eq_top := simple 3 Nat.prime_three }
    exact ⟨IsSimpleOrder.orderIsoBool.trans IsSimpleOrder.orderIsoBool.symm⟩
  obtain ⟨e, he, hec, hel⟩ := diamond_lattice S3sub (by decide) (by decide) S3_all
  obtain ⟨f, hf, hfc, hfl⟩ := diamond_lattice C33sub (by decide) (by decide) C33_all
  have iso := iso_of_diamonds e f he hf hel hfl
  have c6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have c9 : Nat.card C33 = 9 := by
    rw [Nat.card_eq_fintype_card]; decide
  have card : ∀ {G : Type} [Group G] (H : Subgroup G) (F : Finset G), (H : Set G) = F →
      Nat.card H = F.card := by
    intro G _ H F h
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, h, Set.ncard_coe_finset]
  refine ⟨⟨simple 2 Nat.prime_two, ne 2 Nat.prime_two, simple 3 Nat.prime_three,
    ne 3 Nat.prime_three, small, by simp⟩,
    ⟨e, f, he, hf, hel, hfl, ?_, ?_⟩, ?_, iso, c6, c9, ?_⟩
  · intro i
    rw [card _ _ (hec i)]
    revert i; decide
  · intro i
    rw [card _ _ (hfc i)]
    revert i; decide
  · intro v hv
    refine orderOf_eq_prime ?_ hv
    revert v hv; decide
  · intro claim
    obtain ⟨φ⟩ := claim (Equiv.Perm (Fin 3)) C33 iso
    have := Nat.card_congr φ.toEquiv
    rw [c6, c9] at this
    omega

end Arche.Lessons.Sol.L1.B05
