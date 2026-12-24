import Arche.Lessons.LocalFields.Basic
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.IntegralDomain

/-!
# Lifting simple roots in a local field

Certificate for `nt.local-fields.hensel.proof`: Newton's method with the two estimates of the prose,
uniqueness from the binomial formula, the Teichmüller representatives as the roots of `X^q - X`, and
their additivity in characteristic `p`. No form of Hensel's lemma is taken from Mathlib.
-/

namespace Arche.Lessons.LocalFields.Hensel

open Arche.Lessons.LocalFields.Basic Polynomial

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-! ### Steps 1 and 2: the root -/

/-- `f' x` is a unit if `x` is in the class of `a` and `f' a` is a unit. -/
theorem isUnit_derivative {f : (𝒪 v)[X]} {a x : 𝒪 v} (hd : f.derivative.eval a ∉ 𝔭 v)
    (hx : x - a ∈ 𝔭 v) : IsUnit (f.derivative.eval x) := by
  rw [isUnit_iff_not_mem]
  intro h
  refine hd ?_
  have h1 := (𝔭 v).mem_of_dvd (sub_dvd_eval_sub x a f.derivative) hx
  simpa using (𝔭 v).sub_mem h h1

/-- One step of Newton's method. -/
noncomputable def newton (f : (𝒪 v)[X]) (x : 𝒪 v) : 𝒪 v :=
  x + -(f.eval x * Ring.inverse (f.derivative.eval x))

theorem newton_step {f : (𝒪 v)[X]} {a x : 𝒪 v} (hd : f.derivative.eval a ∉ 𝔭 v)
    (hx : x - a ∈ 𝔭 v) {n : ℕ} (hn : ((n + 1 : ℤ) : WithTop ℤ) ≤ v ((f.eval x : 𝒪 v) : K)) :
    ((n + 1 : ℤ) : WithTop ℤ) ≤ v ((newton f x : K) - x) ∧ newton f x - a ∈ 𝔭 v ∧
      ((n + 2 : ℤ) : WithTop ℤ) ≤ v ((f.eval (newton f x) : 𝒪 v) : K) := by
  have hu := isUnit_derivative hd hx
  set h : 𝒪 v := -(f.eval x * Ring.inverse (f.derivative.eval x)) with hh
  have hval : ((n + 1 : ℤ) : WithTop ℤ) ≤ v (h : K) := by
    have := coe_add_le v (n := 0) hn (Ring.inverse (f.derivative.eval x)).2
    rw [hh, NegMemClass.coe_neg, v.map_neg, Subring.coe_mul]
    simpa using this
  have hmem : h ∈ 𝔭 v := le_trans (WithTop.coe_le_coe.2 (by omega)) hval
  refine ⟨by simpa [newton, ← hh] using hval, ?_, ?_⟩
  · have : newton f x - a = (x - a) + h := by rw [newton, ← hh]; ring
    rw [this]; exact (𝔭 v).add_mem hx hmem
  · obtain ⟨c, hc⟩ := f.binom_expansion x h
    have e : f.eval (newton f x) = c * h ^ 2 := by
      rw [newton, ← hh, hc]
      have : f.derivative.eval x * h = -f.eval x := by
        rw [hh, mul_neg, mul_left_comm, Ring.mul_inverse_cancel _ hu, mul_one]
      rw [this]; ring
    rw [e, Subring.coe_mul, Subring.coe_pow]
    have := coe_add_le v (m := 0) c.2 (coe_mul_le_pow v hval 2)
    exact le_trans (WithTop.coe_le_coe.2 (by push_cast; omega)) this

/-- Step 1: existence of the root. -/
theorem exists_root (hv : IsLocalField v) {f : (𝒪 v)[X]} {a : 𝒪 v} (ha : f.eval a ∈ 𝔭 v)
    (hd : f.derivative.eval a ∉ 𝔭 v) : ∃ b : 𝒪 v, f.eval b = 0 ∧ b - a ∈ 𝔭 v := by
  let s : ℕ → 𝒪 v := fun n => (newton f)^[n] a
  have hs : ∀ n, s (n + 1) = newton f (s n) := fun n => Function.iterate_succ_apply' _ _ _
  have key : ∀ n : ℕ, s n - a ∈ 𝔭 v ∧ ((n + 1 : ℤ) : WithTop ℤ) ≤ v ((f.eval (s n) : 𝒪 v) : K) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [s], ha⟩
    | succ n ih =>
      rw [hs]
      obtain ⟨-, h2, h3⟩ := newton_step hd ih.1 ih.2
      exact ⟨h2, le_trans (WithTop.coe_le_coe.2 (by push_cast; omega)) h3⟩
  obtain ⟨b, hb, hbn⟩ := hv.exists_limit (x := fun n => (s n : K)) fun n => by
    rw [hs]
    exact le_trans (WithTop.coe_le_coe.2 (by omega)) (newton_step hd (key n).1 (key n).2).1
  have hbO : b ∈ 𝒪 v := hb.nonneg fun n => (s n).2
  refine ⟨⟨b, hbO⟩, Subtype.ext (eq_zero_of_forall v fun m => ?_), ?_⟩
  · -- `f b - f (s n)` is divisible by `b - s n`
    let n := m.toNat
    obtain ⟨c, hc⟩ := sub_dvd_eval_sub (⟨b, hbO⟩ : 𝒪 v) (s n) f
    have h1 : ((n : ℤ) : WithTop ℤ) ≤ v ((f.eval ⟨b, hbO⟩ - f.eval (s n) : 𝒪 v) : K) := by
      rw [hc]
      simpa using coe_add_le v (n := 0) (hbn n) c.2
    have h2 : ((n : ℤ) : WithTop ℤ) ≤ v ((f.eval (s n) : 𝒪 v) : K) :=
      le_trans (WithTop.coe_le_coe.2 (by omega)) (key n).2
    have h3 := v.map_le_add h1 h2
    rw [← Subring.coe_add, sub_add_cancel] at h3
    exact le_trans (WithTop.coe_le_coe.2 (by omega)) h3
  · exact (hb.sub (conv_const (a : K))).le_val (M := 0) fun n _ => (key n).1

/-- Step 2: uniqueness of the root. -/
theorem root_unique {f : (𝒪 v)[X]} {a b c : 𝒪 v} (hd : f.derivative.eval a ∉ 𝔭 v)
    (hb : f.eval b = 0) (hba : b - a ∈ 𝔭 v) (hc : f.eval c = 0) (hca : c - a ∈ 𝔭 v) : c = b := by
  have hh : c - b ∈ 𝔭 v := by simpa using (𝔭 v).sub_mem hca hba
  obtain ⟨d, hd'⟩ := f.binom_expansion b (c - b)
  rw [add_sub_cancel, hc, hb] at hd'
  have h0 : (c - b) * (f.derivative.eval b + d * (c - b)) = 0 := by rw [zero_add] at hd'; rw [hd']; ring
  have hu : f.derivative.eval b + d * (c - b) ≠ 0 := by
    intro h
    refine (isUnit_iff_not_mem v).1 (isUnit_derivative hd hba) ?_
    rw [eq_neg_of_add_eq_zero_left h]
    exact (𝔭 v).neg_mem ((𝔭 v).mul_mem_left _ hh)
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hu)

/-- **Simple roots lift** (part (a)). -/
theorem existsUnique_root (hv : IsLocalField v) {f : (𝒪 v)[X]} {a : 𝒪 v} (ha : f.eval a ∈ 𝔭 v)
    (hd : f.derivative.eval a ∉ 𝔭 v) : ∃! b : 𝒪 v, f.eval b = 0 ∧ b - a ∈ 𝔭 v := by
  obtain ⟨b, hb, hba⟩ := exists_root hv ha hd
  exact ⟨b, ⟨hb, hba⟩, fun c hc => root_unique hd hb hba hc.1 hc.2⟩

/-! ### Step 3: the Teichmüller representatives -/

/-- The set `T` of all `x` with `x ^ q = x`. -/
def teich (v : AddValuation K (WithTop ℤ)) : Set K := {x | x ^ resCard v = x}

theorem mem_teich {x : K} : x ∈ teich v ↔ x ^ resCard v = x := Iff.rfl

/-- An element with `x ^ m = 1` and `m > 0` has the value `0`. -/
theorem val_eq_zero_of_pow {x : K} {m : ℕ} (hm : m ≠ 0) (h : x ^ m = 1) : v x = 0 := by
  have h0 : x ≠ 0 := by rintro rfl; rw [zero_pow hm] at h; exact zero_ne_one h
  have h1 := ord_pow v h0 m
  rw [h, ord_one] at h1
  have h2 : ord v x = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact absurd (by exact_mod_cast h) hm
    · exact h
  rw [← coe_ord v h0, h2]; rfl

theorem pow_sub_one_iff (hv : IsLocalField v) {x : K} (hx : x ≠ 0) :
    x ^ (resCard v - 1) = 1 ↔ x ∈ teich v := by
  have h1 : x ^ resCard v = x ^ (resCard v - 1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel hv.resCard_pos]
  rw [mem_teich, h1]
  exact ⟨fun h => by rw [h, one_mul], fun h => mul_right_cancel₀ hx (by rw [h, one_mul])⟩

theorem teich_subset (hv : IsLocalField v) : teich v ⊆ (𝒪 v : Set K) := by
  intro x hx
  by_cases h0 : x = 0
  · rw [h0]; exact (𝒪 v).zero_mem
  · exact (val_eq_zero_of_pow (v := v) (Nat.sub_pos_of_lt hv.one_lt_resCard).ne'
      ((pow_sub_one_iff hv h0).2 hx)).ge

theorem pow_resCard (hv : IsLocalField v) (c : Res v) : c ^ resCard v = c := by
  have := hv.finite_res
  have := Fintype.ofFinite (Res v)
  rw [resCard, Nat.card_eq_fintype_card]; exact FiniteField.pow_card c

theorem resCard_cast (hv : IsLocalField v) : (resCard v : Res v) = 0 := by
  have := hv.finite_res
  have := Fintype.ofFinite (Res v)
  rw [resCard, Nat.card_eq_fintype_card]; exact Nat.cast_card_eq_zero _

/-- Each class modulo `𝔭` contains exactly one element of `T`. -/
theorem existsUnique_teich (hv : IsLocalField v) (a : 𝒪 v) :
    ∃! b : 𝒪 v, (b : K) ∈ teich v ∧ b - a ∈ 𝔭 v := by
  have h1 : (X ^ resCard v - X : (𝒪 v)[X]).eval a ∈ 𝔭 v := by
    rw [← red_eq_zero]; simp [pow_resCard hv]
  have h2 : (X ^ resCard v - X : (𝒪 v)[X]).derivative.eval a ∉ 𝔭 v := by
    rw [← red_eq_zero]; simp [derivative_X_pow, resCard_cast hv]
  have h := existsUnique_root hv h1 h2
  have e : ∀ b : 𝒪 v, (X ^ resCard v - X : (𝒪 v)[X]).eval b = 0 ↔ (b : K) ∈ teich v := fun b => by
    rw [mem_teich, ← Subring.coe_pow, Subtype.coe_inj]; simp [sub_eq_zero]
  simpa only [e] using h

theorem existsUnique_teich_red (hv : IsLocalField v) (c : Res v) :
    ∃! b : 𝒪 v, (b : K) ∈ teich v ∧ red v b = c := by
  obtain ⟨a, rfl⟩ := red_surjective v c
  simpa only [red_eq] using existsUnique_teich hv a

/-- Reduction is a bijection from `T` to the residue field. -/
theorem teich_bijective (hv : IsLocalField v) :
    Function.Bijective fun x : teich v => red v ⟨x, teich_subset hv x.2⟩ := by
  refine ⟨fun x y h => ?_, fun c => ?_⟩
  · exact Subtype.ext (congrArg (Subtype.val : 𝒪 v → K)
      ((existsUnique_teich_red hv _).unique (y₁ := ⟨x, teich_subset hv x.2⟩)
        (y₂ := ⟨y, teich_subset hv y.2⟩) ⟨x.2, h⟩ ⟨y.2, rfl⟩))
  · obtain ⟨b, ⟨hb, hc⟩, -⟩ := existsUnique_teich_red hv c
    exact ⟨⟨b, hb⟩, hc⟩

theorem card_teich (hv : IsLocalField v) : Nat.card (teich v) = resCard v :=
  Nat.card_congr (Equiv.ofBijective _ (teich_bijective hv))

theorem finite_teich (hv : IsLocalField v) : Finite (teich v) :=
  Nat.finite_of_card_ne_zero (by rw [card_teich hv]; exact hv.resCard_pos.ne')

/-- The group `μ_{q-1}` of all `x ≠ 0` with `x ^ (q-1) = 1`. -/
def mu (v : AddValuation K (WithTop ℤ)) : Subgroup Kˣ where
  carrier := {u | u ^ (resCard v - 1) = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *; rw [mul_pow, ha, hb, one_mul]
  one_mem' := one_pow _
  inv_mem' {a} ha := by simp only [Set.mem_ofPred_eq] at *; rw [inv_pow, ha, inv_one]

theorem mem_mu {u : Kˣ} : u ∈ mu v ↔ u ^ (resCard v - 1) = 1 := Iff.rfl

theorem mem_mu_iff (hv : IsLocalField v) {u : Kˣ} : u ∈ mu v ↔ (u : K) ∈ teich v := by
  rw [mem_mu, ← pow_sub_one_iff hv u.ne_zero, ← Units.val_inj, Units.val_pow_eq_pow_val,
    Units.val_one]

theorem card_mu (hv : IsLocalField v) : Nat.card (mu v) = resCard v - 1 := by
  have := finite_teich hv
  have h0 : (0 : K) ∈ teich v := by rw [mem_teich, zero_pow hv.resCard_pos.ne']
  have e : mu v ≃ ((teich v) \ {0} : Set K) :=
    { toFun := fun u => ⟨(u : Kˣ), (mem_mu_iff hv).1 u.2, by simp⟩
      invFun := fun x => ⟨Units.mk0 x x.2.2, (mem_mu_iff hv).2 x.2.1⟩
      left_inv := fun u => Subtype.ext (Units.ext rfl)
      right_inv := fun x => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem h0,
    ← Nat.card_coe_set_eq, card_teich hv]

theorem isCyclic_mu (hv : IsLocalField v) : IsCyclic (mu v) := by
  have : Finite (mu v) := Nat.finite_of_card_ne_zero (by
    rw [card_mu hv]; exact (Nat.sub_pos_of_lt hv.one_lt_resCard).ne')
  exact isCyclic_subgroup_units (S := mu v)

/-! ### Step 4: characteristic `p` -/

theorem exists_resCard_eq_pow (hv : IsLocalField v) : ∃ n : ℕ, 0 < n ∧ resCard v = resChar v ^ n := by
  have := hv.finite_res
  have := Fintype.ofFinite (Res v)
  obtain ⟨n, -, hn⟩ := FiniteField.card (Res v) (resChar v)
  exact ⟨n, n.2, by rw [resCard, Nat.card_eq_fintype_card, hn]⟩

theorem add_pow_resCard (hv : IsLocalField v) [CharP K (resChar v)] (x y : K) :
    (x + y) ^ resCard v = x ^ resCard v + y ^ resCard v := by
  obtain ⟨n, -, hn⟩ := exists_resCard_eq_pow hv
  have : Fact (resChar v).Prime := ⟨hv.prime_resChar⟩
  rw [hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]

/-- In characteristic `p` the set `T` is a subfield. -/
def teichField (hv : IsLocalField v) [CharP K (resChar v)] : Subfield K where
  carrier := teich v
  mul_mem' {x y} hx hy := by rw [mem_teich] at *; rw [mul_pow, hx, hy]
  one_mem' := one_pow _
  add_mem' {x y} hx hy := by rw [mem_teich] at *; rw [add_pow_resCard hv, hx, hy]
  zero_mem' := zero_pow hv.resCard_pos.ne'
  neg_mem' {x} hx := by
    rw [mem_teich] at *
    have h := add_pow_resCard hv x (-x)
    rw [add_neg_cancel, zero_pow hv.resCard_pos.ne', hx] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  inv_mem' x hx := by
    change x⁻¹ ^ resCard v = x⁻¹
    rw [inv_pow, show x ^ resCard v = x from hx]

/-- In characteristic `p` the reduction `T → k` is an isomorphism of fields. -/
noncomputable def teichEquiv (hv : IsLocalField v) [CharP K (resChar v)] :
    teichField hv ≃+* Res v :=
  RingEquiv.ofBijective
    ((red v).comp ((teichField hv).subtype.codRestrict (𝒪 v) fun x => teich_subset hv x.2))
    (teich_bijective hv)

theorem teichEquiv_apply (hv : IsLocalField v) [CharP K (resChar v)] (x : teichField hv) :
    teichEquiv hv x = red v ⟨x, teich_subset hv x.2⟩ := rfl

/-! ### The statement -/

/-- **Lifting simple roots in a local field** (`nt.local-fields.hensel.proof`), parts (a), (b), (c). -/
theorem hensel (hv : IsLocalField v) :
    -- (a)
    (∀ (f : (𝒪 v)[X]) (a : 𝒪 v), f.eval a ∈ 𝔭 v → f.derivative.eval a ∉ 𝔭 v →
      ∃! b : 𝒪 v, f.eval b = 0 ∧ b - a ∈ 𝔭 v) ∧
    -- (b)
    (Nat.card (teich v) = resCard v ∧ teich v ⊆ (𝒪 v : Set K) ∧
      (∀ a : 𝒪 v, ∃! b : 𝒪 v, (b : K) ∈ teich v ∧ b - a ∈ 𝔭 v) ∧
      (∀ u : Kˣ, u ∈ mu v ↔ (u : K) ∈ teich v) ∧ IsCyclic (mu v) ∧
      Nat.card (mu v) = resCard v - 1) ∧
    -- (c)
    (CharP K (resChar v) → ∃ F : Subfield K, (F : Set K) = teich v ∧
      ∃ e : F ≃+* Res v, ∀ (x : F) (hx : (x : K) ∈ 𝒪 v), e x = red v ⟨x, hx⟩) :=
  ⟨fun _ _ ha hd => existsUnique_root hv ha hd,
    ⟨card_teich hv, teich_subset hv, existsUnique_teich hv, fun _ => mem_mu_iff hv,
      isCyclic_mu hv, card_mu hv⟩,
    fun _ => ⟨teichField hv, rfl, teichEquiv hv, fun _ _ => rfl⟩⟩

end Arche.Lessons.LocalFields.Hensel
