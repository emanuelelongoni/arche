import Arche.Lessons.PGroups.ExtraspecialSymplecticForm
import Mathlib.GroupTheory.Exponent
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The `p`-th power map of an extraspecial group

`x ^ p = z ^ q(x̄)` defines a map `q` on `V = G / Z(G)`. For odd `p` it is linear. For `p = 2` it is
quadratic with polar form the commutator form, and its zeros are counted by the sum of `(-1) ^ q(v)`,
which is a product over the planes of a symplectic basis.
-/

namespace Arche.Lessons.PGroups.ExtraspecialPowerForm

open Subgroup Module CentralProducts ClassTwoCommutators ExtraspecialSymplecticForm
open scoped commutatorElement

variable {G : Type*} [Group G]

/-! ## The map `q` -/

section Power

variable {p : ℕ} [hp : Fact p.Prime] (h : IsExtraspecial p G) {z : G}

omit hp in
include h in
/-- `(xc)^p = x^p` for central `c`. -/
theorem pow_eq_of_bar {x y : G} (e : bar h x = bar h y) : x ^ p = y ^ p := by
  have hc := (bar_eq_iff h).1 e
  obtain ⟨c, hc', rfl⟩ : ∃ c ∈ center G, y = x * c := ⟨_, hc, by group⟩
  have : c ^ p = 1 := by
    have := h.finite
    have := pow_card_eq_one' (x := (⟨c, hc'⟩ : center G))
    rw [h.card] at this
    exact congrArg Subtype.val this
  rw [Commute.mul_pow (mem_center_iff.1 hc' x), this, mul_one]

/-- The map `q` is well defined. -/
theorem exists_powerForm (hz : zpowers z = center G) :
    ∃ q : V h → ZMod p, ∀ x : G, x ^ p = z ^ (q (bar h x)).val := by
  have ex (v : V h) : ∃ k : ZMod p, ∀ x : G, bar h x = v → x ^ p = z ^ k.val := by
    obtain ⟨x, rfl⟩ := bar_surjective h v
    obtain ⟨k, hk⟩ := exists_exponent h hz (pow_mem_center h x)
    exact ⟨k, fun y hy => (pow_eq_of_bar h hy).trans hk⟩
  choose q hq using ex
  exact ⟨q, fun x => hq _ x rfl⟩

omit hp in
/-- Each vector is the class of exactly `p` elements. -/
theorem card_fibres (S : V h → Prop) :
    Nat.card {x : G // S (bar h x)} = p * Nat.card {v : V h // S v} := by
  classical
  have := h.finite
  have fibre (v : V h) : Nat.card {x : G // bar h x = v} = p := by
    obtain ⟨x₀, rfl⟩ := bar_surjective h v
    refine Eq.trans (Nat.card_congr ?_) h.card
    exact
      { toFun := fun x => ⟨x₀⁻¹ * x.1, (bar_eq_iff h).1 x.2.symm⟩
        invFun := fun c => ⟨x₀ * c.1, ((bar_eq_iff h).2 (by simp)).symm⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun c => Subtype.ext (by simp) }
  let e : {x : G // S (bar h x)} ≃ Σ v : {v : V h // S v}, {x : G // bar h x = v.1} :=
    { toFun := fun x => ⟨⟨bar h x.1, x.2⟩, x.1, rfl⟩
      invFun := fun t => ⟨t.2.1, by rw [t.2.2]; exact t.1.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨v, hv⟩, x, hx⟩
        change bar h x = v at hx
        subst hx
        rfl }
  have := Fintype.ofFinite {v : V h // S v}
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [fibre, Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]
  rw [mul_comm]

variable {q : V h → ZMod p}

theorem pow_eq_one_iff (hz : zpowers z = center G) (hq : ∀ x : G, x ^ p = z ^ (q (bar h x)).val)
    (x : G) : x ^ p = 1 ↔ q (bar h x) = 0 := by
  rw [hq, pow_val_eq_one (orderOf_generator h hz)]

/-- Part 3. -/
theorem card_roots (hz : zpowers z = center G) (hq : ∀ x : G, x ^ p = z ^ (q (bar h x)).val) :
    Nat.card {x : G // x ^ p = 1} = p * Nat.card {v : V h // q v = 0} := by
  simp only [pow_eq_one_iff h hz hq]
  exact card_fibres h fun v => q v = 0

include h in
/-- For odd `p` the `p`-th power map is a homomorphism. -/
theorem mul_pow_odd (odd : p ≠ 2) (x y : G) : (x * y) ^ p = x ^ p * y ^ p := by
  obtain ⟨m, hm⟩ := (hp.out.odd_of_ne_two odd)
  have e : p * (p - 1) / 2 = p * m := by
    rw [show p - 1 = 2 * m by omega, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
  have c : ⁅y, x⁆ ^ p = 1 := by
    have := (zpow_left h.derived.le y x p).symm
    rw [zpow_natCast, zpow_natCast] at this
    rw [this, commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.1 (pow_mem_center h y) x).symm
  rw [product_pow h.derived.le, e, pow_mul, c, one_pow, mul_one]

/-- Part 1. -/
theorem add_odd (odd : p ≠ 2) (hz : zpowers z = center G)
    (hq : ∀ x : G, x ^ p = z ^ (q (bar h x)).val) (u v : V h) : q (u + v) = q u + q v := by
  obtain ⟨x, rfl⟩ := bar_surjective h u
  obtain ⟨y, rfl⟩ := bar_surjective h v
  refine pow_val_inj (orderOf_generator h hz) ?_
  rw [pow_add_val (orderOf_generator h hz), ← hq, ← hq, ← bar_mul, ← hq, mul_pow_odd h odd]

/-- Part 4 for odd `p`. -/
theorem odd_part (odd : p ≠ 2) (hz : zpowers z = center G)
    (hq : ∀ x : G, x ^ p = z ^ (q (bar h x)).val) {n : ℕ} (hn : Nat.card G = p ^ (1 + 2 * n))
    {x y : Fin n → G} (s : IsSymplecticFamily z x y) {ε δ : Fin n → ℕ}
    (hε : ∀ i, ε i < p ∧ x i ^ p = z ^ ε i) (hδ : ∀ i, δ i < p ∧ y i ^ p = z ^ δ i) :
    ((∀ i, ε i = 0 ∧ δ i = 0) → (∀ v, q v = 0) ∧ Monoid.exponent G = p ∧
      (∀ x : G, x ^ p = 1) ∧ Nat.card {x : G // x ^ p = 1} = p ^ (1 + 2 * n)) ∧
    (¬ (∀ i, ε i = 0 ∧ δ i = 0) → (∃ v, q v ≠ 0) ∧ Monoid.exponent G = p ^ 2 ∧
      Nat.card {x : G // x ^ p = 1} = p ^ (2 * n) ∧
      ∃ H : Subgroup G, (∀ x, x ∈ H ↔ x ^ p = 1) ∧ H.index = p) := by
  have := h.finite
  have o := orderOf_generator h hz
  obtain ⟨f, hf, -⟩ := exists_form h hz
  obtain ⟨-, b, hx, hy⟩ := s.exists_basis h hn hf hz
  let L : V h →ₗ[ZMod p] ZMod p :=
    (AddMonoidHom.mk' q (add_odd h odd hz hq)).toZModLinearMap p
  have hL (v : V h) : L v = q v := rfl
  have qx (i : Fin n) : q (bar h (x i)) = (ε i : ZMod p) :=
    pow_val_inj o (by rw [← hq, (hε i).2, pow_eq o])
  have qy (i : Fin n) : q (bar h (y i)) = (δ i : ZMod p) :=
    pow_val_inj o (by rw [← hq, (hδ i).2, pow_eq o])
  have zp : z ^ p = 1 := o ▸ pow_orderOf_eq_one z
  have dvd : Monoid.exponent G ∣ p ^ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one fun x => by
    rw [pow_two, pow_mul, hq x, ← pow_mul, mul_comm, pow_mul, zp, one_pow]
  have ne1 : Monoid.exponent G ≠ 1 := fun h1 => by
    have : z = 1 := by simpa [h1] using Monoid.pow_exponent_eq_one z
    rw [this, orderOf_one] at o
    exact hp.out.one_lt.ne o
  constructor
  · intro data
    have L0 : L = 0 := b.ext fun i => by
      rcases i with i | i
      · rw [hx, hL, qx, (data i).1]; simp
      · rw [hy, hL, qy, (data i).2]; simp
    have q0 (v : V h) : q v = 0 := by rw [← hL, L0]; rfl
    have all (x : G) : x ^ p = 1 := (pow_eq_one_iff h hz hq x).2 (q0 _)
    refine ⟨q0, ?_, all, ?_⟩
    · exact ((Nat.dvd_prime hp.out).1 (Monoid.exponent_dvd_of_forall_pow_eq_one all)).resolve_left ne1
    · rw [← hn]
      exact Nat.card_congr (Equiv.subtypeUnivEquiv all)
  · intro data
    have ex : ∃ v, q v ≠ 0 := by
      by_contra! H
      refine data fun i => ⟨?_, ?_⟩
      · have := (qx i).symm.trans (H _)
        exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 this) (hε i).1
      · have := (qy i).symm.trans (H _)
        exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 this) (hδ i).1
    have L0 : L ≠ 0 := fun h0 => by
      obtain ⟨v, hv⟩ := ex
      exact hv (by rw [← hL, h0]; rfl)
    have : FiniteDimensional (ZMod p) (V h) := Module.Finite.of_finite
    -- the kernel of `L` is a hyperplane
    have rk : finrank (ZMod p) (LinearMap.ker L) + 1 = 2 * n := by
      have := LinearMap.finrank_range_add_finrank_ker L
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective L0), finrank_top, finrank_self,
        finrank_eq h hn] at this
      omega
    have cK : Nat.card {v : V h // q v = 0} = p ^ finrank (ZMod p) (LinearMap.ker L) := by
      have := Module.natCard_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker L)
      rwa [Nat.card_zmod] at this
    have cR : Nat.card {x : G // x ^ p = 1} = p ^ (2 * n) := by
      rw [card_roots h hz hq, cK, ← rk, pow_succ']
    let H : Subgroup G := (MonoidHom.mk' (fun x : G => x ^ p) (mul_pow_odd h odd)).ker
    have cH : Nat.card H = p ^ (2 * n) := cR
    refine ⟨ex, ?_, cR, H, fun x => Iff.rfl, ?_⟩
    · obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow hp.out).1 dvd
      obtain ⟨v, hv⟩ := ex
      obtain ⟨x, rfl⟩ := bar_surjective h v
      interval_cases i
      · exact absurd e (by simpa using ne1)
      · refine absurd ((pow_eq_one_iff h hz hq x).1 ?_) hv
        have := Monoid.pow_exponent_eq_one x
        rwa [e, pow_one] at this
      · exact e
    · have := card_mul_index H
      rw [cH, hn, add_comm 1, pow_succ] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) this

end Power

/-! ## The prime 2 -/

section Two

/-- The sign `(-1)^a`. -/
def χ (a : ZMod 2) : ℤ := (-1) ^ a.val

theorem χ_add : ∀ a b : ZMod 2, χ (a + b) = χ a * χ b := by decide

theorem χ_eq : ∀ a : ZMod 2, χ a = 2 * (if a = 0 then 1 else 0) - 1 := by decide

theorem χ_natCast (m : ℕ) : χ m = (-1) ^ m := by
  rw [χ, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

/-- The four values on a plane: `d = 1 + (-1)^ε + (-1)^δ - (-1)^(ε+δ) = 2 (-1)^(εδ)`. -/
theorem plane_sum : ∀ e d : ZMod 2,
    ∑ c : ZMod 2 × ZMod 2, χ (c.1 * e + c.2 * d + c.1 * c.2) = 2 * χ (e * d) := by decide

variable (h : IsExtraspecial 2 G) {z : G} {q : V h → ZMod 2}

/-- Part 2. -/
theorem add_two (hz : zpowers z = center G) (hq : ∀ x : G, x ^ 2 = z ^ (q (bar h x)).val)
    {f : LinearMap.BilinForm (ZMod 2) (V h)}
    (hf : ∀ x y : G, ⁅x, y⁆ = z ^ (f (bar h x) (bar h y)).val) (u v : V h) :
    q (u + v) = q u + q v + f u v := by
  obtain ⟨x, rfl⟩ := bar_surjective h u
  obtain ⟨y, rfl⟩ := bar_surjective h v
  have o := orderOf_generator h hz
  have sw : ⁅y, x⁆ = ⁅x, y⁆ := by
    have z2 : z ^ 2 = 1 := o ▸ pow_orderOf_eq_one z
    have e : ⁅x, y⁆ ^ 2 = 1 := by rw [hf, ← pow_mul, mul_comm, pow_mul, z2, one_pow]
    rw [(swap x y).1, inv_eq_iff_mul_eq_one, ← pow_two, e]
  refine pow_val_inj o ?_
  rw [pow_add_val o, pow_add_val o, ← hq, ← hq, ← hf, ← bar_mul, ← hq, product_pow h.derived.le, sw]
  simp

/-- The sign of `q` is multiplicative over a sum of vectors that are orthogonal in pairs. -/
theorem χ_sum {f : LinearMap.BilinForm (ZMod 2) (V h)} (q0 : q 0 = 0)
    (hadd : ∀ u v, q (u + v) = q u + q v + f u v) {n : ℕ} (u : Fin n → V h)
    (hu : ∀ i j, i ≠ j → f (u i) (u j) = 0) (S : Finset (Fin n)) :
    χ (q (∑ i ∈ S, u i)) = ∏ i ∈ S, χ (q (u i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [q0, χ]
  | insert i S hi ih =>
    have orth : f (u i) (∑ j ∈ S, u j) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun j hj => hu i j fun e => hi (e ▸ hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi, hadd, orth, add_zero, χ_add, ih]

/-- Part 4 for `p = 2`: the number of zeros of `q`. -/
theorem card_zeros (hz : zpowers z = center G) (hq : ∀ x : G, x ^ 2 = z ^ (q (bar h x)).val)
    {n : ℕ} (hn : Nat.card G = 2 ^ (1 + 2 * n)) {x y : Fin n → G} (s : IsSymplecticFamily z x y)
    {ε δ : Fin n → ℕ} (hε : ∀ i, x i ^ 2 = z ^ ε i) (hδ : ∀ i, y i ^ 2 = z ^ δ i) :
    2 * (Nat.card {v : V h // q v = 0} : ℤ) = 4 ^ n + (-1) ^ (∑ i, ε i * δ i) * 2 ^ n := by
  classical
  have o := orderOf_generator h hz
  obtain ⟨f, hf, alt, -⟩ := exists_form h hz
  obtain ⟨sym, b, hx, hy⟩ := s.exists_basis h hn hf hz
  have hadd := add_two h hz hq hf
  have q0 : q 0 = 0 := by simpa using hadd 0 0
  have qx (i : Fin n) : q (bar h (x i)) = (ε i : ZMod 2) :=
    pow_val_inj o (by rw [← hq, hε i, pow_eq o])
  have qy (i : Fin n) : q (bar h (y i)) = (δ i : ZMod 2) :=
    pow_val_inj o (by rw [← hq, hδ i, pow_eq o])
  have := Fintype.ofFinite (V h)
  -- the vectors of the plane `P i`
  let u (i : Fin n) (c : ZMod 2 × ZMod 2) : V h := c.1 • bar h (x i) + c.2 • bar h (y i)
  have smul (c : ZMod 2) (v : V h) : q (c • v) = c * q v := by
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl <;> simp [q0]
  have qu (i : Fin n) (c : ZMod 2 × ZMod 2) :
      q (u i c) = c.1 * (ε i : ZMod 2) + c.2 * (δ i : ZMod 2) + c.1 * c.2 := by
    have := sym.pair i
    simp only [u, hadd, smul, qx, qy, map_smul, LinearMap.smul_apply, smul_eq_mul, this]
    ring
  have orth (t : Fin n → ZMod 2 × ZMod 2) (i j : Fin n) (hij : i ≠ j) :
      f (u i (t i)) (u j (t j)) = 0 := by
    have h1 := sym.left i j
    have h2 := sym.right i j
    have h3 := sym.off i j hij
    have h4 := sym.off' i j hij
    simp only [u, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, h1, h2, h3, h4,
      smul_zero, add_zero]
  -- `V` is the direct sum of the planes
  let T (t : Fin n → ZMod 2 × ZMod 2) : V h := ∑ i, u i (t i)
  have hT : Function.Bijective T := by
    let e : (Fin n → ZMod 2 × ZMod 2) ≃ (Fin n ⊕ Fin n → ZMod 2) :=
      { toFun := fun t => Sum.elim (fun i => (t i).1) fun i => (t i).2
        invFun := fun k i => (k (.inl i), k (.inr i))
        left_inv := fun _ => rfl
        right_inv := fun k => funext fun i => by cases i <;> rfl }
    have : T = e.trans b.equivFun.symm.toEquiv := funext fun t => by
      simp [T, u, e, Basis.equivFun_symm_apply, Fintype.sum_sum_type, hx, hy,
        Finset.sum_add_distrib]
      rfl
    rw [this]
    exact Equiv.bijective _
  have total : ∑ v : V h, χ (q v) = 2 ^ n * (-1) ^ (∑ i, ε i * δ i) := by
    calc ∑ v : V h, χ (q v) = ∑ t, χ (q (T t)) := (hT.sum_comp fun v => χ (q v)).symm
      _ = ∑ t : Fin n → ZMod 2 × ZMod 2, ∏ i, χ (q (u i (t i))) :=
        Finset.sum_congr rfl fun t _ => χ_sum h q0 hadd _ (orth t) _
      _ = ∏ i, ∑ c, χ (q (u i c)) := (Fintype.prod_sum fun i c => χ (q (u i c))).symm
      _ = ∏ i, (2 * (-1) ^ (ε i * δ i)) := Finset.prod_congr rfl fun i _ => by
        simp only [qu]
        rw [plane_sum, ← Nat.cast_mul, χ_natCast]
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; simp
  have cV : (Fintype.card (V h) : ℤ) = 4 ^ n := by
    have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V h)
    rw [finrank_eq h hn, Nat.card_zmod, Nat.card_eq_fintype_card, pow_mul] at this
    rw [this]; norm_num
  have count : ∑ v : V h, χ (q v) = 2 * (Nat.card {v : V h // q v = 0} : ℤ) - 4 ^ n := by
    simp only [χ_eq]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.card_eq_fintype_card,
      Fintype.card_subtype, ← cV]
    simp
  linarith

end Two

/-- grp.pgroups.extraspecial-power-form.proof-expand-the-power-of-a-product: the `p`-th power map of an
extraspecial group in terms of the map `q` on `V = G / Z(G)`, for the commutator form `f`. -/
theorem powerForm {p : ℕ} [hp : Fact p.Prime] (h : IsExtraspecial p G) {z : G}
    (hz : zpowers z = center G) {f : LinearMap.BilinForm (ZMod p) (V h)}
    (hf : ∀ x y : G, ⁅x, y⁆ = z ^ (f (bar h x) (bar h y)).val) :
    ∃ q : V h → ZMod p, (∀ x : G, x ^ p = z ^ (q (bar h x)).val) ∧
      (∀ q' : V h → ZMod p, (∀ x : G, x ^ p = z ^ (q' (bar h x)).val) → q' = q) ∧
      (p ≠ 2 → ∃ L : V h →ₗ[ZMod p] ZMod p, ∀ v, L v = q v) ∧
      (p = 2 → ∀ u v, q (u + v) = q u + q v + f u v ∧ (f u v = 0 → q (u + v) = q u + q v)) ∧
      Nat.card {x : G // x ^ p = 1} = p * Nat.card {v : V h // q v = 0} ∧
      ∀ n : ℕ, Nat.card G = p ^ (1 + 2 * n) → ∀ x y : Fin n → G, IsSymplecticFamily z x y →
        ∀ ε δ : Fin n → ℕ, (∀ i, ε i < p ∧ x i ^ p = z ^ ε i) → (∀ i, δ i < p ∧ y i ^ p = z ^ δ i) →
        (p ≠ 2 →
          ((∀ i, ε i = 0 ∧ δ i = 0) → (∀ v, q v = 0) ∧ Monoid.exponent G = p ∧
            (∀ x : G, x ^ p = 1) ∧ Nat.card {x : G // x ^ p = 1} = p ^ (1 + 2 * n)) ∧
          (¬ (∀ i, ε i = 0 ∧ δ i = 0) → (∃ v, q v ≠ 0) ∧ Monoid.exponent G = p ^ 2 ∧
            Nat.card {x : G // x ^ p = 1} = p ^ (2 * n) ∧
            ∃ H : Subgroup G, (∀ x, x ∈ H ↔ x ^ p = 1) ∧ H.index = p)) ∧
        (p = 2 → ∀ s, s = ∑ i, ε i * δ i →
          (Nat.card {v : V h // q v = 0} : ℚ) = 1 / 2 * (4 ^ n + (-1) ^ s * 2 ^ n) ∧
          (Nat.card {x : G // x ^ 2 = 1} : ℤ) = 4 ^ n + (-1) ^ s * 2 ^ n ∧
          (Nat.card {x : G // orderOf x = 2} : ℤ) = 4 ^ n + (-1) ^ s * 2 ^ n - 1) := by
  classical
  obtain ⟨q, hq⟩ := exists_powerForm h hz
  refine ⟨q, hq, fun q' hq' => funext fun v => ?_, fun odd => ?_, ?_, card_roots h hz hq, ?_⟩
  · obtain ⟨x, rfl⟩ := bar_surjective h v
    exact pow_val_inj (orderOf_generator h hz) ((hq' x).symm.trans (hq x))
  · exact ⟨(AddMonoidHom.mk' q (add_odd h odd hz hq)).toZModLinearMap p, fun _ => rfl⟩
  · rintro rfl u v
    have := add_two h hz hq hf u v
    exact ⟨this, fun h0 => by rw [this, h0, add_zero]⟩
  intro n hn x y s ε δ hε hδ
  refine ⟨fun odd => odd_part h odd hz hq hn s hε hδ, ?_⟩
  rintro rfl _ rfl
  have := h.finite
  have := Fintype.ofFinite G
  have N := card_zeros h hz hq hn s (fun i => (hε i).2) (fun i => (hδ i).2)
  have R : (Nat.card {x : G // x ^ 2 = 1} : ℤ) = 4 ^ n + (-1) ^ (∑ i, ε i * δ i) * 2 ^ n := by
    rw [card_roots h hz hq, ← N]; push_cast; rfl
  refine ⟨?_, R, ?_⟩
  · have := congrArg (fun m : ℤ => (m : ℚ)) N
    push_cast at this
    linarith
  · -- all of them but the identity have order 2
    rw [← R]
    have e : (Finset.univ.filter fun x : G => orderOf x = 2) =
        (Finset.univ.filter fun x : G => x ^ 2 = 1).erase 1 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · intro hx
        refine ⟨?_, hx ▸ pow_orderOf_eq_one x⟩
        rintro rfl
        simp at hx
      · rintro ⟨h1, h2⟩
        exact orderOf_eq_prime h2 h1
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype, e, Finset.card_erase_of_mem (by simp)]
    have pos : 0 < (Finset.univ.filter fun x : G => x ^ 2 = 1).card :=
      Finset.card_pos.2 ⟨1, by simp⟩
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt pos)]
    ring

end Arche.Lessons.PGroups.ExtraspecialPowerForm
