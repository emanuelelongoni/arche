import Arche.Lessons.PGroups.CentralProducts
import Arche.Lessons.PGroups.ClassTwoCommutators
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic

/-!
# The commutator form of an extraspecial group and its symplectic families

The space `V = G/Z(G)` over the field with `p` elements, the commutator form, the `p`-th power map on
`V`, and families of pairs of elements whose cosets are a symplectic basis of `V`.
-/

namespace Arche.Lessons.PGroups.ExtraspecialTools

open Subgroup CentralProducts
open scoped commutatorElement

/-! ### Powers of `z` with exponents in `ZMod p` -/

section Powers

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] {z : G}

theorem pw_natCast (h : z ^ p = 1) (k : ℕ) : z ^ (k : ZMod p).val = z ^ k := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, h, one_pow, one_mul]

theorem pw_add (h : z ^ p = 1) (a b : ZMod p) : z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  have := pw_natCast h (a.val + b.val)
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  rw [this, pow_add]

theorem pw_neg (h : z ^ p = 1) (a : ZMod p) : z ^ (-a).val = (z ^ a.val)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pw_add h, neg_add_cancel, ZMod.val_zero, pow_zero]

theorem pw_mul (h : z ^ p = 1) (a b : ZMod p) : z ^ (a * b).val = (z ^ a.val) ^ b.val := by
  have := pw_natCast h (a.val * b.val)
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  rw [this, pow_mul]

theorem pw_inj (h : orderOf z = p) {a b : ZMod p} (e : z ^ a.val = z ^ b.val) : a = b := by
  apply ZMod.val_injective p
  have := pow_inj_mod.mp e
  rwa [h, Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at this

theorem exists_pw (h : z ^ p = 1) {c : G} (hc : c ∈ zpowers z) : ∃ a : ZMod p, c = z ^ a.val := by
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hc
  refine ⟨(n : ZMod p), ?_⟩
  have e : (n : ZMod p) = ((n % p).toNat : ZMod p) := by
    rw [← Int.cast_natCast (R := ZMod p), Int.toNat_of_nonneg
      (Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero))]
    simp
  rw [e, pw_natCast h, ← zpow_natCast, Int.toNat_of_nonneg
      (Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero))]
  conv_lhs => rw [← Int.mul_ediv_add_emod n p, zpow_add, zpow_mul, zpow_natCast, h, one_zpow, one_mul]

end Powers

/-! ### The space `V = G/Z(G)` -/

section Space

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] (h : IsExtraspecial p G)
include h

omit hp in
theorem le : commutator G ≤ center G := h.derived.le

omit hp in
theorem comm_mem (x y : G) : ⁅x, y⁆ ∈ center G :=
  le h (commutator_mem_commutator (mem_top x) (mem_top y))

theorem pow_mem (x : G) : x ^ p ∈ center G := by
  have := h.finite
  rw [← h.frattini]; exact FrattiniQuotient.pow_mem_frattini h.pGroup x

omit hp in
theorem orderOf_z {z : G} (hz : zpowers z = center G) : orderOf z = p := by
  rw [← Nat.card_zpowers, hz, h.card]

omit hp in
theorem z_pow {z : G} (hz : zpowers z = center G) : z ^ p = 1 := by
  rw [← orderOf_z h hz, pow_orderOf_eq_one]

theorem z_ne {z : G} (hz : zpowers z = center G) : z ≠ 1 := by
  rintro rfl
  have := orderOf_z h hz
  rw [orderOf_one] at this
  exact hp.out.one_lt.ne this

theorem exists_z : ∃ z : G, zpowers z = center G := by
  have : IsCyclic (center G) := isCyclic_of_prime_card h.card
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := center G)
  refine ⟨g, le_antisymm (zpowers_le.2 g.2) fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hg ⟨x, hx⟩)
  exact ⟨k, by simpa using congrArg Subtype.val hk⟩

/-- The group `G/Z(G)`, written additively. -/
def V (_ : IsExtraspecial p G) : Type _ := Additive (G ⧸ center G)

noncomputable instance : AddCommGroup (V h) :=
  letI := ClassTwoCommutators.quotientCommGroup (le h)
  inferInstanceAs (AddCommGroup (Additive (G ⧸ center G)))

/-- The coset `x̄ = xZ`. -/
def bar (x : G) : V h := Additive.ofMul (x : G ⧸ center G)

omit hp in
theorem bar_surj (v : V h) : ∃ x, bar h x = v := by
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul (show Additive (G ⧸ center G) from v))
  exact ⟨x, hx⟩

omit hp in
theorem bar_mul (x y : G) : bar h (x * y) = bar h x + bar h y := rfl

omit hp in
theorem bar_one : bar h 1 = 0 := rfl

omit hp in
theorem bar_inv (x : G) : bar h x⁻¹ = -bar h x := rfl

omit hp in
theorem bar_pow (x : G) (n : ℕ) : bar h (x ^ n) = n • bar h x := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; rfl
  | succ n ih => rw [pow_succ, bar_mul, ih, succ_nsmul]

omit hp in
theorem bar_eq {x y : G} : bar h x = bar h y ↔ x⁻¹ * y ∈ center G :=
  (Equiv.apply_eq_iff_eq Additive.ofMul).trans QuotientGroup.eq

omit hp in
theorem bar_eq_zero {x : G} : bar h x = 0 ↔ x ∈ center G := by
  rw [eq_comm, ← bar_one h, bar_eq, inv_one, one_mul]

/-- `V` is a vector space over the field with `p` elements. -/
noncomputable instance : Module (ZMod p) (V h) :=
  AddCommGroup.zmodModule (n := p) fun v => by
    obtain ⟨x, rfl⟩ := bar_surj h v
    rw [← bar_pow, bar_eq_zero]; exact pow_mem h x

theorem bar_pw (x : G) (a : ZMod p) : bar h (x ^ a.val) = a • bar h x := by
  rw [bar_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

instance : Finite (V h) := by
  have := h.finite
  exact inferInstanceAs (Finite (G ⧸ center G))

omit hp in
theorem card_V : Nat.card G = p * Nat.card (V h) := by
  rw [card_eq_card_quotient_mul_card_subgroup (center G), h.card, mul_comm]; rfl

theorem finrank_V {m : ℕ} (hG : Nat.card G = p ^ (1 + m)) : Module.finrank (ZMod p) (V h) = m := by
  have := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V h)
  rw [Nat.card_zmod] at this
  have e := card_V h
  rw [hG, this, pow_add, pow_one] at e
  exact (Nat.pow_right_injective hp.out.two_le (Nat.eq_of_mul_eq_mul_left hp.out.pos e)).symm

/-- The image in `V` of a subgroup of `G`. -/
noncomputable def sub (A : Subgroup G) : Submodule (ZMod p) (V h) :=
  AddSubgroup.toZModSubmodule p
    { carrier := {v | ∃ a ∈ A, bar h a = v}
      zero_mem' := ⟨1, one_mem _, rfl⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_mem ha hb, rfl⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, inv_mem ha, rfl⟩ }

theorem mem_sub {A : Subgroup G} {v : V h} : v ∈ sub h A ↔ ∃ a ∈ A, bar h a = v := Iff.rfl

theorem bar_mem_sub {A : Subgroup G} (hA : center G ≤ A) {g : G} : bar h g ∈ sub h A ↔ g ∈ A := by
  refine ⟨?_, fun hg => ⟨g, hg, rfl⟩⟩
  rintro ⟨a, ha, e⟩
  have := mul_mem ha (hA ((bar_eq h).1 e))
  rwa [mul_inv_cancel_left] at this

theorem card_sub {A : Subgroup G} (hA : center G ≤ A) : Nat.card A = p * Nat.card (sub h A) := by
  have e : (A : Set G) = QuotientGroup.mk ⁻¹' {q : G ⧸ center G | (Additive.ofMul q : V h) ∈ sub h A} := by
    ext g; exact (bar_mem_sub h hA).symm
  have c := QuotientGroup.card_preimage_mk (center G)
    {q : G ⧸ center G | (Additive.ofMul q : V h) ∈ sub h A}
  rw [← e, h.card] at c
  exact c

theorem card_sub_pow {A : Subgroup G} (hA : center G ≤ A) :
    Nat.card A = p ^ (1 + Module.finrank (ZMod p) (sub h A)) := by
  rw [card_sub h hA, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, pow_add, pow_one]

/-! ### The commutator form and the power map -/

/-- The commutator form: `[x, y] = z^{f(x̄, ȳ)}`. -/
theorem exists_form {z : G} (hz : zpowers z = center G) :
    ∃ f : LinearMap.BilinForm (ZMod p) (V h), (∀ x y, ⁅x, y⁆ = z ^ (f (bar h x) (bar h y)).val) := by
  have zp := z_pow h hz
  have oz := orderOf_z h hz
  have key (u v : V h) : ∃ a : ZMod p, ∀ x y, bar h x = u → bar h y = v → ⁅x, y⁆ = z ^ a.val := by
    obtain ⟨x, rfl⟩ := bar_surj h u
    obtain ⟨y, rfl⟩ := bar_surj h v
    obtain ⟨a, ha⟩ := exists_pw zp (hz ▸ comm_mem h x y)
    refine ⟨a, fun x' y' hx hy => ?_⟩
    rw [← ha]
    exact ClassTwoCommutators.well_defined (le h) ((bar_eq h).1 hx) ((bar_eq h).1 hy)
  choose f hf using key
  have hf' (x y : G) : ⁅x, y⁆ = z ^ (f (bar h x) (bar h y)).val := hf _ _ x y rfl rfl
  have addL (u u' v : V h) : f (u + u') v = f u v + f u' v := by
    obtain ⟨x, rfl⟩ := bar_surj h u
    obtain ⟨x', rfl⟩ := bar_surj h u'
    obtain ⟨y, rfl⟩ := bar_surj h v
    refine pw_inj oz ?_
    rw [pw_add zp, ← bar_mul, ← hf', ← hf', ← hf', ClassTwoCommutators.mul_left (le h)]
  have addR (u v v' : V h) : f u (v + v') = f u v + f u v' := by
    obtain ⟨x, rfl⟩ := bar_surj h u
    obtain ⟨y, rfl⟩ := bar_surj h v
    obtain ⟨y', rfl⟩ := bar_surj h v'
    refine pw_inj oz ?_
    rw [pw_add zp, ← bar_mul, ← hf', ← hf', ← hf', ClassTwoCommutators.mul_right (le h)]
  exact ⟨LinearMap.mk₂ (ZMod p) f addL
    (fun c u v => ZMod.map_smul (AddMonoidHom.mk' (f · v) (addL · · v)) c u) addR
    (fun c u v => ZMod.map_smul (AddMonoidHom.mk' (f u) (addR u)) c v), hf'⟩

section Form

variable {z : G} (hz : zpowers z = center G) {f : LinearMap.BilinForm (ZMod p) (V h)}
  (hf : ∀ x y, ⁅x, y⁆ = z ^ (f (bar h x) (bar h y)).val)
include hz hf

theorem form_eq_zero {x y : G} : f (bar h x) (bar h y) = 0 ↔ x * y = y * x := by
  rw [← commutatorElement_eq_one_iff_mul_comm, hf]
  refine ⟨fun e => by rw [e, ZMod.val_zero, pow_zero], fun e => pw_inj (orderOf_z h hz) ?_⟩
  rw [e, ZMod.val_zero, pow_zero]

theorem form_eq_one {x y : G} (e : ⁅x, y⁆ = z) : f (bar h x) (bar h y) = 1 := by
  refine pw_inj (orderOf_z h hz) ?_
  have := Fact.mk hp.out.one_lt
  rw [← hf, e, ZMod.val_one, pow_one]

theorem form_alt : f.IsAlt := fun v => by
  obtain ⟨x, rfl⟩ := bar_surj h v
  exact (form_eq_zero h hz hf).2 rfl

theorem form_nondeg {u : V h} (hu : ∀ v, f u v = 0) : u = 0 := by
  obtain ⟨x, rfl⟩ := bar_surj h u
  exact (bar_eq_zero h).2 (mem_center_iff.2 fun y => ((form_eq_zero h hz hf).1 (hu _)).symm)

end Form

/-- The `p`-th power map: `x^p = z^{q(x̄)}`. -/
theorem exists_power {z : G} (hz : zpowers z = center G) :
    ∃ q : V h → ZMod p, ∀ x, x ^ p = z ^ (q (bar h x)).val := by
  have key (u : V h) : ∃ a : ZMod p, ∀ x, bar h x = u → x ^ p = z ^ a.val := by
    obtain ⟨x, rfl⟩ := bar_surj h u
    obtain ⟨a, ha⟩ := exists_pw (z_pow h hz) (hz ▸ pow_mem h x)
    refine ⟨a, fun x' e => ?_⟩
    obtain ⟨c, hc, rfl⟩ : ∃ c ∈ center G, x' = x * c := ⟨_, (bar_eq h).1 e.symm, by group⟩
    have cp : c ^ p = 1 := by
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 (hz ▸ hc)
      rw [← zpow_natCast, zpow_comm, zpow_natCast, z_pow h hz, one_zpow]
    rw [(show Commute x c from mem_center_iff.1 hc x).mul_pow, cp, mul_one, ha]
  choose q hq using key
  exact ⟨q, fun x => hq _ x rfl⟩

/-- For odd `p` the `p`-th power map is multiplicative. -/
theorem mul_pow_odd (odd : p ≠ 2) (x y : G) : (x * y) ^ p = x ^ p * y ^ p := by
  have := ClassTwoCommutators.product_pow (le h) x y p
  obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two odd
  have e : ⁅y, x⁆ ^ p = 1 := by
    obtain ⟨z, hz⟩ := exists_z h
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hz ▸ comm_mem h y x)
    rw [← hk, ← zpow_natCast, zpow_comm, zpow_natCast, z_pow h hz, one_zpow]
  have e2 : p * (p - 1) / 2 = p * m := by
    rw [Nat.mul_div_assoc _ (by omega)]; congr 1; omega
  have e' : ⁅x, y⁆ ^ p = 1 := by rw [(ClassTwoCommutators.swap y x).1, inv_pow, e, inv_one]
  simpa [e2, pow_mul, e, e'] using this

end Space

end Arche.Lessons.PGroups.ExtraspecialTools
