import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic
import Arche.Lessons.QuadraticForms.Ternary

/-! # nt.places.symbol-extension.proof: a conic is a question about an extension of groups -/

open Polynomial
namespace Arche.Lessons.Places.SymbolExtension
open Arche.Lessons.QuadraticForms.Shared (Place Solvable symbol hilb_one)

noncomputable section
variable {k : Type*} [Field k] {a b : k}

/-! ## The ring `L` -/

/-- `L = k[X] / (X² - a)`. -/
abbrev L (a : k) : Type _ := AdjoinRoot (X ^ 2 - C a : k[X])

/-- `α`, the class of `X`. -/
def α (a : k) : L a := AdjoinRoot.root _

/-- `k ⊆ L`. -/
abbrev of (a : k) : k →+* L a := AdjoinRoot.of _

lemma α_sq (a : k) : α a ^ 2 = of a a := by
  have := AdjoinRoot.eval₂_root (X ^ 2 - C a : k[X])
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at this
  exact sub_eq_zero.1 this

lemma degree_ne (a : k) : (X ^ 2 - C a : k[X]).degree ≠ 0 := by
  rw [degree_X_pow_sub_C two_pos]; decide

lemma of_injective (a : k) : Function.Injective (of a) :=
  AdjoinRoot.of.injective_of_degree_ne_zero (degree_ne a)

/-- Every element of `L` is `z + xα`. -/
lemma form (c : L a) : ∃ z x : k, c = of a z + of a x * α a := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective c
  have m : (X ^ 2 - C a : k[X]).Monic := monic_X_pow_sub_C a two_ne_zero
  have d : (p %ₘ (X ^ 2 - C a)).degree ≤ 1 := by
    have := degree_modByMonic_lt p m
    rw [degree_X_pow_sub_C two_pos] at this
    exact Order.le_of_lt_succ this
  refine ⟨(p %ₘ (X ^ 2 - C a)).coeff 0, (p %ₘ (X ^ 2 - C a)).coeff 1, ?_⟩
  have e : AdjoinRoot.mk (X ^ 2 - C a) p = AdjoinRoot.mk _ (p %ₘ (X ^ 2 - C a)) := by
    conv_lhs => rw [← modByMonic_add_div p (X ^ 2 - C a)]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  rw [e]
  conv_lhs => rw [eq_X_add_C_of_degree_le_one d]
  rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, add_comm]
  rfl

/-- The map `c ↦ c̄`. -/
def bar (a : k) : L a →+* L a := AdjoinRoot.lift (of a) (-α a) (by
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, α_sq, sub_self])

@[simp] lemma bar_of (z : k) : bar a (of a z) = of a z := AdjoinRoot.lift_of _
@[simp] lemma bar_α : bar a (α a) = -α a := AdjoinRoot.lift_root _

lemma bar_form (z x : k) : bar a (of a z + of a x * α a) = of a z - of a x * α a := by
  rw [map_add, map_mul, bar_of, bar_of, bar_α]; ring

/-- The square of `c ↦ c̄` is the identity. -/
@[simp] lemma bar_bar (c : L a) : bar a (bar a c) = c := by
  obtain ⟨z, x, rfl⟩ := form c
  simp

/-- `N(z + xα) = z² - ax²`. -/
lemma norm_form (z x : k) : (of a z + of a x * α a) * bar a (of a z + of a x * α a) =
    of a (z ^ 2 - a * x ^ 2) := by
  rw [bar_form, map_sub, map_mul, map_pow, map_pow]
  linear_combination -(of a x) ^ 2 * α_sq a

lemma norm_exists (c : L a) : ∃ n : k, of a n = c * bar a c := by
  obtain ⟨z, x, rfl⟩ := form c
  exact ⟨_, (norm_form z x).symm⟩

/-- `N(c) = c c̄`, an element of `k`. -/
def N (c : L a) : k := (norm_exists c).choose

lemma of_N (c : L a) : of a (N c) = c * bar a c := (norm_exists c).choose_spec

lemma N_form (z x : k) : N (of a z + of a x * α a) = z ^ 2 - a * x ^ 2 :=
  of_injective a (by rw [of_N, norm_form])

lemma N_mul (c d : L a) : N (c * d) = N c * N d :=
  of_injective a (by rw [map_mul, of_N, of_N, of_N, map_mul]; ring)

lemma N_one : N (1 : L a) = 1 := of_injective a (by rw [of_N, map_one, map_one, mul_one])

/-! ## Step 1: the group -/

/-- `c ↦ c̄` on the group of units. -/
def ubar (a : k) : (L a)ˣ →* (L a)ˣ := Units.map (bar a : L a →* L a)

@[simp] lemma ubar_ubar (c : (L a)ˣ) : ubar a (ubar a c) = c := Units.ext (bar_bar _)

/-- `b` as a unit of `L`. -/
def u (a : k) (hb : b ≠ 0) : (L a)ˣ := Units.map (of a : k →* L a) (Units.mk0 b hb)

@[simp] lemma ubar_u (hb : b ≠ 0) : ubar a (u a hb) = u a hb := Units.ext (bar_of _)

/-- The set `E_b = Lˣ × {0,1}`; the second entry is an integer modulo `2`. -/
@[ext] structure E (a : k) {b : k} (hb : b ≠ 0) where
  c : (L a)ˣ
  i : ZMod 2

/-- `d̄^i`: this is `d` for `i = 0` and `d̄` for `i = 1`. -/
def tw (i : ZMod 2) (d : (L a)ˣ) : (L a)ˣ := if i = 0 then d else ubar a d

/-- `f(i,j)`: this is `b` for `i = j = 1` and `1` otherwise. -/
def fac (a : k) (hb : b ≠ 0) (i j : ZMod 2) : (L a)ˣ := if i = 1 ∧ j = 1 then u a hb else 1

variable {hb : b ≠ 0}

instance : Mul (E a hb) := ⟨fun s t => ⟨s.c * tw s.i t.c * fac a hb s.i t.i, s.i + t.i⟩⟩
instance : One (E a hb) := ⟨⟨1, 0⟩⟩
/-- `(c,0)⁻¹ = (c⁻¹,0)` and `(c,1)⁻¹ = (c̄⁻¹ b⁻¹, 1)`. -/
instance : Inv (E a hb) :=
  ⟨fun s => if s.i = 0 then ⟨s.c⁻¹, 0⟩ else ⟨(ubar a s.c)⁻¹ * (u a hb)⁻¹, 1⟩⟩

lemma mul_def (s t : E a hb) :
    s * t = ⟨s.c * tw s.i t.c * fac a hb s.i t.i, s.i + t.i⟩ := rfl
lemma one_def : (1 : E a hb) = ⟨1, 0⟩ := rfl

/-- The three cases of the rule. -/
lemma rule (c d : (L a)ˣ) : (∀ j, (⟨c, 0⟩ * ⟨d, j⟩ : E a hb) = ⟨c * d, j⟩) ∧
    (⟨c, 1⟩ * ⟨d, 0⟩ : E a hb) = ⟨c * ubar a d, 1⟩ ∧
    (⟨c, 1⟩ * ⟨d, 1⟩ : E a hb) = ⟨c * ubar a d * u a hb, 0⟩ := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨fun j => ?_, ?_, ?_⟩ <;> simp [mul_def, tw, fac, h]

lemma zero_or_one (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide

lemma tw_mul (i : ZMod 2) (c d : (L a)ˣ) : tw i (c * d) = tw i c * tw i d := by
  unfold tw; split <;> simp

/-- `d̄^{i+j}` arises from two steps. -/
lemma tw_tw (i j : ZMod 2) (d : (L a)ˣ) : tw i (tw j d) = tw (i + j) d := by
  obtain rfl | rfl := zero_or_one i <;> obtain rfl | rfl := zero_or_one j <;>
    simp [tw, show (1 : ZMod 2) + 1 = 0 by decide]

/-- `f` has its values in `k`, so it does not change under the bar. -/
lemma tw_fac (i j l : ZMod 2) : tw i (fac a hb j l) = fac a hb j l := by
  unfold tw fac; split_ifs <;> simp

/-- `f(i,j) f(i+j,l) = f(j,l) f(i,j+l)`. -/
lemma fac_rule (i j l : ZMod 2) :
    fac a hb i j * fac a hb (i + j) l = fac a hb j l * fac a hb i (j + l) := by
  obtain rfl | rfl := zero_or_one i <;> obtain rfl | rfl := zero_or_one j <;>
    obtain rfl | rfl := zero_or_one l <;> simp [fac, show (1 : ZMod 2) + 1 = 0 by decide]

lemma assoc (r s t : E a hb) : r * s * t = r * (s * t) := by
  simp only [mul_def, tw_mul, tw_tw, tw_fac]
  refine E.ext ?_ (add_assoc _ _ _)
  have := fac_rule (a := a) (hb := hb) r.i s.i t.i
  calc _ = r.c * tw r.i s.c * tw (r.i + s.i) t.c *
        (fac a hb r.i s.i * fac a hb (r.i + s.i) t.i) := by ac_rfl
    _ = _ := by rw [this]; ac_rfl

/-- Step 1. The rule in (a) defines a group. -/
instance : Group (E a hb) := Group.ofLeftAxioms assoc
  (fun s => by obtain ⟨c, i⟩ := s; rw [one_def, (rule _ _).1, one_mul])
  (fun s => by
    obtain ⟨c, i⟩ := s
    obtain rfl | rfl : i = 0 ∨ i = 1 := zero_or_one i
    · change (if (0 : ZMod 2) = 0 then (⟨c⁻¹, 0⟩ : E a hb) else _) * _ = _
      rw [ite_eq_left rfl, (rule _ _).1, inv_mul_cancel, one_def]
    · change (if (1 : ZMod 2) = 0 then _ else (⟨(ubar a c)⁻¹ * (u a hb)⁻¹, 1⟩ : E a hb)) * _ = _
      rw [ite_eq_right one_ne_zero, (rule _ _).2.2, one_def]
      congr 1
      rw [mul_right_comm, inv_mul_cancel_right, inv_mul_cancel])

/-- `(c,i) ↦ i`, a homomorphism onto the group with two elements. -/
def proj (a : k) (hb : b ≠ 0) : E a hb →* Multiplicative (ZMod 2) :=
  MonoidHom.mk' (fun s => .ofAdd s.i) fun _ _ => rfl

lemma proj_surjective : Function.Surjective (proj a hb) := fun i => ⟨⟨1, i.toAdd⟩, rfl⟩

/-- `Lˣ` as the set of all `(c,0)`. -/
def incl (a : k) (hb : b ≠ 0) : (L a)ˣ →* E a hb :=
  MonoidHom.mk' (fun c => ⟨c, 0⟩) fun c d => ((rule c d).1 0).symm

lemma range_incl : (incl a hb).range = (proj a hb).ker := by
  ext s
  constructor
  · rintro ⟨c, rfl⟩; rfl
  · intro h
    exact ⟨s.c, E.ext rfl (show (0 : ZMod 2) = s.i from (Multiplicative.ofAdd.injective h).symm)⟩

/-- Part (a): the set of all `(c,0)` is a normal subgroup of index `2`. -/
theorem partA (a : k) (hb : b ≠ 0) : Function.Injective (incl a hb) ∧
    ((incl a hb).range : Set (E a hb)) = {s | s.i = 0} ∧
    (incl a hb).range.Normal ∧ (incl a hb).range.index = 2 := by
  refine ⟨fun c d h => congrArg E.c h, ?_, ?_, ?_⟩
  · rw [range_incl]; ext s; exact Iff.rfl
  · rw [range_incl]; infer_instance
  · rw [range_incl, Subgroup.index_ker, MonoidHom.range_eq_top.2 proj_surjective]
    simp

/-! ## Step 2: splitting means that `b` is a norm -/

/-- The extension splits in the sense of (b). -/
def Splits (a : k) (hb : b ≠ 0) : Prop :=
  ∃ σ : Multiplicative (ZMod 2) →* E a hb, ∃ c, σ (.ofAdd 1) = ⟨c, 1⟩

/-- `(c,1)² = (N(c) b, 0)`. -/
lemma square (c : (L a)ˣ) : (⟨c, 1⟩ * ⟨c, 1⟩ : E a hb) = 1 ↔ N (c : L a) * b = 1 := by
  rw [(rule c c).2.2, one_def, E.mk.injEq, and_iff_left rfl, Units.ext_iff,
    ← (of_injective a).eq_iff, map_mul, map_one, of_N]
  rfl

/-- A homomorphism with `σ(1) = g` exists if `g² = 1`. -/
lemma hom_of_square {G : Type*} [Group G] (g : G) (h : g * g = 1) :
    ∃ σ : Multiplicative (ZMod 2) →* G, σ (.ofAdd 1) = g := by
  refine ⟨MonoidHom.mk' (fun i => if i.toAdd = 0 then 1 else g) fun i j => ?_,
    ite_eq_right (t := (1 : G)) (one_ne_zero : (1 : ZMod 2) ≠ 0)⟩
  obtain hi | hi : i = .ofAdd 0 ∨ i = .ofAdd 1 := by revert i; decide
  all_goals obtain hj | hj : j = .ofAdd 0 ∨ j = .ofAdd 1 := by revert j; decide
  all_goals subst hi hj; simp [h, ← ofAdd_add, show (1 : ZMod 2) + 1 = 0 by decide]

lemma step2 : Splits a hb ↔ ∃ d : (L a)ˣ, b = N (d : L a) := by
  have inv (c : (L a)ˣ) : N (c : L a) * N (↑c⁻¹ : L a) = 1 := by
    rw [← N_mul, Units.mul_inv, N_one]
  constructor
  · rintro ⟨σ, c, hc⟩
    have h : N (c : L a) * b = 1 := (square (hb := hb) c).1 (by
      rw [← hc, ← map_mul, show Multiplicative.ofAdd (1 : ZMod 2) * .ofAdd 1 = 1 by decide, map_one])
    refine ⟨c⁻¹, mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h) (h.trans (inv c).symm)⟩
  · rintro ⟨d, hd⟩
    have h : N (↑d⁻¹ : L a) * b = 1 := by rw [hd, mul_comm]; exact inv d
    obtain ⟨σ, hσ⟩ := hom_of_square (⟨d⁻¹, 1⟩ : E a hb) ((square d⁻¹).2 h)
    exact ⟨σ, d⁻¹, hσ⟩

/-! ## Step 3: norms and the equation -/

/-- An element whose norm is not `0` is a unit. -/
lemma unit_of_norm {c : L a} (hb : b ≠ 0) (h : N c = b) : ∃ d : (L a)ˣ, b = N (d : L a) := by
  refine ⟨Units.mkOfMulEqOne c (bar a c * of a b⁻¹) ?_, h.symm⟩
  rw [← mul_assoc, ← of_N, h, ← map_mul, mul_inv_cancel₀ hb, map_one]

lemma step3 (h2 : (1 : k) + 1 ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ x y z : k, (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2) ↔
      ∃ d : (L a)ˣ, b = N (d : L a) := by
  constructor
  · rintro ⟨x, y, z, ne, e⟩
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := by
        rintro rfl
        have : z = 0 := by simpa using e
        exact ne (by rw [this])
      have hz : z ≠ 0 := by
        rintro rfl
        have : a * x ^ 2 = 0 := by linear_combination -e
        exact mul_ne_zero ha (pow_ne_zero 2 hx) this
      obtain ⟨s, hs⟩ : ∃ s, s = z / x := ⟨_, rfl⟩
      have s0 : s ≠ 0 := hs ▸ div_ne_zero hz hx
      have as : a = s ^ 2 := by rw [hs]; field_simp; linear_combination -e
      have h2' : (2 : k) ≠ 0 := by rwa [← one_add_one_eq_two]
      refine unit_of_norm (c := of a ((b + 1) / 2) + of a ((b - 1) / (2 * s)) * α a) hb ?_
      rw [N_form]
      conv_lhs => rw [as]
      field_simp
      ring
    · refine unit_of_norm (c := of a (z / y) + of a (x / y) * α a) hb ?_
      rw [N_form]
      field_simp
      linear_combination e
  · rintro ⟨d, hd⟩
    obtain ⟨z, x, e⟩ := form (d : L a)
    rw [e, N_form] at hd
    exact ⟨x, 1, z, by simp, by rw [hd]; ring⟩

/-- Part (b). -/
theorem partB (h2 : (1 : k) + 1 ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) : Splits a hb ↔
    ∃ x y z : k, (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2 :=
  step2.trans (step3 h2 ha hb).symm

/-! ## Step 4: all places -/

/-- Part (c). The places and the fields `ℚ_v` are those of `nt.quadratic.symbol`. -/
theorem partC {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : Splits a hb ↔
    ∀ v : Place, Splits (a : v.Completion) (b := (b : v.Completion)) (Rat.cast_ne_zero.2 hb) := by
  rw [partB (by norm_num) ha hb, (QuadraticForms.Ternary.ternary a b ha hb).1]
  refine forall_congr' fun v => ?_
  rw [partB (by rw [one_add_one_eq_two]; exact two_ne_zero) (Rat.cast_ne_zero.2 ha)]
  exact hilb_one

/-- Certifies `nt.places.symbol-extension.proof`, parts (a), (b) and (c). In (a) the group is the
instance `Group (E a hb)`, whose product is given by the three cases of the rule. -/
theorem symbol_extension :
    (∀ (k : Type) [Field k] (a b : k), (1 : k) + 1 ≠ 0 → a ≠ 0 → ∀ hb : b ≠ 0,
      ((∀ c d : (L a)ˣ, (∀ j, (⟨c, 0⟩ * ⟨d, j⟩ : E a hb) = ⟨c * d, j⟩) ∧
          (⟨c, 1⟩ * ⟨d, 0⟩ : E a hb) = ⟨c * ubar a d, 1⟩ ∧
          (⟨c, 1⟩ * ⟨d, 1⟩ : E a hb) = ⟨c * ubar a d * u a hb, 0⟩) ∧
        Function.Injective (incl a hb) ∧
        ((incl a hb).range : Set (E a hb)) = {s | s.i = 0} ∧
        (incl a hb).range.Normal ∧ (incl a hb).range.index = 2) ∧
      ((∃ σ : Multiplicative (ZMod 2) →* E a hb, ∃ c, σ (.ofAdd 1) = ⟨c, 1⟩) ↔
        ∃ x y z : k, (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2)) ∧
    ∀ (a b : ℚ) (_ : a ≠ 0) (hb : b ≠ 0), Splits a hb ↔
      ∀ v : Place, Splits (a : v.Completion) (b := (b : v.Completion)) (Rat.cast_ne_zero.2 hb) :=
  ⟨fun _ _ a _ h2 ha hb => ⟨⟨rule, partA a hb⟩, partB h2 ha hb⟩, fun _ _ => partC⟩

end
end Arche.Lessons.Places.SymbolExtension
