import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.GroupAction.Pointwise
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# A transitive group in which all elements of prime order have fixed points
(`grp.permutation-groups.false-prime-order`)
-/
namespace Arche.Lessons.PermutationGroups.FalsePrimeOrder
open MulAction
open scoped Pointwise

/-- The field `𝔽₉ = {a + b i}` with `i² = -1`. -/
abbrev F := QuadraticAlgebra (ZMod 3) (-1) 0

instance : Fact (∀ r : ZMod 3, r ^ 2 ≠ -1 + 0 * r) := ⟨by decide⟩

instance : Finite F := Finite.of_equiv _ (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0).symm

lemma card_F : Nat.card F = 9 := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0), Nat.card_prod, Nat.card_zmod]

/-- The element `i`. -/
def i : F := ⟨0, 1⟩

lemma i_sq : i * i = -1 := by
  ext <;> simp [i]

lemma three (b : F) : b + b + b = 0 := by
  have h : ∀ r : ZMod 3, r + r + r = 0 := by decide
  ext
  · exact h b.re
  · exact h b.im

/-- The group of the maps `z ↦ a z + b` with `a ≠ 0`. -/
def G : Subgroup (Equiv.Perm F) where
  carrier := {σ | ∃ a b : F, a ≠ 0 ∧ ∀ z, σ z = a * z + b}
  one_mem' := ⟨1, 0, one_ne_zero, fun z => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨a, b, ha, h⟩ ⟨c, d, hc, h'⟩
    exact ⟨a * c, a * d + b, mul_ne_zero ha hc, fun z => by
      rw [Equiv.Perm.mul_apply, h', h]; ring⟩
  inv_mem' := by
    rintro σ ⟨a, b, ha, h⟩
    exact ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun z => by
      rw [Equiv.Perm.inv_eq_iff_eq, h]; field_simp; ring⟩

/-- The map `z ↦ a z + b`. -/
def mk (a : Fˣ) (b : F) : G :=
  ⟨⟨fun z => a * z + b, fun z => (a⁻¹ : Fˣ) * (z - b), fun z => by simp, fun z => by simp⟩,
    a, b, a.ne_zero, fun _ => rfl⟩

lemma mk_smul (a : Fˣ) (b z : F) : mk a b • z = a * z + b := rfl

lemma exists_mk (g : G) : ∃ (a : Fˣ) (b : F), g = mk a b := by
  obtain ⟨σ, a, b, ha, h⟩ := g
  exact ⟨Units.mk0 a ha, b, Subtype.ext (Equiv.ext h)⟩

/-- `|G| = 72`. -/
lemma card_G : Nat.card G = 72 := by
  have bij : Function.Bijective fun p : Fˣ × F => mk p.1 p.2 := by
    constructor
    · rintro ⟨a, b⟩ ⟨c, d⟩ e
      have h (z : F) : a * z + b = c * z + d := congrArg (fun g : G => g • z) e
      have hb : b = d := by simpa using h 0
      subst hb
      exact Prod.ext (Units.ext (by simpa using h 1)) rfl
    · intro g
      obtain ⟨a, b, rfl⟩ := exists_mk g
      exact ⟨(a, b), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_prod, Nat.card_units, card_F]

/-- The line `{u + s v : s ∈ 𝔽₃}`. -/
def line (u v : F) : Set F := {z | ∃ s : ZMod 3, z = u + s • v}

/-- The lines of the plane `𝔽₉` over `𝔽₃`. -/
def Lines := {S : Set F // ∃ u v : F, v ≠ 0 ∧ S = line u v}

instance : Finite Lines := inferInstanceAs (Finite {S : Set F // ∃ u v : F, v ≠ 0 ∧ S = line u v})

/-- `z ↦ a z + b` carries the line through `u` with the direction `v` to the line through
`a u + b` with the direction `a v`. -/
lemma smul_line (a : Fˣ) (b u v : F) : mk a b • line u v = line (a * u + b) (a * v) := by
  have e (s : ZMod 3) : mk a b • (u + s • v) = a * u + b + s • (a * v) := by
    rw [mk_smul, mul_add, mul_smul_comm]; ring
  ext z
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, e s⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, e s⟩

/-- `G` permutes the lines. -/
instance : MulAction G Lines where
  smul g S := ⟨g • S.1, by
    obtain ⟨u, v, hv, e⟩ := S.2
    obtain ⟨a, b, rfl⟩ := exists_mk g
    rw [e]
    exact ⟨_, _, mul_ne_zero a.ne_zero hv, smul_line a b u v⟩⟩
  one_smul S := Subtype.ext (one_smul G S.1)
  mul_smul g h S := Subtype.ext (mul_smul g h S.1)

/-- The line through `u` with the direction `v`, as an element of `Lines`. -/
def mkLine (u v : F) (hv : v ≠ 0) : Lines := ⟨line u v, u, v, hv, rfl⟩

lemma exists_line (S : Lines) : ∃ u v hv, S = mkLine u v hv := by
  obtain ⟨_, u, v, hv, rfl⟩ := S
  exact ⟨u, v, hv, rfl⟩

lemma smul_eq_iff (a : Fˣ) (b u v u' v' : F) (hv : v ≠ 0) (hv' : v' ≠ 0) :
    mk a b • mkLine u v hv = mkLine u' v' hv' ↔ line (a * u + b) (a * v) = line u' v' := by
  rw [← smul_line]
  exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩

/-- The map `z ↦ v z + u` carries the line `𝔽₃` to the line `{u + s v}`. -/
instance transitive : IsPretransitive G Lines := by
  rw [isPretransitive_iff_base (mkLine 0 1 one_ne_zero)]
  intro S
  obtain ⟨u, v, hv, rfl⟩ := exists_line S
  refine ⟨mk (Units.mk0 v hv) u, (smul_eq_iff _ _ _ _ _ _ _ _).mpr ?_⟩
  simp

/-- There are at least two lines. -/
instance nontrivial : Nontrivial Lines := by
  have i0 : i ≠ 0 := fun e => one_ne_zero (congrArg QuadraticAlgebra.im e)
  refine ⟨mkLine 0 1 one_ne_zero, mkLine 0 i i0, fun e => ?_⟩
  have e' : line 0 1 = line 0 i := congrArg Subtype.val e
  have h : i ∈ line 0 i := ⟨1, by rw [one_smul, zero_add]⟩
  rw [← e'] at h
  obtain ⟨s, hs⟩ := h
  rw [zero_add, Algebra.smul_def, mul_one] at hs
  have := congrArg QuadraticAlgebra.im hs
  simp [i] at this

/-- `g^m(z) = a^m z + b (1 + a + ⋯ + a^(m-1))`. -/
lemma pow_smul (a : Fˣ) (b z : F) (m : ℕ) :
    mk a b ^ m • z = (a : F) ^ m * z + b * ∑ j ∈ Finset.range m, (a : F) ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, mk_smul, Finset.sum_range_succ' , mul_add (a : F)]
    have : ∑ j ∈ Finset.range m, (a : F) ^ (j + 1) = a * ∑ j ∈ Finset.range m, (a : F) ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => pow_succ' _ _
    rw [this]; ring

lemma ext_smul {g h : G} (e : ∀ z : F, g • z = h • z) : g = h := Subtype.ext (Equiv.ext e)

/-- If `g^m = 1`, then `a^m = 1`. -/
lemma pow_eq_one {a : Fˣ} {b : F} {m : ℕ} (h : mk a b ^ m = 1) : (a : F) ^ m = 1 := by
  have h0 := pow_smul a b 0 m
  have h1 := pow_smul a b 1 m
  rw [h, one_smul] at h0 h1
  rw [mul_zero, zero_add] at h0
  rw [← h0, mul_one, add_zero] at h1
  exact h1.symm

/-- Every element of prime order fixes a line. -/
lemma fixes (g : G) (hg : (orderOf g).Prime) : ∃ S : Lines, g • S = S := by
  -- a prime order is `2` or `3`
  have hd : orderOf g ∣ 72 := card_G ▸ orderOf_dvd_natCard g
  have h23 : orderOf g = 2 ∨ orderOf g = 3 := by
    rw [show 72 = 2 ^ 3 * 3 ^ 2 by norm_num] at hd
    rcases (Nat.Prime.dvd_mul hg).mp hd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hg Nat.prime_two).mp (hg.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hg Nat.prime_three).mp (hg.dvd_of_dvd_pow h))
  have hp := pow_orderOf_eq_one g
  obtain ⟨a, b, rfl⟩ := exists_mk g
  -- if `a = 1`, then `g³ = 1`
  have cube (ha : (a : F) = 1) : mk a b ^ 3 = 1 := ext_smul fun z => by
    rw [pow_smul, ha, one_smul]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_pow]
    have := three b
    linear_combination this
  rcases h23 with h | h
  · -- order `2`: `a = -1`, and `g` fixes every line through `w = -b`
    rw [h] at hp
    have ha : (a : F) = -1 := by
      refine (sq_eq_one_iff.mp (pow_eq_one hp)).resolve_left fun ha => ?_
      have := orderOf_dvd_of_pow_eq_one (cube ha)
      rw [h] at this
      norm_num at this
    refine ⟨mkLine (-b) 1 one_ne_zero, (smul_eq_iff _ _ _ _ _ _ _ _).mpr ?_⟩
    rw [ha]
    have hw : -1 * -b + b = -b := by have := three b; linear_combination this
    rw [hw]
    ext z
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨-s, by simp⟩
    · rintro ⟨s, rfl⟩; exact ⟨-s, by simp⟩
  · -- order `3`: `a³ = 1` and `a⁸ = 1`, so `a = 1`, and `g` fixes the line `{s b}`
    rw [h] at hp
    have a3 := pow_eq_one hp
    have a8 : (a : F) ^ 8 = 1 := by
      have := pow_card_eq_one' (x := a)
      rw [Nat.card_units, card_F] at this
      exact congrArg Units.val this
    have ha : (a : F) = 1 := by
      calc (a : F) = a * (a ^ 8) := by rw [a8, mul_one]
        _ = (a ^ 3) ^ 3 := by ring
        _ = 1 := by rw [a3, one_pow]
    have hb : b ≠ 0 := by
      rintro rfl
      have : mk a 0 = 1 := ext_smul fun z => by rw [mk_smul, ha, one_mul, add_zero, one_smul]
      rw [this, orderOf_one] at h
      norm_num at h
    refine ⟨mkLine 0 b hb, (smul_eq_iff _ _ _ _ _ _ _ _).mpr ?_⟩
    rw [ha, mul_zero, zero_add, one_mul]
    ext z
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨1 + s, by rw [add_smul, one_smul, zero_add]⟩
    · rintro ⟨s, rfl⟩; exact ⟨s - 1, by rw [sub_smul, one_smul]; ring⟩

/-- The map `z ↦ i z` has order `4`. -/
lemma order_i (u : Fˣ) (hu : (u : F) = i) : orderOf (mk u 0) = 4 := by
  have sq (z : F) : mk u 0 ^ 2 • z = -z := by
    rw [pow_smul, hu, pow_two, i_sq, zero_mul, add_zero, neg_one_mul]
  refine orderOf_eq_prime_pow (p := 2) (n := 1) (fun h => ?_) (ext_smul fun z => ?_)
  · have := sq 1
    rw [show (2 : ℕ) = 2 ^ 1 from rfl, h, one_smul] at this
    have h1 := congrArg QuadraticAlgebra.re this
    simp at h1
    exact absurd h1 (by decide)
  · rw [show (2 : ℕ) ^ (1 + 1) = 2 + 2 from rfl, pow_add, mul_smul, sq, sq, neg_neg, one_smul]

/-- The map `z ↦ i z` fixes no line: it turns the direction `v` to `i v ≠ ± v`. -/
lemma moves_i (u : Fˣ) (hu : (u : F) = i) (S : Lines) : mk u 0 • S ≠ S := by
  obtain ⟨p, v, hv, rfl⟩ := exists_line S
  intro e
  rw [smul_eq_iff, hu] at e
  -- the difference of two points of the line is a multiple of `v`, and `i v` is not
  obtain ⟨s, hs⟩ : i * p + 0 ∈ line p v := e ▸ ⟨0, by simp⟩
  obtain ⟨t, ht⟩ : i * p + 0 + i * v ∈ line p v := e ▸ ⟨1, by rw [one_smul]⟩
  have h : i * v = (t - s) • v := by
    rw [sub_smul]
    linear_combination ht - hs
  rw [Algebra.smul_def] at h
  have h' := congrArg QuadraticAlgebra.im (mul_right_cancel₀ hv h)
  simp [i] at h'

/-- `grp.permutation-groups.false-prime-order.witness`. The group `G` of order `72` is transitive on
the lines, there are at least two lines, and every element of prime order fixes a line. (An element
of order `4` fixes none.) So the claim is false. -/
theorem witness :
    (Finite G ∧ Nat.card G = 72 ∧ IsPretransitive G Lines ∧ Finite Lines ∧ Nontrivial Lines ∧
      (∀ g : G, (orderOf g).Prime → ∃ S : Lines, g • S = S) ∧
      ∃ g : G, orderOf g = 4 ∧ ∀ S : Lines, g • S ≠ S) ∧
    ¬ ∀ (G X : Type) [Group G] [Finite G] [MulAction G X] [IsPretransitive G X] [Nontrivial X],
      ∃ g : G, (orderOf g).Prime ∧ ∀ x : X, g • x ≠ x := by
  have i0 : i ≠ 0 := fun e => one_ne_zero (congrArg QuadraticAlgebra.im e)
  refine ⟨⟨inferInstance, card_G, transitive, inferInstance, nontrivial, fixes,
    mk (Units.mk0 i i0) 0, order_i _ rfl, moves_i _ rfl⟩, fun claim => ?_⟩
  obtain ⟨g, hg, h⟩ := claim G Lines
  obtain ⟨S, hS⟩ := fixes g hg
  exact h S hS
end Arche.Lessons.PermutationGroups.FalsePrimeOrder
