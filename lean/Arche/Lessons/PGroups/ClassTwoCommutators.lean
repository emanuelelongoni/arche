import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic

/-! Groups in which every commutator is central: the identities, the sorted word and the pairing on
`G / Z(G)`. Here `⁅x, y⁆ = x * y * x⁻¹ * y⁻¹`. -/

namespace Arche.Lessons.PGroups.ClassTwoCommutators
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

lemma central (h : commutator G ≤ center G) (x y g : G) : ⁅x, y⁆ * g = g * ⁅x, y⁆ :=
  (mem_center_iff.mp (h (commutator_mem_commutator (mem_top x) (mem_top y))) g).symm

/-- Part 1 without the last equality, in every group. -/
lemma swap (x y : G) : ⁅y, x⁆ = ⁅x, y⁆⁻¹ ∧ x * y = ⁅x, y⁆ * (y * x) := by
  refine ⟨eq_inv_of_mul_eq_one_right ?_, ?_⟩ <;> simp only [commutatorElement_def] <;> group

/-- Part 2, first half: insert `z⁻¹ z` and move `⁅y, z⁆` to the front. -/
lemma mul_left (h : commutator G ≤ center G) (x y z : G) : ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  calc ⁅x * y, z⁆ = x * ⁅y, z⁆ * (z * x⁻¹ * z⁻¹) := by simp only [commutatorElement_def]; group
    _ = ⁅y, z⁆ * ⁅x, z⁆ := by
      rw [← central h y z x]; simp only [commutatorElement_def x z, mul_assoc]
    _ = _ := central h y z _

/-- Part 2, second half: insert `x⁻¹ x` and move `⁅x, z⁆` to the front. -/
lemma mul_right (h : commutator G ≤ center G) (x y z : G) : ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  calc ⁅x, y * z⁆ = (x * y * x⁻¹) * ⁅x, z⁆ * y⁻¹ := by simp only [commutatorElement_def]; group
    _ = ⁅x, z⁆ * ⁅x, y⁆ := by
      rw [← central h x z (x * y * x⁻¹)]; simp only [commutatorElement_def x y, mul_assoc]
    _ = _ := central h x z _

/-- `x ↦ ⁅x, y⁆` is a homomorphism. -/
def leftHom (h : commutator G ≤ center G) (y : G) : G →* G :=
  MonoidHom.mk' (fun x => ⁅x, y⁆) fun x x' => mul_left h x x' y

/-- `y ↦ ⁅x, y⁆` is a homomorphism. -/
def rightHom (h : commutator G ≤ center G) (x : G) : G →* G :=
  MonoidHom.mk' (fun y => ⁅x, y⁆) fun y y' => mul_right h x y y'

lemma zpow_left (h : commutator G ≤ center G) (x y : G) (m : ℤ) : ⁅x ^ m, y⁆ = ⁅x, y⁆ ^ m :=
  map_zpow (leftHom h y) x m

lemma zpow_right (h : commutator G ≤ center G) (x y : G) (m : ℤ) : ⁅x, y ^ m⁆ = ⁅x, y⁆ ^ m :=
  map_zpow (rightHom h x) y m

lemma triangle (m : ℕ) : (m + 1) * m / 2 = m + m * (m - 1) / 2 := by
  have := Nat.triangle_succ m
  simpa [add_comm] using this

/-- Part 4 for `m ≥ 0`, by induction on `m`. -/
lemma product_pow (h : commutator G ≤ center G) (x y : G) (m : ℕ) :
    (x * y) ^ m = x ^ m * y ^ m * ⁅y, x⁆ ^ (m * (m - 1) / 2) := by
  have cen (k : ℕ) (g : G) : ⁅y, x⁆ ^ k * g = g * ⁅y, x⁆ ^ k :=
    (Commute.pow_left (central h y x g) k).eq
  induction m with
  | zero => simp
  | succ m ih =>
    have move : y ^ m * x = ⁅y, x⁆ ^ m * (x * y ^ m) := by
      have := (swap (y ^ m) x).2
      have e := zpow_left h y x m
      rw [zpow_natCast, zpow_natCast] at e
      rwa [e] at this
    calc (x * y) ^ (m + 1) = x ^ m * y ^ m * ⁅y, x⁆ ^ (m * (m - 1) / 2) * (x * y) := by
          rw [pow_succ, ih]
      _ = x ^ m * (y ^ m * x) * y * ⁅y, x⁆ ^ (m * (m - 1) / 2) := by
          rw [mul_assoc _ _ (x * y), cen]; simp only [mul_assoc]
      _ = x ^ (m + 1) * y ^ (m + 1) * (⁅y, x⁆ ^ m * ⁅y, x⁆ ^ (m * (m - 1) / 2)) := by
          rw [move, cen, pow_succ x, pow_succ y]
          simp only [mul_assoc]
          rw [← mul_assoc (⁅y, x⁆ ^ m) y, cen m y]
          simp only [mul_assoc]
      _ = _ := by rw [← pow_add, Nat.add_sub_cancel, triangle]

/-- grp.pgroups.class-two-identities.proof-move-central-commutators: the four identities for a group
with `G' ≤ Z(G)`, for all elements and every integer `m`. -/
theorem moveCentralCommutators (h : commutator G ≤ center G) (x y z : G) (m : ℤ) :
    (⁅y, x⁆ = ⁅x, y⁆⁻¹ ∧ x * y = ⁅x, y⁆ * (y * x) ∧ ⁅x, y⁆ * (y * x) = y * x * ⁅x, y⁆) ∧
    (⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ ∧ ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆) ∧
    (⁅x ^ m, y⁆ = ⁅x, y⁆ ^ m ∧ ⁅x, y ^ m⁆ = ⁅x, y⁆ ^ m) ∧
    (x * y) ^ m = x ^ m * y ^ m * ⁅y, x⁆ ^ (m * (m - 1) / 2) := by
  refine ⟨⟨(swap x y).1, (swap x y).2, central h x y _⟩, ⟨mul_left h x y z, mul_right h x y z⟩,
    ⟨zpow_left h x y m, zpow_right h x y m⟩, ?_⟩
  have half (k : ℕ) : ((k * (k - 1) / 2 : ℕ) : ℤ) = (k : ℤ) * (k - 1) / 2 := by
    rcases k with _ | k
    · simp
    · push_cast; simp
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · have := product_pow h x y k
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, half] at this
    exact this
  · -- apply the case `k ≥ 0` to `y⁻¹, x⁻¹`
    have base := product_pow h y⁻¹ x⁻¹ k
    rw [← zpow_natCast ⁅x⁻¹, y⁻¹⁆, half] at base
    have inv : ⁅x⁻¹, y⁻¹⁆ = ⁅y, x⁆⁻¹ := by
      have a := zpow_left h x y⁻¹ (-1)
      have b := zpow_right h x y (-1)
      simp only [zpow_neg, zpow_one] at a b
      rw [a, b, inv_inv, (swap x y).1, inv_inv]
    have sw : y ^ (-(k : ℤ)) * x ^ (-(k : ℤ)) =
        x ^ (-(k : ℤ)) * y ^ (-(k : ℤ)) * ⁅y, x⁆ ^ ((k : ℤ) * k) := by
      rw [(swap (y ^ (-(k : ℤ))) (x ^ (-(k : ℤ)))).2, central h, zpow_left h, zpow_right h,
        ← zpow_mul]
      simp
    have expo : (k : ℤ) * k + -((k : ℤ) * (k - 1) / 2) = -(k : ℤ) * (-(k : ℤ) - 1) / 2 := by
      obtain ⟨a, ha⟩ := Int.even_mul_pred_self (k : ℤ)
      have e : -(k : ℤ) * (-(k : ℤ) - 1) = 2 * ((k : ℤ) * k - a) := by linarith
      rw [e, ha]; omega
    calc (x * y) ^ (-(k : ℤ)) = (y⁻¹ * x⁻¹) ^ k := by
          rw [zpow_neg, zpow_natCast, ← inv_pow, mul_inv_rev]
      _ = y ^ (-(k : ℤ)) * x ^ (-(k : ℤ)) * ⁅y, x⁆ ^ (-((k : ℤ) * (k - 1) / 2)) := by
          rw [base, inv, inv_zpow', inv_pow, inv_pow, zpow_neg y, zpow_neg x, zpow_natCast, zpow_natCast]
      _ = _ := by rw [sw, mul_assoc, ← zpow_add, expo]

/-! ### Sorting the word. A word is a list of letters; `true` is the letter `y`, `false` is `x`. -/

/-- The product of the letters of a word. -/
def value (x y : G) (w : List Bool) : G := (w.map fun b => if b then y else x).prod

/-- The number of inversions: pairs of positions with a `y` to the left of an `x`. -/
def inversions : List Bool → ℕ
  | [] => 0
  | true :: w => w.count false + inversions w
  | false :: w => inversions w

/-- The word `xyxy⋯xy` with `m` letters `x` and `m` letters `y`. -/
def alternating : ℕ → List Bool
  | 0 => []
  | m + 1 => false :: true :: alternating m

lemma count_alternating (m : ℕ) (b : Bool) : (alternating m).count b = m := by
  induction m with
  | zero => rfl
  | succ m ih => cases b <;> simp [alternating, ih]

/-- `(xy)^m` has `(m - 1) + ⋯ + 1 + 0 = m(m-1)/2` inversions. -/
lemma inversions_alternating (m : ℕ) : inversions (alternating m) = m * (m - 1) / 2 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [alternating, inversions, count_alternating, ih, Nat.add_sub_cancel, triangle]

lemma value_alternating (x y : G) (m : ℕ) : value x y (alternating m) = (x * y) ^ m := by
  induction m with
  | zero => simp [alternating, value]
  | succ m ih =>
    rw [pow_succ', ← ih]; simp [alternating, value, mul_assoc]

/-- A word with an inversion has a `y` immediately followed by an `x`. -/
lemma exists_adjacent : ∀ w : List Bool, inversions w ≠ 0 →
    ∃ s t, w = s ++ true :: false :: t
  | [], h => absurd rfl h
  | false :: w, h => by
    obtain ⟨s, t, e⟩ := exists_adjacent w h
    exact ⟨false :: s, t, by rw [e]; rfl⟩
  | true :: [], h => absurd rfl h
  | true :: false :: w, _ => ⟨[], w, rfl⟩
  | true :: true :: w, h => by
    have : inversions (true :: w) ≠ 0 := by
      simp only [inversions, List.count_cons] at h ⊢
      simp at h ⊢
      tauto
    obtain ⟨s, t, e⟩ := exists_adjacent (true :: w) this
    exact ⟨true :: s, t, by rw [e]; rfl⟩

/-- A swap removes exactly one inversion. -/
lemma inversions_swap (s t : List Bool) :
    inversions (s ++ true :: false :: t) = inversions (s ++ false :: true :: t) + 1 := by
  induction s with
  | nil => simp [inversions]; omega
  | cons b s ih => cases b <;> simp [inversions, ih]; omega

/-- A word without inversions is `x⋯xy⋯y`. -/
lemma sorted : ∀ w : List Bool, inversions w = 0 →
    w = List.replicate (w.count false) false ++ List.replicate (w.count true) true
  | [], _ => rfl
  | false :: w, h => by
    have := sorted w h
    simpa [List.replicate_succ] using this
  | true :: w, h => by
    simp only [inversions, Nat.add_eq_zero_iff] at h
    have := sorted w h.2
    rw [h.1] at this
    simpa [h.1, List.replicate_succ] using this

/-- Sorting by swaps of adjacent letters: each one costs a factor `⁅y, x⁆`. -/
lemma sort (h : commutator G ≤ center G) (x y : G) (k : ℕ) : ∀ w : List Bool, inversions w = k →
    value x y w = x ^ w.count false * y ^ w.count true * ⁅y, x⁆ ^ k := by
  induction k with
  | zero =>
    intro w hw
    conv_lhs => rw [sorted w hw]
    simp [value]
  | succ k ih =>
    intro w hw
    obtain ⟨s, t, rfl⟩ := exists_adjacent w (by omega)
    have step : value x y (s ++ true :: false :: t) =
        value x y (s ++ false :: true :: t) * ⁅y, x⁆ := by
      have : y * x = x * y * ⁅y, x⁆ := by rw [← central h, (swap y x).2]
      simp only [value, List.map_append, List.map_cons, List.prod_append, List.prod_cons, ite_true,
        Bool.false_eq_true, ite_false, mul_assoc]
      rw [← central h y x, ← mul_assoc y x, this]
      simp only [mul_assoc]
    rw [step, ih (s ++ false :: true :: t) (by have := inversions_swap s t; omega), pow_succ]
    simp only [mul_assoc, List.count_append, List.count_cons]
    congr 2

/-- grp.pgroups.class-two-identities.proof-sort-the-word: `(xy)^m = x^m y^m [y,x]^{m(m-1)/2}` for
`m ≥ 0`, by sorting the word and counting its inversions. -/
theorem sortTheWord (h : commutator G ≤ center G) (x y : G) (m : ℕ) :
    (x * y) ^ m = x ^ m * y ^ m * ⁅y, x⁆ ^ (m * (m - 1) / 2) := by
  rw [← value_alternating, sort h x y _ _ (inversions_alternating m), count_alternating,
    count_alternating]

/-! ### The pairing -/

/-- A commutator does not change when its entries move inside their cosets of the centre. -/
lemma well_defined (h : commutator G ≤ center G) {x x' y y' : G}
    (hx : x⁻¹ * x' ∈ center G) (hy : y⁻¹ * y' ∈ center G) : ⁅x, y⁆ = ⁅x', y'⁆ := by
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ center G, x' = x * u := ⟨_, hx, by group⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v ∈ center G, y' = y * v := ⟨_, hy, by group⟩
  have a : ⁅u, y * v⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hu _).symm
  have b : ⁅x, v⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hv _)
  rw [mul_left h, a, mul_one, mul_right h, b, mul_one]

/-- The commutator pairing `β(xZ, yZ) = [x, y]` with values in `G'`. -/
def pairing (h : commutator G ≤ center G) (u v : G ⧸ center G) : commutator G :=
  Quotient.liftOn₂' u v
    (fun x y => ⟨⁅x, y⁆, commutator_mem_commutator (mem_top x) (mem_top y)⟩)
    fun _ _ _ _ hx hy => Subtype.ext
      (well_defined h (QuotientGroup.leftRel_apply.mp hx) (QuotientGroup.leftRel_apply.mp hy))

/-- `G / Z(G)` is commutative, as every commutator is central. -/
abbrev quotientCommGroup (h : commutator G ≤ center G) : CommGroup (G ⧸ center G) :=
  { (inferInstance : Group (G ⧸ center G)) with
    mul_comm := by
      rintro ⟨x⟩ ⟨y⟩
      refine QuotientGroup.eq.mpr (h ?_)
      have := commutator_mem_commutator (mem_top y⁻¹) (mem_top x⁻¹)
      rw [commutatorElement_def] at this
      change (x * y)⁻¹ * (y * x) ∈ ⁅(⊤ : Subgroup G), ⊤⁆
      convert this using 1
      group }

/-- A map that is additive in each variable is a bilinear form over `𝔽_p`. -/
lemma exists_bilinear {V : Type*} [AddCommGroup V] (p : ℕ) (hV : ∀ v : V, p • v = 0)
    (f : V → V → ZMod p) (addL : ∀ u u' v, f (u + u') v = f u v + f u' v)
    (addR : ∀ u v v', f u (v + v') = f u v + f u v') :
    ∃ (_ : Module (ZMod p) V) (B : LinearMap.BilinForm (ZMod p) V), ∀ u v, B u v = f u v :=
  let _ : Module (ZMod p) V := AddCommGroup.zmodModule hV
  ⟨_, LinearMap.mk₂ (ZMod p) f addL
    (fun c u v => ZMod.map_smul (AddMonoidHom.mk' (f · v) (addL · · v)) c u) addR
    (fun c u v => ZMod.map_smul (AddMonoidHom.mk' (f u) (addR u)) c v), fun _ _ => rfl⟩

/-- The last paragraph for any pairing `β` of a commutative group `V`, written additively, with values
in a group `C` of prime order `p` generated by `z`: its exponent is an alternating form with trivial
radical. -/
lemma exists_form {V C : Type*} [AddCommGroup V] [Group C] (β : V → V → C)
    (p1 : ∀ u u' v v' : V, β (u + u') v = β u v * β u' v ∧ β u (v + v') = β u v * β u v')
    (p2 : ∀ u : V, β u u = 1) (p3 : ∀ u : V, (∀ v, β u v = 1) → u = 0)
    (p : ℕ) (hp : p.Prime) (hV : ∀ v : V, p • v = 0) (hc : Nat.card C = p)
    (z : C) (hz : zpowers z = ⊤) :
    ∃ (_ : Module (ZMod p) V) (f : LinearMap.BilinForm (ZMod p) V),
      (∀ u v, β u v = z ^ (f u v).val) ∧
      (∀ g : V → V → ZMod p, (∀ u v, β u v = z ^ (g u v).val) → ∀ u v, g u v = f u v) ∧
      f.IsAlt ∧ ∀ u, (∀ v, f u v = 0) → u = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have ord : orderOf z = p := by
    rw [← Nat.card_zpowers, hz, card_top, hc]
  have exists_exp (c : C) : ∃ a : ZMod p, c = z ^ a.val := by
    have : c ∈ zpowers z := hz ▸ mem_top c
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp this
    refine ⟨(n : ZMod p), ?_⟩
    rw [← zpow_natCast, ZMod.val_intCast, ← ord, zpow_mod_orderOf]
  have inj (a b : ZMod p) (e : z ^ a.val = z ^ b.val) : a = b := by
    apply ZMod.val_injective p
    have := pow_inj_mod.mp e
    rwa [ord, Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at this
  have add (a b : ZMod p) : z ^ (a + b).val = z ^ a.val * z ^ b.val := by
    rw [ZMod.val_add, ← pow_add, ← pow_mod_orderOf z (a.val + b.val), ord]
  choose f hf using fun u v => exists_exp (β u v)
  have addR (u v v' : V) : f u (v + v') = f u v + f u v' := inj _ _ (by
    rw [add, ← hf, ← hf, ← hf]; exact (p1 u 0 v v').2)
  have addL (u u' v : V) : f (u + u') v = f u v + f u' v := inj _ _ (by
    rw [add, ← hf, ← hf, ← hf]; exact (p1 u u' v 0).1)
  obtain ⟨M, B, hB⟩ := exists_bilinear p hV f addL addR
  refine ⟨M, B, fun u v => ?_, fun g hg u v => ?_, fun u => ?_, fun u hu => ?_⟩
  · rw [hB]; exact hf u v
  · rw [hB]; exact inj _ _ ((hg u v).symm.trans (hf u v))
  · rw [hB]
    refine inj _ _ ?_
    rw [← hf, p2]; simp
  · refine p3 u fun v => ?_
    rw [hf, (hB u v).symm.trans (hu v)]; simp

/-- grp.pgroups.class-two-commutator-pairing.proof-read-off-the-identities: the pairing is well
defined, multiplicative, alternating, has trivial radical, and its values generate `G'`; if `G / Z(G)`
has exponent dividing `p` and `G'` has order `p`, its exponent with respect to a generator `z` of `G'`
is an alternating bilinear form over `𝔽_p` with trivial radical. -/
theorem commutatorPairing (h : commutator G ≤ center G) :
    (∀ x y : G, (pairing h x y : G) = ⁅x, y⁆) ∧
    (∀ u u' v v' : G ⧸ center G, pairing h (u * u') v = pairing h u v * pairing h u' v ∧
      pairing h u (v * v') = pairing h u v * pairing h u v') ∧
    (∀ u v : G ⧸ center G, pairing h u u = 1 ∧ pairing h v u = (pairing h u v)⁻¹) ∧
    (∀ u : G ⧸ center G, (∀ v, pairing h u v = 1) → u = 1) ∧
    closure {c | ∃ u v, pairing h u v = c} = ⊤ ∧
    (letI := quotientCommGroup h
      ∀ p : ℕ, p.Prime → (∀ v : G ⧸ center G, v ^ p = 1) → Nat.card (commutator G) = p →
      ∀ z : commutator G, zpowers z = ⊤ →
      ∃ (_ : Module (ZMod p) (Additive (G ⧸ center G)))
        (f : LinearMap.BilinForm (ZMod p) (Additive (G ⧸ center G))),
        (∀ u v, pairing h u v = z ^ (f (.ofMul u) (.ofMul v)).val) ∧
        (∀ g : G ⧸ center G → G ⧸ center G → ZMod p,
          (∀ u v, pairing h u v = z ^ (g u v).val) → ∀ u v, g u v = f (.ofMul u) (.ofMul v)) ∧
        f.IsAlt ∧ ∀ u, (∀ v, f u v = 0) → u = 0) := by
  have p1 : ∀ u u' v v' : G ⧸ center G, pairing h (u * u') v = pairing h u v * pairing h u' v ∧
      pairing h u (v * v') = pairing h u v * pairing h u v' := by
    rintro ⟨x⟩ ⟨x'⟩ ⟨y⟩ ⟨y'⟩
    exact ⟨Subtype.ext (mul_left h x x' y), Subtype.ext (mul_right h x y y')⟩
  have p2 : ∀ u v : G ⧸ center G, pairing h u u = 1 ∧ pairing h v u = (pairing h u v)⁻¹ := by
    rintro ⟨x⟩ ⟨y⟩
    exact ⟨Subtype.ext (commutatorElement_self x), Subtype.ext (swap x y).1⟩
  have p3 : ∀ u : G ⧸ center G, (∀ v, pairing h u v = 1) → u = 1 := by
    rintro ⟨x⟩ hx
    refine (QuotientGroup.eq_one_iff x).mpr (mem_center_iff.mpr fun y => ?_)
    exact (commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val (hx (y : G ⧸ center G)))).symm
  refine ⟨fun _ _ => rfl, p1, p2, p3, ?_, ?_⟩
  · have e : Subtype.val '' {c : commutator G | ∃ u v, pairing h u v = c} = commutatorSet G := by
      ext g
      constructor
      · rintro ⟨_, ⟨⟨x⟩, ⟨y⟩, rfl⟩, rfl⟩
        exact ⟨x, y, rfl⟩
      · rintro ⟨x, y, rfl⟩
        exact ⟨pairing h x y, ⟨x, y, rfl⟩, rfl⟩
    apply map_injective (commutator G).subtype_injective
    rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, range_subtype]
    exact (congrArg Subgroup.closure e).trans (commutator_eq_closure G).symm
  · let := quotientCommGroup h
    intro p hp hV hc z hz
    exact exists_form (V := Additive (G ⧸ center G)) (fun u v => pairing h u.toMul v.toMul)
      (fun u u' v v' => p1 u.toMul u'.toMul v.toMul v'.toMul) (fun u => (p2 u.toMul 1).1)
      (fun u hu => p3 u.toMul fun v => hu (.ofMul v)) p hp (fun v => hV v.toMul) hc z hz

end Arche.Lessons.PGroups.ClassTwoCommutators
