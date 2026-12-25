import Arche.Lessons.First.W6Modules.Plane
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WhatARingDoes

/-!
Certificates for the drills of `library/drills/dev.mod.first.action.what-a-ring-does.yaml`.

`AddMonoid.End A` is the ring of additive maps of the abelian group `A`: sums are taken value by value,
and `f * g` does first `g` and then `f`. The clock with `n` hours is `ZMod n`, and the Gaussian integer
`a + bi` is `⟨a, b⟩`. `Module R A` is the type of all ways in which the ring `R` can act on `A`, with `1`
as the identity, and `act m r a` is the product `ra` for the action `m`.
-/

open Arche.Lessons.First.W6Modules.Action Arche.Lessons.First.W6Modules.Numbers
  Arche.Lessons.First.W6Modules.Plane

/-! ### Multiply out -/

/-- The quarter turn `T(x, y) = (-y, x)` of the points of the plane with whole coordinates. -/
def T : AddMonoid.End (ℤ × ℤ) where
  toFun v := (-v.2, v.1)
  map_zero' := rfl
  map_add' v w := by ext <;> simp [add_comm]

theorem T_sq : T ^ 2 = -1 := by
  rw [pow_two]
  exact DFunLike.ext _ _ fun v => rfl

/-- If a map is the integer `n` of the ring of additive maps, then it multiplies all points by `n`, and
by no other integer. -/
theorem multiplies_iff {f : AddMonoid.End (ℤ × ℤ)} {n : ℤ}
    (h : f = (n : AddMonoid.End (ℤ × ℤ))) (k : ℤ) : (∀ v, f v = k • v) ↔ k = n := by
  subst h
  constructor
  · intro H
    have h1 : n * 1 = k * 1 := congrArg Prod.fst (H (1, 0))
    linarith
  · rintro rfl v
    rfl

/-- Drill `dev.mod.first.action.what-a-ring-does/turns-to-numbers`. The maps `(2 + T)(2 - T)`,
`(1 + T)(1 - T)`, `(1 + T)¹²` and `T⁶` multiply all points by `5`, `2`, `-64` and `-1`, and by no other
integer. The steps of the explanation are equations between maps. -/
theorem turns_to_numbers :
    ((∀ x y : ℤ, T (x, y) = (-y, x)) ∧ T ^ 2 = -1) ∧
    ((∀ k : ℤ, (∀ v, ((2 + T) * (2 - T)) v = k • v) ↔ k = 5) ∧
      (∀ k : ℤ, (∀ v, ((1 + T) * (1 - T)) v = k • v) ↔ k = 2) ∧
      (∀ k : ℤ, (∀ v, ((1 + T) ^ 12 : AddMonoid.End (ℤ × ℤ)) v = k • v) ↔ k = -64) ∧
      (∀ k : ℤ, (∀ v, (T ^ 6) v = k • v) ↔ k = -1)) ∧
    ((2 + T) * (2 - T) = 4 - 2 * T + 2 * T - T ^ 2 ∧ (1 + T) * (1 - T) = 1 - T ^ 2 ∧
      (1 + T) ^ 2 = 1 + 2 * T + T ^ 2 ∧ (1 + T) ^ 2 = 2 * T ∧
      T ^ 6 = (T ^ 2) ^ 3 ∧ (1 + T) ^ 12 = (2 * T) ^ 6 ∧ (2 * T) ^ 6 = 64 * T ^ 6) := by
  have e1 : (2 + T) * (2 - T) = 4 - 2 * T + 2 * T - T ^ 2 := by
    have h : T * 2 = 2 * T := (Commute.ofNat_right T 2).eq
    have h4 : (2 * 2 : AddMonoid.End (ℤ × ℤ)) = 4 := by norm_num
    rw [mul_sub, add_mul, add_mul, h, h4, pow_two]; abel
  have e2 : (1 + T) * (1 - T) = 1 - T ^ 2 := by
    rw [mul_sub, mul_one, add_mul, one_mul, pow_two]; abel
  have e3 : (1 + T) ^ 2 = 1 + 2 * T + T ^ 2 := by noncomm_ring
  have e4 : (1 + T) ^ 2 = 2 * T := by rw [e3, T_sq]; abel
  have e5 : T ^ 6 = (T ^ 2) ^ 3 := by rw [← pow_mul]
  have e6 : (1 + T) ^ 12 = (2 * T) ^ 6 := by rw [← e4, ← pow_mul]
  have e7 : (2 * T) ^ 6 = 64 * T ^ 6 := by
    rw [(Commute.ofNat_left 2 T).mul_pow]; norm_num
  refine ⟨⟨fun _ _ => rfl, T_sq⟩, ⟨multiplies_iff ?_, multiplies_iff ?_, multiplies_iff ?_,
    multiplies_iff ?_⟩, e1, e2, e3, e4, e5, e6, e7⟩
  · rw [e1, T_sq, sub_add_cancel]; norm_num
  · rw [e2, T_sq]; norm_num
  · rw [e6, e7, e5, T_sq]; norm_num
  · rw [e5, T_sq]; norm_num

/-- Drill `dev.mod.first.action.what-a-ring-does/laws-for-all-maps`. For arbitrary maps of `ℤ` the laws
`(-f)g = -(fg)`, `(fg)h = f(gh)` and `0f = 0` hold. The laws `f(-g) = -(fg)` and `f0 = 0` fail for
`f(n) = n + 1`, the first with `g(n) = n`. The one holds for all `g` exactly when `f(-u) = -f(u)` for all
`u`, the other exactly when `f(0) = 0`. For additive maps all five hold. -/
theorem laws_for_all_maps :
    ((∀ f g : ℤ → ℤ, (-f) ∘ g = -(f ∘ g)) ∧
      (∀ f g h : ℤ → ℤ, (f ∘ g) ∘ h = f ∘ (g ∘ h)) ∧
      (¬ ∀ f g : ℤ → ℤ, f ∘ (-g) = -(f ∘ g)) ∧
      (∀ f : ℤ → ℤ, (0 : ℤ → ℤ) ∘ f = 0) ∧
      ¬ ∀ f : ℤ → ℤ, f ∘ (0 : ℤ → ℤ) = 0) ∧
    (let s : ℤ → ℤ := fun n => n + 1
     s ∘ (-id) ≠ -(s ∘ id) ∧ s ∘ (0 : ℤ → ℤ) ≠ 0) ∧
    (∀ f : ℤ → ℤ, (∀ g : ℤ → ℤ, f ∘ (-g) = -(f ∘ g)) ↔ ∀ u, f (-u) = -f u) ∧
    (∀ f : ℤ → ℤ, f ∘ (0 : ℤ → ℤ) = 0 ↔ f 0 = 0) ∧
    (∀ f g h : AddMonoid.End ℤ, (-f) * g = -(f * g) ∧ (f * g) * h = f * (g * h) ∧
      f * (-g) = -(f * g) ∧ 0 * f = 0 ∧ f * 0 = 0) := by
  have h3 : (fun n : ℤ => n + 1) ∘ (-id) ≠ -((fun n : ℤ => n + 1) ∘ id) := fun h =>
    absurd (congrFun h 0) (by decide)
  have h5 : (fun n : ℤ => n + 1) ∘ (0 : ℤ → ℤ) ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
  exact ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl, fun h => h3 (h _ _), fun _ => rfl,
      fun h => h5 (h _)⟩, ⟨h3, h5⟩,
    fun f => ⟨fun H u => congrFun (H (fun _ => u)) 0, fun H g => funext fun n => H (g n)⟩,
    fun f => ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩,
    fun f g h => ⟨neg_mul f g, mul_assoc f g h, mul_neg f g, zero_mul f, mul_zero f⟩⟩

/-- The square of a sum in any ring. -/
theorem square_iff {R : Type*} [Ring R] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + a * b + b * a + b ^ 2 ∧
      ((a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 ↔ a * b = b * a) := by
  have e : (a + b) ^ 2 = a ^ 2 + a * b + b * a + b ^ 2 := by noncomm_ring
  refine ⟨e, ?_⟩
  rw [e, two_mul, ← add_assoc, add_left_inj, add_right_inj]
  exact eq_comm

/-- Drill `dev.mod.first.action.what-a-ring-does/square-of-a-sum`. In every ring
`(a + b)² = a² + ab + ba + b²`, and this is `a² + 2ab + b²` if and only if `ab = ba`.
Option 0: in the `2 × 2` matrices over `ℤ` the formula fails for some `a` and `b`.
Option 1: a commutative ring is sufficient; it is not necessary, for the formula holds for `a = b = 1` in
a ring that is not commutative.
Option 3: `a = b` is sufficient; it is not necessary, for the formula holds for `1` and `2` in `ℤ`. -/
theorem square_of_a_sum :
    (∀ (R : Type*) [Ring R] (a b : R), (a + b) ^ 2 = a ^ 2 + a * b + b * a + b ^ 2 ∧
      ((a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 ↔ a * b = b * a)) ∧
    (∃ a b : Matrix (Fin 2) (Fin 2) ℤ, (a + b) ^ 2 ≠ a ^ 2 + 2 * (a * b) + b ^ 2) ∧
    ((∀ (R : Type*) [CommRing R] (a b : R), (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2) ∧
      (∃ c d : Matrix (Fin 2) (Fin 2) ℤ, c * d ≠ d * c) ∧
      (1 + 1 : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = 1 ^ 2 + 2 * (1 * 1) + 1 ^ 2) ∧
    ((∀ (R : Type*) [Ring R] (a b : R), a = b → (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2) ∧
      ((1 + 2 : ℤ) ^ 2 = 1 ^ 2 + 2 * (1 * 2) + 2 ^ 2 ∧ (1 : ℤ) ≠ 2)) := by
  have ne : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 0; 1, 0] ≠
      !![0, 0; 1, 0] * !![0, 1; 0, 0] := by decide
  exact ⟨fun R _ => square_iff, ⟨_, _, fun h => ne ((square_iff _ _).2.1 h)⟩,
    ⟨fun R _ a b => by ring, ⟨_, _, ne⟩, (square_iff _ _).2.2 rfl⟩,
    fun R _ a b h => by subst h; noncomm_ring, by norm_num, by norm_num⟩

/-! ### Two values say everything -/

/-- `f(x, y) = x f(1, 0) + y f(0, 1)` for an additive map of pairs of integers. -/
theorem pair_apply (f : AddMonoid.End (ℤ × ℤ)) (x y : ℤ) :
    f (x, y) = x • f (1, 0) + y • f (0, 1) := by
  rw [← map_zsmul, ← map_zsmul, ← map_add]
  congr 1
  ext <;> simp

/-- The additive map with the values `u` at `(1, 0)` and `v` at `(0, 1)`. -/
def ofValues (u v : ℤ × ℤ) : AddMonoid.End (ℤ × ℤ) where
  toFun a := a.1 • u + a.2 • v
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel

/-- Drill `dev.mod.first.action.what-a-ring-does/columns-of-a-product`. For all additive `f` and `g` with
the given values, `fg` has the value `(2, 7)` at `(1, 0)` and `(1, 5)` at `(0, 1)`. These are the columns
of the matrix with the rows `2, 1` and `7, 5`, which is also the product of the two matrices, and there
are such `f` and `g`. -/
theorem columns_of_a_product :
    (∀ f g : AddMonoid.End (ℤ × ℤ), f (1, 0) = (1, 2) → f (0, 1) = (0, 3) → g (1, 0) = (2, 1) →
      g (0, 1) = (1, 1) → (f * g) (1, 0) = (2, 7) ∧ (f * g) (0, 1) = (1, 5)) ∧
    (!![1, 0; 2, 3] * !![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) = !![2, 1; 7, 5] ∧
    ∃ f g : AddMonoid.End (ℤ × ℤ), f (1, 0) = (1, 2) ∧ f (0, 1) = (0, 3) ∧ g (1, 0) = (2, 1) ∧
      g (0, 1) = (1, 1) := by
  refine ⟨fun f g f1 f2 g1 g2 => ⟨?_, ?_⟩, by decide,
    ofValues (1, 2) (0, 3), ofValues (2, 1) (1, 1), by decide, by decide, by decide, by decide⟩
  · change f (g (1, 0)) = _
    rw [g1, pair_apply, f1, f2]; decide
  · change f (g (0, 1)) = _
    rw [g2, pair_apply, f1, f2]; decide

/-- An additive map of the clock with `n` hours is multiplication by its value at `1`, and this value
may be any hour. -/
def clockEnd (n : ℕ) : AddMonoid.End (ZMod n) ≃ ZMod n where
  toFun f := f 1
  invFun c := AddMonoidHom.mulLeft c
  left_inv f := DFunLike.ext _ _ fun a => (eq_mul_at_one ZMod.intCast_surjective f a).symm
  right_inv c := mul_one c

/-- An additive map of the pairs of bits is known from its values at `(1, 0)` and `(0, 1)`, which may
be any two pairs. -/
def bitsEnd : AddMonoid.End (ZMod 2 × ZMod 2) ≃ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) where
  toFun f := (f (1, 0), f (0, 1))
  invFun u :=
    { toFun := fun a => a.1 • u.1 + a.2 • u.2
      map_zero' := by simp
      map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel }
  left_inv f := DFunLike.ext _ _ fun a => by
    change a.1 • f (1, 0) + a.2 • f (0, 1) = f a
    rw [← ZMod.map_smul f, ← ZMod.map_smul f, ← map_add]
    congr 1
    ext <;> simp
  right_inv u := by
    revert u; decide

/-- Drill `dev.mod.first.action.what-a-ring-does/count-additive-maps`. There are `7`, `6`, `16` and `1`
additive maps. On every clock `f(k) = k f(1)`, the value `f(1)` may be any hour, and so there are `n`
maps for `n` hours. For pairs of bits the values at `(1, 0)` and `(0, 1)` may be any two of the `4` pairs,
and the maps correspond one to one to the `2 × 2` matrices of bits with these columns. -/
theorem count_additive_maps :
    (Nat.card (AddMonoid.End (ZMod 7)) = 7 ∧ Nat.card (AddMonoid.End (ZMod 6)) = 6 ∧
      Nat.card (AddMonoid.End (ZMod 2 × ZMod 2)) = 16 ∧
      ∀ (A : Type*) [AddCommGroup A], (∀ a : A, a = 0) → Nat.card (AddMonoid.End A) = 1) ∧
    (∀ n : ℕ, 1 ≤ n → Nat.card (AddMonoid.End (ZMod n)) = n ∧
      (∀ (f : AddMonoid.End (ZMod n)) (k : ZMod n), f k = k * f 1) ∧
      (∀ c : ZMod n, n • c = 0) ∧ ∀ c : ZMod n, ∃ f : AddMonoid.End (ZMod n), f 1 = c) ∧
    (∀ u v : ZMod 2 × ZMod 2, ∃! f : AddMonoid.End (ZMod 2 × ZMod 2),
      f (1, 0) = u ∧ f (0, 1) = v) ∧
    (Nat.card (ZMod 2 × ZMod 2) = 4 ∧ 4 * 4 = 16) ∧
    Function.Bijective (fun f : AddMonoid.End (ZMod 2 × ZMod 2) =>
      (!![(f (1, 0)).1, (f (0, 1)).1; (f (1, 0)).2, (f (0, 1)).2] :
        Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  have clock : ∀ n : ℕ, Nat.card (AddMonoid.End (ZMod n)) = n := fun n => by
    rw [Nat.card_congr (clockEnd n), Nat.card_zmod]
  have four : Nat.card (ZMod 2 × ZMod 2) = 4 := by rw [Nat.card_prod, Nat.card_zmod]
  refine ⟨⟨clock 7, clock 6, ?_, fun A _ h => ?_⟩, fun n _ => ⟨clock n, fun f k => ?_,
    fun c => ?_, fun c => ⟨(clockEnd n).symm c, (clockEnd n).apply_symm_apply c⟩⟩, fun u v => ?_, ⟨four, by norm_num⟩,
    ⟨fun f g h => ?_, fun M => ?_⟩⟩
  · rw [Nat.card_congr bitsEnd, Nat.card_prod, four]
  · have : Subsingleton (AddMonoid.End A) :=
      ⟨fun f g => DFunLike.ext _ _ fun a => (h _).trans (h _).symm⟩
    exact Nat.card_eq_one_iff_unique.2 ⟨this, ⟨0⟩⟩
  · rw [mul_comm]; exact eq_mul_at_one ZMod.intCast_surjective f k
  · rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · refine ⟨bitsEnd.symm (u, v), ?_, ?_⟩
    · have h := bitsEnd.apply_symm_apply (u, v)
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · rintro f ⟨h1, h2⟩
      exact (Equiv.eq_symm_apply _).2 (Prod.ext h1 h2)
  · have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    exact bitsEnd.injective (Prod.ext (Prod.ext h00 h10) (Prod.ext h01 h11))
  · refine ⟨bitsEnd.symm ((M 0 0, M 1 0), (M 0 1, M 1 1)), ?_⟩
    have h := bitsEnd.apply_symm_apply ((M 0 0, M 1 0), (M 0 1, M 1 1))
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    ext i j
    fin_cases i <;> fin_cases j
    · exact congrArg Prod.fst h1
    · exact congrArg Prod.fst h2
    · exact congrArg Prod.snd h1
    · exact congrArg Prod.snd h2

/-! ### Four laws -/

/-- The four laws of a module for a product `r * a = m r a` of integers. -/
def FourLaws (m : ℤ → ℤ → ℤ) : Prop :=
  (∀ r a b, m r (a + b) = m r a + m r b) ∧ (∀ r s a, m (r + s) a = m r a + m s a) ∧
    (∀ r s a, m (r * s) a = m r (m s a)) ∧ ∀ a, m 1 a = a

/-- Drill `dev.mod.first.action.what-a-ring-does/which-rule-is-an-action`. Of the four rules only
`r * a = ra` obeys the four laws. For `r * a = a`, `r * a = r²a` and `r * a = |r|a` the law
`(r + s) * a = r * a + s * a` fails, for every `a ≠ 0`: the two sides are `a` and `2a` for all `r` and `s`,
then `4a` and `2a` for `r = s = 1`, then `0` and `2a` for `r = 1` and `s = -1`. The other three laws hold for
these three rules. -/
theorem which_rule_is_an_action :
    (¬ FourLaws (fun _ a => a) ∧ FourLaws (fun r a => r * a) ∧
      ¬ FourLaws (fun r a => r ^ 2 * a) ∧ ¬ FourLaws (fun r a => |r| * a)) ∧
    (let t : ℤ → ℤ → ℤ := fun _ a => a
     (∀ r s a, t (r + s) a = a ∧ t r a + t s a = 2 * a) ∧
      (∀ r s a, a ≠ 0 → t (r + s) a ≠ t r a + t s a) ∧
      (∀ r a b, t r (a + b) = t r a + t r b) ∧ (∀ r s a, t (r * s) a = t r (t s a)) ∧
      ∀ a, t 1 a = a) ∧
    (let q : ℤ → ℤ → ℤ := fun r a => r ^ 2 * a
     (∀ a, q (1 + 1) a = 4 * a ∧ q 1 a + q 1 a = 2 * a) ∧
      (∀ a, a ≠ 0 → q (1 + 1) a ≠ q 1 a + q 1 a) ∧
      (∀ r a b, q r (a + b) = q r a + q r b) ∧ (∀ r s a, q (r * s) a = q r (q s a)) ∧
      ∀ a, q 1 a = a) ∧
    (let v : ℤ → ℤ → ℤ := fun r a => |r| * a
     (∀ a, v (1 + -1) a = 0 ∧ v 1 a + v (-1) a = 2 * a) ∧
      (∀ a, a ≠ 0 → v (1 + -1) a ≠ v 1 a + v (-1) a) ∧
      (∀ r a b, v r (a + b) = v r a + v r b) ∧ (∀ r s a, v (r * s) a = v r (v s a)) ∧
      ∀ a, v 1 a = a) := by
  have q1 : ∀ a : ℤ, (1 + 1) ^ 2 * a = 4 * a ∧ 1 ^ 2 * a + 1 ^ 2 * a = 2 * a :=
    fun a => ⟨by ring, by ring⟩
  have v1 : ∀ a : ℤ, |(1 + -1 : ℤ)| * a = 0 ∧ |(1 : ℤ)| * a + |(-1 : ℤ)| * a = 2 * a :=
    fun a => ⟨by simp, by rw [abs_neg, abs_one]; ring⟩
  refine ⟨⟨fun h => ?_, ⟨mul_add, add_mul, mul_assoc, one_mul⟩, fun h => ?_, fun h => ?_⟩,
    ⟨fun _ _ a => ⟨rfl, (two_mul a).symm⟩, fun _ _ a ha h => ha (left_eq_add.1 h),
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩,
    ⟨q1, fun a ha h => ha ?_, fun r a b => mul_add _ a b,
      fun r s a => by change (r * s) ^ 2 * a = r ^ 2 * (s ^ 2 * a); ring,
      fun a => by change 1 ^ 2 * a = a; ring⟩,
    v1, fun a ha h => ha ?_, fun r a b => mul_add _ a b,
    fun r s a => by change |r * s| * a = |r| * (|s| * a); rw [abs_mul, mul_assoc],
    fun a => by change |(1 : ℤ)| * a = a; rw [abs_one, one_mul]⟩
  · exact absurd (h.2.1 1 1 1) (by decide)
  · exact absurd (h.2.1 1 1 1) (by decide)
  · exact absurd (h.2.1 1 (-1) 1) (by decide)
  · have := (q1 a).1.symm.trans (h.trans (q1 a).2)
    omega
  · have := (v1 a).1.symm.trans (h.trans (v1 a).2)
    omega

/-- Drill `dev.mod.first.action.what-a-ring-does/which-law-fails`. For the rule `(a + bi) * n = an` the first,
the second and the fourth law of a module hold, and the third fails: `i * (i * n) = 0`, but `i · i = -1` and
`(-1) * n = -n`, which differ for every `n ≠ 0`. In every action of the Gaussian integers on the group of
integers `i` would act as multiplication by an integer `c` with `c² = -1`. There is no such `c`, and so there is
no such action. -/
theorem which_law_fails :
    let p : GaussianInt → ℤ → ℤ := fun r n => r.re * n
    (∀ a b n : ℤ, p ⟨a, b⟩ n = a * n) ∧
    ((∀ r m n, p r (m + n) = p r m + p r n) ∧ (∀ r s n, p (r + s) n = p r n + p s n) ∧
      (¬ ∀ r s n, p (r * s) n = p r (p s n)) ∧ ∀ n, p 1 n = n) ∧
    ((∀ n, p ⟨0, 1⟩ n = 0 ∧ p ⟨0, 1⟩ (p ⟨0, 1⟩ n) = 0) ∧
      (⟨0, 1⟩ * ⟨0, 1⟩ : GaussianInt) = -1 ∧ (∀ n, p (-1) n = -n) ∧
      ∀ n, n ≠ 0 → p (⟨0, 1⟩ * ⟨0, 1⟩) n ≠ p ⟨0, 1⟩ (p ⟨0, 1⟩ n)) ∧
    ((∀ m : Module GaussianInt ℤ, ∃ c : ℤ, c ^ 2 = -1 ∧ ∀ n, act m ⟨0, 1⟩ n = c * n) ∧
      (¬ ∃ c : ℤ, c ^ 2 = -1) ∧ IsEmpty (Module GaussianInt ℤ)) := by
  intro p
  have i0 : ∀ n, p ⟨0, 1⟩ n = 0 := fun n => zero_mul n
  have ii : (⟨0, 1⟩ * ⟨0, 1⟩ : GaussianInt) = -1 := by decide
  have neg : ∀ n, p (-1) n = -n := fun n => neg_one_mul n
  have ne : ∀ n, n ≠ 0 → p (⟨0, 1⟩ * ⟨0, 1⟩) n ≠ p ⟨0, 1⟩ (p ⟨0, 1⟩ n) := fun n hn h => by
    rw [ii, neg, i0] at h
    exact hn (neg_eq_zero.1 h)
  have root : ∀ m : Module GaussianInt ℤ, ∃ c : ℤ, c ^ 2 = -1 ∧ ∀ n, act m ⟨0, 1⟩ n = c * n := by
    intro m
    have hs : Function.Surjective (Int.cast : ℤ → ℤ) := fun k => ⟨k, rfl⟩
    have h := (turnEquiv hs (gaussEquiv ℤ m)).2
    exact ⟨_, (pow_two _).trans h, eq_mul_at_one hs (gaussEquiv ℤ m).1⟩
  have none : ¬ ∃ c : ℤ, c ^ 2 = -1 := fun ⟨c, hc⟩ => by nlinarith [sq_nonneg c]
  exact ⟨fun _ _ _ => rfl, ⟨fun r => mul_add r.re, fun r s => add_mul r.re s.re,
      fun h => ne 1 one_ne_zero (h _ _ _), one_mul⟩,
    ⟨fun n => ⟨i0 n, i0 _⟩, ii, neg, ne⟩, root, none,
    ⟨fun m => none ((root m).imp fun _ h => h.1)⟩⟩

/-! ### Count the ways -/

/-- The ways in which the Gaussian integers can act on the clock with `n` hours, and the hours `c` with
`c² = -1`: to an action belongs the `c` by which `i` multiplies. -/
def waysEquiv (n : ℕ) : Module GaussianInt (ZMod n) ≃ {c : ZMod n // c * c = -1} :=
  (gaussEquiv (ZMod n)).trans (turnEquiv ZMod.intCast_surjective)

/-- Drill `dev.mod.first.action.what-a-ring-does/ways-for-gaussian-integers`. The Gaussian integers can act
on the clocks with `2`, `7`, `10` and `13` hours in `1`, `0`, `2` and `2` ways. For every `n` the element `i`
acts as multiplication by some `c` with `c² = -1`, and each such `c` belongs to exactly one action. These `c`
are `1` for `n = 2`, none for `n = 7`, where the squares are `0, 1, 2, 4` and `-1 = 6`, then `3` and `7` for
`n = 10`, where `-1 = 9`, and `5` and `8` for `n = 13`, where `-1 = 12`. -/
theorem ways_for_gaussian_integers :
    (Nat.card (Module GaussianInt (ZMod 2)) = 1 ∧ Nat.card (Module GaussianInt (ZMod 7)) = 0 ∧
      Nat.card (Module GaussianInt (ZMod 10)) = 2 ∧
      Nat.card (Module GaussianInt (ZMod 13)) = 2) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ e : Module GaussianInt (ZMod n) ≃ {c : ZMod n // c * c = -1},
      ∀ m a, act m ⟨0, 1⟩ a = (e m).1 * a) ∧
    ((∀ c : ZMod 2, c * c = -1 ↔ c = 1) ∧ (-1 : ZMod 2) = 1) ∧
    ((∀ b : ZMod 7, (∃ c, c * c = b) ↔ b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 4) ∧ (-1 : ZMod 7) = 6 ∧
      ∀ c : ZMod 7, c * c ≠ -1) ∧
    ((∀ c : ZMod 10, c * c = -1 ↔ c = 3 ∨ c = 7) ∧ (-1 : ZMod 10) = 9 ∧ 7 ^ 2 = 49 ∧
      49 % 10 = 9) ∧
    ((∀ c : ZMod 13, c * c = -1 ↔ c = 5 ∨ c = 8) ∧ (-1 : ZMod 13) = 12 ∧ 5 ^ 2 = 25 ∧
      25 % 13 = 12 ∧ 8 ^ 2 = 64 ∧ 64 % 13 = 12) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun n _ => ⟨waysEquiv n, fun m a =>
      eq_mul_at_one ZMod.intCast_surjective (gaussEquiv _ m).1 a⟩,
    by decide, by decide, by decide, by decide⟩ <;>
  · rw [Nat.card_congr (waysEquiv _), Nat.card_eq_fintype_card]
    decide

/-- Drill `dev.mod.first.action.what-a-ring-does/finite-group-and-fractions`. No finite abelian group with
more than one element can be a vector space over `ℚ`. In a finite group every `a` has `na = 0` for some
`n ≥ 1`, and in a vector space over `ℚ` this gives `a = 0`. -/
theorem finite_group_and_fractions :
    (∀ (A : Type*) [AddCommGroup A] [Finite A] [Nontrivial A], IsEmpty (Module ℚ A)) ∧
    (∀ (A : Type*) [AddCommGroup A] [Finite A] (a : A), ∃ n : ℕ, 1 ≤ n ∧ n • a = 0) ∧
    (∀ (A : Type*) [AddCommGroup A] [Module ℚ A] (n : ℕ) (a : A), 1 ≤ n → n • a = 0 →
      a = (1 / n : ℚ) • (n • a) ∧ a = 0) := by
  refine ⟨fun A _ _ _ => ⟨fun m => ?_⟩, fun A _ _ a => ?_, fun A _ _ n a hn h => ?_⟩
  · obtain ⟨a, ha⟩ := exists_ne (0 : A)
    have hn := addOrderOf_pos a
    have hn0 : (addOrderOf a : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    apply ha
    rw [← one_smul ℚ a, ← one_div_mul_cancel hn0, mul_smul, Nat.cast_smul_eq_nsmul,
      addOrderOf_nsmul_eq_zero, smul_zero]
  · exact ⟨addOrderOf a, addOrderOf_pos a, addOrderOf_nsmul_eq_zero a⟩
  · have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have e : a = (1 / n : ℚ) • (n • a) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, one_div_mul_cancel hn0, one_smul]
    exact ⟨e, by rw [e, h, smul_zero]⟩

/-! ### Closed under a turn -/

/-- The quarter turn on `Col`, where the pair `(x, y)` is `![x, y]`. -/
def turn (v : Col) : Col := ![-v 1, v 0]

/-- The subgroup of all `(x, y)` with `x` and `y` divisible by `3`. -/
def bothThree : AddSubgroup Col where
  carrier := {v | 3 ∣ v 0 ∧ 3 ∣ v 1}
  zero_mem' := ⟨dvd_zero 3, dvd_zero 3⟩
  add_mem' hv hw := ⟨dvd_add hv.1 hw.1, dvd_add hv.2 hw.2⟩
  neg_mem' hv := ⟨(dvd_neg).2 hv.1, (dvd_neg).2 hv.2⟩

/-- The subgroup of all `(x, y)` with `x - y` divisible by `3`. -/
def differenceThree : AddSubgroup Col where
  carrier := {v | 3 ∣ v 0 - v 1}
  zero_mem' := by simp
  add_mem' {v w} hv hw := by
    change 3 ∣ (v 0 + w 0) - (v 1 + w 1)
    have h1 : 3 ∣ v 0 - v 1 := hv
    have h2 : 3 ∣ w 0 - w 1 := hw
    omega
  neg_mem' {v} hv := by
    change 3 ∣ -v 0 - -v 1
    have h1 : 3 ∣ v 0 - v 1 := hv
    omega

/-- The subgroup of all `(x, y)` with `y` even. -/
def secondEven : AddSubgroup Col where
  carrier := {v | Even (v 1)}
  zero_mem' := ⟨0, rfl⟩
  add_mem' hv hw := Even.add hv hw
  neg_mem' hv := Even.neg hv

/-- The subgroup of all `(x, y)` with `x + 2y` divisible by `5`. -/
def byFive : AddSubgroup Col where
  carrier := {v | 5 ∣ v 0 + 2 * v 1}
  zero_mem' := by simp
  add_mem' {v w} hv hw := by
    change 5 ∣ (v 0 + w 0) + 2 * (v 1 + w 1)
    have h1 : 5 ∣ v 0 + 2 * v 1 := hv
    have h2 : 5 ∣ w 0 + 2 * w 1 := hw
    omega
  neg_mem' {v} hv := by
    change 5 ∣ -v 0 + 2 * -v 1
    have h1 : 5 ∣ v 0 + 2 * v 1 := hv
    omega

/-- Drill `dev.mod.first.action.what-a-ring-does/kept-by-the-turn`. All four sets are subgroups. The quarter
turn maps the first and the third into themselves. It does not do so with the second, which contains `(1, 0)` but
not `(0, 1)`, nor with the fourth, which contains `(1, 1)` but not `(-1, 1)`. A subgroup is kept by the turn
exactly when it is a submodule for the action of the Gaussian integers with `i` as the quarter turn, so the first
and the third are submodules. -/
theorem kept_by_the_turn :
    ((∀ x y : ℤ, ![x, y] ∈ bothThree ↔ 3 ∣ x ∧ 3 ∣ y) ∧
      (∀ x y : ℤ, ![x, y] ∈ secondEven ↔ Even y) ∧
      (∀ x y : ℤ, ![x, y] ∈ byFive ↔ 5 ∣ x + 2 * y) ∧
      (∀ x y : ℤ, ![x, y] ∈ differenceThree ↔ 3 ∣ x - y) ∧
      ∀ x y : ℤ, turn ![x, y] = ![-y, x]) ∧
    (Set.MapsTo turn bothThree bothThree ∧ ¬ Set.MapsTo turn secondEven secondEven ∧
      Set.MapsTo turn byFive byFive ∧ ¬ Set.MapsTo turn differenceThree differenceThree) ∧
    ((∀ x y : ℤ, 3 ∣ x ∧ 3 ∣ y → 3 ∣ -y ∧ 3 ∣ x) ∧
      (∀ x y : ℤ, -y + 2 * x = 2 * (x + 2 * y) - 5 * y) ∧
      (turn ![1, 0] = ![0, 1] ∧ ![1, 0] ∈ secondEven ∧ ![0, 1] ∉ secondEven) ∧
      turn ![1, 1] = ![-1, 1] ∧ ![1, 1] ∈ differenceThree ∧ ![-1, 1] ∉ differenceThree) ∧
    ((∀ v, act gauss ⟨0, 1⟩ v = turn v) ∧
      (∀ H : AddSubgroup Col, IsSub gauss (H : Set Col) ↔ Set.MapsTo turn H H) ∧
      IsSub gauss (bothThree : Set Col) ∧ IsSub gauss (byFive : Set Col)) := by
  have t : turn ![1, 0] = ![0, 1] := by decide
  have u : turn ![1, 1] = ![-1, 1] := by decide
  have a1 : ![1, 0] ∈ secondEven := ⟨0, rfl⟩
  have a2 : ![0, 1] ∉ secondEven := fun h => absurd (show Even (1 : ℤ) from h) (by decide)
  have b1 : ![1, 1] ∈ differenceThree := dvd_zero 3
  have b2 : ![-1, 1] ∉ differenceThree := fun h =>
    absurd (show (3 : ℤ) ∣ -1 - 1 from h) (by decide)
  have three : Set.MapsTo turn bothThree bothThree := fun v hv => ⟨(dvd_neg).2 hv.2, hv.1⟩
  have five : Set.MapsTo turn byFive byFive := fun v hv => by
    change 5 ∣ -v 1 + 2 * v 0
    have h1 : 5 ∣ v 0 + 2 * v 1 := hv
    omega
  refine ⟨⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ _ => rfl⟩,
    ⟨three, fun h => a2 (t ▸ h a1), five, fun h => b2 (u ▸ h b1)⟩,
    ⟨fun x y h => ⟨(dvd_neg).2 h.2, h.1⟩, fun x y => by ring, ⟨t, a1, a2⟩, u, b1, b2⟩,
    fun v => ?_, gauss_sub, (gauss_sub bothThree).2 three, (gauss_sub byFive).2 five⟩
  rw [act_gaussCol]
  ext i; fin_cases i <;> simp [turn]

/-- An additive map of pairs that is given by the matrix with the rows `a, b` and `c, d`. -/
def lin (a b c d : ℤ) : AddMonoid.End (ℤ × ℤ) where
  toFun v := (a * v.1 + b * v.2, c * v.1 + d * v.2)
  map_zero' := by simp
  map_add' v w := by ext <;> simp <;> ring

/-- An additive map commutes with the quarter turn if and only if `f(0, 1)` is the turn of `f(1, 0)`. -/
theorem commutes_iff (f : AddMonoid.End (ℤ × ℤ)) :
    (∀ v, f (T v) = T (f v)) ↔ f (0, 1) = T (f (1, 0)) := by
  refine ⟨fun h => h (1, 0), fun h => ?_⟩
  rintro ⟨x, y⟩
  have h2 : T (f (0, 1)) = -f (1, 0) := by
    rw [h]; rfl
  change f (-y, x) = _
  rw [pair_apply f, pair_apply f x y, map_add, map_zsmul, map_zsmul, h2, ← h]
  module

/-- Drill `dev.mod.first.action.what-a-ring-does/commutes-with-the-turn`. All four maps are additive. The
second and the third commute with the quarter turn; the first and the last do not, as one sees at `(1, 0)`. An
additive `f` commutes with the turn if and only if `f(0, 1)` is the turn of `f(1, 0)`, and if and only if it is
`(x, y) ↦ (ax - by, bx + ay)`, where `(a, b) = f(1, 0)`. This is multiplication of `x + yi` by `a + bi`, with
`1 + i` for the second map and `3` for the third. -/
theorem commutes_with_the_turn :
    let f₀ := lin 0 1 1 0
    let f₁ := lin 1 (-1) 1 1
    let f₂ := lin 3 0 0 3
    let f₃ := lin 1 0 0 0
    (∀ x y : ℤ, f₀ (x, y) = (y, x) ∧ f₁ (x, y) = (x - y, x + y) ∧ f₂ (x, y) = (3 * x, 3 * y) ∧
      f₃ (x, y) = (x, 0) ∧ T (x, y) = (-y, x)) ∧
    ((¬ ∀ v, f₀ (T v) = T (f₀ v)) ∧ (∀ v, f₁ (T v) = T (f₁ v)) ∧ (∀ v, f₂ (T v) = T (f₂ v)) ∧
      ¬ ∀ v, f₃ (T v) = T (f₃ v)) ∧
    (f₀ (T (1, 0)) ≠ T (f₀ (1, 0)) ∧ f₃ (T (1, 0)) ≠ T (f₃ (1, 0))) ∧
    (∀ f : AddMonoid.End (ℤ × ℤ), ((∀ v, f (T v) = T (f v)) ↔ f (0, 1) = T (f (1, 0))) ∧
      ∀ a b : ℤ, f (1, 0) = (a, b) →
        ((∀ v, f (T v) = T (f v)) ↔ ∀ x y, f (x, y) = (a * x - b * y, b * x + a * y))) ∧
    (∀ a b x y : ℤ, (⟨a, b⟩ * ⟨x, y⟩ : GaussianInt) = ⟨a * x - b * y, b * x + a * y⟩) ∧
    (f₁ (1, 0) = (1, 1) ∧ f₂ (1, 0) = (3, 0)) ∧
    (f₀ (0, 1) ≠ T (f₀ (1, 0)) ∧ f₃ (0, 1) ≠ T (f₃ (1, 0))) := by
  intro f₀ f₁ f₂ f₃
  have n0 : f₀ (T (1, 0)) ≠ T (f₀ (1, 0)) := by decide
  have n3 : f₃ (T (1, 0)) ≠ T (f₃ (1, 0)) := by decide
  refine ⟨fun x y => ?_, ⟨fun h => n0 (h _), (commutes_iff f₁).2 (by decide),
    (commutes_iff f₂).2 (by decide), fun h => n3 (h _)⟩, ⟨n0, n3⟩,
    fun f => ⟨commutes_iff f, fun a b hf => ?_⟩, fun a b x y => ?_, by decide, by decide⟩
  · have e : ∀ a b c d : ℤ, lin a b c d (x, y) = (a * x + b * y, c * x + d * y) :=
      fun _ _ _ _ => rfl
    refine ⟨(e _ _ _ _).trans ?_, (e _ _ _ _).trans ?_, (e _ _ _ _).trans ?_,
      (e _ _ _ _).trans ?_, rfl⟩ <;> ext <;> simp [sub_eq_add_neg]
  · rw [commutes_iff]
    constructor
    · intro h x y
      rw [pair_apply f, h, hf]
      change (x * a + y * -b, x * b + y * a) = _
      ext <;> ring
    · intro h
      rw [h, hf]
      change _ = (-b, a)
      ext <;> ring
  · ext
    · change a * x + -1 * b * y = _
      ring
    · change a * y + b * x = _
      ring

/-! ### Look at `1` -/

/-- Drill `dev.mod.first.action.what-a-ring-does/which-multiplication`. The second map is multiplication by `i`
and the fourth by `1 + 2i`. The first and the third are not multiplication by any Gaussian integer. The first sends
`1` to `i`, so this could only be `i`, but it sends `i` to `1`, and `i · i = -1`. The third sends `1` to `1`, so this
could only be `1`, but it sends `i` to `0`. In every ring, if `f(z) = rz` for all
`z`, then `r = f(1)`. -/
theorem which_multiplication :
    let f₀ : GaussianInt → GaussianInt := fun z => ⟨z.im, z.re⟩
    let f₁ : GaussianInt → GaussianInt := fun z => ⟨-z.im, z.re⟩
    let f₂ : GaussianInt → GaussianInt := fun z => ⟨z.re, 0⟩
    let f₃ : GaussianInt → GaussianInt := fun z => ⟨z.re - 2 * z.im, 2 * z.re + z.im⟩
    ((¬ ∃ r, ∀ z, f₀ z = r * z) ∧ (∃ r, ∀ z, f₁ z = r * z) ∧ (¬ ∃ r, ∀ z, f₂ z = r * z) ∧
      ∃ r, ∀ z, f₃ z = r * z) ∧
    (∀ (R : Type*) [Ring R] (f : R → R) (r : R), (∀ z, f z = r * z) → r = f 1) ∧
    (f₀ 1 = ⟨0, 1⟩ ∧ f₁ 1 = ⟨0, 1⟩ ∧ f₂ 1 = 1 ∧ f₃ 1 = ⟨1, 2⟩) ∧
    (f₀ ⟨0, 1⟩ = 1 ∧ (⟨0, 1⟩ * ⟨0, 1⟩ : GaussianInt) = -1 ∧ f₂ ⟨0, 1⟩ = 0) ∧
    ((∀ z, f₁ z = ⟨0, 1⟩ * z) ∧ ∀ z, f₃ z = ⟨1, 2⟩ * z) := by
  intro f₀ f₁ f₂ f₃
  have test : ∀ (f : GaussianInt → GaussianInt), f ⟨0, 1⟩ ≠ f 1 * ⟨0, 1⟩ →
      ¬ ∃ r, ∀ z, f z = r * z := by
    rintro f hi ⟨r, hr⟩
    exact hi (by rw [hr 1, mul_one, hr])
  have m1 : ∀ z, f₁ z = ⟨0, 1⟩ * z := fun z => by
    ext
    · change -z.im = 0 * z.re + -1 * 1 * z.im
      ring
    · change z.re = 0 * z.im + 1 * z.re
      ring
  have m3 : ∀ z, f₃ z = ⟨1, 2⟩ * z := fun z => by
    ext
    · change z.re - 2 * z.im = 1 * z.re + -1 * 2 * z.im
      ring
    · change 2 * z.re + z.im = 1 * z.im + 2 * z.re
      ring
  exact ⟨⟨test f₀ (by decide), ⟨_, m1⟩, test f₂ (by decide), ⟨_, m3⟩⟩,
    fun R _ f r h => by rw [h, mul_one], by decide, by decide, m1, m3⟩

/-- The set `{0, 4}` on the clock with eight hours. It is closed under sums, negatives and products, and so it
satisfies all laws of a ring except that it need not have an identity. -/
def zeroFour : NonUnitalSubring (ZMod 8) where
  carrier := {0, 4}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp; decide
  neg_mem' := by
    rintro a (rfl | rfl) <;> simp; decide
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp; decide

/-- Drill `dev.mod.first.action.what-a-ring-does/without-an-identity`. In `{0, 4}` on the clock with eight hours,
a ring except that it has no identity, the different elements `0` and `4` give the same map, for both multiply
everything to `0`. With an identity, and even with an element `e` such that `re = r` for all `r`, different elements
give different maps. -/
theorem without_an_identity :
    (¬ ∀ (R : Type) [NonUnitalRing R] (r s : R), r ≠ s → (fun x => r * x) ≠ fun x => s * x) ∧
    ((∀ a : ZMod 8, a ∈ zeroFour ↔ a = 0 ∨ a = 4) ∧
      ((4 + 4 : ZMod 8) = 0 ∧ (4 * 4 : ZMod 8) = 0) ∧
      (∀ x y : zeroFour, x * y = 0) ∧ ¬ ∃ e : zeroFour, ∀ x, e * x = x) ∧
    (∀ (R : Type*) [NonUnitalRing R] (e : R), (∀ r, r * e = r) →
      ∀ r s : R, r ≠ s → (fun x => r * x) ≠ fun x => s * x) := by
  have zero : ∀ x y : zeroFour, x * y = 0 := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    apply Subtype.ext
    change x * y = 0
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  have ne : (0 : zeroFour) ≠ ⟨4, Or.inr rfl⟩ := fun h =>
    absurd (congrArg Subtype.val h) (show (0 : ZMod 8) ≠ 4 by decide)
  refine ⟨fun h => h zeroFour 0 ⟨4, Or.inr rfl⟩ ne (funext fun x => ?_),
    ⟨fun _ => Iff.rfl, by decide, zero, ?_⟩, fun R _ e he r s hrs h => hrs ?_⟩
  · rw [zero, zero]
  · rintro ⟨e, he⟩
    exact ne ((zero e _).symm.trans (he _))
  · rw [← he r, ← he s]
    exact congrFun h e

end Arche.Drills.Items.WhatARingDoes
