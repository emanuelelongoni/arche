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
`(1 + T)(1 - T)`, `(1 + T)⁴` and `T⁶` multiply all points by `5`, `2`, `-4` and `-1`, and by no other
integer. The steps of the explanation are equations between maps. -/
theorem turns_to_numbers :
    ((∀ x y : ℤ, T (x, y) = (-y, x)) ∧ T ^ 2 = -1) ∧
    ((∀ k : ℤ, (∀ v, ((2 + T) * (2 - T)) v = k • v) ↔ k = 5) ∧
      (∀ k : ℤ, (∀ v, ((1 + T) * (1 - T)) v = k • v) ↔ k = 2) ∧
      (∀ k : ℤ, (∀ v, ((1 + T) ^ 4 : AddMonoid.End (ℤ × ℤ)) v = k • v) ↔ k = -4) ∧
      (∀ k : ℤ, (∀ v, (T ^ 6) v = k • v) ↔ k = -1)) ∧
    ((2 + T) * (2 - T) = 4 - 2 * T + 2 * T - T ^ 2 ∧ (1 + T) * (1 - T) = 1 - T ^ 2 ∧
      (1 + T) ^ 2 = 1 + 2 * T + T ^ 2 ∧ (1 + T) ^ 2 = 2 * T ∧ (1 + T) ^ 4 = 4 * T ^ 2 ∧
      T ^ 6 = (T ^ 2) ^ 3) := by
  have e1 : (2 + T) * (2 - T) = 4 - 2 * T + 2 * T - T ^ 2 := by
    have h : T * 2 = 2 * T := (Commute.ofNat_right T 2).eq
    have h4 : (2 * 2 : AddMonoid.End (ℤ × ℤ)) = 4 := by norm_num
    rw [mul_sub, add_mul, add_mul, h, h4, pow_two]; abel
  have e2 : (1 + T) * (1 - T) = 1 - T ^ 2 := by
    rw [mul_sub, mul_one, add_mul, one_mul, pow_two]; abel
  have e3 : (1 + T) ^ 2 = 1 + 2 * T + T ^ 2 := by noncomm_ring
  have e4 : (1 + T) ^ 2 = 2 * T := by rw [e3, T_sq]; abel
  have e5 : (1 + T) ^ 4 = 4 * T ^ 2 := by
    have h : (1 + T) ^ 4 = ((1 + T) ^ 2) ^ 2 := by rw [← pow_mul]
    rw [h, e4]; noncomm_ring
  have e6 : T ^ 6 = (T ^ 2) ^ 3 := by rw [← pow_mul]
  refine ⟨⟨fun _ _ => rfl, T_sq⟩, ⟨multiplies_iff ?_, multiplies_iff ?_, multiplies_iff ?_,
    multiplies_iff ?_⟩, e1, e2, e3, e4, e5, e6⟩
  · rw [e1, T_sq, sub_add_cancel]; norm_num
  · rw [e2, T_sq]; norm_num
  · rw [e5, T_sq]; norm_num
  · rw [e6, T_sq]; norm_num

/-- Drill `dev.mod.first.action.what-a-ring-does/laws-for-all-maps`. For arbitrary maps of `ℤ` the laws
`(f + g)h = fh + gh`, `(fg)h = f(gh)` and `0f = 0` hold. The laws `f(g + h) = fg + fh` and `f0 = 0` fail
for `f(n) = n + 1`, the first with `g(n) = h(n) = n`. The one holds for all `g` and `h` exactly when `f`
respects sums, the other exactly when `f(0) = 0`. For additive maps all five hold. -/
theorem laws_for_all_maps :
    ((∀ f g h : ℤ → ℤ, (f + g) ∘ h = f ∘ h + g ∘ h) ∧
      (∀ f g h : ℤ → ℤ, (f ∘ g) ∘ h = f ∘ (g ∘ h)) ∧
      (¬ ∀ f g h : ℤ → ℤ, f ∘ (g + h) = f ∘ g + f ∘ h) ∧
      (∀ f : ℤ → ℤ, (0 : ℤ → ℤ) ∘ f = 0) ∧
      ¬ ∀ f : ℤ → ℤ, f ∘ (0 : ℤ → ℤ) = 0) ∧
    (let s : ℤ → ℤ := fun n => n + 1
     s ∘ (id + id) ≠ s ∘ id + s ∘ id ∧ s ∘ (0 : ℤ → ℤ) ≠ 0) ∧
    (∀ f : ℤ → ℤ, (∀ g h : ℤ → ℤ, f ∘ (g + h) = f ∘ g + f ∘ h) ↔ ∀ u v, f (u + v) = f u + f v) ∧
    (∀ f : ℤ → ℤ, f ∘ (0 : ℤ → ℤ) = 0 ↔ f 0 = 0) ∧
    (∀ f g h : AddMonoid.End ℤ, (f + g) * h = f * h + g * h ∧ (f * g) * h = f * (g * h) ∧
      f * (g + h) = f * g + f * h ∧ 0 * f = 0 ∧ f * 0 = 0) := by
  have h3 : (fun n : ℤ => n + 1) ∘ (id + id) ≠
      (fun n : ℤ => n + 1) ∘ id + (fun n : ℤ => n + 1) ∘ id := fun h =>
    absurd (congrFun h 0) (by decide)
  have h5 : (fun n : ℤ => n + 1) ∘ (0 : ℤ → ℤ) ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
  exact ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun h => h3 (h _ _ _), fun _ => rfl,
      fun h => h5 (h _)⟩, ⟨h3, h5⟩,
    fun f => ⟨fun H u v => congrFun (H (fun _ => u) (fun _ => v)) 0,
      fun H g h => funext fun n => H (g n) (h n)⟩,
    fun f => ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩,
    fun f g h => ⟨add_mul f g h, mul_assoc f g h, mul_add f g h, zero_mul f, mul_zero f⟩⟩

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
`r * a = ra` obeys the four laws. For `r * a = a` and `r * a = r²a` the law `(r + s) * a = r * a + s * a`
fails, already for `r = s = 1` and every `a ≠ 0`, where the two sides are `a` and `2a`, and `4a` and `2a`;
the other three laws hold. For `r * a = 0` the first three laws hold, and `1 * a = a` fails for every
`a ≠ 0`. -/
theorem which_rule_is_an_action :
    (¬ FourLaws (fun _ a => a) ∧ FourLaws (fun r a => r * a) ∧
      ¬ FourLaws (fun r a => r ^ 2 * a) ∧ ¬ FourLaws (fun _ _ => 0)) ∧
    (let t : ℤ → ℤ → ℤ := fun _ a => a
     (∀ r s a, t r a + t s a = 2 * a) ∧ (∀ r s a, a ≠ 0 → t (r + s) a ≠ t r a + t s a) ∧
      (∀ r a b, t r (a + b) = t r a + t r b) ∧ (∀ r s a, t (r * s) a = t r (t s a)) ∧
      ∀ a, t 1 a = a) ∧
    ((∀ a : ℤ, (1 + 1) ^ 2 * a = 4 * a ∧ 1 ^ 2 * a + 1 ^ 2 * a = 2 * a) ∧
      (∀ a : ℤ, a ≠ 0 → 4 * a ≠ 2 * a) ∧
      (∀ r a b : ℤ, r ^ 2 * (a + b) = r ^ 2 * a + r ^ 2 * b) ∧
      (∀ r s a : ℤ, (r * s) ^ 2 * a = r ^ 2 * (s ^ 2 * a)) ∧ ∀ a : ℤ, 1 ^ 2 * a = a) ∧
    (let z : ℤ → ℤ → ℤ := fun _ _ => 0
     (∀ r a b, z r (a + b) = z r a + z r b) ∧ (∀ r s a, z (r + s) a = z r a + z s a) ∧
      (∀ r s a, z (r * s) a = z r (z s a)) ∧ ∀ a, a ≠ 0 → z 1 a ≠ a) := by
  refine ⟨⟨fun h => ?_, ⟨mul_add, add_mul, mul_assoc, one_mul⟩, fun h => ?_, fun h => ?_⟩,
    ⟨fun _ _ a => (two_mul a).symm, fun _ _ a ha h => ha (left_eq_add.1 h), fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ => rfl⟩,
    ⟨fun a => ⟨by ring, by ring⟩, fun a ha h => ha (by omega), fun r a b => by ring,
      fun r s a => by ring, fun a => by ring⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun a ha h => ha h.symm⟩
  · exact absurd (h.2.1 1 1 1) (by decide)
  · exact absurd (h.2.1 1 1 1) (by decide)
  · exact absurd (h.2.2.2 1) (by decide)

/-- Drill `dev.mod.first.action.what-a-ring-does/law-and-sentence`. Let `act r a = ra` be any product of the
elements of a ring `R` with those of an abelian group `A`, and `λ_r` the map `a ↦ ra`. The law
`(rs)a = r(sa)` says that `λ_{rs}` is first `λ_s`, then `λ_r`. The other laws say that each `λ_r` is additive,
that `λ_{r+s} = λ_r + λ_s`, and that `λ_1` changes nothing. These three together do not imply that `λ_{rs}` is
first `λ_s`, then `λ_r`: they hold and this fails when `(a, b)` in `ℤ × ℤ` acts on `ℤ` as `2a - b`. -/
theorem law_and_sentence :
    (∀ (R A : Type*) [Ring R] [AddCommGroup A] (act : R → A → A),
      ((∀ r s a, act (r * s) a = act r (act s a)) ↔ ∀ r s, act (r * s) = act r ∘ act s) ∧
      ((∀ r a b, act r (a + b) = act r a + act r b) ↔ ∀ r, ∃ l : A →+ A, ⇑l = act r) ∧
      ((∀ r s a, act (r + s) a = act r a + act s a) ↔ ∀ r s, act (r + s) = act r + act s) ∧
      ((∀ a, act 1 a = a) ↔ act 1 = id)) ∧
    (let act : ℤ × ℤ → ℤ → ℤ := fun r a => (2 * r.1 - r.2) * a
     (∀ r a b, act r (a + b) = act r a + act r b) ∧
     (∀ r s a, act (r + s) a = act r a + act s a) ∧ (∀ a, act 1 a = a) ∧
     ¬ ∀ r s, act (r * s) = act r ∘ act s) := by
  refine ⟨fun R A _ _ act => ⟨⟨fun h r s => funext (h r s), fun h r s => congrFun (h r s)⟩,
    ⟨fun h r => ⟨AddMonoidHom.mk' (act r) (h r), rfl⟩, fun h r a b => ?_⟩,
    ⟨fun h r s => funext (h r s), fun h r s => congrFun (h r s)⟩, ⟨funext, congrFun⟩⟩,
    fun r a b => mul_add _ a b, fun r s a => ?_, fun a => ?_, fun h => ?_⟩
  · obtain ⟨l, hl⟩ := h r
    rw [← hl, map_add]
  · change (2 * (r.1 + s.1) - (r.2 + s.2)) * a = _
    ring
  · change (2 * 1 - 1) * a = a
    ring
  · exact absurd (congrFun (h (1, 0) (1, 0)) 1) (by decide)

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
turn maps the first and the third into themselves, and not the second and the fourth, which contain `(1, 0)`
but not `(0, 1)`. A subgroup is kept by the turn exactly when it is a submodule for the action of the
Gaussian integers with `i` as the quarter turn, so the first and the third are submodules. -/
theorem kept_by_the_turn :
    ((∀ x y : ℤ, ![x, y] ∈ evenSum ↔ Even (x + y)) ∧ (∀ x y : ℤ, ![x, y] ∈ secondEven ↔ Even y) ∧
      (∀ x y : ℤ, ![x, y] ∈ byFive ↔ 5 ∣ x + 2 * y) ∧ (∀ x y : ℤ, ![x, y] ∈ axis ↔ y = 0) ∧
      ∀ x y : ℤ, turn ![x, y] = ![-y, x]) ∧
    (Set.MapsTo turn evenSum evenSum ∧ ¬ Set.MapsTo turn secondEven secondEven ∧
      Set.MapsTo turn byFive byFive ∧ ¬ Set.MapsTo turn axis axis) ∧
    ((∀ x y : ℤ, -y + x = (x + y) - 2 * y) ∧
      (∀ x y : ℤ, -y + 2 * x = 2 * (x + 2 * y) - 5 * y) ∧ turn ![1, 0] = ![0, 1] ∧
      ![1, 0] ∈ secondEven ∧ ![0, 1] ∉ secondEven ∧ ![1, 0] ∈ axis ∧ ![0, 1] ∉ axis) ∧
    ((∀ v, act gauss ⟨0, 1⟩ v = turn v) ∧
      (∀ H : AddSubgroup Col, IsSub gauss (H : Set Col) ↔ Set.MapsTo turn H H) ∧
      IsSub gauss (evenSum : Set Col) ∧ IsSub gauss (byFive : Set Col)) := by
  have t : turn ![1, 0] = ![0, 1] := by decide
  have a1 : ![1, 0] ∈ secondEven := ⟨0, rfl⟩
  have a2 : ![0, 1] ∉ secondEven := fun h => absurd (show Even (1 : ℤ) from h) (by decide)
  have b1 : ![1, 0] ∈ axis := rfl
  have b2 : ![0, 1] ∉ axis := fun h => absurd (show (1 : ℤ) = 0 from h) (by decide)
  have five : Set.MapsTo turn byFive byFive := fun v hv => by
    change 5 ∣ -v 1 + 2 * v 0
    have h1 : 5 ∣ v 0 + 2 * v 1 := hv
    omega
  refine ⟨⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ _ => rfl⟩,
    ⟨(gauss_sub evenSum).1 gauss_even, fun h => a2 (t ▸ h a1), five, fun h => b2 (t ▸ h b1)⟩,
    ⟨fun x y => by ring, fun x y => by ring, t, a1, a2, b1, b2⟩,
    fun v => ?_, gauss_sub, gauss_even, (gauss_sub byFive).2 five⟩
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
and the fourth by `1 + 2i`. The first and the third are not multiplication by any Gaussian integer: they send `1`
to `1`, so this could only be `1`, but they send `i` to `-i` and to `0`. In every ring, if `f(z) = rz` for all
`z`, then `r = f(1)`. -/
theorem which_multiplication :
    let f₀ : GaussianInt → GaussianInt := fun z => ⟨z.re, -z.im⟩
    let f₁ : GaussianInt → GaussianInt := fun z => ⟨-z.im, z.re⟩
    let f₂ : GaussianInt → GaussianInt := fun z => ⟨z.re, 0⟩
    let f₃ : GaussianInt → GaussianInt := fun z => ⟨z.re - 2 * z.im, 2 * z.re + z.im⟩
    ((¬ ∃ r, ∀ z, f₀ z = r * z) ∧ (∃ r, ∀ z, f₁ z = r * z) ∧ (¬ ∃ r, ∀ z, f₂ z = r * z) ∧
      ∃ r, ∀ z, f₃ z = r * z) ∧
    (∀ (R : Type*) [Ring R] (f : R → R) (r : R), (∀ z, f z = r * z) → r = f 1) ∧
    (f₀ 1 = 1 ∧ f₁ 1 = ⟨0, 1⟩ ∧ f₂ 1 = 1 ∧ f₃ 1 = ⟨1, 2⟩) ∧
    (f₀ ⟨0, 1⟩ = -⟨0, 1⟩ ∧ f₀ ⟨0, 1⟩ ≠ ⟨0, 1⟩ ∧ f₂ ⟨0, 1⟩ = 0) ∧
    ((∀ z, f₁ z = ⟨0, 1⟩ * z) ∧ ∀ z, f₃ z = ⟨1, 2⟩ * z) := by
  intro f₀ f₁ f₂ f₃
  have at1 : ∀ (f : GaussianInt → GaussianInt), f 1 = 1 → f ⟨0, 1⟩ ≠ ⟨0, 1⟩ →
      ¬ ∃ r, ∀ z, f z = r * z := by
    rintro f h1 hi ⟨r, hr⟩
    have hr1 : r = 1 := by rw [← mul_one r, ← hr, h1]
    exact hi (by rw [hr, hr1, one_mul])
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
  exact ⟨⟨at1 f₀ (by decide) (by decide), ⟨_, m1⟩, at1 f₂ (by decide) (by decide), ⟨_, m3⟩⟩,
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
