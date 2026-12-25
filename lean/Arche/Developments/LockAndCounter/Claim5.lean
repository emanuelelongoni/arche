import Arche.Lessons.First.W2Sequences.Short
import Mathlib.GroupTheory.SpecificGroups.Cyclic

set_option autoImplicit false

namespace Arche.Developments.LockAndCounter.Claim5

open Arche.Lessons.First.W2Sequences.Ends

/-!
Certificate for the claim `m5` of `dev.mod.sequences.short.lock-and-counter`, from the problem "Other
counters".

A digit is an element of `ZMod 10`, and `x.val` is the digit as an ordinary number from `0` to `9`. A
position of the machine `B_k` is a pair: the left digit, then the right digit.
-/

/-- The carry at school: `1` if the ordinary sum of the digits is at least `10`, otherwise `0`. -/
def c (x y : ZMod 10) : ℕ := if 10 ≤ x.val + y.val then 1 else 0

/-- Taking the carry away: `x + y = 10 c(x, y) + ` the right digit of the sum. -/
theorem val_add (x y : ZMod 10) : x.val + y.val = 10 * c x y + (x + y).val := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rw [ZMod.val_add, c]
  split_ifs <;> omega

theorem c_comm (x y : ZMod 10) : c x y = c y x := by rw [c, c, add_comm]

/-- Both sides count the tens in the ordinary sum `x + y + z`. -/
theorem carries (x y z : ZMod 10) :
    c x y + c (x + y) z = (x.val + y.val + z.val) / 10 ∧
    c y z + c x (y + z) = (x.val + y.val + z.val) / 10 := by
  have h1 := val_add x y
  have h2 := val_add (x + y) z
  have h3 := val_add y z
  have h4 := val_add x (y + z)
  have h5 := ZMod.val_lt (x + y + z)
  have h6 := ZMod.val_lt (x + (y + z))
  omega

/-- The positions of the machine with the number `k`. -/
@[ext] structure Machine (k : ZMod 10) where
  /-- the left digit -/
  left : ZMod 10
  /-- the right digit -/
  right : ZMod 10

variable {k : ZMod 10}

instance : Add (Machine k) := ⟨fun p q => ⟨p.left + q.left + k * c p.right q.right, p.right + q.right⟩⟩
instance : Zero (Machine k) := ⟨⟨0, 0⟩⟩
instance : Neg (Machine k) := ⟨fun p => ⟨-p.left - k * c (-p.right) p.right, -p.right⟩⟩

@[simp] theorem add_left (p q : Machine k) :
    (p + q).left = p.left + q.left + k * c p.right q.right := rfl
@[simp] theorem add_right (p q : Machine k) : (p + q).right = p.right + q.right := rfl
@[simp] theorem zero_left : (0 : Machine k).left = 0 := rfl
@[simp] theorem zero_right : (0 : Machine k).right = 0 := rfl
@[simp] theorem neg_left (p : Machine k) : (-p).left = -p.left - k * c (-p.right) p.right := rfl
@[simp] theorem neg_right (p : Machine k) : (-p).right = -p.right := rfl

theorem c_zero (x : ZMod 10) : c 0 x = 0 := by
  have := ZMod.val_lt x
  simp only [c, ZMod.val_zero]
  split_ifs <;> omega

theorem assoc (p q r : Machine k) : p + q + r = p + (q + r) := by
  ext
  · have h := (carries p.right q.right r.right).1.trans (carries p.right q.right r.right).2.symm
    have h' := congrArg (Nat.cast : ℕ → ZMod 10) h
    push_cast at h'
    simp only [add_left, add_right]
    linear_combination k * h'
  · exact add_assoc _ _ _

theorem comm (p q : Machine k) : p + q = q + p := by
  ext
  · simp only [add_left, c_comm p.right, add_comm p.left]
  · exact add_comm _ _

theorem zero_add' (p : Machine k) : 0 + p = p := by
  ext <;> simp [c_zero]

theorem neg_add' (p : Machine k) : -p + p = 0 := by
  ext
  · simp only [add_left, neg_left, neg_right, zero_left]
    ring
  · exact neg_add_cancel p.right

/-- The commutative group `B_k`. -/
instance : AddCommGroup (Machine k) where
  add_assoc := assoc
  zero_add := zero_add'
  add_zero p := (comm p 0).trans (zero_add' p)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := neg_add'
  add_comm := comm

/-- The map `a ↦ (a, 0)`. -/
def incl (k : ZMod 10) : ZMod 10 →ₗ[ℤ] Machine k :=
  (AddMonoidHom.mk' (fun a => (⟨a, 0⟩ : Machine k)) fun a b => by
    ext <;> simp [c_zero]).toIntLinearMap

/-- The map `(a, x) ↦ x`. -/
def proj (k : ZMod 10) : Machine k →ₗ[ℤ] ZMod 10 :=
  (AddMonoidHom.mk' (fun p : Machine k => p.right) fun _ _ => rfl).toIntLinearMap

theorem exact_machine (k : ZMod 10) : ShortExact (incl k) (proj k) := by
  refine ⟨(exact_left _).mpr fun a b h => congrArg Machine.left h, Submodule.ext fun p => ?_,
    (exact_right _).mpr fun x => ⟨⟨0, x⟩, rfl⟩⟩
  change (∃ a, (⟨a, 0⟩ : Machine k) = p) ↔ p.right = 0
  exact ⟨by rintro ⟨a, rfl⟩; rfl, fun h => ⟨p.left, Machine.ext rfl h.symm⟩⟩

/-- Adding a position `n` times: on the right `nx`, and on the left `na` and `k` times the number of
tens in the ordinary product `nx`. -/
theorem steps (n : ℕ) (p : Machine k) :
    n • p = ⟨n * p.left + k * ((n * p.right.val / 10 : ℕ) : ZMod 10), n * p.right⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [succ_nsmul, ih]
    ext
    · have v : ((n : ZMod 10) * p.right).val = n * p.right.val % 10 := by
        rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
      have h : (n + 1) * p.right.val / 10 = n * p.right.val / 10 + c (n * p.right) p.right := by
        have := ZMod.val_lt p.right
        rw [c, v, Nat.succ_mul]
        split_ifs <;> omega
      rw [add_left, h]
      push_cast
      ring
    · rw [add_right]
      push_cast
      ring

/-- Ten times a position with the right digit `u` is the position `(ku, 0)`. -/
theorem ten_steps (p : Machine k) : 10 • p = ⟨k * p.right, 0⟩ := by
  have t : ((10 : ℕ) : ZMod 10) = 0 := ZMod.natCast_self 10
  rw [steps, t, zero_mul, zero_mul, zero_add, Nat.mul_div_cancel_left _ (by norm_num),
    ZMod.natCast_zmod_val]

theorem unit_iff (k : ZMod 10) : IsUnit k ↔ k = 1 ∨ k = 3 ∨ k = 7 ∨ k = 9 := by
  rw [isUnit_iff_exists_inv]
  revert k
  decide

/-- A position from which one reaches everything exists exactly if `k` has no common factor with
`10`. -/
theorem reach_iff (k : ZMod 10) :
    (∃ p : Machine k, ∀ q, ∃ n : ℕ, n • p = q) ↔ k = 1 ∨ k = 3 ∨ k = 7 ∨ k = 9 := by
  rw [← unit_iff]
  constructor
  · rintro ⟨p, hp⟩
    -- the right digit `u` of `p` reaches the right digit `1`
    obtain ⟨m, hm⟩ := hp ⟨0, 1⟩
    have hu : (m : ZMod 10) * p.right = 1 := by
      have := congrArg Machine.right hm
      rwa [steps] at this
    -- `p` reaches `(1, 0)`, and only after `10 j` steps
    obtain ⟨n, hn⟩ := hp ⟨1, 0⟩
    have h0 : (n : ZMod 10) * p.right = 0 := by
      have := congrArg Machine.right hn
      rwa [steps] at this
    have n0 : (n : ZMod 10) = 0 := by linear_combination (m : ZMod 10) * h0 - (n : ZMod 10) * hu
    obtain ⟨j, rfl⟩ := (ZMod.natCast_eq_zero_iff n 10).mp n0
    rw [mul_comm, mul_nsmul', ten_steps, steps] at hn
    have h1 := congrArg Machine.left hn
    refine IsUnit.of_mul_eq_one (p.right * j) ?_
    simp only [ZMod.val_zero, mul_zero, Nat.zero_div, Nat.cast_zero, add_zero] at h1
    linear_combination h1
  · rintro h
    obtain ⟨l, hl⟩ := h.exists_right_inv
    refine ⟨⟨0, 1⟩, fun q => ⟨10 * (l * q.left).val + q.right.val, ?_⟩⟩
    have t : ((10 : ℕ) : ZMod 10) = 0 := ZMod.natCast_self 10
    have o : (1 : ZMod 10).val = 1 := rfl
    have d : (10 * (l * q.left).val + q.right.val) / 10 = (l * q.left).val := by
      have := ZMod.val_lt q.right
      omega
    rw [steps]
    ext
    · rw [o, mul_one, d, ZMod.natCast_zmod_val, mul_zero, zero_add, ← mul_assoc, hl, one_mul]
    · rw [mul_one, Nat.cast_add, Nat.cast_mul, t, zero_mul, zero_add, ZMod.natCast_zmod_val]

/-- For `k = 1` the machine is the counter: `(a, x)` is the number `10a + x` modulo `100`. -/
theorem counter : ∃ e : Machine 1 ≃+ ZMod 100, ∀ p, e p = ((10 * p.left.val + p.right.val : ℕ) :
    ZMod 100) := by
  let F : Machine 1 →+ ZMod 100 := AddMonoidHom.mk'
    (fun p => ((10 * p.left.val + p.right.val : ℕ) : ZMod 100)) fun p q => by
      have h1 := val_add p.right q.right
      have h2 : (p.left + q.left + 1 * (c p.right q.right : ZMod 10)).val =
          (p.left.val + q.left.val + c p.right q.right) % 10 := by
        rw [one_mul, ZMod.val_add, ZMod.val_add, ZMod.val_natCast]
        omega
      rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', add_left, add_right, h2]
      omega
  have bij : Function.Bijective F := by
    constructor
    · intro p q h
      have h' := (ZMod.natCast_eq_natCast_iff' _ _ 100).mp h
      have := ZMod.val_lt p.left
      have := ZMod.val_lt p.right
      have := ZMod.val_lt q.left
      have := ZMod.val_lt q.right
      exact Machine.ext (ZMod.val_injective 10 (by omega)) (ZMod.val_injective 10 (by omega))
    · intro x
      have hx := ZMod.val_lt x
      refine ⟨⟨((x.val / 10 : ℕ) : ZMod 10), ((x.val % 10 : ℕ) : ZMod 10)⟩, ?_⟩
      change ((10 * ((x.val / 10 : ℕ) : ZMod 10).val + ((x.val % 10 : ℕ) : ZMod 10).val : ℕ) :
        ZMod 100) = x
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega), Nat.div_add_mod,
        ZMod.natCast_zmod_val]
  exact ⟨AddEquiv.ofBijective F bij, fun _ => rfl⟩

/-- For `k = 0` the machine is the lock. -/
theorem lock : ∃ e : Machine 0 ≃+ ZMod 10 × ZMod 10, ∀ p, e p = (p.left, p.right) :=
  ⟨{ toFun := fun p => (p.left, p.right)
     invFun := fun p => ⟨p.1, p.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_add' := fun p q => by simp }, fun _ => rfl⟩

/-- The claim `m5`. -/
theorem certificate :
    -- the carry, and why the addition is associative: both sides are the number `q` of tens in the
    -- ordinary sum `x + y + z`
    ((∀ x y : ZMod 10, c x y = if 10 ≤ x.val + y.val then 1 else 0) ∧
      (∀ x y z : ZMod 10, c x y + c (x + y) z = c y z + c x (y + z)) ∧
      (∀ x y z : ZMod 10, c x y + c (x + y) z = (x.val + y.val + z.val) / 10)) ∧
    ∀ k : ZMod 10,
      -- the addition on `B_k`, and that it makes a commutative group
      ((∀ a x b y : ZMod 10, (⟨a, x⟩ + ⟨b, y⟩ : Machine k) = ⟨a + b + k * c x y, x + y⟩) ∧
        (∀ p q r : Machine k, p + q + r = p + (q + r)) ∧ (∀ p q : Machine k, p + q = q + p) ∧
        (∀ p : Machine k, ⟨0, 0⟩ + p = p) ∧ (∀ p : Machine k, ∃ q, q + p = ⟨0, 0⟩)) ∧
      -- `a ↦ (a, 0)` and `(a, x) ↦ x` form a short exact sequence `0 → ℤ/10 → B_k → ℤ/10 → 0`
      ((∀ a, incl k a = ⟨a, 0⟩) ∧ (∀ a x, proj k ⟨a, x⟩ = x) ∧ ShortExact (incl k) (proj k)) ∧
      -- ten steps with a position whose right digit is `u` lead from `00` to left digit `ku`, right
      -- digit `0`
      (∀ a u : ZMod 10, 10 • (⟨a, u⟩ : Machine k) = ⟨k * u, 0⟩) ∧
      -- by adding one position again and again one reaches everything exactly for `k = 1, 3, 7, 9`;
      -- it is the same to ask that `B_k` is generated by one element
      ((∃ p : Machine k, ∀ q, ∃ n : ℕ, n • p = q) ↔ k = 1 ∨ k = 3 ∨ k = 7 ∨ k = 9) ∧
      (IsAddCyclic (Machine k) ↔ k = 1 ∨ k = 3 ∨ k = 7 ∨ k = 9) ∧
      -- for `k = 0` it is the lock, for `k = 1` the counter
      (k = 0 → ∃ e : Machine k ≃+ ZMod 10 × ZMod 10, ∀ p, e p = (p.left, p.right)) ∧
      (k = 1 → ∃ e : Machine k ≃+ ZMod 100, ∀ p, e p =
        ((10 * p.left.val + p.right.val : ℕ) : ZMod 100)) := by
  refine ⟨⟨fun _ _ => rfl, fun x y z => (carries x y z).1.trans (carries x y z).2.symm,
    fun x y z => (carries x y z).1⟩, fun k => ⟨⟨fun _ _ _ _ => rfl, assoc, comm, zero_add',
      fun p => ⟨-p, neg_add' p⟩⟩, ⟨fun _ => rfl, fun _ _ => rfl, exact_machine k⟩,
      fun a u => ten_steps ⟨a, u⟩, reach_iff k, ?_, ?_, ?_⟩⟩
  · rw [← reach_iff]
    constructor
    · rintro ⟨p, hp⟩
      have : Finite (Machine k) :=
        Finite.of_injective (fun p : Machine k => (p.left, p.right)) fun p q h =>
          Machine.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
      refine ⟨p, fun q => ?_⟩
      obtain ⟨n, hn⟩ := mem_multiples_iff_mem_zmultiples.mpr (hp q)
      exact ⟨n, hn⟩
    · rintro ⟨p, hp⟩
      refine ⟨p, fun q => ?_⟩
      obtain ⟨n, rfl⟩ := hp q
      exact ⟨n, natCast_zsmul p n⟩
  · rintro rfl
    exact lock
  · rintro rfl
    exact counter

end Arche.Developments.LockAndCounter.Claim5
