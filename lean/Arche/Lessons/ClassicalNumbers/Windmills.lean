import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic

namespace Arche.Lessons.ClassicalNumbers.Windmills

open Finset

/-- The condition for a triple of positive integers. -/
def Valid (p : ℕ) (v : ℤ × ℤ × ℤ) : Prop :=
  0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧ v.1 ^ 2 + 4 * v.2.1 * v.2.2 = p

/-- The finite set of windmills. -/
noncomputable def S (p : ℕ) : Finset (ℤ × ℤ × ℤ) := by
  classical
  exact (Ioo 0 (p : ℤ) ×ˢ Ioo 0 (p : ℤ) ×ˢ Ioo 0 (p : ℤ)).filter (Valid p)

/-- The bounds in the definition of `S` lose no triple. -/
lemma mem_S {p : ℕ} {x y z : ℤ} :
    (x, y, z) ∈ S p ↔ 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 + 4 * y * z = p := by
  classical
  simp only [S, Valid, mem_filter, mem_product, mem_Ioo, and_iff_right_iff_imp]
  rintro ⟨hx, hy, hz, e⟩
  have yz : 0 < y * z := mul_pos hy hz
  refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩, hz, ?_⟩ <;> nlinarith

/-- The first symmetry, with its three cases. -/
def g (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (x, y, z) := v
  if x < y - z then (x + 2 * z, z, y - x - z)
  else if y - z < x ∧ x < 2 * y then (2 * y - x, y, x - y + z)
  else if 2 * y < x then (x - 2 * y, x - y + z, y)
  else (x, y, z)

lemma g_first {x y z : ℤ} (h : x < y - z) : g (x, y, z) = (x + 2 * z, z, y - x - z) := by
  simp only [g, ite_eq_left h]

lemma g_second {x y z : ℤ} (h : y - z < x) (h' : x < 2 * y) :
    g (x, y, z) = (2 * y - x, y, x - y + z) := by
  simp only [g, ite_eq_right (not_lt.mpr h.le), ite_eq_left (And.intro h h')]

lemma g_third {x y z : ℤ} (hy : 0 < y) (hz : 0 < z) (h : 2 * y < x) :
    g (x, y, z) = (x - 2 * y, x - y + z, y) := by
  simp only [g, ite_eq_right (show ¬ x < y - z by omega),
    ite_eq_right (show ¬ (y - z < x ∧ x < 2 * y) by omega), ite_eq_left h]

/-- Step 2: the cases `x = y - z` and `x = 2y` do not occur. -/
lemma cases {p : ℕ} (hp : p.Prime) (odd : p % 2 = 1) {x y z : ℤ} (h : (x, y, z) ∈ S p) :
    x < y - z ∨ (y - z < x ∧ x < 2 * y) ∨ 2 * y < x := by
  obtain ⟨hx, hy, hz, e⟩ := mem_S.mp h
  have one : x ≠ y - z := by
    intro h
    have sq : (p : ℤ) = (y + z) * (y + z) := by rw [← e, h]; ring
    exact (Nat.prime_iff_prime_int.mp hp).irreducible.not_isSquare ⟨_, sq⟩
  have two : x ≠ 2 * y := by
    intro h
    have even : (p : ℤ) = 2 * (2 * y ^ 2 + 2 * y * z) := by rw [← e, h]; ring
    omega
  omega

/-- Step 2: `g` sends `S` to `S`. -/
theorem g_maps {p : ℕ} (hp : p.Prime) (odd : p % 2 = 1) : ∀ v ∈ S p, g v ∈ S p := by
  rintro ⟨x, y, z⟩ h
  obtain ⟨hx, hy, hz, e⟩ := mem_S.mp h
  rcases cases hp odd h with c | ⟨c, c'⟩ | c
  · rw [g_first c, mem_S]
    exact ⟨by omega, hz, by omega, by rw [← e]; ring⟩
  · rw [g_second c c', mem_S]
    exact ⟨by omega, hy, by omega, by rw [← e]; ring⟩
  · rw [g_third hy hz c, mem_S]
    exact ⟨by omega, by omega, hy, by rw [← e]; ring⟩

/-- Step 2: `g` is its own inverse on `S`. The first case leads to the third
one, the third to the first, and the second to itself. -/
theorem g_inv {p : ℕ} (hp : p.Prime) (odd : p % 2 = 1) : ∀ v ∈ S p, g (g v) = v := by
  rintro ⟨x, y, z⟩ h
  obtain ⟨hx, hy, hz, -⟩ := mem_S.mp h
  rcases cases hp odd h with c | ⟨c, c'⟩ | c
  · rw [g_first c, g_third hz (by omega) (by omega)]
    ext <;> dsimp only <;> ring
  · rw [g_second c c', g_second (by omega) (by omega)]
    ext <;> dsimp only <;> ring
  · rw [g_third hy hz c, g_first (by omega)]
    ext <;> dsimp only <;> ring

/-- The elements that an involution moves form pairs. -/
lemma pairs (A : Finset (ℤ × ℤ × ℤ)) (i : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ)
    (maps : ∀ v ∈ A, i v ∈ A) (inv : ∀ v ∈ A, i (i v) = v) :
    Even (A.filter fun v => i v ≠ v).card := by
  have zero : ∑ _v ∈ A.filter (fun v => i v ≠ v), (1 : ZMod 2) = 0 := by
    refine sum_involution (fun v _ => i v) (fun _ _ => by decide)
      (fun v hv _ => (mem_filter.mp hv).2) (fun v hv => ?_)
      (fun v hv => inv v (mem_filter.mp hv).1)
    obtain ⟨hA, ne⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨maps v hA, fun e => ne ((inv v hA).symm.trans e).symm⟩
  rw [sum_const, nsmul_eq_mul, mul_one] at zero
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp zero)

/-- Step 3: the only fixed point of `g`. Here `p = 4k + 1`. -/
theorem fixed {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : p = 4 * k + 1) (v : ℤ × ℤ × ℤ) :
    (v ∈ S p ∧ g v = v) ↔ v = (1, 1, (k : ℤ)) := by
  have odd : p % 2 = 1 := by omega
  have kpos : 0 < k := by
    have := hp.one_lt
    omega
  obtain ⟨x, y, z⟩ := v
  constructor
  · rintro ⟨h, fix⟩
    obtain ⟨hx, hy, hz, e⟩ := mem_S.mp h
    rcases cases hp odd h with c | ⟨c, c'⟩ | c
    · rw [g_first c] at fix
      have : x + 2 * z = x := congrArg Prod.fst fix
      omega
    · rw [g_second c c'] at fix
      have : 2 * y - x = x := congrArg Prod.fst fix
      obtain rfl : x = y := by omega
      have fac : (p : ℤ) = x * (x + 4 * z) := by rw [← e]; ring
      have x1 : x = 1 := by
        rcases (Nat.prime_iff_prime_int.mp hp).irreducible.isUnit_or_isUnit fac with u | u
        · rcases Int.isUnit_iff.mp u with h | h <;> omega
        · rcases Int.isUnit_iff.mp u with h | h <;> omega
      subst x1
      have : z = k := by
        rw [hk] at fac
        push_cast at fac
        omega
      rw [this]
    · rw [g_third hy hz c] at fix
      have : x - 2 * y = x := congrArg Prod.fst fix
      omega
  · intro h
    obtain ⟨rfl, rfl, rfl⟩ : x = 1 ∧ y = 1 ∧ z = k := by simpa using h
    refine ⟨mem_S.mpr ⟨one_pos, one_pos, by exact_mod_cast kpos, ?_⟩, ?_⟩
    · rw [hk]; push_cast; ring
    · rw [g_second (by omega) (by omega)]
      ext <;> dsimp only <;> ring

/-- Step 3: the number of windmills is odd. -/
theorem odd_card {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) : Odd (S p).card := by
  have hk : p = 4 * (p / 4) + 1 := by omega
  have single : (S p).filter (fun v => g v = v) = {(1, 1, ((p / 4 : ℕ) : ℤ))} := by
    ext v
    rw [mem_filter, mem_singleton]
    exact fixed hp hk v
  have even := pairs (S p) g (g_maps hp (by omega)) (g_inv hp (by omega))
  have split := card_filter_add_card_filter_not (s := S p) (fun v => g v = v)
  rw [single, card_singleton] at split
  rw [← split]
  exact even.one_add

/-- The second symmetry exchanges `y` and `z`. -/
def f (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (v.1, v.2.2, v.2.1)

lemma f_maps {p : ℕ} : ∀ v ∈ S p, f v ∈ S p := by
  rintro ⟨x, y, z⟩ h
  obtain ⟨hx, hy, hz, e⟩ := mem_S.mp h
  exact mem_S.mpr ⟨hx, hz, hy, by rw [← e]; ring⟩

/-- Step 4: `f` has a fixed point, and it gives the two squares. -/
theorem two_squares {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) :
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2 := by
  have ex : ∃ v ∈ S p, f v = v := by
    by_contra! none
    have even := pairs (S p) f f_maps fun _ _ => rfl
    rw [filter_true_of_mem none] at even
    exact Nat.not_even_iff_odd.mpr (odd_card hp h1) even
  obtain ⟨⟨x, y, z⟩, h, fix⟩ := ex
  obtain ⟨-, -, -, e⟩ := mem_S.mp h
  obtain rfl : z = y := congrArg (fun v => v.2.1) fix
  exact ⟨x, 2 * z, by rw [← e]; ring⟩

/-- Step 1: the remainder modulo four. -/
lemma remainder {p : ℕ} (odd : p % 2 = 1) (h : ∃ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2) :
    p % 4 = 1 := by
  obtain ⟨a, b, e⟩ := h
  have square (c : ℤ) : c ^ 2 % 4 = 0 ∨ c ^ 2 % 4 = 1 := by
    rcases Int.even_or_odd' c with ⟨m, rfl | rfl⟩
    · left; ring_nf; omega
    · right; ring_nf; omega
  have := square a
  have := square b
  omega

/-- ring.gauss.fermat.proof-by-windmills. An odd prime is a sum of two integer
squares if and only if it is one modulo four. -/
theorem fermat {p : ℕ} (hp : p.Prime) (odd : p % 2 = 1) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2) ↔ p % 4 = 1 :=
  ⟨remainder odd, two_squares hp⟩

end Arche.Lessons.ClassicalNumbers.Windmills
