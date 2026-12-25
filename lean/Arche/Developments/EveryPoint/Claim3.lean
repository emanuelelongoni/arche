import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.EveryPoint.Claim3

/-!
Certificate for the claim `m3` of `dev.comb.graphs.connected.every-point`, stated in the problem
"Jumps on a clock".

The remainders on division by `n` are `ZMod n`, and `x.val` is the remainder `x` as a number from `0`
to `n - 1`.
-/

/-- One jump: from `x` to `x + k` or to `x - k`. -/
def Jump (n k : ℕ) (x y : ZMod n) : Prop := y = x + k ∨ y = x - k

/-- `y` can be reached from `x` by finitely many jumps, none included. -/
def Reach (n k : ℕ) : ZMod n → ZMod n → Prop := Relation.ReflTransGen (Jump n k)

/-- The circle as a graph: two different points are neighbours if a jump leads from one to the
other. (If `n` divides `k`, a jump does not move, and there are no lines.) -/
def circle (n k : ℕ) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ Jump n k x y
  symm := ⟨by
    rintro x y ⟨ne, rfl | rfl⟩
    · exact ⟨ne.symm, .inr (by ring)⟩
    · exact ⟨ne.symm, .inl (by ring)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Walks in the graph and sequences of jumps reach the same points. -/
theorem reachable_iff (n k : ℕ) (x y : ZMod n) : (circle n k).Reachable x y ↔ Reach n k x y := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact .refl
    | cons e _ ih => exact .head e.2 ih
  · intro h
    induction h with
    | refl => exact .refl _
    | @tail y z _ e ih =>
      by_cases eq : y = z
      · exact eq ▸ ih
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨eq, e⟩)

/-- The function that no jump changes: the remainder on division by a common divisor `g`. -/
theorem jump_mod {n k g : ℕ} [NeZero n] (hn : g ∣ n) (hk : g ∣ k) {x y : ZMod n}
    (h : Jump n k x y) : x.val % g = y.val % g := by
  have cast (z : ZMod n) : ((z.val : ℕ) : ZMod g) = ZMod.castHom hn (ZMod g) z := by
    conv_rhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast]
  have zero : ((k : ℕ) : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff k g).mpr hk
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [cast, cast]
  rcases h with rfl | rfl <;> simp only [map_add, map_sub, map_natCast, zero, add_zero, sub_zero]

/-- `j` jumps forwards, or `-j` backwards, lead from `x` to `x + jk`. -/
theorem reach_mul (n k : ℕ) (x : ZMod n) (j : ℤ) : Reach n k x (x + j * k) := by
  induction j using Int.induction_on with
  | zero => rw [Int.cast_zero, zero_mul, add_zero]; exact .refl
  | succ j ih => exact ih.tail (.inl (by push_cast; ring))
  | pred j ih => exact ih.tail (.inr (by push_cast; ring))

/-- Two points can be reached from each other exactly if they have the same remainder by `g`. -/
theorem reach_iff (n k : ℕ) [NeZero n] (x y : ZMod n) :
    Reach n k x y ↔ x.val % n.gcd k = y.val % n.gcd k := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ e ih => exact ih.trans (jump_mod (Nat.gcd_dvd_left n k) (Nat.gcd_dvd_right n k) e)
  · intro h
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd.mp h : ((n.gcd k : ℕ) : ℤ) ∣ _)
    -- `g = n t + k s`, so `y = x + m g = x + (m s) k`
    have bezout := Nat.gcd_eq_gcd_ab n k
    have eq : y = x + ((m * n.gcdB k : ℤ) : ZMod n) * k := by
      have : (y.val : ℤ) = x.val + m * n.gcdB k * k + n * (n.gcdA k * m) := by
        rw [bezout] at hm; linear_combination hm
      have := congrArg (Int.cast : ℤ → ZMod n) this
      push_cast at this ⊢
      simpa only [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] using this
    rw [eq]
    exact reach_mul n k x _

/-- The claim `m3`, with `g = n.gcd k`. -/
theorem certificate (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    -- each of two points can be reached from the other exactly if the remainders by `g` are equal
    (∀ x y : ZMod n, (Reach n k x y ∧ Reach n k y x) ↔ x.val % n.gcd k = y.val % n.gcd k) ∧
    (∀ x y : ZMod n, Reach n k x y ↔ x.val % n.gcd k = y.val % n.gcd k) ∧
    -- these are the components of the graph, and there are exactly `g`
    (∀ x y : ZMod n, (circle n k).Reachable x y ↔ Reach n k x y) ∧
    Nat.card (circle n k).ConnectedComponent = n.gcd k ∧
    -- from `0` one reaches exactly the multiples of `g`
    (∀ y : ZMod n, Reach n k 0 y ↔ n.gcd k ∣ y.val) := by
  have : NeZero n := ⟨hn.ne'⟩
  have pos : 0 < n.gcd k := Nat.gcd_pos_of_pos_right n hk
  refine ⟨fun x y => ?_, reach_iff n k, reachable_iff n k, ?_, fun y => ?_⟩
  · rw [reach_iff, reach_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
  · let f : (circle n k).ConnectedComponent → Fin (n.gcd k) :=
      SimpleGraph.ConnectedComponent.lift (fun x => ⟨x.val % n.gcd k, Nat.mod_lt _ pos⟩)
        fun x y w _ => Fin.ext ((reach_iff n k x y).mp ((reachable_iff n k x y).mp ⟨w⟩))
    have bij : Function.Bijective f := by
      constructor
      · intro c d
        induction c using SimpleGraph.ConnectedComponent.ind with | _ x
        induction d using SimpleGraph.ConnectedComponent.ind with | _ y
        intro h
        exact SimpleGraph.ConnectedComponent.sound
          ((reachable_iff n k x y).mpr ((reach_iff n k x y).mpr (congrArg Fin.val h)))
      · intro r
        have lt : r.val < n := r.2.trans_le (Nat.gcd_le_left k hn)
        refine ⟨(circle n k).connectedComponentMk (r.val : ZMod n), Fin.ext ?_⟩
        change (r.val : ZMod n).val % n.gcd k = r.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt r.2]
    rw [Nat.card_eq_of_bijective f bij, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [reach_iff, ZMod.val_zero, Nat.zero_mod, Nat.dvd_iff_mod_eq_zero, eq_comm]

end Arche.Developments.EveryPoint.Claim3
