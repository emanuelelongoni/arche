import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic
import Arche.Drills.Json

set_option autoImplicit false

namespace Arche.Drills.Squeeze

open Arche.Drills.Json

/-!
Certificate and rows for the drill family `squeeze`: the orders that Lagrange's theorem leaves for a
subgroup which contains subgroups of orders `a` and `b`.
-/

/-- What Lagrange's theorem asks of the order `h` of `H`. -/
def Allowed (n a b h : ℕ) : Prop := h ∣ n ∧ a ∣ h ∧ b ∣ h

instance (n a b h : ℕ) : Decidable (Allowed n a b h) := by unfold Allowed; infer_instance

/-- One case. `left` lists the orders that are allowed, `key` their places among the options. -/
structure Row where
  n : ℕ
  a : ℕ
  b : ℕ
  left : List ℕ
  options : List ℕ
  key : List ℕ

def leftOrders (n a b : ℕ) : List ℕ := (List.range (n + 1)).filter fun h => 0 < h ∧ Allowed n a b h

/-- The allowed orders, `a + b` and `a b` if at most `n`, and the two smallest divisors of `n` above
`b` that are not allowed. Increasing, each once. -/
def optionList (n a b : ℕ) : List ℕ :=
  let more := ((List.range (n + 1)).filter fun h => b < h ∧ h ∣ n ∧ ¬ Allowed n a b h).take 2
  (List.range (n + 1)).filter fun h =>
    h ∈ leftOrders n a b ∨ h = a + b ∨ h = a * b ∨ h ∈ more

def mkRow (n a b : ℕ) : Row :=
  let o := optionList n a b
  ⟨n, a, b, leftOrders n a b, o,
    (List.range o.length).filter fun i => Allowed n a b (o.getD i 0)⟩

def rows : List Row :=
  [24, 30, 36, 40, 48, 60, 72, 84, 90, 120].flatMap fun n =>
    (List.range' 2 11).flatMap fun a => ((List.range' 2 11).filter fun b =>
      a < b ∧ a ∣ n ∧ b ∣ n ∧ ¬ a ∣ b ∧
        2 ≤ (leftOrders n a b).length ∧ (leftOrders n a b).length ≤ 4).map fun b => mkRow n a b

/-- Lagrange's theorem, three times. -/
theorem squeeze {G : Type*} [Group G] (H A B : Subgroup G) (hA : A ≤ H) (hB : B ≤ H) :
    Allowed (Nat.card G) (Nat.card A) (Nat.card B) (Nat.card H) :=
  ⟨H.card_subgroup_dvd_card, Subgroup.card_dvd_of_le hA, Subgroup.card_dvd_of_le hB⟩

def Checked (r : Row) : Prop :=
  0 < r.n ∧
  (∀ i < r.options.length, i ∈ r.key ↔ Allowed r.n r.a r.b (r.options.getD i 0)) ∧
  (∀ i ∈ r.key, i < r.options.length) ∧
  (∀ h < r.n + 1, Allowed r.n r.a r.b h ↔ h ∈ r.left) ∧
  (∀ h ∈ r.left, h ∈ r.options ∧ h < r.n + 1) ∧
  r.options.Pairwise (· < ·) ∧ r.left.Pairwise (· < ·) ∧
  2 ≤ r.left.length ∧ r.left.length < r.options.length

instance (r : Row) : Decidable (Checked r) := by unfold Checked; infer_instance

theorem rows_ok : ∀ r ∈ rows, Checked r := by decide +kernel

/-- Certificate of the family `squeeze`. In every finite group the order of `H` is allowed. For each
row the key holds the places of the allowed options and no other, every allowed number is an
option, and so the order of every such `H` is among the options that the key names. -/
theorem certificate :
    (∀ (G : Type*) [Group G] [Finite G] (H A B : Subgroup G), A ≤ H → B ≤ H →
      Nat.card H ∣ Nat.card G ∧ Nat.card A ∣ Nat.card H ∧ Nat.card B ∣ Nat.card H) ∧
    (∀ r ∈ rows,
      (∀ (i : ℕ) (hi : i < r.options.length),
        i ∈ r.key ↔ r.options[i] ∣ r.n ∧ r.a ∣ r.options[i] ∧ r.b ∣ r.options[i]) ∧
      (∀ i ∈ r.key, i < r.options.length) ∧
      (∀ h, (h ∣ r.n ∧ r.a ∣ h ∧ r.b ∣ h) ↔ h ∈ r.left) ∧
      (∀ h ∈ r.left, h ∈ r.options) ∧ r.options.Nodup ∧
      ∀ (G : Type*) [Group G] [Finite G] (H A B : Subgroup G), A ≤ H → B ≤ H →
        Nat.card G = r.n → Nat.card A = r.a → Nat.card B = r.b →
        ∃ i ∈ r.key, r.options[i]? = some (Nat.card H)) := by
  refine ⟨fun G _ _ H A B hA hB => squeeze H A B hA hB, fun r hr => ?_⟩
  obtain ⟨hn, h1, h2, h3, h4, h5, -, -, -⟩ := rows_ok r hr
  have k1 : ∀ (i : ℕ) (hi : i < r.options.length),
      i ∈ r.key ↔ Allowed r.n r.a r.b r.options[i] := by
    intro i hi
    rw [h1 i hi]; simp [List.getD, hi]
  have k3 : ∀ h, Allowed r.n r.a r.b h ↔ h ∈ r.left := by
    intro h
    constructor
    · intro w
      exact (h3 h (Nat.lt_succ_of_le (Nat.le_of_dvd hn w.1))).1 w
    · intro w
      exact (h3 h (h4 h w).2).2 w
  refine ⟨k1, h2, k3, fun h w => (h4 h w).1, h5.imp fun h => h.ne, ?_⟩
  intro G _ _ H A B hA hB eG eA eB
  have w := squeeze H A B hA hB
  rw [eG, eA, eB] at w
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem (h4 _ ((k3 _).1 w)).1
  exact ⟨i, (k1 i hi).2 (e ▸ w), by rw [List.getElem?_eq_getElem hi, e]⟩

/-- A finite cyclic group has a subgroup of each order that divides its own. -/
theorem exists_card {G : Type*} [Group G] [Finite G] [IsCyclic G] (d : ℕ) (hd : d ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  obtain ⟨k, hk⟩ := hd
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hk0 : k ≠ 0 := by rintro rfl; omega
  refine ⟨Subgroup.zpowers (g ^ k), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd hk0 (by rw [hg, hk]; exact dvd_mul_left k d), hg, hk]
  exact Nat.mul_div_cancel d (Nat.pos_of_ne_zero hk0)

/-- What the explanation of the family says of the orders that are left: each occurs in some group
with `n` elements. For `n > 0` and `d ∣ n` the cyclic group with `n` elements has a subgroup `H` with
`d` elements, and if `a` and `b` divide `d`, then `H` contains subgroups with `a` and with `b`
elements. -/
theorem occurs (n d : ℕ) (hn : 0 < n) (hd : d ∣ n) :
    ∃ (G : Type) (_ : Group G) (_ : IsCyclic G) (H : Subgroup G),
      Nat.card G = n ∧ Nat.card H = d ∧
      ∀ a b : ℕ, a ∣ d → b ∣ d →
        ∃ A B : Subgroup G, A ≤ H ∧ B ≤ H ∧ Nat.card A = a ∧ Nat.card B = b := by
  have : NeZero n := ⟨hn.ne'⟩
  have hc : Nat.card (Multiplicative (ZMod n)) = n := by simp
  obtain ⟨H, hH⟩ := exists_card (G := Multiplicative (ZMod n)) d (hc.symm ▸ hd)
  have sub : ∀ a : ℕ, a ∣ d → ∃ A : Subgroup (Multiplicative (ZMod n)), A ≤ H ∧ Nat.card A = a := by
    intro a ha
    obtain ⟨A, hA⟩ := exists_card (G := H) a (hH.symm ▸ ha)
    exact ⟨A.map H.subtype, Subgroup.map_subtype_le A,
      (Subgroup.card_map_of_injective H.subtype_injective).trans hA⟩
  refine ⟨Multiplicative (ZMod n), inferInstance, inferInstance, H, hc, hH, fun a b ha hb => ?_⟩
  obtain ⟨A, hA, eA⟩ := sub a ha
  obtain ⟨B, hB, eB⟩ := sub b hb
  exact ⟨A, B, hA, hB, eA, eB⟩

def Row.json (r : Row) : String :=
  rowObject s!"n{r.n}-a{r.a}-b{r.b}" "any" none
    [("n", toString r.n), ("a", toString r.a), ("b", toString r.b), ("left", elements r.left)]
    (some (r.options.map fun h => s!"${h}$")) (numbers r.key)

def print : IO Unit := printRows (rows.map Row.json)

end Arche.Drills.Squeeze
