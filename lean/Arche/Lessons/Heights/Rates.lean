import Arche.Lessons.Heights.Tree
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Basic.Real.Basic

/-!
# Changing money in a circle

The solution `x.comb.heights.rates.solution`. The currencies are the elements of a finite type `V`,
and `r x y` is the number of units of `y` for one unit of `x`; only its values for `x ≠ y` matter.
-/

namespace Arche.Lessons.Heights.Rates

open SimpleGraph

variable {V : Type*} {r : V → V → ℝ}

/-- `r` gives rates: `r x y > 0` and `r y x = 1 / r x y` for different currencies. -/
def IsRates (r : V → V → ℝ) : Prop :=
  ∀ x y, x ≠ y → 0 < r x y ∧ r y x = 1 / r x y

/-- The rates come from prices. -/
def FromPrices (r : V → V → ℝ) : Prop :=
  ∃ p : V → ℝ, (∀ x, 0 < p x) ∧ ∀ x y, x ≠ y → r x y = p x / p y

/-- What one unit becomes on a walk through currencies. -/
def product (r : V → V → ℝ) : {x y : V} → (⊤ : SimpleGraph V).Walk x y → ℝ
  | _, _, .nil => 1
  | x, _, .cons (v := v) _ p => r x v * product r p

/-- Step 1. If the round trips of three steps that begin and end at `o` have the product `1`, the
rates come from prices, namely from the prices in the currency `o`. -/
theorem step1 (hr : IsRates r) (o : V)
    (H : ∀ x y, x ≠ o → y ≠ o → x ≠ y → r o x * r x y * r y o = 1) : FromPrices r := by
  classical
  let p : V → ℝ := fun x => if x = o then 1 else r x o
  have po : p o = 1 := ite_eq_left rfl
  have px : ∀ x, x ≠ o → p x = r x o := fun x hx => ite_eq_right hx
  refine ⟨p, fun x => ?_, fun x y hxy => ?_⟩
  · by_cases hx : x = o
    · rw [hx, po]; exact one_pos
    · rw [px x hx]; exact (hr x o hx).1
  · by_cases hx : x = o
    · subst hx
      rw [po, px y hxy.symm]
      exact (hr y x hxy.symm).2
    · by_cases hy : y = o
      · subst hy
        rw [po, px x hx, div_one]
      · rw [px x hx, px y hy]
        have h1 := (hr o x (Ne.symm hx)).1
        have h2 := (hr y o hy).1
        have e1 : r x y = 1 / (r o x * r y o) := by
          rw [eq_div_iff (mul_pos h1 h2).ne', ← H x y hx hy hxy]; ring
        rw [e1, (hr o x (Ne.symm hx)).2, div_div]

/-- Step 2. If the rates come from prices, the product for three different currencies is `1`. -/
theorem step2 (H : FromPrices r) {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    r x y * r y z * r z x = 1 := by
  obtain ⟨p, hp, h⟩ := H
  rw [h x y hxy, h y z hyz, h z x hzx]
  have := (hp x).ne'
  have := (hp y).ne'
  have := (hp z).ne'
  field_simp

/-- Part (a). There are at least three currencies, but one is enough for this proof. -/
theorem partA [Nonempty V] (hr : IsRates r) :
    FromPrices r ↔ ∀ x y z, x ≠ y → y ≠ z → z ≠ x → r x y * r y z * r z x = 1 := by
  constructor
  · exact fun H x y z h1 h2 h3 => step2 H h1 h2 h3
  · intro H
    obtain ⟨o⟩ := ‹Nonempty V›
    exact step1 hr o fun x y hx hy hxy => H o x y hx.symm hxy hy

/-- The round trip `o, x, y, o`. -/
def trip (o : V) (q : {q : V × V // q.1 ≠ o ∧ q.2 ≠ o ∧ q.1 ≠ q.2}) :
    (⊤ : SimpleGraph V).Walk o o :=
  .cons (v := q.1.1) q.2.1.symm (.cons (v := q.1.2) q.2.2.2 (.cons q.2.2.1 .nil))

theorem product_trip (o : V) (q : {q : V × V // q.1 ≠ o ∧ q.2 ≠ o ∧ q.1 ≠ q.2}) :
    product r (trip o q) = r o q.1.1 * r q.1.1 q.1.2 * r q.1.2 o := by
  simp only [trip, product]; ring

/-- These are all round trips of three steps from `o` to `o`. -/
theorem trip_surjective (o : V) (W : (⊤ : SimpleGraph V).Walk o o) (hW : W.length = 3) :
    ∃ q, trip o q = W := by
  match W, hW with
  | .cons (v := x) e (.cons (v := y) f (.cons g .nil)), _ =>
    exact ⟨⟨(x, y), e.ne.symm, g.ne, f.ne⟩, rfl⟩

/-- Two round trips are counted as one if they are equal or opposite to each other. -/
def Same {o : V} (W W' : (⊤ : SimpleGraph V).Walk o o) : Prop := W' = W ∨ W' = W.reverse

/-- The round trip opposite to `o, x, y, o` is `o, y, x, o`, so two of these round trips are counted
as one if and only if they belong to the same pair `{x, y}`. -/
theorem same_iff (o : V) (q q' : {q : V × V // q.1 ≠ o ∧ q.2 ≠ o ∧ q.1 ≠ q.2}) :
    Same (trip o q) (trip o q') ↔ s(q.1.1, q.1.2) = s(q'.1.1, q'.1.2) := by
  obtain ⟨⟨x, y⟩, h⟩ := q
  obtain ⟨⟨x', y'⟩, h'⟩ := q'
  have supp : ∀ (W W' : (⊤ : SimpleGraph V).Walk o o), W = W' ↔ W.support = W'.support :=
    fun W W' => ⟨fun e => e ▸ rfl, Walk.ext_support⟩
  rw [Same, supp, supp, Walk.support_reverse, Sym2.eq_iff]
  simp only [trip, Walk.support_cons, Walk.support_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.cons.injEq, and_true, true_and]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- Counting a round trip and its opposite as one is an equivalence relation on the round trips of
three steps from `o` to `o`. -/
def sameSetoid (o : V) : Setoid {W : (⊤ : SimpleGraph V).Walk o o // W.length = 3} where
  r W W' := Same W.1 W'.1
  iseqv := by
    refine ⟨fun W => .inl rfl, ?_, ?_⟩
    · rintro W W' (h | h)
      · exact .inl h.symm
      · exact .inr (by rw [h, Walk.reverse_reverse])
    · rintro W W' W'' (h | h) (h' | h')
      · exact .inl (h'.trans h)
      · exact .inr (by rw [h', h])
      · exact .inr (h'.trans h)
      · exact .inl (by rw [h', h, Walk.reverse_reverse])

/-- Step 3. There are `(n - 1)(n - 2) / 2` tests in (b). -/
theorem step3 [Finite V] (o : V) :
    Nat.card (Quotient (sameSetoid o)) = (Nat.card V - 1) * (Nat.card V - 2) / 2 := by
  classical
  have := Fintype.ofFinite V
  let S : Finset (Sym2 V) := (Finset.univ.erase o).offDiag.image (Function.uncurry Sym2.mk)
  have mem : ∀ q : V × V, q ∈ (Finset.univ.erase o).offDiag ↔ q.1 ≠ o ∧ q.2 ≠ o ∧ q.1 ≠ q.2 := by
    intro q; simp [Finset.mem_offDiag]
  -- the pair `{x, y}` that belongs to a round trip
  choose q hq using fun W : {W : (⊤ : SimpleGraph V).Walk o o // W.length = 3} =>
    trip_surjective o W.1 W.2
  have hqs : ∀ W W', Same W.1 W'.1 ↔
      s((q W).1.1, (q W).1.2) = s((q W').1.1, (q W').1.2) := by
    intro W W'
    rw [← same_iff, hq, hq]
  let f : Quotient (sameSetoid o) → S := Quotient.lift
    (fun W => ⟨s((q W).1.1, (q W).1.2), Finset.mem_image.2 ⟨(q W).1, (mem _).2 (q W).2, rfl⟩⟩)
    fun W W' h => Subtype.ext ((hqs W W').1 h)
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b fun W W' h => Quotient.sound ?_
      exact (hqs W W').2 (congrArg Subtype.val h)
    · rintro ⟨e, he⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 he
      let W : {W : (⊤ : SimpleGraph V).Walk o o // W.length = 3} := ⟨trip o ⟨c, (mem c).1 hc⟩, rfl⟩
      refine ⟨Quotient.mk _ W, Subtype.ext ?_⟩
      exact (same_iff o (q W) ⟨c, (mem c).1 hc⟩).1 (.inl (hq W).symm)
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_coe,
    Sym2.card_image_offDiag, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ,
    Nat.card_eq_fintype_card, Nat.choose_two_right, Nat.sub_sub]

/-- Part (b), first half: it is enough to test the round trips of three steps at `o`. -/
theorem partB (hr : IsRates r) (o : V) :
    FromPrices r ↔ ∀ W : (⊤ : SimpleGraph V).Walk o o, W.length = 3 → product r W = 1 := by
  constructor
  · intro H W hW
    obtain ⟨q, rfl⟩ := trip_surjective o W hW
    rw [product_trip]
    exact step2 H q.2.1.symm q.2.2.2 q.2.2.1
  · intro H
    refine step1 hr o fun x y hx hy hxy => ?_
    rw [← H (trip o ⟨(x, y), hx, hy, hxy⟩) rfl, product_trip]

/-- A round trip and the opposite one are one test: the product of the one is `1` if and only if the
product of the other is. -/
theorem product_reverse (hr : IsRates r) {x y : V} (W : (⊤ : SimpleGraph V).Walk x y) :
    product r W.reverse = (product r W)⁻¹ := by
  have app : ∀ {x y z : V} (p : (⊤ : SimpleGraph V).Walk x y) (q : (⊤ : SimpleGraph V).Walk y z),
      product r (p.append q) = product r p * product r q := by
    intro x y z p q
    induction p with
    | nil => simp [product]
    | cons e p ih => rw [Walk.cons_append, product, product, ih, mul_assoc]
  induction W with
  | nil => simp [product]
  | cons e W ih =>
    rw [Walk.reverse_cons, app, ih, product, product, product, (hr _ _ e.ne).2, mul_inv]
    ring

/-- The abelian group of positive numbers under multiplication, written with `+`. -/
abbrev Pos : Type := Additive {a : ℝ // 0 < a}

/-- The number `a` as a real number. -/
def val (a : Pos) : ℝ := (Additive.toMul a).1

theorem val_pos (a : Pos) : 0 < val a := (Additive.toMul a).2
theorem val_add (a b : Pos) : val (a + b) = val a * val b := rfl
theorem val_zero : val 0 = 1 := rfl
theorem val_neg (a : Pos) : val (-a) = (val a)⁻¹ := rfl
theorem val_sub (a b : Pos) : val (a - b) = val a / val b := by
  rw [sub_eq_add_neg, val_add, val_neg, div_eq_mul_inv]

/-- With `d x y = r y x`, the product of the rates along a walk is the inverse of the sum of `d`. -/
theorem product_eq {d : V → V → Pos} (hd : Basic.IsDiff ⊤ d) {x y : V}
    (W : (⊤ : SimpleGraph V).Walk x y) :
    product (fun x y => val (d y x)) W = (val (Basic.sum d W))⁻¹ := by
  induction W with
  | nil => simp [product, val_zero]
  | cons e W ih => rw [product, ih, Basic.sum_cons, val_add, hd _ _ e, val_neg, mul_inv]

/-- Step 4, part (c). If fewer than `(n - 1)(n - 2) / 2` closed walks are given, there are rates that
do not come from prices, although the product along each of these walks is `1`. -/
theorem step4 [Finite V] [Nonempty V] {k : ℕ}
    (hk : k < (Nat.card V - 1) * (Nat.card V - 2) / 2) (o : Fin k → V)
    (W : ∀ j, (⊤ : SimpleGraph V).Walk (o j) (o j)) :
    ∃ r : V → V → ℝ, IsRates r ∧ (∀ j, product r (W j) = 1) ∧ ¬ FromPrices r := by
  classical
  have := Fintype.ofFinite V
  -- the number of edges, and `m - n + 1`
  have edges : Nat.card (⊤ : SimpleGraph V).edgeSet = (Nat.card V).choose 2 := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two,
      Nat.card_eq_fintype_card]
  have num : (Nat.card V - 1) * (Nat.card V - 2) / 2 + Nat.card V =
      Nat.card (⊤ : SimpleGraph V).edgeSet + 1 := by
    rw [edges]
    obtain ⟨n, hn⟩ : ∃ n, Nat.card V = n + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
    have h1 : (n + 1 - 1) * (n + 1 - 2) / 2 = n.choose 2 := by
      rw [Nat.choose_two_right]; rfl
    rw [hn, h1, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    ring
  have : Nontrivial Pos :=
    ⟨⟨Additive.ofMul ⟨1, one_pos⟩, Additive.ofMul ⟨2, two_pos⟩, fun h => by
      have : (1 : ℝ) = 2 := congrArg val h
      norm_num at this⟩⟩
  obtain ⟨d, hd, hW, hn⟩ := Tree.fewer (⊤ : SimpleGraph V) connected_top Pos
    (by omega : k + Nat.card V < _) o W
  refine ⟨fun x y => val (d y x), fun x y hxy => ⟨val_pos _, ?_⟩, fun j => ?_, ?_⟩
  · change val (d x y) = 1 / val (d y x)
    rw [hd x y hxy, val_neg, one_div, inv_inv]
  · rw [product_eq hd, hW j, val_zero, inv_one]
  · rintro ⟨p, hp, h⟩
    refine hn ⟨fun x => Additive.ofMul ⟨p x, hp x⟩, fun x y e => ?_⟩
    refine Additive.toMul.injective (Subtype.ext ?_)
    change val (d x y) = val (_ - _)
    rw [val_sub]
    exact h y x (Ne.symm e)

/-- `x.comb.heights.rates.solution`: parts (a), (b) and (c) for `n ≥ 3` currencies. -/
theorem rates [Finite V] (hn : 3 ≤ Nat.card V) :
    (∀ r : V → V → ℝ, IsRates r →
      (FromPrices r ↔ ∀ x y z, x ≠ y → y ≠ z → z ≠ x → r x y * r y z * r z x = 1)) ∧
    (∀ o : V, (∀ r : V → V → ℝ, IsRates r → (FromPrices r ↔
        ∀ W : (⊤ : SimpleGraph V).Walk o o, W.length = 3 → product r W = 1)) ∧
      Nat.card (Quotient (sameSetoid o)) = (Nat.card V - 1) * (Nat.card V - 2) / 2) ∧
    (∀ k < (Nat.card V - 1) * (Nat.card V - 2) / 2, ∀ (o : Fin k → V)
      (W : ∀ j, (⊤ : SimpleGraph V).Walk (o j) (o j)),
      ∃ r : V → V → ℝ, IsRates r ∧ (∀ j, product r (W j) = 1) ∧ ¬ FromPrices r) := by
  have : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  exact ⟨fun r hr => partA hr, fun o => ⟨fun r hr => partB hr o, step3 o⟩,
    fun k hk o W => step4 hk o W⟩

end Arche.Lessons.Heights.Rates
