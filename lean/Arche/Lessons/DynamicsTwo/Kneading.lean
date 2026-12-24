import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Topology.Order.Real
import Mathlib.Tactic

/-!
# Itineraries are ordered like the points

A map `q` of `I = [0,1]` into itself that rises strictly on `[0, 1/2]` and falls strictly on
`[1/2, 1]`. The itinerary of `x` records on which side of `1/2` the points `qⁿ(x)` lie.
-/

noncomputable section

namespace Arche.Lessons.DynamicsTwo.Kneading

open Set Function

/-- The three symbols. -/
inductive Sym | L | C | R
  deriving DecidableEq

/-- The order `L < C < R`, through the ranks `0, 1, 2`. -/
def Sym.rank : Sym → ℕ
  | .L => 0
  | .C => 1
  | .R => 2

/-- The symbol of a point. -/
def sym (x : ℝ) : Sym := if x < 1 / 2 then .L else if x = 1 / 2 then .C else .R

/-- The itinerary `ι(x) = s₀ s₁ s₂ …`. -/
def itin (q : ℝ → ℝ) (x : ℝ) : ℕ → Sym := fun n => sym (q^[n] x)

/-- The number of `R` among the places `0, …, k-1` of a sequence. -/
def countR (a : ℕ → Sym) (k : ℕ) : ℕ := ((Finset.range k).filter fun i => a i = .R).card

/-- The strict signed order: at the first place `k` of difference the symbol decides, in the
order `L < C < R` if the common part has an even number of `R`, and in the reverse order if odd. -/
def SignedLt (a b : ℕ → Sym) : Prop :=
  ∃ k, (∀ i < k, a i = b i) ∧
    (if Even (countR a k) then (a k).rank < (b k).rank else (b k).rank < (a k).rank)

/-- The signed order. -/
def SignedLe (a b : ℕ → Sym) : Prop := a = b ∨ SignedLt a b

/-- The kneading sequence `κ(q) = ι(q(1/2))`. -/
def kneading (q : ℝ → ℝ) : ℕ → Sym := itin q (q (1 / 2))

/-- The shift `σ`, which removes the first symbol. -/
def shift (a : ℕ → Sym) : ℕ → Sym := fun i => a (i + 1)

/-- The symbol is monotone in the point. -/
lemma sym_rank_mono {a b : ℝ} (h : a < b) : (sym a).rank ≤ (sym b).rank := by
  unfold sym
  split_ifs <;> simp [Sym.rank] <;> linarith

lemma countR_succ (a : ℕ → Sym) (k : ℕ) :
    countR a (k + 1) = countR a k + if a k = .R then 1 else 0 := by
  unfold countR
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

variable {q : ℝ → ℝ}

lemma iter_mem (hI : MapsTo q (Icc 0 1) (Icc 0 1)) (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    q^[k] x ∈ Icc (0 : ℝ) 1 := (hI.iterate k) hx

/-- Step 1: if `x < y` and `ι(x)`, `ι(y)` agree at the places `0, …, k-1`, then `qᵏ(x) < qᵏ(y)`
when the number of `R` among these places is even, and `qᵏ(x) > qᵏ(y)` when it is odd; in
particular `qᵏ(x) ≠ qᵏ(y)`. -/
theorem step1 (hI : MapsTo q (Icc 0 1) (Icc 0 1))
    (hup : StrictMonoOn q (Icc 0 (1 / 2))) (hdown : StrictAntiOn q (Icc (1 / 2) 1))
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x < y) :
    ∀ k, (∀ i < k, itin q x i = itin q y i) →
      if Even (countR (itin q x) k) then q^[k] x < q^[k] y else q^[k] y < q^[k] x := by
  intro k
  induction k with
  | zero => intro _; simpa [countR] using hxy
  | succ k ih =>
    intro hag
    have ih' := ih fun i hi => hag i (by omega)
    have hk : sym (q^[k] x) = sym (q^[k] y) := hag k (by omega)
    have haI := iter_mem hI k hx
    have hbI := iter_mem hI k hy
    rw [iterate_succ_apply', iterate_succ_apply', countR_succ]
    show if Even (countR (itin q x) k + if sym (q^[k] x) = .R then 1 else 0) then _ else _
    have hsym : ∀ c : ℝ, (c < 1 / 2 ∧ sym c = .L) ∨ (c = 1 / 2 ∧ sym c = .C) ∨
        (1 / 2 < c ∧ sym c = .R) := by
      intro c
      rcases lt_trichotomy c (1 / 2) with h | h | h
      · exact Or.inl ⟨h, if_pos h⟩
      · exact Or.inr (Or.inl ⟨h, by rw [sym, if_neg (by rw [h]; norm_num), if_pos h]⟩)
      · exact Or.inr (Or.inr ⟨h, by rw [sym, if_neg (not_lt.2 h.le), if_neg h.ne']⟩)
    rcases hsym (q^[k] x) with ⟨h1, s1⟩ | ⟨h1, s1⟩ | ⟨h1, s1⟩ <;>
    rcases hsym (q^[k] y) with ⟨h2, s2⟩ | ⟨h2, s2⟩ | ⟨h2, s2⟩ <;>
    rw [s1, s2] at hk <;>
    try exact absurd hk (by decide)
    · -- The common symbol is `L`: both lie on the left half, where `q` keeps the order.
      simp only [s1, reduceCtorEq, if_false, add_zero]
      have m1 : q^[k] x ∈ Icc (0 : ℝ) (1 / 2) := ⟨haI.1, h1.le⟩
      have m2 : q^[k] y ∈ Icc (0 : ℝ) (1 / 2) := ⟨hbI.1, h2.le⟩
      split_ifs at ih' ⊢
      · exact hup m1 m2 ih'
      · exact hup m2 m1 ih'
    · -- The common symbol cannot be `C`: then `qᵏ(x) = qᵏ(y) = 1/2`.
      rw [h1, h2] at ih'
      split_ifs at ih' <;> exact absurd ih' (lt_irrefl _)
    · -- The common symbol is `R`: both lie on the right half, where `q` reverses the order.
      simp only [s1, if_true]
      have m1 : q^[k] x ∈ Icc (1 / 2 : ℝ) 1 := ⟨h1.le, haI.2⟩
      have m2 : q^[k] y ∈ Icc (1 / 2 : ℝ) 1 := ⟨h2.le, hbI.2⟩
      by_cases he : Even (countR (itin q x) k)
      · rw [if_pos he] at ih'
        rw [if_neg (by simpa [Nat.even_add_one] using he)]
        exact hdown m1 m2 ih'
      · rw [if_neg he] at ih'
        rw [if_pos (by simpa [Nat.even_add_one] using he)]
        exact hdown m2 m1 ih'

/-- Step 2, part (a): if `0 ≤ x < y ≤ 1`, then `ι(x) ≤ ι(y)` in the signed order. -/
theorem partA (hI : MapsTo q (Icc 0 1) (Icc 0 1))
    (hup : StrictMonoOn q (Icc 0 (1 / 2))) (hdown : StrictAntiOn q (Icc (1 / 2) 1))
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x < y) :
    SignedLe (itin q x) (itin q y) := by
  classical
  by_cases he : itin q x = itin q y
  · exact Or.inl he
  right
  have hex : ∃ k, itin q x k ≠ itin q y k := by
    by_contra h; push Not at h; exact he (funext h)
  -- The first place `k` where the itineraries differ.
  let k := Nat.find hex
  have hk : itin q x k ≠ itin q y k := Nat.find_spec hex
  have hbefore : ∀ i < k, itin q x i = itin q y i := fun i hi => by
    have := Nat.find_min hex hi; push Not at this; exact this
  refine ⟨k, hbefore, ?_⟩
  have s1 := step1 hI hup hdown hx hy hxy k hbefore
  have hrank : (itin q x k).rank ≠ (itin q y k).rank := by
    intro e; apply hk
    revert e; cases itin q x k <;> cases itin q y k <;> simp [Sym.rank]
  split_ifs at s1 ⊢
  · exact lt_of_le_of_ne (sym_rank_mono s1) hrank
  · exact lt_of_le_of_ne (sym_rank_mono s1) (Ne.symm hrank)

/-- top.dynamics.kneading.proof. For `q : [0,1] → [0,1]` continuous, strictly increasing on
`[0, 1/2]` and strictly decreasing on `[1/2, 1]`:
(a) `0 ≤ x < y ≤ 1` implies `ι(x) ≤ ι(y)` in the signed order;
(b) `σⁿ ι(x) ≤ κ(q)` for all `x ∈ I` and `n ≥ 1` with `s_{n-1} ≠ C`. -/
theorem certificate (_hcont : ContinuousOn q (Icc 0 1)) (hI : MapsTo q (Icc 0 1) (Icc 0 1))
    (hup : StrictMonoOn q (Icc 0 (1 / 2))) (hdown : StrictAntiOn q (Icc (1 / 2) 1)) :
    (∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → SignedLe (itin q x) (itin q y)) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ n, 1 ≤ n → itin q x (n - 1) ≠ .C →
      SignedLe (shift^[n] (itin q x)) (kneading q)) := by
  refine ⟨fun x y h0 hxy h1 => partA hI hup hdown ⟨h0, by linarith⟩ ⟨by linarith, h1⟩ hxy, ?_⟩
  -- Step 3, part (b).
  intro x hx n hn _hC
  have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- `σⁿ ι(x) = ι(qⁿ(x))`.
  have hshift : ∀ m, shift^[m] (itin q x) = itin q (q^[m] x) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iterate_succ_apply', ih]
      funext i
      simp only [shift, itin]
      rw [iterate_succ_apply, ← iterate_succ_apply' q m x, ← iterate_add_apply]
  rw [hshift]
  -- `qⁿ(x) = q(z)` with `z = q^{n-1}(x)`, and `q(z) ≤ q(1/2)`.
  set z := q^[n - 1] x
  have hz : z ∈ Icc (0 : ℝ) 1 := iter_mem hI (n - 1) hx
  have hqn : q^[n] x = q z := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [z, iterate_succ_apply']
  have hmax : q z ≤ q (1 / 2) := by
    rcases le_total z (1 / 2) with h | h
    · exact hup.monotoneOn ⟨hz.1, h⟩ ⟨by norm_num, le_rfl⟩ h
    · exact hdown.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨h, hz.2⟩ h
  rw [hqn]
  rcases hmax.lt_or_eq with hlt | heq
  · exact partA hI hup hdown (hI hz) (hI half) hlt
  · left; simp [kneading, heq]

end Arche.Lessons.DynamicsTwo.Kneading

end
