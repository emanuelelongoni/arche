import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Arche.Lessons.LatticePaths.Objects

/-!
# Handshakes that do not cross

An arrangement sends each person at the table to the partner. The partner of the first person cuts
the table into two smaller ones, which gives the recursion of the Catalan numbers.
-/

namespace Arche.Lessons.First.W9Series.Handshakes

open Finset
open LatticePaths.Objects (C C_formula determined number)

/-- The four seats are different and stand in this order around the table: going round from `a`,
one meets `b`, then `c`, then `d`, and the step from the last seat to the first is somewhere. -/
def Around {N : ℕ} (a b c d : Fin N) : Prop :=
  (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨ (c < d ∧ d < a ∧ a < b) ∨
    (d < a ∧ a < b ∧ b < c)

/-- An arrangement of the `2n` people: `σ x` is the one with whom `x` shakes hands. -/
structure Arrangement (n : ℕ) (σ : Fin (2*n) → Fin (2*n)) : Prop where
  back : ∀ x, σ (σ x) = x
  other : ∀ x, σ x ≠ x
  cross : ¬ ∃ a b c d, Around a b c d ∧ σ a = c ∧ σ b = d

/-- The number `hₙ` of ways for `2n` people. -/
noncomputable def h (n : ℕ) : ℕ := Nat.card {σ // Arrangement n σ}

/-! ### The people in a section of a row -/

/-- An arrangement of the people `p, …, q-1` without crossings. The map fixes all other numbers. -/
structure Row (p q : ℕ) (f : ℕ → ℕ) : Prop where
  back : ∀ x, f (f x) = x
  out : ∀ x, x < p ∨ q ≤ x → f x = x
  other : ∀ x, p ≤ x → x < q → f x ≠ x
  cross : ∀ a b, a < b → b < f a → f a < f b → False

variable {p q t : ℕ} {f g k : ℕ → ℕ}

lemma Row.cast {p' q' : ℕ} (r : Row p q f) (hp : p = p') (hq : q = q') : Row p' q' f := by
  subst hp hq; exact r

/-- They shake hands among themselves. -/
lemma Row.mem (r : Row p q f) {x : ℕ} (h : p ≤ x) (h' : x < q) : p ≤ f x ∧ f x < q := by
  by_contra c
  have := r.out (f x) (by omega)
  rw [r.back] at this
  exact r.other x h h' this.symm

/-- Only the number of people matters, and at a round table a crossing can be read from any seat. -/
def seats (n p : ℕ) : {σ // Arrangement n σ} ≃ {f // Row p (p+2*n) f} where
  toFun σ := ⟨fun x => if h : p ≤ x ∧ x < p+2*n then p + σ.1 ⟨x-p, by omega⟩ else x, by
    obtain ⟨σ, s⟩ := σ
    refine ⟨fun x => ?_, fun x h => dite_eq_right (by omega), fun x h h' => ?_, fun a b h₁ h₂ h₃ => ?_⟩
    · by_cases h : p ≤ x ∧ x < p+2*n
      · have := (σ ⟨x-p, by omega⟩).2
        simp only [dite_eq_left h]
        rw [dite_eq_left (by omega)]
        simp only [Nat.add_sub_cancel_left, Fin.eta, s.back]
        omega
      · simp only [dite_eq_right h]
    · rw [dite_eq_left ⟨h, h'⟩]
      have := s.other ⟨x-p, by omega⟩
      rw [Ne, Fin.ext_iff] at this
      change p + (σ ⟨x-p, _⟩ : ℕ) ≠ x
      change (σ ⟨x-p, _⟩ : ℕ) ≠ x-p at this
      omega
    · by_cases ha : p ≤ a ∧ a < p+2*n
      · by_cases hb : p ≤ b ∧ b < p+2*n
        · simp only [dite_eq_left ha, dite_eq_left hb] at h₂ h₃
          refine s.cross ⟨⟨a-p, by omega⟩, ⟨b-p, by omega⟩, _, _, .inl ⟨?_, ?_, ?_⟩, rfl, rfl⟩ <;>
            rw [Fin.lt_def] <;> (try dsimp only) <;> omega
        · simp only [dite_eq_left ha, dite_eq_right hb] at h₂ h₃
          have := (σ ⟨a-p, by omega⟩).2
          omega
      · simp only [dite_eq_right ha] at h₂
        omega⟩
  invFun f := ⟨fun i => ⟨f.1 (p+i) - p, by
      have := f.2.mem (x := p+i) (by omega) (by omega); omega⟩, by
    obtain ⟨f, r⟩ := f
    have m (i : Fin (2*n)) := r.mem (x := p+i) (by omega) (by omega)
    refine ⟨fun x => Fin.ext ?_, fun x h => ?_, ?_⟩
    · have := m x
      dsimp only
      rw [Nat.add_sub_cancel' this.1, r.back]; omega
    · have := m x
      rw [Fin.ext_iff] at h
      dsimp only at h
      exact r.other (p+x) (by omega) (by omega) (by omega)
    · rintro ⟨a, b, c, d, o, rfl, rfl⟩
      have ha := m a
      have hb := m b
      have ba := r.back (p+a)
      have bb := r.back (p+b)
      simp only [Around, Fin.lt_def] at o
      rcases o with o | o | o | o
      · exact r.cross (p+a) (p+b) (by omega) (by omega) (by omega)
      · exact r.cross (p+b) (f (p+a)) (by omega) (by omega) (by omega)
      · exact r.cross (f (p+a)) (f (p+b)) (by omega) (by omega) (by omega)
      · exact r.cross (f (p+b)) (p+a) (by omega) (by omega) (by omega)⟩
  left_inv σ := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    dsimp only
    rw [dite_eq_left (by omega)]
    simp
  right_inv f := by
    apply Subtype.ext
    funext x
    dsimp only
    split_ifs with h
    · have := f.2.mem h.1 h.2
      rw [Nat.add_sub_cancel' h.1]; omega
    · exact (f.2.out x (by omega)).symm

lemma card_row (n p : ℕ) : Nat.card {f // Row p (p+2*n) f} = h n :=
  (Nat.card_congr (seats n p)).symm

instance (n : ℕ) : Finite {σ // Arrangement n σ} := inferInstance

lemma finite_row (n p : ℕ) : Finite {f // Row p (p+2*n) f} := .of_equiv _ (seats n p)

/-- People who shake hands among themselves are even in number. -/
lemma Row.even (r : Row p q f) : Even (q-p) := by
  have : ∑ _x ∈ Ico p q, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun x _ => f x) (fun _ _ => by decide) ?_ ?_ fun x _ => r.back x
    · intro x hx _
      rw [mem_Ico] at hx
      exact r.other x hx.1 hx.2
    · intro x hx
      rw [mem_Ico] at hx ⊢
      exact r.mem hx.1 hx.2
  rwa [sum_const, Nat.card_Ico, nsmul_one, ZMod.natCast_eq_zero_iff_even] at this

/-! ### Step 1: the partner of the first person -/

/-- The restriction to the people `u, …, v-1`. -/
def res (u v : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ := if u ≤ x ∧ x < v then f x else x

/-- If they shake hands among themselves, this is an arrangement. -/
lemma Row.res (r : Row p q f) {u v : ℕ} (hu : p ≤ u) (hv : v ≤ q)
    (m : ∀ x, u ≤ x → x < v → u ≤ f x ∧ f x < v) : Row u v (res u v f) := by
  refine ⟨fun x => ?_, fun x h => ite_eq_right (by omega), fun x h h' => ?_, fun a b h₁ h₂ h₃ => ?_⟩
  · by_cases h : u ≤ x ∧ x < v
    · simp only [Handshakes.res, ite_eq_left h, ite_eq_left (m x h.1 h.2), r.back]
    · simp only [Handshakes.res, ite_eq_right h]
  · rw [Handshakes.res, ite_eq_left ⟨h, h'⟩]
    exact r.other x (by omega) (by omega)
  · unfold Handshakes.res at h₂ h₃
    by_cases ha : u ≤ a ∧ a < v
    · have := m a ha.1 ha.2
      rw [ite_eq_left ha] at h₂ h₃
      rw [ite_eq_left (by omega)] at h₃
      exact r.cross a b h₁ h₂ h₃
    · rw [ite_eq_right ha] at h₂; omega

/-- The people between the first one and the partner shake hands among themselves, since otherwise
arms would cross. -/
lemma Row.left (r : Row p q f) (hpq : p < q) :
    ∀ x, p+1 ≤ x → x < f p → p+1 ≤ f x ∧ f x < f p := by
  intro x h h'
  have hp := r.mem le_rfl hpq
  have hx := r.mem (x := x) (by omega) (by omega)
  have back := r.back x
  have back' := r.back p
  have h₁ : f x ≠ p := fun e => by rw [e] at back; omega
  have h₂ : f x ≠ f p := fun e => by rw [e, back'] at back; omega
  have h₃ : ¬ f p < f x := fun l => r.cross p x (by omega) h' l
  omega

/-- The remaining people also shake hands among themselves. -/
lemma Row.right (r : Row p q f) (hpq : p < q) :
    ∀ x, f p + 1 ≤ x → x < q → f p + 1 ≤ f x ∧ f x < q := by
  intro x h h'
  have hp := r.mem le_rfl hpq
  have hx := r.mem (x := x) (by omega) h'
  have back := r.back x
  have back' := r.back p
  have h₁ : f x ≠ p := fun e => by rw [e] at back; omega
  have h₂ : f x ≠ f p := fun e => by rw [e, back'] at back; omega
  have h₃ : ¬ f x < f p := fun l => by
    have := r.left hpq (f x) (by omega) l
    omega
  omega

/-- The whole table from the two sides: `p` shakes hands with `t`. -/
def join (p t : ℕ) (g k : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x = p then t else if x = t then p else if x < t then g x else k x

lemma join_first : join p t g k p = t := ite_eq_left rfl

/-- Any two arrangements on the two sides give one for the whole table. -/
lemma join_row (hpt : p < t) (htq : t < q) (hg : Row (p+1) t g) (hk : Row (t+1) q k) :
    Row p q (join p t g k) := by
  have a₁ : join p t g k p = t := join_first
  have a₂ : join p t g k t = p := by rw [join, ite_eq_right (by omega), ite_eq_left rfl]
  have a₃ (x : ℕ) (h : p < x) (h' : x < t) : join p t g k x = g x ∧ p < g x ∧ g x < t := by
    have := hg.mem (x := x) h h'
    exact ⟨by rw [join, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h'], this⟩
  have a₄ (x : ℕ) (h : t < x) (h' : x < q) : join p t g k x = k x ∧ t < k x ∧ k x < q := by
    have := hk.mem (x := x) h h'
    exact ⟨by rw [join, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)], this⟩
  have a₅ (x : ℕ) (h : x < p ∨ q ≤ x) : join p t g k x = x := by
    rw [join, ite_eq_right (by omega), ite_eq_right (by omega)]
    split_ifs
    · exact hg.out x (by omega)
    · exact hk.out x (by omega)
  have cases (x : ℕ) : x = p ∨ x = t ∨ (p < x ∧ x < t) ∨ (t < x ∧ x < q) ∨ (x < p ∨ q ≤ x) := by
    omega
  refine ⟨fun x => ?_, a₅, fun x h h' => ?_, fun a b h₁ h₂ h₃ => ?_⟩
  · rcases cases x with rfl | rfl | h | h | h
    · rw [a₁, a₂]
    · rw [a₂, a₁]
    · obtain ⟨e, l⟩ := a₃ x h.1 h.2
      rw [e, (a₃ _ l.1 l.2).1, hg.back]
    · obtain ⟨e, l⟩ := a₄ x h.1 h.2
      rw [e, (a₄ _ l.1 l.2).1, hk.back]
    · rw [a₅ x h, a₅ x h]
  · rcases cases x with rfl | rfl | h | h | h
    · omega
    · omega
    · rw [(a₃ x h.1 h.2).1]; exact hg.other x h.1 h.2
    · rw [(a₄ x h.1 h.2).1]; exact hk.other x h.1 h.2
    · omega
  · rcases cases a with rfl | rfl | h | h | h
    · rw [a₁] at h₂ h₃
      have := a₃ b h₁ h₂
      omega
    · omega
    · obtain ⟨e, l⟩ := a₃ a h.1 h.2
      rw [e] at h₂ h₃
      rw [(a₃ b (by omega) (by omega)).1] at h₃
      exact hg.cross a b h₁ h₂ h₃
    · obtain ⟨e, l⟩ := a₄ a h.1 h.2
      rw [e] at h₂ h₃
      rw [(a₄ b (by omega) (by omega)).1] at h₃
      exact hk.cross a b h₁ h₂ h₃
    · rw [a₅ a h] at h₂; omega

/-- The two sides of the joined table are the given ones. -/
lemma res_join (hpt : p < t) (hg : Row (p+1) t g) (hk : Row (t+1) q k) :
    res (p+1) t (join p t g k) = g ∧ res (t+1) q (join p t g k) = k := by
  constructor <;> funext x <;> unfold res join
  · split_ifs
    all_goals first | omega | exact (hg.out x (by omega)).symm
  · split_ifs
    all_goals first | omega | exact (hk.out x (by omega)).symm

/-- An arrangement consists of the first handshake and the two sides. -/
lemma join_res (r : Row p q f) (hpq : p < q) :
    join p (f p) (res (p+1) (f p) f) (res (f p + 1) q f) = f := by
  have := r.mem le_rfl hpq
  funext x
  unfold join res
  split_ifs with h₁ h₂
  · rw [h₁]
  · rw [h₂, r.back]
  · rfl
  · exact (r.out x (by omega)).symm
  · rfl
  · exact (r.out x (by omega)).symm

/-- With `2n+2` people the first one, `0`, shakes hands with `2i+1` for some `i ≤ n`. Then `2i` and
`2(n-i)` people remain on the two sides, and their arrangements are arbitrary. -/
lemma cut (n : ℕ) : Function.Bijective
    fun y : Σ i : Fin (n+1), {g // Row 1 (1+2*i) g} × {k // Row (2*i+2) (2*i+2+2*(n-i)) k} =>
      (⟨join 0 (2*y.1+1) y.2.1.1 y.2.2.1, join_row (by omega) (by omega)
        (y.2.1.2.cast (by omega) (by omega)) (y.2.2.2.cast (by omega) (by omega))⟩ :
        {f // Row 0 (0+2*(n+1)) f}) := by
  constructor
  · rintro ⟨i, ⟨g, hg⟩, ⟨k, hk⟩⟩ ⟨j, ⟨g', hg'⟩, ⟨k', hk'⟩⟩ e
    have e : join 0 (2*i+1) g k = join 0 (2*j+1) g' k' := congrArg Subtype.val e
    have first := congrFun e 0
    rw [join_first, join_first] at first
    obtain rfl : i = j := Fin.ext (by omega)
    have a := res_join (p := 0) (t := 2*i+1) (by omega) (hg.cast (by omega) (by omega)) hk
    have a' := res_join (p := 0) (t := 2*i+1) (by omega) (hg'.cast (by omega) (by omega)) hk'
    rw [e] at a
    obtain rfl : g = g' := a.1.symm.trans a'.1
    obtain rfl : k = k' := a.2.symm.trans a'.2
    rfl
  · rintro ⟨f, r⟩
    have hp := r.mem le_rfl (by omega : 0 < 0+2*(n+1))
    have l := r.res (u := 0+1) (v := f 0) (by omega) (by omega) (r.left (by omega))
    have l' := r.res (u := f 0 + 1) (v := 0+2*(n+1)) (by omega) le_rfl (r.right (by omega))
    have ne := r.other 0 le_rfl (by omega)
    obtain ⟨i, hi⟩ := l.even
    have t : f 0 = 2*i+1 := by omega
    have whole := join_res r (by omega)
    rw [t] at l l' whole
    obtain ⟨j, rfl⟩ : ∃ j : Fin (n+1), (j:ℕ) = i := ⟨⟨i, by omega⟩, rfl⟩
    exact ⟨⟨j, ⟨_, l.cast (by omega) (by omega)⟩, ⟨_, l'.cast (by omega) (by omega)⟩⟩,
      Subtype.ext whole⟩

/-- `x.comb.genfun.handshakes.solution`, step 1: for no people there is one way. -/
theorem h_zero : h 0 = 1 := by
  have : Unique {σ // Arrangement 0 σ} :=
    { default := ⟨id, ⟨fun x => x.elim0, fun x => x.elim0, fun ⟨a, _⟩ => a.elim0⟩⟩
      uniq := fun σ => Subtype.ext (funext fun x => x.elim0) }
  exact Nat.card_unique

/-- `x.comb.genfun.handshakes.solution`, step 1: the recursion. -/
theorem recursion (n : ℕ) : h (n+1) = ∑ i ∈ range (n+1), h i * h (n-i) := by
  have (i : Fin (n+1)) := finite_row i 1
  have (i : Fin (n+1)) := finite_row (n-i) (2*i+2)
  rw [← card_row (n+1) 0, ← Nat.card_congr (Equiv.ofBijective _ (cut n)), Nat.card_sigma]
  simp only [Nat.card_prod, card_row]
  exact Fin.sum_univ_eq_sum_range (fun i => h i * h (n-i)) (n+1)

/-! ### Step 2: the recursion determines the numbers -/

/-- `x.comb.genfun.handshakes.solution`: `hₙ = Cₙ`, and there are 42 ways for ten people. -/
theorem handshakes :
    (∀ n : ℕ, (h n : ℚ) = 1/((n:ℚ)+1) * ((2*n).choose n : ℕ)) ∧ h 5 = 42 := by
  have all (n : ℕ) : (h n : ℚ) = 1/((n:ℚ)+1) * ((2*n).choose n : ℕ) := by
    rw [determined h h_zero recursion n, C_formula, number]
  refine ⟨all, ?_⟩
  have := all 5
  rw [show Nat.choose (2*5) 5 = 252 by decide] at this
  norm_num at this
  exact_mod_cast this

end Arche.Lessons.First.W9Series.Handshakes
