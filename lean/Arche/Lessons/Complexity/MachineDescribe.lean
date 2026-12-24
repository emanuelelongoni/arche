import Arche.Lessons.Complexity.MachineUniversal

/-!
# Descriptions of machines

Each machine with one work tape is described by a program of the universal machine: the symbols
and the states are written as words of a fixed length, a transition becomes a rule that compares
and rewrites these words.
-/

namespace Arche.Lessons.Complexity.Machine

open Relation

namespace Univ

/-- Words of a fixed length `n` for the elements of a finite set; the word of `z` is `0…0`. -/
structure Coding (α : Type) (z : α) where
  n : ℕ
  pos : 0 < n
  bit : α → ℕ → Bool
  zero : ∀ i, bit z i = false
  high : ∀ a i, n ≤ i → bit a i = false
  inj : ∀ a b, (∀ i < n, bit a i = bit b i) → a = b

lemma exists_coding (α : Type) [Finite α] (z : α) : Nonempty (Coding α z) := by
  classical
  let e := Finite.equivFin α
  refine ⟨⟨Nat.card α, (e z).pos, fun a i => decide (a ≠ z ∧ (e a).1 = i), by simp, fun a i h => ?_, fun a b h => ?_⟩⟩
  · have := (e a).2
    simp only [decide_eq_false_iff_not, not_and]
    omega
  by_cases ha : a = z <;> by_cases hb : b = z
  · rw [ha, hb]
  · have := h (e b) (e b).2
    simp [ha, hb] at this
  · have := h (e a) (e a).2
    simp [ha, hb] at this
  · have := h (e a) (e a).2
    simp only [ne_eq, ha, not_false_eq_true, and_self, decide_true, hb, true_and] at this
    exact e.injective (Fin.ext (of_decide_eq_true this.symm).symm)

/-- Read the word `f 0 … f (n-1)` and replace it by `f' 0 … f' (n-1)`. -/
def rewr (t : Fin 3) (n : ℕ) (f f' : ℕ → Bool) : List Act :=
  (List.range n).map fun i =>
    (t, fun s => if s = .bit (f i) then some (.bit (f' i)) else none, .R)

/-- Move the head back by `n` cells. -/
def back (t : Fin 3) (n : ℕ) : List Act := List.replicate n (t, some, .L)

lemma act1_iff {a : Act} {S S' : Store} : act1 a S = some S' ↔
    ∃ s s', S.tape a.1 (S.head a.1) = some s ∧ a.2.1 s = some s' ∧ S' =
      ⟨Function.update S.tape a.1 (Function.update (S.tape a.1) (S.head a.1) (some s')),
        Function.update S.head a.1 (S.head a.1 + a.2.2.int)⟩ := by
  simp only [act1, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨s, h, s', h', rfl⟩; exact ⟨s, s', h, h', rfl⟩
  · rintro ⟨s, s', h, h', rfl⟩; exact ⟨s, h, s', h', rfl⟩

lemma exec_one (a : Act) (S : Store) : exec [a] S = act1 a S := by simp [exec]

lemma exec_rewr {t : Fin 3} {n : ℕ} {f f' : ℕ → Bool} {S S' : Store} :
    exec (rewr t n f f') S = some S' ↔
      (∀ i < n, S.tape t (S.head t + i) = some (.bit (f i))) ∧ S' =
        ⟨Function.update S.tape t fun y => if S.head t ≤ y ∧ y < S.head t + n then
          some (.bit (f' (y - S.head t).toNat)) else S.tape t y,
          Function.update S.head t (S.head t + n)⟩ := by
  induction n generalizing S' with
  | zero =>
    have : (fun y => if S.head t ≤ y ∧ y < S.head t + (0 : ℕ) then
        some (Sign.bit (f' (y - S.head t).toNat)) else S.tape t y) = S.tape t := by
      funext y; rw [ite_eq_right (by push_cast; omega)]
    rw [this]
    simp only [rewr, exec, List.range_zero, List.map_nil, not_lt_zero, false_implies, implies_true,
      true_and, Nat.cast_zero, add_zero, Function.update_eq_self, Option.some.injEq]
    exact eq_comm
  | succ n ih =>
    rw [rewr, List.range_succ, List.map_append, exec_append, ← rewr, List.map_singleton]
    simp only [Option.bind_eq_some_iff, ih, exec_one, act1_iff]
    have new : ∀ s : Sign, (if s = .bit (f n) then some (Sign.bit (f' n)) else none) ≠ none ↔
        s = .bit (f n) := by intro s; split <;> simp [*]
    have key : Function.update (Function.update S.tape t fun y =>
          if S.head t ≤ y ∧ y < S.head t + n then some (Sign.bit (f' (y - S.head t).toNat))
          else S.tape t y) t (Function.update (fun y =>
          if S.head t ≤ y ∧ y < S.head t + n then some (Sign.bit (f' (y - S.head t).toNat))
          else S.tape t y) (S.head t + n) (some (.bit (f' n)))) =
        Function.update S.tape t fun y => if S.head t ≤ y ∧ y < S.head t + (n + 1 : ℕ) then
          some (Sign.bit (f' (y - S.head t).toNat)) else S.tape t y := by
      rw [Function.update_idem]
      congr 1
      funext y
      rw [Function.update_apply]
      by_cases h : y = S.head t + n
      · subst h
        rw [ite_eq_left rfl, ite_eq_left (by push_cast; omega)]
        simp
      · rw [ite_eq_right h]
        by_cases h' : S.head t ≤ y ∧ y < S.head t + n
        · rw [ite_eq_left h', ite_eq_left (by push_cast; omega)]
        · rw [ite_eq_right h', ite_eq_right (by push_cast; omega)]
    constructor
    · rintro ⟨S₁, ⟨h, rfl⟩, s, s', h₁, h₂, rfl⟩
      simp only [Function.update_self] at h₁ h₂ ⊢
      rw [ite_eq_right (by omega)] at h₁
      obtain rfl := (new s).mp (by rw [h₂]; simp)
      rw [ite_eq_left rfl] at h₂
      cases h₂
      refine ⟨fun i hi => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
        · exact h i l
        · exact h₁
      · rw [key, Function.update_idem]
        congr 2
        simp only [Dir.int]; push_cast; ring
    · rintro ⟨h, rfl⟩
      refine ⟨_, ⟨fun i hi => h i (by omega), rfl⟩, .bit (f n), .bit (f' n), ?_, ?_, ?_⟩
      · simp only [Function.update_self]
        rw [ite_eq_right (by omega)]
        exact h n (by omega)
      · simp
      · simp only [Function.update_self]
        rw [key, Function.update_idem]
        congr 2
        simp only [Dir.int]; push_cast; ring

lemma exec_back {t : Fin 3} {n : ℕ} {S S' : Store} : exec (back t n) S = some S' ↔
    (∀ i < n, S.tape t (S.head t - i) ≠ none) ∧
      S' = ⟨S.tape, Function.update S.head t (S.head t - n)⟩ := by
  induction n generalizing S' with
  | zero =>
    simp only [back, exec, List.replicate_zero, not_lt_zero, false_implies, implies_true,
      true_and, Nat.cast_zero, sub_zero, Function.update_eq_self, Option.some.injEq]
    exact eq_comm
  | succ n ih =>
    rw [back, List.replicate_succ', exec_append, ← back]
    simp only [Option.bind_eq_some_iff, ih, exec_one, act1_iff]
    constructor
    · rintro ⟨S₁, ⟨h, rfl⟩, s, s', h₁, h₂, rfl⟩
      simp only [Function.update_self] at h₁ h₂ ⊢
      cases h₂
      refine ⟨fun i hi => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
        · exact h i l
        · rw [h₁]; simp
      · rw [← h₁, Function.update_eq_self, Function.update_eq_self, Function.update_idem]
        congr 2
        simp only [Dir.int]; push_cast; ring
    · rintro ⟨h, rfl⟩
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (h n (by omega))
      refine ⟨_, ⟨fun i hi => h i (by omega), rfl⟩, s, s, ?_, rfl, ?_⟩
      · simpa using hs
      · simp only [Function.update_self]
        rw [← hs, Function.update_eq_self, Function.update_eq_self, Function.update_idem]
        congr 2
        simp only [Dir.int]; push_cast; ring

/-! ### The program of a machine -/

section describe
variable (M : TM) [Unique M.ι] (cΓ : Coding M.Γ M.blank) (cQ : Coding M.Q M.start)

/-- The move of the input head that is really carried out. -/
def eff (a : Sign) (d : Dir) : Dir :=
  if (a = .left ∧ d = .L) ∨ (a = .right ∧ d = .R) then .S else d

lemma eff_shift {x : List Bool} {p : ℕ} (hp : p ≤ x.length + 1) (d : Dir) :
    (shift x p d : ℤ) = p + (eff (sign x p) d).int := by
  cases p with
  | zero => cases d <;> simp [shift, eff, sign, Dir.int]
  | succ p =>
    by_cases h : p < x.length
    · cases d <;> simp [shift, eff, sign, Dir.int, h]
    · obtain rfl : p = x.length := by omega
      cases d <;> simp [shift, eff, sign, Dir.int]

/-- The three tapes: the input `x`, the tape `T` of the machine and the state `q`, with `l` cells on
the second and the third tape. -/
def shape (x : List Bool) (l : ℕ) (p : ℕ) (T : ℤ → M.Γ) (y : ℤ) (q : M.Q) (k : ℤ) : Store :=
  ⟨fun
    | 0 => fun z => if 0 ≤ z ∧ z ≤ x.length + 1 then some (sign x z.toNat) else none
    | 1 => fun z => if 0 ≤ z ∧ z < l then
        some (.bit (cΓ.bit (T (z / cΓ.n)) (z % cΓ.n).toNat)) else none
    | 2 => fun z => if 0 ≤ z ∧ z < l then some (.bit (cQ.bit q z.toNat)) else none, fun
    | 0 => p
    | 1 => y
    | 2 => k⟩

/-- The store that belongs to a configuration. -/
def shown (x : List Bool) (l : ℕ) (c : M.Conf) : Store :=
  shape M cΓ cQ x l c.p (c.tape default) (cΓ.n * c.head default) c.q 0

/-- The number of cells by which the head on the second tape has to go back. -/
def steps (b : ℕ) : Dir → ℕ
  | .L => 2 * b
  | .S => b
  | .R => 0

structure Move where
  q : M.Q
  a : Sign
  g : M.Γ
  q' : M.Q
  d : Dir
  g' : M.Γ
  μ : Dir

instance : Finite (Move M) := by
  have := M.finQ; have := M.finΓ
  refine Finite.of_injective (fun m : Move M => (m.q, m.a, m.g, m.q', m.d, m.g', m.μ)) ?_
  rintro ⟨⟩ ⟨⟩ h
  simpa using h

/-- The rule for a transition. -/
def moveRule (m : Move M) : Rule :=
  ⟨[(0, fun s => if s = m.a then some s else none, eff m.a m.d)] ++
    rewr 1 cΓ.n (cΓ.bit m.g) (cΓ.bit m.g') ++ back 1 (steps cΓ.n m.μ) ++
    rewr 2 cQ.n (cQ.bit m.q) (cQ.bit m.q') ++ back 2 cQ.n, false⟩

/-- The rule for an accepting state. -/
def stopRule (q : M.Q) : Rule := ⟨rewr 2 cQ.n (cQ.bit q) (cQ.bit q), true⟩

def Allowed (m : Move M) : Prop :=
  m.q ∉ M.acc ∪ M.rej ∧ M.tr m.q m.a (fun _ => m.g) m.q' m.d (fun _ => m.g') fun _ => m.μ

/-- The list of all rules. -/
noncomputable def rules : List Rule :=
  (Set.toFinite {m : Move M | Allowed M m}).toFinset.toList.map (moveRule M cΓ cQ) ++
    (have := M.finQ; (Set.toFinite M.acc).toFinset.toList.map (stopRule M cQ))

variable {M cΓ cQ}

omit [Unique M.ι] in
lemma mem_rules {r : Rule} : r ∈ rules M cΓ cQ ↔
    (∃ m, Allowed M m ∧ moveRule M cΓ cQ m = r) ∨ ∃ q ∈ M.acc, stopRule M cQ q = r := by
  simp [rules]

variable {x : List Bool} {l : ℕ} {c : M.Conf}

lemma block {b : ℕ} (hb : 0 < b) (h : ℤ) {i : ℕ} (hi : i < b) :
    ((b * h + i : ℤ) / b = h) ∧ ((b * h + i : ℤ) % b).toNat = i := by
  have hb' : (b : ℤ) ≠ 0 := by omega
  constructor
  · rw [Int.mul_add_ediv_left _ _ hb', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
  · rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; simp

lemma in_block {b : ℕ} (hb : 0 < b) (h y : ℤ) : y / b = h ↔ b * h ≤ y ∧ y < b * h + b := by
  rw [Int.ediv_eq_iff_of_pos (by omega)]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

variable {p : ℕ} {T : ℤ → M.Γ} {y h k : ℤ} {q : M.Q} {S' : Store}

omit [Unique M.ι] in
lemma shape_ext {S : Store} (h₀ : S.tape 0 = (shape M cΓ cQ x l p T y q k).tape 0)
    (h₁ : S.tape 1 = (shape M cΓ cQ x l p T y q k).tape 1)
    (h₂ : S.tape 2 = (shape M cΓ cQ x l p T y q k).tape 2)
    (h₃ : S.head 0 = p) (h₄ : S.head 1 = y) (h₅ : S.head 2 = k) :
    S = shape M cΓ cQ x l p T y q k := by
  refine Store.ext (funext fun t => ?_) (funext fun t => ?_) <;> fin_cases t <;> assumption

lemma input_iff {a : Sign} {d : Dir} (hp : p ≤ x.length + 1) :
    act1 (0, fun s => if s = a then some s else none, eff a d) (shape M cΓ cQ x l p T y q k) =
      some S' ↔ sign x p = a ∧ S' = shape M cΓ cQ x l (shift x p d) T y q k := by
  have read : (shape M cΓ cQ x l p T y q k).tape 0 ((shape M cΓ cQ x l p T y q k).head 0) =
      some (sign x p) := by
    simp only [shape]; rw [ite_eq_left (by omega)]; simp
  have new : (⟨Function.update (shape M cΓ cQ x l p T y q k).tape 0 (Function.update
      ((shape M cΓ cQ x l p T y q k).tape 0) ((shape M cΓ cQ x l p T y q k).head 0)
        (some (sign x p))), Function.update (shape M cΓ cQ x l p T y q k).head 0
        ((shape M cΓ cQ x l p T y q k).head 0 + (eff (sign x p) d).int)⟩ : Store) =
      shape M cΓ cQ x l (shift x p d) T y q k := by
    rw [← read, Function.update_eq_self, Function.update_eq_self]
    refine shape_ext rfl rfl rfl ?_ rfl rfl
    simp only [Function.update_self]
    exact (eff_shift hp d).symm
  rw [act1_iff]
  simp only [read]
  constructor
  · rintro ⟨s, s', h₁, h₂, rfl⟩
    cases h₁
    split at h₂
    · next e => cases h₂; subst e; exact ⟨rfl, new⟩
    · cases h₂
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, rfl, ite_eq_left rfl, new.symm⟩

lemma symbol_iff {g g' : M.Γ} :
    exec (rewr 1 cΓ.n (cΓ.bit g) (cΓ.bit g')) (shape M cΓ cQ x l p T (cΓ.n * h) q k) = some S' ↔
      (0 ≤ h ∧ cΓ.n * h + cΓ.n ≤ l ∧ T h = g) ∧
        S' = shape M cΓ cQ x l p (Function.update T h g') (cΓ.n * h + cΓ.n) q k := by
  have pos := cΓ.pos
  have read : (∀ i < cΓ.n, (shape M cΓ cQ x l p T (cΓ.n * h) q k).tape 1
      ((shape M cΓ cQ x l p T (cΓ.n * h) q k).head 1 + i) = some (.bit (cΓ.bit g i))) ↔
      0 ≤ h ∧ cΓ.n * h + cΓ.n ≤ l ∧ T h = g := by
    simp only [shape]
    constructor
    · intro H
      have in₁ : ∀ i < cΓ.n, 0 ≤ cΓ.n * h + (i : ℤ) ∧ cΓ.n * h + (i : ℤ) < l := by
        intro i hi
        by_contra k
        have := H i hi
        rw [ite_eq_right k] at this
        cases this
      have h₀ := in₁ 0 pos
      have h₁ := in₁ (cΓ.n - 1) (by omega)
      refine ⟨?_, by omega, cΓ.inj _ _ fun i hi => ?_⟩
      · by_contra! neg
        have : (cΓ.n : ℤ) * h < 0 := mul_neg_of_pos_of_neg (by omega) neg
        push_cast at h₀; omega
      · have := H i hi
        rw [ite_eq_left (in₁ i hi), (block pos _ hi).1, (block pos _ hi).2] at this
        simpa using this
    · rintro ⟨h₀, len, rfl⟩ i hi
      have : 0 ≤ (cΓ.n : ℤ) * h := by positivity
      rw [ite_eq_left (by omega), (block pos _ hi).1, (block pos _ hi).2]
  rw [exec_rewr, read]
  refine and_congr_right fun ⟨h₀, len, _⟩ => ?_
  have h₀' : 0 ≤ (cΓ.n : ℤ) * h := by positivity
  suffices e : _ = shape M cΓ cQ x l p (Function.update T h g') (cΓ.n * h + cΓ.n) q k by
    rw [← e]
  refine shape_ext rfl ?_ rfl rfl ?_ rfl
  · simp only [Function.update_self]
    funext z
    change (if (cΓ.n : ℤ) * h ≤ z ∧ z < cΓ.n * h + cΓ.n then
        some (Sign.bit (cΓ.bit g' (z - cΓ.n * h).toNat)) else if 0 ≤ z ∧ z < l then
          some (Sign.bit (cΓ.bit (T (z / cΓ.n)) (z % cΓ.n).toNat)) else none) =
      if 0 ≤ z ∧ z < l then
        some (Sign.bit (cΓ.bit (Function.update T h g' (z / cΓ.n)) (z % cΓ.n).toNat)) else none
    simp only [Function.update_apply, in_block pos]
    by_cases hz : cΓ.n * h ≤ z ∧ z < cΓ.n * h + cΓ.n
    · rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left (by omega)]
      obtain ⟨i, rfl⟩ : ∃ i : ℕ, z = cΓ.n * h + i := ⟨(z - cΓ.n * h).toNat, by omega⟩
      rw [(block pos h (by omega)).2]; simp
    · rw [ite_eq_right hz, ite_eq_right hz]
  · simp [shape]

lemma go_iff {n : ℕ} : exec (back 1 n) (shape M cΓ cQ x l p T y q k) = some S' ↔
    (∀ i < n, 0 ≤ y - (i : ℤ) ∧ y - (i : ℤ) < l) ∧ S' = shape M cΓ cQ x l p T (y - n) q k := by
  rw [exec_back]
  refine and_congr (forall₂_congr fun i _ => ?_) ?_
  · simp only [shape]
    split <;> simp_all
  · suffices e : _ = shape M cΓ cQ x l p T (y - n) q k by rw [← e]
    exact shape_ext rfl rfl rfl rfl (by simp [shape]) rfl

lemma state_iff {q' q'' : M.Q} :
    exec (rewr 2 cQ.n (cQ.bit q') (cQ.bit q'')) (shape M cΓ cQ x l p T y q 0) = some S' ↔
      (cQ.n ≤ l ∧ q = q') ∧ S' = shape M cΓ cQ x l p T y q'' cQ.n := by
  have pos := cQ.pos
  have read : (∀ i < cQ.n, (shape M cΓ cQ x l p T y q 0).tape 2
      ((shape M cΓ cQ x l p T y q 0).head 2 + i) = some (.bit (cQ.bit q' i))) ↔
      cQ.n ≤ l ∧ q = q' := by
    simp only [shape, zero_add]
    constructor
    · intro H
      have len : cQ.n ≤ l := by
        by_contra! k
        have := H (cQ.n - 1) (by omega)
        rw [ite_eq_right (by omega)] at this
        cases this
      refine ⟨len, cQ.inj _ _ fun i hi => ?_⟩
      have := H i hi
      rw [ite_eq_left (by omega)] at this
      simpa using this
    · rintro ⟨len, rfl⟩ i hi
      rw [ite_eq_left (by omega)]; simp
  rw [exec_rewr, read]
  refine and_congr_right fun ⟨len, _⟩ => ?_
  suffices e : _ = shape M cΓ cQ x l p T y q'' cQ.n by rw [← e]
  refine shape_ext rfl rfl ?_ rfl rfl ?_
  · simp only [Function.update_self]
    funext z
    change (if (0 : ℤ) ≤ z ∧ z < 0 + cQ.n then
        some (Sign.bit (cQ.bit q'' (z - 0).toNat)) else if 0 ≤ z ∧ z < l then
          some (Sign.bit (cQ.bit q z.toNat)) else none) =
      if 0 ≤ z ∧ z < l then some (Sign.bit (cQ.bit q'' z.toNat)) else none
    by_cases hz : (0 : ℤ) ≤ z ∧ z < 0 + cQ.n
    · rw [ite_eq_left hz, ite_eq_left (by omega), sub_zero]
    · rw [ite_eq_right hz]
      by_cases hl : 0 ≤ z ∧ z < l
      · rw [ite_eq_left hl, ite_eq_left hl, cQ.high _ _ (by omega), cQ.high _ _ (by omega)]
      · rw [ite_eq_right hl, ite_eq_right hl]
  · simp [shape]

lemma home_iff {n : ℕ} : exec (back 2 n) (shape M cΓ cQ x l p T y q k) = some S' ↔
    (∀ i < n, 0 ≤ k - (i : ℤ) ∧ k - (i : ℤ) < l) ∧ S' = shape M cΓ cQ x l p T y q (k - n) := by
  rw [exec_back]
  refine and_congr (forall₂_congr fun i _ => ?_) ?_
  · simp only [shape]
    split <;> simp_all
  · suffices e : _ = shape M cΓ cQ x l p T y q (k - n) by rw [← e]
    exact shape_ext rfl rfl rfl rfl rfl (by simp [shape])

/-- The configuration after a transition. -/
def after (x : List Bool) (c : M.Conf) (m : Move M) : M.Conf :=
  ⟨m.q', shift x c.p m.d, fun i => Function.update (c.tape i) (c.head i) m.g',
    fun i => c.head i + m.μ.int⟩

lemma steps_int (b : ℕ) (h : ℤ) (μ : Dir) :
    (b : ℤ) * h + b - steps b μ = b * (h + μ.int) := by
  cases μ <;> simp [steps, Dir.int] <;> ring

/-- A rule can be carried out if and only if the transition fits and there is enough place, and
then the new store is the one of the next configuration. -/
lemma move_iff {m : Move M} (hp : c.p ≤ x.length + 1) :
    exec (moveRule M cΓ cQ m).acts (shown M cΓ cQ x l c) = some S' ↔
      sign x c.p = m.a ∧ (0 ≤ c.head default ∧ cΓ.n * c.head default + cΓ.n ≤ l ∧
        c.tape default (c.head default) = m.g) ∧
        (∀ i < steps cΓ.n m.μ, 0 ≤ cΓ.n * c.head default + cΓ.n - (i : ℤ) ∧
          cΓ.n * c.head default + cΓ.n - (i : ℤ) < l) ∧ (cQ.n ≤ l ∧ c.q = m.q) ∧
        (∀ i < cQ.n, 0 ≤ cQ.n - (i : ℤ) ∧ cQ.n - (i : ℤ) < l) ∧
        S' = shown M cΓ cQ x l (after x c m) := by
  simp only [moveRule, exec_append, Option.bind_eq_some_iff, exec_one, shown]
  constructor
  · rintro ⟨S₄, ⟨S₃, ⟨S₂, ⟨S₁, h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    obtain ⟨a, rfl⟩ := (input_iff hp).mp h₁
    obtain ⟨b, rfl⟩ := symbol_iff.mp h₂
    obtain ⟨c, rfl⟩ := go_iff.mp h₃
    obtain ⟨d, rfl⟩ := state_iff.mp h₄
    obtain ⟨e, rfl⟩ := home_iff.mp h₅
    refine ⟨a, b, c, d, e, ?_⟩
    rw [steps_int, sub_self]
    rfl
  · rintro ⟨a, b, c, d, e, rfl⟩
    refine ⟨_, ⟨_, ⟨_, ⟨_, (input_iff hp).mpr ⟨a, rfl⟩, symbol_iff.mpr ⟨b, rfl⟩⟩,
      go_iff.mpr ⟨c, rfl⟩⟩, state_iff.mpr ⟨d, rfl⟩⟩, home_iff.mpr ⟨e, ?_⟩⟩
    rw [steps_int, sub_self]
    rfl

lemma stop_iff {q : M.Q} : (∃ S', exec (stopRule M cQ q).acts (shown M cΓ cQ x l c) = some S') ↔
    cQ.n ≤ l ∧ c.q = q := by
  simp only [stopRule, shown, state_iff]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

lemma shift_le (x : List Bool) {p : ℕ} (hp : p ≤ x.length + 1) (d : Dir) :
    shift x p d ≤ x.length + 1 := by
  cases d <;> simp [shift] <;> omega

/-- A round of the program is a step of the machine. -/
lemma round_step (hp : c.p ≤ x.length + 1)
    (h : Round (rules M cΓ cQ) (shown M cΓ cQ x l c) S') :
    ∃ c', M.Step x c c' ∧ S' = shown M cΓ cQ x l c' := by
  obtain ⟨r, hr, no, e⟩ := h
  rcases mem_rules.mp hr with ⟨m, ⟨run, t⟩, rfl⟩ | ⟨q, -, rfl⟩
  · obtain ⟨a, ⟨-, -, b⟩, -, ⟨-, q⟩, -, rfl⟩ := (move_iff hp).mp e
    refine ⟨_, ⟨by rwa [q], m.d, fun _ => m.g', fun _ => m.μ, ?_, rfl, rfl, rfl⟩, rfl⟩
    have : (fun i => c.tape i (c.head i)) = fun _ => m.g := by
      funext i; rw [Unique.eq_default i, b]
    rw [q, a, this]
    exact t
  · cases no

/-- A step of the machine is a round of the program, if there is enough place. -/
lemma step_round {c' : M.Conf} (hp : c.p ≤ x.length + 1) (s : M.Step x c c')
    (h₀ : 0 ≤ c.head default) (h₁ : 0 ≤ c'.head default)
    (h₂ : cΓ.n * c.head default + cΓ.n < l) (hQ : cQ.n < l) :
    Round (rules M cΓ cQ) (shown M cΓ cQ x l c) (shown M cΓ cQ x l c') := by
  obtain ⟨run, d, g, μ, t, e₁, e₂, e₃⟩ := s
  let m : Move M := ⟨c.q, sign x c.p, c.tape default (c.head default), c'.q, d, g default, μ default⟩
  have const : ∀ {α : Type} (f : M.ι → α), f = fun _ => f default := fun f => by
    funext i; rw [Unique.eq_default i]
  have hm : Allowed M m := by
    refine ⟨run, ?_⟩
    change M.tr c.q (sign x c.p) (fun _ => c.tape default (c.head default)) c'.q d
      (fun _ => g default) (fun _ => μ default)
    rw [← const g, ← const μ, ← const fun i => c.tape i (c.head i)]
    exact t
  have e : c' = after x c m := by
    refine Cfg.ext rfl e₁ (e₂.trans ?_) (e₃.trans ?_)
    · funext i; rw [Unique.eq_default i]; rfl
    · funext i; rw [Unique.eq_default i]; rfl
  refine ⟨_, mem_rules.mpr (.inl ⟨m, hm, rfl⟩), rfl, (move_iff hp).mpr ⟨rfl, ⟨h₀, by omega, rfl⟩,
    fun i hi => ?_, ⟨by omega, rfl⟩, fun i hi => by omega, by rw [e]⟩⟩
  have : (0 : ℤ) ≤ cΓ.n * (c.head default + (μ default).int) := by
    rw [e₃] at h₁
    positivity
  rw [← steps_int] at this
  change i < steps cΓ.n (μ default) at hi
  omega

/-- The entries of the three tapes for the input `x` and `l` marks. -/
def entries (x : List Bool) (l : ℕ) : List (Fin 3 × Sign) :=
  (0, .left) :: x.map (fun b => (0, .bit b)) ++ [(0, .right)] ++
    (List.replicate l [((1 : Fin 3), Sign.bit false), (2, .bit false)]).flatten

lemma contents_append (p q : List (Fin 3 × Sign)) (t : Fin 3) :
    contents (p ++ q) t = contents p t ++ contents q t := List.filterMap_append ..

lemma contents_marks (l : ℕ) (t : Fin 3) :
    contents (List.replicate l [((1 : Fin 3), Sign.bit false), (2, .bit false)]).flatten t =
      if t = 0 then [] else List.replicate l (.bit false) := by
  induction l with
  | zero => simp [contents]
  | succ l ih =>
    rw [List.replicate_succ, List.flatten_cons, contents_append, ih]
    fin_cases t <;> simp [contents, List.replicate_succ]

lemma contents_word (x : List Bool) (t : Fin 3) :
    contents (x.map fun b => ((0 : Fin 3), Sign.bit b)) t = if t = 0 then x.map .bit else [] := by
  induction x with
  | nil => simp [contents]
  | cons b x ih =>
    rw [List.map_cons, ← List.singleton_append, contents_append, ih]
    fin_cases t <;> simp [contents]

lemma store_entries (x : List Bool) (l : ℕ) :
    store (entries x l) = shown M cΓ cQ x l M.init := by
  have h₀ : contents (entries x l) 0 = .left :: x.map .bit ++ [.right] := by
    rw [entries, contents_append, contents_marks, contents_append, ← List.singleton_append,
      contents_append, contents_word]
    simp [contents]
  have h₁ : ∀ t ≠ 0, contents (entries x l) t = List.replicate l (.bit false) := by
    intro t ht
    rw [entries, contents_append, contents_marks, contents_append, ← List.singleton_append,
      contents_append, contents_word]
    simp [contents, ht, ht.symm]
  have blanks : ∀ z : ℤ, cells (List.replicate l (Sign.bit false)) z =
      if 0 ≤ z ∧ z < l then some (.bit false) else none := by
    intro z
    unfold cells
    by_cases h : 0 ≤ z
    · by_cases h' : z < l
      · rw [ite_eq_left h, ite_eq_left ⟨h, h'⟩, List.getElem?_replicate_of_lt (by omega)]
      · rw [ite_eq_left h, ite_eq_right (by omega), List.getElem?_eq_none (by simp; omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  refine shape_ext ?_ ?_ ?_ rfl (by simp [store, TM.init]) rfl
  · funext z
    change cells (contents (entries x l) 0) z =
      if 0 ≤ z ∧ z ≤ x.length + 1 then some (sign x z.toNat) else none
    rw [h₀]
    unfold cells
    by_cases h : 0 ≤ z
    · lift z to ℕ using h
      rw [ite_eq_left (by omega), Int.toNat_natCast]
      cases z with
      | zero => simp [sign]; omega
      | succ z =>
        simp only [List.cons_append, List.getElem?_cons_succ, sign]
        rcases lt_trichotomy z x.length with k | rfl | k
        · rw [ite_eq_left (by push_cast; omega), List.getElem?_append_left (by simpa using k)]
          simp [k]
        · rw [ite_eq_left (by push_cast; omega)]; simp
        · rw [ite_eq_right (by push_cast; omega), List.getElem?_eq_none (by simp; omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  · funext z
    change cells (contents (entries x l) 1) z = if 0 ≤ z ∧ z < l then
      some (Sign.bit (cΓ.bit M.blank (z % cΓ.n).toNat)) else none
    rw [h₁ 1 (by decide), blanks, cΓ.zero]
  · funext z
    change cells (contents (entries x l) 2) z = if 0 ≤ z ∧ z < l then
      some (Sign.bit (cQ.bit M.start z.toNat)) else none
    rw [h₁ 2 (by decide), blanks, cQ.zero]

end describe

/-- Each machine `M` with one work tape has a description: if the universal machine accepts the
description together with `x` and some marks, then `M` accepts `x`; and if `M` accepts `x` by a
computation in the cells `0, …, l' - 1`, then the universal machine accepts, as soon as there are
at least `B l' + B` marks. -/
theorem described (M : TM) [Unique M.ι] : ∃ (rs : List Rule) (B : ℕ), ∀ x l,
    (U.Accepts (code rs (entries x l)) → M.Accepts x) ∧
    ∀ l' : ℕ, B * l' + B ≤ l → (∃ f N, M.Comp x f N ∧ (f N).q ∈ M.acc ∧
      ∀ j ≤ N, 0 ≤ (f j).head default ∧ (f j).head default < l') →
      U.Accepts (code rs (entries x l)) := by
  have := M.finQ; have := M.finΓ
  obtain ⟨cΓ⟩ := exists_coding M.Γ M.blank
  obtain ⟨cQ⟩ := exists_coding M.Q M.start
  refine ⟨rules M cΓ cQ, cΓ.n + cQ.n + 1, fun x l => ⟨fun h => ?_, ?_⟩⟩
  · rw [universal, store_entries (M := M) (cΓ := cΓ) (cQ := cQ)] at h
    obtain ⟨S, rounds, r, hr, y, e⟩ := h
    have : ∃ c, M.Reach x c ∧ c.p ≤ x.length + 1 ∧ S = shown M cΓ cQ x l c := by
      clear e
      induction rounds with
      | refl => exact ⟨_, .refl, by simp [TM.init], rfl⟩
      | tail _ s ih =>
        obtain ⟨c, hc, hp, rfl⟩ := ih
        obtain ⟨c', s', rfl⟩ := round_step hp s
        refine ⟨c', hc.tail s', ?_, rfl⟩
        obtain ⟨-, d, _, _, -, k, -⟩ := s'
        rw [k]; exact shift_le x hp d
    obtain ⟨c, hc, hp, rfl⟩ := this
    rcases mem_rules.mp hr with ⟨m, -, rfl⟩ | ⟨q, hq, rfl⟩
    · cases y
    · exact ⟨c, hc, by rw [(stop_iff.mp e).2]; exact hq⟩
  · rintro l' len ⟨f, N, hf, acc, inside⟩
    rw [universal, store_entries (M := M) (cΓ := cΓ) (cQ := cQ)]
    have pos : 0 < l' := by have := inside 0 (by omega); omega
    have big : cΓ.n * l' + cΓ.n + cQ.n < l := by nlinarith
    have go : ∀ j ≤ N, (f j).p ≤ x.length + 1 ∧ ReflTransGen (Round (rules M cΓ cQ))
        (shown M cΓ cQ x l M.init) (shown M cΓ cQ x l (f j)) := by
      intro j
      induction j with
      | zero => intro _; rw [hf.1]; exact ⟨by simp [TM.init], .refl⟩
      | succ j ih =>
        intro hj
        obtain ⟨hp, r⟩ := ih (by omega)
        have s := hf.2 j (by omega)
        have h₁ := inside j (by omega)
        refine ⟨?_, r.tail (step_round hp s h₁.1 (inside (j + 1) hj).1 ?_ (by omega))⟩
        · obtain ⟨-, d, _, _, -, k, -⟩ := s
          rw [k]; exact shift_le x hp d
        · have : (cΓ.n : ℤ) * (f j).head default ≤ cΓ.n * l' :=
            mul_le_mul_of_nonneg_left h₁.2.le (by omega)
          zify at big; omega
    exact ⟨_, (go N le_rfl).2, _, mem_rules.mpr (.inr ⟨_, acc, rfl⟩), rfl,
      stop_iff.mpr ⟨by omega, rfl⟩⟩

end Univ
end Arche.Lessons.Complexity.Machine
