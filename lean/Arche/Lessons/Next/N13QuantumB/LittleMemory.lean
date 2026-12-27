import Arche.Lessons.Next.N13QuantumB.Paths

/-! One path after the other on the same paper. -/

open Matrix
open Arche.Lessons.Quantum.Shared Arche.Lessons.Quantum.DeutschJozsa
open Arche.Lessons.Next.N13QuantumB.Shared Arche.Lessons.Next.N13QuantumB.Paths

noncomputable section
namespace Arche.Lessons.Next.N13QuantumB.LittleMemory

variable {n h : ℕ}

/-- The registers: two words and two integers. -/
structure Reg (n h : ℕ) where
  z : Str n
  w : Fin h → Fin 2
  D : ℤ
  S : ℤ

/-- The three kinds of actions of the calculation. -/
inductive Act (n h : ℕ)
  /-- Take the next `z` and put `D = 0`. -/
  | start (z : Str n)
  /-- Take the next `w`, follow its path, and change `D` if it ends at `z`. -/
  | follow (w : Fin h → Fin 2)
  /-- Add `D²` to `S`. -/
  | add

/-- Is this the following of a path? -/
def Act.isFollow : Act n h → Bool
  | follow _ => true
  | _ => false

/-- What an action does with the registers. -/
def act (l : Steps n h) (x : Str n) (q : Reg n h) : Act n h → Reg n h
  | .start z => { q with z := z, D := 0 }
  | .follow w => { q with
      w := w
      D := if l.walk x w = q.z then (if Even (l.ones x w) then q.D + 1 else q.D - 1) else q.D }
  | .add => { q with S := q.S + q.D ^ 2 }

/-- The registers after a list of actions. -/
def exec (l : Steps n h) (x : Str n) : Reg n h → List (Act n h) → Reg n h := List.foldl (act l x)

/-- The loop: for each `z`, one after the other, put `D = 0`, follow all paths, and add `D²`. -/
def loop (zs : List (Str n)) (ws : List (Fin h → Fin 2)) : List (Act n h) :=
  zs.flatMap fun z => .start z :: (ws.map .follow ++ [.add])

/-- `P` holds in each state that occurs, the first and the last one included. -/
def Always (l : Steps n h) (x : Str n) (P : Reg n h → Prop) (q : Reg n h) :
    List (Act n h) → Prop
  | [] => P q
  | a :: as => P q ∧ Always l x P (act l x q a) as

variable {l : Steps n h} {x : Str n} {P : Reg n h → Prop}

theorem always_append (q : Reg n h) (as bs : List (Act n h)) (h1 : Always l x P q as)
    (h2 : Always l x P (exec l x q as) bs) : Always l x P q (as ++ bs) := by
  induction as generalizing q with
  | nil => exact h2
  | cons a as ih => exact ⟨h1.1, ih _ h1.2 h2⟩

theorem always_take (q : Reg n h) (as : List (Act n h)) (h1 : Always l x P q as) (k : ℕ) :
    P (exec l x q (as.take k)) := by
  induction as generalizing q k with
  | nil => rw [List.take_nil]; exact h1
  | cons a as ih =>
    cases k with
    | zero => exact h1.1
    | succ k => exact ih _ h1.2 k

/-- The bounds of part (b). -/
def Bounds (q : Reg n h) : Prop := |q.D| ≤ 2 ^ h ∧ 0 ≤ q.S ∧ q.S ≤ 2 ^ h

/-- Following the paths of a list changes `D` by the signs of the paths that end at `z`. -/
theorem follow_exec (q : Reg n h) (ws : List (Fin h → Fin 2)) :
    (exec l x q (ws.map .follow)).D =
      q.D + (ws.map fun w => if l.walk x w = q.z then (-1 : ℤ) ^ l.ones x w else 0).sum ∧
    (exec l x q (ws.map .follow)).S = q.S := by
  induction ws generalizing q with
  | nil => simp [exec]
  | cons w ws ih =>
    obtain ⟨a, b⟩ := ih (act l x q (.follow w))
    refine ⟨a.trans ?_, b⟩
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    simp only [act]
    rcases Nat.even_or_odd (l.ones x w) with e | e
    · simp only [e, e.neg_one_pow, ite_true]
      split_ifs <;> simp
    · simp only [Nat.not_even_iff_odd.2 e, e.neg_one_pow, ite_false]
      split_ifs <;> ring

/-- Step 2 for `D`: it is a sum of at most as many terms `±1` as paths were followed. -/
theorem follow_bounds (q : Reg n h) (ws : List (Fin h → Fin 2))
    (hD : |q.D| + ws.length ≤ 2 ^ h) (h0 : 0 ≤ q.S) (h1 : q.S ≤ 2 ^ h) :
    Always l x Bounds q (ws.map .follow) := by
  induction ws generalizing q with
  | nil => exact ⟨by simpa using hD, h0, h1⟩
  | cons w ws ih =>
    rw [List.length_cons] at hD
    push_cast at hD
    refine ⟨⟨by linarith [Int.natCast_nonneg ws.length], h0, h1⟩, ih _ ?_ h0 h1⟩
    have : |(act l x q (.follow w)).D| ≤ |q.D| + 1 := by
      simp only [act]
      split_ifs
      · exact (abs_add_le _ _).trans (by simp)
      · exact (abs_sub _ _).trans (by simp)
      · linarith
    linarith

variable {ws : List (Fin h → Fin 2)}

/-- Step 1: after the last `w` the number `D` is `a_z - b_z`. -/
theorem after_last (hw : ws.Nodup) (all : ∀ w, w ∈ ws) (z : Str n) :
    (ws.map fun w => if l.walk x w = z then (-1 : ℤ) ^ l.ones x w else 0).sum =
      l.even x z - l.odd x z := by
  classical
  rw [← List.sum_toFinset _ hw, ← signed, Finset.sum_filter]
  exact Finset.sum_congr (by ext w; simp [all]) fun _ _ => rfl

theorem ws_length (hw : ws.Nodup) (all : ∀ w, w ∈ ws) : ws.length = 2 ^ h := by
  classical
  rw [← List.toFinset_card_of_nodup hw, show ws.toFinset = Finset.univ by ext w; simp [all]]
  simp

/-- One round of the outer loop: the state after it, and the bounds during it. -/
theorem round (hw : ws.Nodup) (all : ∀ w, w ∈ ws) (q : Reg n h) (hq : Bounds q) (z : Str n)
    (room : q.S + ((l.even x z : ℤ) - l.odd x z) ^ 2 ≤ 2 ^ h) :
    (exec l x q (.start z :: (ws.map .follow ++ [.add]))).S =
      q.S + ((l.even x z : ℤ) - l.odd x z) ^ 2 ∧
    Always l x Bounds q (.start z :: (ws.map .follow ++ [.add])) := by
  obtain ⟨d, s⟩ := follow_exec (l := l) (x := x) (act l x q (.start z)) ws
  have d' : (exec l x (act l x q (.start z)) (ws.map .follow)).D = l.even x z - l.odd x z := by
    rw [d]
    change 0 + (ws.map fun w => if l.walk x w = z then (-1 : ℤ) ^ l.ones x w else 0).sum = _
    rw [zero_add, after_last hw all z]
  have fin : (exec l x (act l x q (.start z)) (ws.map .follow ++ [.add])).S =
      q.S + ((l.even x z : ℤ) - l.odd x z) ^ 2 := by
    rw [exec, List.foldl_append]
    change (exec l x (act l x q (.start z)) (ws.map .follow)).S +
      (exec l x (act l x q (.start z)) (ws.map .follow)).D ^ 2 = _
    rw [d', s]
    rfl
  have inner : Always l x Bounds (act l x q (.start z)) (ws.map .follow) :=
    follow_bounds _ ws (by simp [act, ws_length hw all]) hq.2.1 hq.2.2
  refine ⟨fin, hq, always_append _ _ _ inner ?_⟩
  have last : Bounds (exec l x (act l x q (.start z)) (ws.map .follow)) := by
    have := always_take _ _ inner (ws.map (Act.follow (n := n))).length
    rwa [List.take_length] at this
  refine ⟨last, last.1, ?_⟩
  have e : (act l x (exec l x (act l x q (.start z)) (ws.map .follow)) .add).S =
      q.S + ((l.even x z : ℤ) - l.odd x z) ^ 2 := by
    rw [← fin]
    simp only [exec, List.foldl_append]
    rfl
  rw [e]
  exact ⟨add_nonneg hq.2.1 (sq_nonneg _), room⟩

/-- The whole loop. During it `S` is a sum of some of the squares. -/
theorem rounds (hw : ws.Nodup) (all : ∀ w, w ∈ ws) (zs : List (Str n)) (q : Reg n h)
    (hq : Bounds q)
    (room : q.S + (zs.map fun z => ((l.even x z : ℤ) - l.odd x z) ^ 2).sum ≤ 2 ^ h) :
    (exec l x q (loop zs ws)).S =
      q.S + (zs.map fun z => ((l.even x z : ℤ) - l.odd x z) ^ 2).sum ∧
    Always l x Bounds q (loop zs ws) := by
  induction zs generalizing q with
  | nil => exact ⟨by simp [loop, exec], hq⟩
  | cons z zs ih =>
    rw [List.map_cons, List.sum_cons, ← add_assoc] at room ⊢
    have rest : 0 ≤ (zs.map fun z => ((l.even x z : ℤ) - l.odd x z) ^ 2).sum :=
      List.sum_nonneg fun a ha => by
        obtain ⟨z, _, rfl⟩ := List.mem_map.1 ha
        exact sq_nonneg _
    obtain ⟨s, b⟩ := round hw all q hq z (by linarith)
    have hq' : Bounds (exec l x q (.start z :: (ws.map .follow ++ [.add]))) := by
      have := always_take _ _ b (Act.start z :: (ws.map Act.follow ++ [Act.add])).length
      rwa [List.take_length] at this
    obtain ⟨s', b'⟩ := ih _ hq' (by rw [s]; exact room)
    have cut : loop (z :: zs) ws = (.start z :: (ws.map .follow ++ [.add])) ++ loop zs ws := by
      simp [loop]
    rw [cut]
    refine ⟨?_, always_append _ _ _ b b'⟩
    rw [← s, ← s', exec, List.foldl_append]

theorem follows (zs : List (Str n)) (ws : List (Fin h → Fin 2)) :
    (loop zs ws).countP Act.isFollow = zs.length * ws.length := by
  induction zs with
  | nil => simp [loop]
  | cons z zs ih =>
    have cut : loop (z :: zs) ws = (.start z :: (ws.map .follow ++ [.add])) ++ loop zs ws := by
      simp [loop]
    have inner : (ws.map Act.follow).countP (Act.isFollow (n := n)) = ws.length := by
      rw [List.countP_map, List.countP_eq_length]
      exact fun _ _ => rfl
    rw [cut, List.countP_append, ih, List.countP_cons, List.countP_append, inner]
    simp [Act.isFollow]
    ring

/-- ana.quantum.little-memory.proof. The words of `Z` and those of `{0,1}^h` are taken in any
order `zs`, `ws` without repetition; at the beginning `S = 0`, `D = 0`, and `z`, `w` are any
words. -/
theorem little_memory (_hn : 1 ≤ n) (l : Steps n h) (x : Str n) (Z : Finset (Str n))
    (zs : List (Str n)) (hz : zs.Nodup) (hZ : ∀ z, z ∈ zs ↔ z ∈ Z)
    (ws : List (Fin h → Fin 2)) (hw : ws.Nodup) (all : ∀ w, w ∈ ws)
    (z₀ : Str n) (w₀ : Fin h → Fin 2) :
    -- (a)
    mean (ketbra (l.run (e x))) (∑ z ∈ Z, ketbra (e z)) =
      ((exec l x ⟨z₀, w₀, 0, 0⟩ (loop zs ws)).S : ℂ) / 2 ^ h ∧
    -- (b)
    (∀ k, |(exec l x ⟨z₀, w₀, 0, 0⟩ ((loop zs ws).take k)).D| ≤ 2 ^ h ∧
      0 ≤ (exec l x ⟨z₀, w₀, 0, 0⟩ ((loop zs ws).take k)).S ∧
      (exec l x ⟨z₀, w₀, 0, 0⟩ ((loop zs ws).take k)).S ≤ 2 ^ h) ∧
    -- (c)
    (loop zs ws).countP Act.isFollow ≤ 2 ^ (n + h) := by
  classical
  have set : zs.toFinset = Z := by ext z; simp [hZ]
  have sum : (zs.map fun z => ((l.even x z : ℤ) - l.odd x z) ^ 2).sum =
      ∑ z ∈ Z, ((l.even x z : ℤ) - l.odd x z) ^ 2 := by
    rw [← set, List.sum_toFinset _ hz]
  have room : ∑ z ∈ Z, ((l.even x z : ℤ) - l.odd x z) ^ 2 ≤ 2 ^ h := by
    rw [← total l x]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  obtain ⟨s, b⟩ := rounds (l := l) (x := x) hw all zs ⟨z₀, w₀, 0, 0⟩
    ⟨by simp, le_rfl, by positivity⟩ (by rw [sum]; simpa using room)
  refine ⟨?_, always_take _ _ b, ?_⟩
  · rw [in_set, s, sum]
    push_cast
    ring
  · rw [follows, ws_length hw all, pow_add]
    refine Nat.mul_le_mul_right _ ?_
    rw [← List.toFinset_card_of_nodup hz]
    exact (Finset.card_le_univ _).trans (by simp)

end Arche.Lessons.Next.N13QuantumB.LittleMemory
