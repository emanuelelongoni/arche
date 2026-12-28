import Mathlib

namespace Arche.Lessons.Astra.ClaimsHomology1.Bits

open Module Submodule
abbrev K := ZMod 2

def clearBit (x y : ℕ) := if y.testBit x.log2 then y ^^^ x else y

def pivots : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | n+1, x::xs => if x = 0 then pivots n xs else
      pivots n (xs.map (clearBit x)) + 1

def bits (d x : ℕ) : Fin d → K :=
  fun i => if x.testBit i.val then 1 else 0

def rows (d : ℕ) (xs : List ℕ) : Submodule K (Fin d → K) :=
  span K (bits d '' {x | x ∈ xs})

lemma bits_xor (d x y : ℕ) : bits d (x ^^^ y) = bits d x + bits d y := by
  ext i
  simp only [bits, Nat.testBit_xor,Pi.add_apply]
  cases x.testBit i.val <;> cases y.testBit i.val <;> decide

lemma bits_single (d : ℕ) (i : Fin d) : bits d (2^i.val) = Pi.single i 1 := by
  ext j
  simp [bits,Nat.testBit_two_pow,Pi.single_apply,Fin.ext_iff,eq_comm]

lemma row_le {d : ℕ} (xs : List ℕ) (U : Submodule K (Fin d → K)) :
    rows d xs ≤ U ↔ ∀ x ∈ xs, bits d x ∈ U := by
  rw [rows,span_le]
  exact ⟨fun h x hx => h ⟨x,hx,rfl⟩,by rintro h _ ⟨x,hx,rfl⟩; exact h x hx⟩

private lemma split (d x : ℕ) (xs : List ℕ) :
    rows d (x::xs) = rows d (xs.map (clearBit x)) ⊔ span K {bits d x} := by
  let U := rows d (xs.map (clearBit x)) ⊔ span K {bits d x}
  have fresh : bits d x ∈ U := Submodule.mem_sup_right (mem_span_singleton_self _)
  apply le_antisymm
  · rw [row_le]
    intro y h
    rcases List.mem_cons.mp h with rfl|hy
    · exact fresh
    have old : bits d (clearBit x y) ∈ U :=
      Submodule.mem_sup_left (subset_span ⟨_,List.mem_map_of_mem hy,rfl⟩)
    unfold clearBit at old
    split at old
    · rw [bits_xor] at old
      exact (U.add_mem_iff_left fresh).mp old
    · exact old
  · have sub := (row_le (x::xs) (rows d (x::xs))).mp le_rfl
    have hx := sub x (by simp)
    refine sup_le ((row_le _ _).mpr ?_) ((span_singleton_le_iff_mem _ _).mpr hx)
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    have hy' := sub y (List.mem_cons_of_mem _ hy)
    unfold clearBit
    split
    · rw [bits_xor]
      exact add_mem hy' hx
    · exact hy'

/-- Each nonzero row gives a pivot. Clear its leading coordinate from
all later rows, which then span a subspace missing this pivot. -/
theorem rank (d n : ℕ) (xs : List ℕ) (hlen : xs.length ≤ n)
    (bound : ∀ x ∈ xs, x < 2^d) : finrank K (rows d xs) = pivots n xs := by
  have empty : rows d [] = ⊥ := le_bot_iff.mp ((row_le _ _).mpr (by simp))
  induction n generalizing xs with
  | zero =>
    have : xs = [] := by simpa using hlen
    subst xs; rw [empty]; simp [pivots]
  | succ n ih =>
    cases xs with
    | nil => rw [empty]; simp [pivots]
    | cons x xs =>
      have len := Nat.le_of_succ_le_succ hlen
      have small := bound x (by simp)
      have rest (y) (hy : y ∈ xs) := bound y (List.mem_cons_of_mem _ hy)
      rw [pivots,split]
      split
      · subst x
        have z : bits d 0 = 0 := by ext; simp [bits]
        have c : clearBit 0 = id := by funext y; simp [clearBit]
        rw [z,c,List.map_id,sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr (zero_mem _))]; exact ih xs len rest
      next hx =>
        let i : Fin d := ⟨x.log2,Nat.log2_lt hx |>.mpr small⟩
        have missed : bits d x ∉ rows d (xs.map (clearBit x)) := by
          have sub : rows d (xs.map (clearBit x)) ≤ LinearMap.ker (LinearMap.proj i) := by
            rw [row_le]
            intro z hz
            obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
            change bits d (clearBit x y) i = 0
            simp only [bits,i,clearBit]
            split <;> simp_all only [Nat.testBit_xor,Nat.testBit_log2 hx,Bool.not_eq_true,Bool.false_eq_true,ite_false,Bool.xor_self]
          intro h
          have e : bits d x i = 0 := sub h
          simp [bits,i,Nat.testBit_log2 hx] at e
        rw [finrank_sup_span_singleton missed,ih _ (by simpa using len)]
        intro z hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        unfold clearBit
        split
        · exact Nat.xor_lt_two_pow (rest y hy) small
        · exact rest y hy

end Arche.Lessons.Astra.ClaimsHomology1.Bits
