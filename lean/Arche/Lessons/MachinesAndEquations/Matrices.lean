import Arche.Lessons.MachinesAndEquations.Post

/-! Words as numbers in base three. -/
namespace Arche.Lessons.MachinesAndEquations.Matrices
open Shared Matrix

/-- The letters 0 and 1 are written 1 and 2. -/
def dig (a : Bool) : ℕ := if a then 2 else 1

/-- `σ(a₁…a_r) = ∑ aᵢ 3^(r-i)`: the first letter has the weight `3^(r-1)`. -/
def σ : List Bool → ℕ
  | [] => 0
  | a :: u => dig a * 3 ^ u.length + σ u

/-- Step 1. Joining words. -/
lemma σ_append (u u' : List Bool) : σ (u ++ u') = σ u * 3 ^ u'.length + σ u' := by
  induction u with
  | nil => simp [σ]
  | cons a u ih => simp only [List.cons_append, σ, ih, List.length_append, pow_add]; ring

/-- `σ(u)` has the digits `a_r, …, a₁` (last digit first) in base 3. -/
lemma σ_digits (u : List Bool) : Nat.digits 3 (σ u) = (u.map dig).reverse := by
  have e : σ u = Nat.ofDigits 3 (u.map dig).reverse := by
    induction u with
    | nil => rfl
    | cons a u ih => simp [σ, ih, Nat.ofDigits_append]; ring
  rw [e]
  apply Nat.digits_ofDigits 3 (by norm_num)
  · intro l hl
    simp only [List.mem_reverse, List.mem_map] at hl
    obtain ⟨a, -, rfl⟩ := hl
    cases a <;> decide
  · intro h
    have := List.getLast_mem h
    simp only [List.mem_reverse, List.mem_map] at this
    obtain ⟨a, -, e⟩ := this
    rw [← e]; cases a <;> decide

/-- Step 1. Different words have different numbers. -/
lemma σ_injective : Function.Injective σ := by
  intro u v h
  have e := congrArg (Nat.digits 3) h
  rw [σ_digits, σ_digits, List.reverse_inj] at e
  exact List.map_injective_iff.mpr (by decide) e

/-- Step 2. The matrices. -/
def M (u v : List Bool) : Matrix (Fin 3) (Fin 3) ℕ :=
  !![3 ^ u.length, 0, 0; 0, 3 ^ v.length, 0; σ u, σ v, 1]

lemma M_mul (u v u' v' : List Bool) : M u v * M u' v' = M (u ++ u') (v ++ v') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, Matrix.mul_apply, Fin.sum_univ_three, σ_append, pow_add]

lemma M_nil : M [] [] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [M, σ]

/-- Some product of the matrices, with at least one factor, has equal first entries in its last
row. -/
def Meets (L : List (Matrix (Fin 3) (Fin 3) ℕ)) : Prop :=
  ∃ s : List (Fin L.length), s ≠ [] ∧ (s.map L.get).prod 2 0 = (s.map L.get).prod 2 1

def matrices (P : Tiles Bool) : List (Matrix (Fin 3) (Fin 3) ℕ) := P.map fun p => M p.1 p.2

lemma product (t : Tiles Bool) : (t.map fun p => M p.1 p.2).prod = M (top t) (bot t) := by
  induction t with
  | nil => exact M_nil.symm
  | cons p t ih => rw [List.map_cons, List.prod_cons, ih, M_mul]; rfl

/-- Step 3. The translation preserves the answer. -/
theorem translate (P : Tiles Bool) : Solvable P ↔ Meets (matrices P) := by
  have key (t : Tiles Bool) : top t = bot t ↔
      (t.map fun p => M p.1 p.2).prod 2 0 = (t.map fun p => M p.1 p.2).prod 2 1 := by
    rw [product]
    exact σ_injective.eq_iff.symm
  rw [solvable_iff]
  constructor
  · rintro ⟨t, ht, m, e⟩
    obtain ⟨s, hs⟩ := indices (matrices P) (t.map fun p => M p.1 p.2) (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact List.mem_map_of_mem (m q hq))
    refine ⟨s, ?_, by rw [hs]; exact (key t).mp e⟩
    rintro rfl
    exact ht (by simpa using hs.symm)
  · rintro ⟨s, hs, e⟩
    have : ∃ t : Tiles Bool, (∀ p ∈ t, p ∈ P) ∧
        t.map (fun p => M p.1 p.2) = s.map (matrices P).get := by
      clear hs e
      induction s with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons i s ih =>
        obtain ⟨t, m, h⟩ := ih
        obtain ⟨p, hp, h'⟩ := List.mem_map.mp (List.get_mem (matrices P) i)
        exact ⟨p :: t, by simpa [hp] using fun a b hab => m (a, b) hab, by
          simp only [List.map_cons, h]; rw [h']⟩
    obtain ⟨t, m, h⟩ := this
    refine ⟨t, ?_, m, (key t).mpr (by rw [h]; exact e)⟩
    rintro rfl
    exact hs (by simpa using h.symm)

instance : Primcodable (Matrix (Fin 3) (Fin 3) ℕ) :=
  inferInstanceAs (Primcodable (Fin 3 → Fin 3 → ℕ))

lemma pow_primrec : Primrec fun u : List Bool => 3 ^ u.length := by
  have : Primrec fun n : ℕ => 3 ^ n :=
    (Primrec.nat_rec₁ (f := fun _ s => 3 * s) 1
      (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd)).of_eq fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp only at ih ⊢; rw [ih, pow_succ']
  exact this.comp Primrec.list_length

lemma σ_primrec : Primrec σ := by
  have h : Primrec fun u : List Bool => List.rec (motive := fun _ => ℕ) 0
      (fun a u s => dig a * 3 ^ u.length + s) u := by
    refine Primrec.list_rec (f := fun u : List Bool => u) (g := fun _ => 0)
      (h := fun _ p => dig p.1 * 3 ^ p.2.1.length + p.2.2) Primrec.id (Primrec.const 0) ?_
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp
      ((Primrec.dom_bool dig).comp (Primrec.fst.comp Primrec.snd))
      (pow_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact h.of_eq fun u => by induction u with
    | nil => rfl
    | cons a u ih => simp only [σ] at ih ⊢; rw [ih]

/-- The matrices can be computed from the tiles. -/
theorem matrices_computable : Computable matrices := by
  have h : Primrec fun p : List Bool × List Bool => M p.1 p.2 := by
    refine Primrec.fin_curry.mpr (Primrec₂.swap (Primrec.fin_curry₁.mpr fun i =>
      Primrec.fin_curry.mpr (Primrec₂.swap (Primrec.fin_curry₁.mpr fun j => ?_))))
    fin_cases i <;> fin_cases j
    · exact pow_primrec.comp Primrec.fst
    · exact Primrec.const 0
    · exact Primrec.const 0
    · exact Primrec.const 0
    · exact pow_primrec.comp Primrec.snd
    · exact Primrec.const 0
    · exact σ_primrec.comp Primrec.fst
    · exact σ_primrec.comp Primrec.snd
    · exact Primrec.const 1
  exact (Primrec.list_map Primrec.id (h.comp Primrec.snd).to₂).to_comp

/-- logic.diagonal.post-matrices.proof. No algorithm decides for every finite list of matrices with
entries in `ℕ` whether some product of them has equal first entries in its last row. -/
theorem cert : ¬ ComputablePred fun L : List (Matrix (Fin 3) (Fin 3) ℕ) => Meets L :=
  fun d => Post.cert (pull matrices matrices_computable translate d)

end Arche.Lessons.MachinesAndEquations.Matrices
