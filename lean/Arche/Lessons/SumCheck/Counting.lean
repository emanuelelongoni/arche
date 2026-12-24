import Arche.Lessons.SumCheck.Protocol
import Mathlib.Algebra.Field.ZMod

/-!
# How many truth values make a formula true?

Clauses in the variables `v_1, …, v_n` as lists of literals, their polynomial over `ZMod p`, and the
protocol for the number of the truth values that make all clauses true.
-/

namespace Arche.Lessons.SumCheck.Counting

open Finset MvPolynomial
open Arche.Lessons.RandomBits.Shared (chance)
open Shared Protocol

/-- A literal: a variable and the truth value that makes the literal true. -/
abbrev Lit (n : ℕ) := Fin n × Bool

variable {n : ℕ}

/-- The truth values `σ` make all clauses true. -/
def Sat (C : List (List (Lit n))) (σ : Fin n → Bool) : Prop := ∀ c ∈ C, ∃ l ∈ c, σ l.1 = l.2

instance (C : List (List (Lit n))) : DecidablePred (Sat C) := fun σ => by unfold Sat; infer_instance

/-- The number `N`. -/
def number (C : List (List (Lit n))) : ℕ := #{σ : Fin n → Bool | Sat C σ}

section
variable (F : Type) [Field F]

/-- `X_i` for the variable `v_i`, and `1 - X_i` for its negation. -/
noncomputable def hat (l : Lit n) : MvPolynomial (Fin n) F := if l.2 then X l.1 else 1 - X l.1

/-- `∏ (1 - l̂)` over the literals of a clause. -/
noncomputable def inner (c : List (Lit n)) : MvPolynomial (Fin n) F :=
  (c.map fun l => 1 - hat F l).prod

/-- The polynomial `g = ∏ (1 - ∏ (1 - l̂))`. -/
noncomputable def poly (C : List (List (Lit n))) : MvPolynomial (Fin n) F :=
  (C.map fun c => 1 - inner F c).prod
end

/-! ### Step 1: degree and cost -/

section
variable {F : Type} [Field F]

lemma degree_sub {f g : MvPolynomial (Fin n) F} {i : Fin n} {k : ℕ} (hf : f.degreeOf i ≤ k)
    (hg : g.degreeOf i ≤ k) : (f - g).degreeOf i ≤ k :=
  (degreeOf_sub_le _ _ _).trans (max_le hf hg)

lemma degree_one (i : Fin n) (k : ℕ) : (1 : MvPolynomial (Fin n) F).degreeOf i ≤ k := by
  rw [← C_1, degreeOf_C]; exact Nat.zero_le _

lemma degree_literal (l : Lit n) (i : Fin n) :
    (1 - hat F l).degreeOf i ≤ if l.1 = i then 1 else 0 := by
  have h : (X l.1 : MvPolynomial (Fin n) F).degreeOf i ≤ if l.1 = i then 1 else 0 := by
    rw [degreeOf_X]; simp only [eq_comm (a := i)]; exact le_rfl
  unfold hat
  split
  · exact degree_sub (degree_one _ _) h
  · exact degree_sub (degree_one _ _) (degree_sub (degree_one _ _) h)

/-- A variable occurs in at most one factor for each clause, so the degree is at most 1. -/
lemma degree_inner {c : List (Lit n)} (hc : (c.map Prod.fst).Nodup) (i : Fin n) :
    (inner F c).degreeOf i ≤ if i ∈ c.map Prod.fst then 1 else 0 := by
  induction c with
  | nil => exact degree_one _ _
  | cons l c ih =>
    rw [List.map_cons, List.nodup_cons] at hc
    have h : inner F (l :: c) = (1 - hat F l) * inner F c := by simp [inner]
    rw [h]
    refine (degreeOf_mul_le _ _ _).trans ((add_le_add (degree_literal l i) (ih hc.2)).trans ?_)
    by_cases hi : l.1 = i
    · subst hi; simp [hc.1]
    · simp [hi, Ne.symm hi]

lemma degree_poly {C : List (List (Lit n))} (hC : ∀ c ∈ C, (c.map Prod.fst).Nodup) (i : Fin n) :
    (poly F C).degreeOf i ≤ C.length := by
  induction C with
  | nil => exact degree_one _ _
  | cons c C ih =>
    have h : poly F (c :: C) = (1 - inner F c) * poly F C := by simp [poly]
    rw [h, List.length_cons, add_comm]
    refine (degreeOf_mul_le _ _ _).trans (add_le_add ?_ (ih fun c h => hC c (by simp [h])))
    refine degree_sub (degree_one _ _) ((degree_inner (hC c (by simp)) i).trans ?_)
    split <;> omega

variable {E : Type} (o : Ops E) (one : E) (x : Fin n → E)

/-- The value of `l̂`. -/
def hatVal (l : Lit n) : Cost E := if l.2 then pure (x l.1) else o.sub one (x l.1)

/-- The value of the product over the literals of a clause. -/
def innerVal : List (Lit n) → Cost E
  | [] => pure one
  | l :: c => do
    let h ← hatVal o one x l
    let f ← o.sub one h
    let q ← innerVal c
    o.mul f q

/-- The value of `g`, computed from the clauses. -/
def polyVal : List (List (Lit n)) → Cost E
  | [] => pure one
  | c :: C => do
    let q ← innerVal o one x c
    let f ← o.sub one q
    let t ← polyVal C
    o.mul f t

variable [DecidableEq F] (r : Fin n → F)

lemma hatVal_spec (l : Lit n) :
    (hatVal (ringOps F) 1 r l).val = eval r (hat F l) ∧ (hatVal (ringOps F) 1 r l).ops ≤ 1 := by
  unfold hatVal hat
  cases l.2 <;> simp

lemma innerVal_spec (c : List (Lit n)) : (innerVal (ringOps F) 1 r c).val = eval r (inner F c) ∧
    (innerVal (ringOps F) 1 r c).ops ≤ 3 * c.length := by
  induction c with
  | nil => simp [innerVal, inner]
  | cons l c ih =>
    obtain ⟨h, h'⟩ := hatVal_spec r l
    have e : inner F (l :: c) = (1 - hat F l) * inner F c := by simp [inner]
    rw [innerVal, e]
    simp only [bind_val, bind_ops, ringOps_sub_val, ringOps_sub_ops, ringOps_mul_val,
      ringOps_mul_ops, h, ih.1, map_mul, map_sub, map_one,
      List.length_cons, true_and]
    omega

/-- A value of `g` costs at most `3k + 2m` operations. -/
lemma polyVal_spec (C : List (List (Lit n))) : (polyVal (ringOps F) 1 r C).val = eval r (poly F C) ∧
    (polyVal (ringOps F) 1 r C).ops ≤ 3 * (C.map List.length).sum + 2 * C.length := by
  induction C with
  | nil => simp [polyVal, poly]
  | cons c C ih =>
    obtain ⟨h, h'⟩ := innerVal_spec r c
    have e : poly F (c :: C) = (1 - inner F c) * poly F C := by simp [poly]
    rw [polyVal, e]
    simp only [bind_val, bind_ops, ringOps_sub_val, ringOps_sub_ops, ringOps_mul_val,
      ringOps_mul_ops, h, ih.1, map_mul, map_sub, map_one,
      List.length_cons, List.map_cons, List.sum_cons, true_and]
    omega

/-! ### Step 2: the sum -/

/-- Truth values as numbers. -/
def asNum (σ : Fin n → Bool) : Fin n → F := fun i => if σ i then 1 else 0

omit [DecidableEq F]

lemma hat_value (σ : Fin n → Bool) (l : Lit n) :
    eval (asNum σ) (hat F l) = if σ l.1 = l.2 then 1 else 0 := by
  unfold hat asNum
  cases h : l.2 <;> cases h' : σ l.1 <;> simp [h']

lemma inner_value (σ : Fin n → Bool) (c : List (Lit n)) :
    eval (asNum σ) (inner F c) = if ∃ l ∈ c, σ l.1 = l.2 then 0 else 1 := by
  induction c with
  | nil => simp [inner]
  | cons l c ih =>
    have e : inner F (l :: c) = (1 - hat F l) * inner F c := by simp [inner]
    rw [e, map_mul, ih, map_sub, map_one, hat_value]
    by_cases h : σ l.1 = l.2 <;> simp [h]

lemma poly_value (σ : Fin n → Bool) (C : List (List (Lit n))) :
    eval (asNum σ) (poly F C) = if Sat C σ then 1 else 0 := by
  induction C with
  | nil => simp [poly, Sat]
  | cons c C ih =>
    have e : poly F (c :: C) = (1 - inner F c) * poly F C := by simp [poly]
    have s : Sat (c :: C) σ ↔ (∃ l ∈ c, σ l.1 = l.2) ∧ Sat C σ := by simp only [Sat, List.forall_mem_cons]
    simp only [e, map_mul, ih, map_sub, map_one, inner_value, s]
    by_cases h : ∃ l ∈ c, σ l.1 = l.2 <;> by_cases h' : Sat C σ <;> simp only [h, h'] <;> simp

/-- The sum of all values of `g` is the class of `N`. -/
theorem total_poly [DecidableEq F] (C : List (List (Lit n))) :
    total (poly F C) = (number C : F) := by
  have h : total (poly F C) = ∑ σ : Fin n → Bool, eval (asNum σ) (poly F C) := by
    refine sum_nbij' (fun x i => decide (x i = 1)) asNum (by simp) ?_ ?_ ?_ ?_
    · intro σ _
      refine Fintype.mem_piFinset.mpr fun i => ?_
      unfold asNum; split <;> simp
    · intro x hx
      funext i
      have := Fintype.mem_piFinset.mp hx i
      rw [mem_insert, mem_singleton] at this
      rcases this with h | h <;> simp [asNum, h]
    · intro σ _
      funext i
      cases h : σ i <;> simp [asNum, h]
    · intro x hx
      congr 2
      funext i
      have := Fintype.mem_piFinset.mp hx i
      rw [mem_insert, mem_singleton] at this
      rcases this with h | h <;> simp [asNum, h]
  rw [h, number, Finset.card_filter]
  simp only [poly_value]
  push_cast
  rfl
end

lemma number_le (C : List (List (Lit n))) : number C ≤ 2 ^ n :=
  (card_le_univ _).trans (by simp)

/-- `N` and `c` are equal if their classes modulo `p > 2^n` are. -/
theorem number_eq_iff {p : ℕ} [Fact p.Prime] (hp : 2 ^ n < p) (C : List (List (Lit n))) {c : ℕ}
    (hc : c ≤ 2 ^ n) : number C = c ↔ total (poly (ZMod p) C) = (c : ZMod p) := by
  rw [total_poly, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((number_le C).trans_lt hp),
    Nat.mod_eq_of_lt (hc.trans_lt hp)]

/-- logic.interactive.counting.proof. Let `C` be `m ≥ 1` clauses in `n ≥ 1` variables, no variable
twice in one clause, and let `p > 2^n` be a prime. (a) `g` has degree at most `m` in each variable,
and the explicit procedure `polyVal` computes a value of `g` from the clauses with at most `3k + 2m`
additions, subtractions and multiplications. (b) For `c ≤ 2^n` we have `N = c` exactly if the sum of
`g` over `{0,1}^n` is `c` in `ZMod p`. (c) In the protocol for `g` and `d = m` the honest prover is
accepted with certainty for `c = N`, and a wrong `c ≤ 2^n` with probability at most `nm/p`. -/
theorem counting (n p : ℕ) [Fact p.Prime] (hn : 1 ≤ n) (hp : 2 ^ n < p) (C : List (List (Lit n)))
    (hm : 1 ≤ C.length) (hC : ∀ c ∈ C, (c.map Prod.fst).Nodup) :
    ((∀ i, (poly (ZMod p) C).degreeOf i ≤ C.length) ∧ ∀ r : Fin n → ZMod p,
      let V := polyVal (ringOps (ZMod p)) 1 r C
      V.val = eval r (poly (ZMod p) C) ∧
        V.ops ≤ 3 * (C.map List.length).sum + 2 * C.length) ∧
    (∀ c ≤ 2 ^ n, number C = c ↔
      ∑ x ∈ Fintype.piFinset fun _ : Fin n => ({0, 1} : Finset (ZMod p)), eval x (poly (ZMod p) C) =
        (c : ZMod p)) ∧
    (∀ r, Accepts (poly (ZMod p) C) (number C : ZMod p) (honest C.length (poly (ZMod p) C)) r) ∧
    ∀ c ≤ 2 ^ n, c ≠ number C → ∀ P : Prover (ZMod p) n C.length,
      chance (Accepts (poly (ZMod p) C) (c : ZMod p) P) ≤ n * C.length / p := by
  have deg := degree_poly (F := ZMod p) hC
  obtain ⟨true', -, -⟩ := sum_check (ZMod p) n C.length hn hm _ deg (number C)
  refine ⟨⟨deg, fun r => polyVal_spec r C⟩, fun c hc => ?_, ?_, fun c hc h P => ?_⟩
  · have := number_eq_iff hp C hc
    unfold total at this
    convert this
  · convert true' (by have := total_poly (F := ZMod p) C; unfold total at this; convert this)
  · obtain ⟨-, false', -⟩ := sum_check (ZMod p) n C.length hn hm _ deg c
    have h := (false' fun e => h ((number_eq_iff hp C hc).mpr (by
      unfold total; convert e)).symm).1 P
    rwa [ZMod.card] at h

end Arche.Lessons.SumCheck.Counting
