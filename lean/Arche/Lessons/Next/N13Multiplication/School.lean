import Arche.Lessons.Next.N13Multiplication.Digits

/-! The method from school for whole numbers given by digits, with its steps counted. -/

namespace Arche.Lessons.Next.N13Multiplication.School

open Arche.Lessons.Algorithms.Karatsuba (Counted choice pow_bound log_bound
  pure_val pure_mults pure_adds bind_val bind_mults bind_adds)

open Digits

variable {B : ℕ}

/-! ### Step 1: the method from school -/

variable [B.AtLeastTwo]

/-- The products of all digits of `a` with the digit `d`. -/
def products (d : Fin B) : List (Fin B) → Counted (List (Fin B × Fin B))
  | [] => pure []
  | x :: l => do
    let p ← mulDigit x d
    let r ← products d l
    pure (p :: r)

/-- The row `a d`: the second digits of the products are added to the first ones, shifted by
one place. -/
def row (a : List (Fin B)) (d : Fin B) : Counted (List (Fin B)) := do
  let p ← products d a
  let r ← addNum false ((p.map Prod.fst).tail ++ [0]) (p.map Prod.snd)
  pure ((p.map Prod.fst).take 1 ++ r.1)

/-- Add the rows of the digits `ds` to the sum `S` of the earlier rows, the first of them
beginning at the place `j`. -/
def addRows (a : List (Fin B)) : ℕ → List (Fin B) → List (Fin B) → Counted (List (Fin B))
  | _, S, [] => pure S
  | j, S, d :: ds => do
    let r ← row a d
    let t ← addNum false (S.drop j ++ [0]) r
    addRows a (j + 1) (S.take j ++ t.1) ds

/-- The method from school. -/
def school (a : List (Fin B)) : List (Fin B) → Counted (List (Fin B))
  | [] => pure []
  | d :: ds => do
    let r ← row a d
    addRows a 1 r ds

omit [B.AtLeastTwo] in
lemma products_spec (d : Fin B) (a : List (Fin B)) :
    num ((products d a).val.map Prod.fst) + B * num ((products d a).val.map Prod.snd) =
      num a * d ∧
    (products d a).val.length = a.length ∧
    (products d a).mults = a.length ∧ (products d a).adds = 0 := by
  induction a with
  | nil => simp [products, num]
  | cons x l ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have h5 := mulDigit_val x d
    refine ⟨?_, by simp [products, h2], by simp [products, h3, mulDigit, add_comm],
      by simp [products, h4, mulDigit]⟩
    simp only [products, bind_val, pure_val, List.map_cons, num]
    linear_combination h5 + B * h1

/-- A row takes `n` multiplications and `n` other steps and has `n + 1` digits. -/
lemma row_spec (a : List (Fin B)) (d : Fin B) (ha : 1 ≤ a.length) :
    num (row a d).val = num a * d ∧ (row a d).val.length = a.length + 1 ∧
    (row a d).mults = a.length ∧ (row a d).adds = a.length := by
  obtain ⟨p1, p2, p3, p4⟩ := products_spec d a
  simp only [row, bind_val, bind_mults, bind_adds, pure_val, pure_mults, pure_adds]
  generalize products d a = p at *
  obtain ⟨q, qs, hq⟩ : ∃ q qs, p.val = q :: qs := List.exists_cons_of_length_pos (by omega)
  rw [hq] at p1 p2 ⊢
  simp only [List.map_cons, List.tail_cons, List.length_cons, List.take_succ_cons,
    List.take_zero, List.singleton_append] at p1 p2 ⊢
  obtain ⟨r1, r2, r3, r4⟩ := addNum_spec false (qs.map Prod.fst ++ [0]) (q.2 :: qs.map Prod.snd)
    (by simp)
  generalize addNum false (qs.map Prod.fst ++ [0]) (q.2 :: qs.map Prod.snd) = r at *
  have hl : (qs.map Prod.fst ++ [(0 : Fin B)]).length = a.length := by simp [p2]
  rw [hl] at r1 r2 r4
  refine ⟨?_, by omega, by omega, by omega⟩
  -- the row has at most `n + 1` digits, since `a d < B^(n+1)`
  have hlt : num a * d < B ^ (a.length + 1) := by
    rw [pow_succ]; exact Nat.mul_lt_mul'' (num_lt a) d.2
  apply no_carry (c := r.val.2) ?_ hlt
  simp only [num_append, num, Fin.val_zero, Bool.toNat_false] at r1 p1 ⊢
  linear_combination p1 + B * r1

/-- Adding the rows: `n` multiplications and `2n + 1` other steps for each. Here `e` is the
number whose digits were already used. -/
lemma addRows_spec (a : List (Fin B)) (ha : 1 ≤ a.length) (ds S : List (Fin B)) (j e : ℕ)
    (hS : S.length = a.length + j) (he : e < B ^ j) (hv : num S = num a * e) :
    num (addRows a j S ds).val = num a * (e + B ^ j * num ds) ∧
    (addRows a j S ds).val.length = a.length + j + ds.length ∧
    (addRows a j S ds).mults = ds.length * a.length ∧
    (addRows a j S ds).adds = ds.length * (a.length + (a.length + 1)) := by
  induction ds generalizing S j e with
  | nil => simp [addRows, num, hS, hv]
  | cons d ds ih =>
    obtain ⟨r1, r2, r3, r4⟩ := row_spec a d ha
    simp only [addRows, bind_val, bind_mults, bind_adds]
    generalize row a d = r at *
    have hl : (S.drop j ++ [(0 : Fin B)]).length = a.length + 1 := by simp [hS]
    obtain ⟨t1, t2, t3, t4⟩ := addNum_spec false (S.drop j ++ [0]) r.val (by omega)
    generalize addNum false (S.drop j ++ [0]) r.val = t at *
    rw [hl] at t1 t2 t4
    have lt : (S.take j).length = j := by simp [hS]
    have hs := num_split S j (by omega)
    -- nothing is carried further, because the new sum is less than `B^(n+j+1)`
    have he' : e + B ^ j * d < B ^ (j + 1) := by
      have h6 : B ^ j * (d + 1) ≤ B ^ j * B := Nat.mul_le_mul_left _ d.2
      rw [pow_succ]; linarith
    have hnew : num a * (e + B ^ j * d) < B ^ (a.length + (j + 1)) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' (num_lt a) he'
    have hv' : num (S.take j ++ t.val.1) = num a * (e + B ^ j * d) := by
      apply no_carry (c := t.val.2) ?_ hnew
      rw [num_append, lt]
      simp only [num_append, num, Fin.val_zero, Bool.toNat_false] at t1
      rw [r1] at t1
      rw [show a.length + (j + 1) = j + (a.length + 1) by ring, pow_add]
      linear_combination B ^ j * t1 + hv - hs
    obtain ⟨i1, i2, i3, i4⟩ := ih (S.take j ++ t.val.1) (j + 1) (e + B ^ j * d)
      (by rw [List.length_append, lt, t2]; ring) he' hv'
    refine ⟨?_, by rw [i2, List.length_cons]; ring, by rw [i3, r3, t3, List.length_cons]; ring,
      by rw [i4, r4, t4, List.length_cons]; ring⟩
    rw [i1, num, pow_succ]; ring

/-- Step 1: `n^2` multiplications, and `2n^2 + (n-1)(n+1) = 3n^2 - 1` steps in all. -/
lemma school_spec (n : ℕ) (hn : 1 ≤ n) (a b : List (Fin B)) (ha : a.length = n)
    (hb : b.length = n) :
    num (school a b).val = num a * num b ∧ (school a b).val.length = 2 * n ∧
    (school a b).mults = n ^ 2 ∧
    (school a b).mults + (school a b).adds = 2 * n ^ 2 + (n - 1) * (n + 1) := by
  obtain ⟨d, ds, rfl⟩ : ∃ d ds, b = d :: ds := List.exists_cons_of_length_pos (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : ds.length = m := by simpa using hb
  obtain ⟨r1, r2, r3, r4⟩ := row_spec a d (by omega)
  simp only [school, bind_val, bind_mults, bind_adds]
  generalize row a d = r at *
  obtain ⟨i1, i2, i3, i4⟩ := addRows_spec a (by omega) ds r.val 1 d r2 (by simp) r1
  rw [ha, hm] at i2 i3 i4
  refine ⟨by rw [i1, num, pow_one], by rw [i2]; ring, by rw [r3, i3, ha]; ring, ?_⟩
  rw [r3, r4, i3, i4, ha, Nat.add_sub_cancel]; ring

end Arche.Lessons.Next.N13Multiplication.School
