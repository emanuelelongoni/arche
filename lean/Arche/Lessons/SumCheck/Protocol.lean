import Arche.Lessons.RandomBits.Shared
import Arche.Lessons.SumCheck.Shared
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Roots

/-!
# Checking an enormous sum in a few questions

The protocol for the claim that the sum of the values of `g` over `{0,1}^n` is `c`. A prover is an
arbitrary function that gives in round `i` the `d + 1` coefficients of `s_i` from the earlier random
values. The random values are a uniform element of `Fin n → F`.
-/

namespace Arche.Lessons.SumCheck.Protocol

open Polynomial Finset
open Arche.Lessons.RandomBits.Shared (chance chance_mono chance_union chance_equiv chance_slices
  chance_eq)
open Shared

variable {F : Type} [Field F] {n d : ℕ}

/-! ### The protocol -/

/-- What the prover sends in round `i`: the `d + 1` coefficients of a polynomial, as a function of
the random values of the rounds before. -/
abbrev Prover (F : Type) (n d : ℕ) := (i : Fin n) → (Fin i → F) → Fin (d + 1) → F

/-- The polynomial with given coefficients. -/
noncomputable def toPoly (v : Fin (d + 1) → F) : F[X] := ∑ k, monomial k.val (v k)

/-- The random values of the rounds before `i`. -/
def before (r : Fin n → F) (i : Fin n) : Fin i → F := fun j => r ⟨j, j.2.trans i.2⟩

/-- The polynomial `s_i`. -/
noncomputable def sent (P : Prover F n d) (r : Fin n → F) (i : Fin n) : F[X] :=
  toPoly (P i (before r i))

/-- The claims `c_0 = c` and `c_i = s_i(r_i)`. -/
noncomputable def claim (c : F) (P : Prover F n d) (r : Fin n → F) : Fin (n + 1) → F :=
  Fin.cases c fun i => (sent P r i).eval (r i)

/-- The verifier accepts: no test `s_i(0) + s_i(1) = c_{i-1}` fails, and `c_n = g(r_1, …, r_n)`. -/
def Accepts (g : MvPolynomial (Fin n) F) (c : F) (P : Prover F n d) (r : Fin n → F) : Prop :=
  (∀ i : Fin n, (sent P r i).eval 0 + (sent P r i).eval 1 = claim c P r i.castSucc) ∧
    MvPolynomial.eval r g = claim c P r (Fin.last n)

/-- The sum of the values of `g` over `{0,1}^n`. -/
noncomputable def total [DecidableEq F] (g : MvPolynomial (Fin n) F) : F :=
  ∑ x ∈ Fintype.piFinset fun _ : Fin n => ({0, 1} : Finset F), MvPolynomial.eval x g

/-- The first coordinates come from `q`, the others from `x`. -/
def point {i : ℕ} (q : Fin i → F) (x : Fin n → F) : Fin n → F :=
  fun j => if h : j.val < i then q ⟨j, h⟩ else x j

/-- The `x` whose coordinates from the place `k` on lie in `{0,1}`; the others, which are not used,
are `0`. -/
def cube [DecidableEq F] (n k : ℕ) : Finset (Fin n → F) :=
  Fintype.piFinset fun j => if k ≤ j.val then {0, 1} else {0}

/-- The polynomial `g_i` of the honest prover:
`∑ g(r_1, …, r_{i-1}, X, x_{i+1}, …, x_n)` over `x_{i+1}, …, x_n` in `{0,1}`. -/
noncomputable def honestPoly [DecidableEq F] (g : MvPolynomial (Fin n) F) (i : Fin n)
    (q : Fin i → F) : F[X] :=
  ∑ x ∈ cube n (i + 1), MvPolynomial.aeval (Function.update (fun j => C (point q x j)) i X) g

/-- The honest prover sends the coefficients of `g_i`. -/
noncomputable def honest [DecidableEq F] (d : ℕ) (g : MvPolynomial (Fin n) F) : Prover F n d :=
  fun i q k => (honestPoly g i q).coeff k

/-! ### Polynomials and their coefficients -/

lemma toPoly_degree (v : Fin (d + 1) → F) : (toPoly v).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp k.2)

lemma toPoly_coeff {f : F[X]} (h : f.natDegree ≤ d) :
    toPoly (fun k : Fin (d + 1) => f.coeff k) = f := by
  rw [toPoly, Fin.sum_univ_eq_sum_range (fun k => monomial k (f.coeff k))]
  exact (f.as_sum_range' (d + 1) (by omega)).symm

lemma eval_toPoly (v : Fin (d + 1) → F) (t : F) : (toPoly v).eval t = ∑ k, v k * t ^ k.val := by
  simp [toPoly, eval_finsetSum]

/-! ### The honest prover -/

section honest
variable [DecidableEq F] (g : MvPolynomial (Fin n) F)

lemma eval_honestPoly (i : Fin n) (q : Fin i → F) (t : F) : (honestPoly g i q).eval t =
    ∑ x ∈ cube n (i + 1), MvPolynomial.eval (Function.update (point q x) i t) g := by
  rw [honestPoly, eval_finsetSum]
  refine sum_congr rfl fun x _ => ?_
  have h : (evalRingHom t).comp (MvPolynomial.aeval
      (Function.update (fun j => C (point q x j)) i X) : MvPolynomial (Fin n) F →ₐ[F] F[X]).toRingHom
      = MvPolynomial.eval (Function.update (point q x) i t) := by
    ext j
    · simp
    · by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  exact congrArg (fun φ => φ g) h

/-- The degree of `g_i` is at most `d`. -/
lemma honestPoly_degree (hg : ∀ i, g.degreeOf i ≤ d) (i : Fin n) (q : Fin i → F) :
    (honestPoly g i q).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  rw [sum_eq_single i]
  · simpa using (MvPolynomial.le_degreeOf_of_mem_support i hm).trans (hg i)
  · intro j _ hj
    rw [Function.update_of_ne hj, ← C_pow, natDegree_C]
  · simp

/-- The sum over the variables from the place `k` on. The others have the random values. -/
noncomputable def rest (r : Fin n → F) (k : ℕ) : F :=
  ∑ x ∈ cube n k, MvPolynomial.eval (fun j => if j.val < k then r j else x j) g

/-- `g_i(0) + g_i(1)` is the sum in which `X_i` is not fixed yet. -/
lemma honest_sum (r : Fin n → F) (i : Fin n) : (honestPoly g i (before r i)).eval 0 +
    (honestPoly g i (before r i)).eval 1 = rest g r i := by
  have h : ∑ b ∈ ({0, 1} : Finset F), (honestPoly g i (before r i)).eval b = rest g r i := by
    simp only [eval_honestPoly, rest]
    rw [← sum_product']
    refine sum_nbij' (fun p => Function.update p.2 i p.1)
      (fun x => (x i, Function.update x i 0)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨b, x⟩ h
      rw [mem_product] at h
      refine Fintype.mem_piFinset.mpr fun j => ?_
      by_cases hj : j = i
      · subst hj; simpa using h.1
      · have := Fintype.mem_piFinset.mp h.2 j
        have hne : j.val ≠ i.val := fun e => hj (Fin.ext e)
        have e : (i.val + 1 ≤ j.val) = (i.val ≤ j.val) := by rw [eq_iff_iff]; omega
        simp only [e] at this
        simpa [hj] using this
    · intro x h
      have h := Fintype.mem_piFinset.mp h
      refine mem_product.mpr ⟨by simpa using h i, Fintype.mem_piFinset.mpr fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · have hne : j.val ≠ i.val := fun e => hj (Fin.ext e)
        have e : (i.val + 1 ≤ j.val) = (i.val ≤ j.val) := by rw [eq_iff_iff]; omega
        simp only [e]
        simpa [hj] using h j
    · rintro ⟨b, x⟩ h
      have := Fintype.mem_piFinset.mp (mem_product.mp h).2 i
      simp at this
      simp [← this]
    · intro x _; simp
    · rintro ⟨b, x⟩ _
      congr 2
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp only [Function.update_of_ne hj, point, before]
        split_ifs <;> rfl
  rwa [sum_pair zero_ne_one] at h

/-- `g_i(r_i)` is the sum in which `X_i` has the random value. -/
lemma honest_eval (r : Fin n → F) (i : Fin n) :
    (honestPoly g i (before r i)).eval (r i) = rest g r (i + 1) := by
  rw [eval_honestPoly, rest]
  refine sum_congr rfl fun x _ => ?_
  congr 2
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · have hne : j.val ≠ i.val := fun e => hj (Fin.ext e)
    have e : (j.val < i.val + 1) = (j.val < i.val) := by rw [eq_iff_iff]; omega
    simp only [Function.update_of_ne hj, point, before, e]
    split_ifs <;> rfl

lemma rest_zero (r : Fin n → F) : rest g r 0 = total g := by simp [rest, cube, total]

lemma rest_last (r : Fin n → F) : rest g r n = MvPolynomial.eval r g := by
  have h : (cube n n : Finset (Fin n → F)) = {fun _ => 0} := by
    ext x
    have e : ∀ j : Fin n, ¬ n ≤ j.val := fun j => by omega
    simp [cube, e, funext_iff]
  simp [rest, h]

lemma sent_honest (hg : ∀ i, g.degreeOf i ≤ d) (r : Fin n → F) (i : Fin n) :
    sent (honest d g) r i = honestPoly g i (before r i) :=
  toPoly_coeff (honestPoly_degree g hg i _)

/-- Step 1. The honest prover convinces the verifier of a true claim. -/
theorem complete (hg : ∀ i, g.degreeOf i ≤ d) (r : Fin n → F) :
    Accepts g (total g) (honest d g) r := by
  have key : ∀ k : Fin (n + 1), claim (total g) (honest d g) r k = rest g r k := by
    refine Fin.cases (rest_zero g r).symm fun i => ?_
    change (sent (honest d g) r i).eval (r i) = _
    rw [sent_honest g hg, honest_eval, Fin.val_succ]
  refine ⟨fun i => ?_, ?_⟩
  · rw [key, sent_honest g hg, honest_sum, Fin.val_castSucc]
  · rw [key, Fin.val_last, rest_last]

end honest

/-! ### Lies -/

/-- Step 2. Two different polynomials of degree at most `d` agree at no more than `d` points. -/
theorem agree [Fintype F] [DecidableEq F] {s t : F[X]} (hs : s.natDegree ≤ d)
    (ht : t.natDegree ≤ d) (h : s ≠ t) : #{x : F | s.eval x = t.eval x} ≤ d := by
  have h₀ : s - t ≠ 0 := sub_ne_zero.mpr h
  calc #{x : F | s.eval x = t.eval x} ≤ #(s - t).roots.toFinset := by
        refine card_le_card fun x hx => ?_
        simpa [h₀, sub_eq_zero] using hx
    _ ≤ Multiset.card (s - t).roots := Multiset.toFinset_card_le _
    _ ≤ (s - t).natDegree := card_roots' _
    _ ≤ d := (natDegree_sub_le_iff_left ht).mpr hs

section lies
variable [DecidableEq F] (g : MvPolynomial (Fin n) F)

/-- In round `i` the polynomials `s_i ≠ g_i` agree at the point `r_i`. -/
def Lucky (P : Prover F n d) (i : Fin n) (r : Fin n → F) : Prop :=
  sent P r i ≠ honestPoly g i (before r i) ∧
    (sent P r i).eval (r i) = (honestPoly g i (before r i)).eval (r i)

/-- Step 3. If a false claim is accepted, then the prover was lucky in some round. -/
theorem chain (hn : 1 ≤ n) {c : F} (hc : c ≠ total g) (P : Prover F n d) (r : Fin n → F)
    (h : Accepts g c P r) : ∃ i, Lucky g P i r := by
  by_contra! no
  have wrong : ∀ (k : ℕ) (hk : k < n), sent P r ⟨k, hk⟩ ≠ honestPoly g ⟨k, hk⟩ (before r ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk e
      have h₁ := h.1 ⟨0, hk⟩
      rw [e, honest_sum, rest_zero] at h₁
      exact hc h₁.symm
    | succ k ih =>
      intro hk e
      have h₁ := h.1 ⟨k + 1, hk⟩
      rw [e, honest_sum] at h₁
      have h₂ : claim c P r (⟨k + 1, hk⟩ : Fin n).castSucc =
          (sent P r ⟨k, by omega⟩).eval (r ⟨k, by omega⟩) := rfl
      have h₃ := honest_eval g r ⟨k, by omega⟩
      exact no ⟨k, by omega⟩ ⟨ih (by omega), by rw [← h₂, ← h₁, h₃]⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h₁ := h.2
  have h₂ : claim c P r (Fin.last (m + 1)) = (sent P r (Fin.last m)).eval (r (Fin.last m)) := rfl
  have h₃ := honest_eval g r (Fin.last m)
  exact no (Fin.last m) ⟨wrong m (by omega), by
    rw [← h₂, ← h₁, h₃, Fin.val_last, rest_last]⟩

/-- One round of Step 4: the earlier values are fixed and `r_i` is still uniform. -/
theorem lucky_chance [Fintype F] (hg : ∀ i, g.degreeOf i ≤ d) (P : Prover F n d) (i : Fin n) :
    chance (Lucky g P i) ≤ d / Fintype.card F := by
  rw [← chance_equiv (Equiv.funSplitAt i F).symm]
  refine chance_slices (by positivity) fun b => ?_
  -- the polynomials do not depend on the value `a` of `r_i`
  have e (a a' : F) : before ((Equiv.funSplitAt i F).symm (a, b)) i =
      before ((Equiv.funSplitAt i F).symm (a', b)) i := by
    funext j
    have : (⟨j, j.2.trans i.2⟩ : Fin n) ≠ i := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    simp [before, Equiv.funSplitAt, this]
  have e' (a : F) : (Equiv.funSplitAt i F).symm (a, b) i = a := by simp [Equiv.funSplitAt]
  let q := before ((Equiv.funSplitAt i F).symm (0, b)) i
  have low : (chance fun a : F => toPoly (P i q) ≠ honestPoly g i q ∧
      (toPoly (P i q)).eval a = (honestPoly g i q).eval a) ≤ d / Fintype.card F := by
    classical
    rw [chance_eq]
    gcongr
    by_cases h : toPoly (P i q) = honestPoly g i q
    · simp [h]
    · simpa [h] using agree (toPoly_degree _) (honestPoly_degree g hg i q) h
  refine (chance_mono fun a ha => ?_).trans low
  simpa only [Lucky, sent, e', e a 0] using ha

/-- Step 4. A false claim is accepted with probability at most `nd/q`. -/
theorem sound [Fintype F] (hn : 1 ≤ n) (hg : ∀ i, g.degreeOf i ≤ d) {c : F} (hc : c ≠ total g)
    (P : Prover F n d) : chance (Accepts g c P) ≤ n * d / Fintype.card F :=
  calc chance (Accepts g c P) ≤ chance fun r => ∃ i, Lucky g P i r :=
        chance_mono fun r h => chain g hn hc P r h
    _ ≤ ∑ i, chance (Lucky g P i) := chance_union _
    _ ≤ ∑ _i : Fin n, (d / Fintype.card F : ℝ) := sum_le_sum fun i _ => lucky_chance g hg P i
    _ = _ := by simp [mul_div_assoc]

end lies

/-! ### The cost -/

section cost
variable {E : Type} (o : Ops E)

/-- The sum of the entries `a, l`. For the coefficients of a polynomial this is its value at 1. -/
def sumUp (a : E) : List E → Cost E
  | [] => pure a
  | b :: l => do let s ← sumUp b l; o.add a s

/-- The value of the polynomial with the coefficients `a, l` at `r`, beginning with the highest
coefficient. -/
def horner (r a : E) : List E → Cost E
  | [] => pure a
  | b :: l => do
    let v ← horner r b l
    let w ← o.mul v r
    o.add a w

/-- One round: `s(0)` is the first coefficient, `s(1)` is the sum of all; compare their sum with the
present claim and compute the next claim `s(r)`. The coefficients are `a, l`. -/
def oneRound (c a : E) (l : List E) (r : E) : Cost (Bool × E) := do
  let one ← sumUp o a l
  let s ← o.add a one
  let ok ← o.eq s c
  if ok then
    let v ← horner o r a l
    pure (true, v)
  else pure (false, c)

/-- The verifier: carry out the rounds, stop as soon as a test fails, and compare the last claim
with the value `z` of `g` at the end. A round consists of the first coefficient, the list of the
others and the random value. -/
def verify (z : E) : E → List (E × List E × E) → Cost Bool
  | c, [] => o.eq z c
  | c, (a, l, r) :: rounds => do
    let (ok, v) ← oneRound o c a l r
    if ok then verify z v rounds else pure false

variable [DecidableEq F]

lemma sumUp_spec (a : F) (l : List F) : sumUp (ringOps F) a l = ⟨a + l.sum, l.length⟩ := by
  induction l generalizing a with
  | nil => simp [sumUp, pure]
  | cons b l ih => rw [sumUp, ih]; simp [bind]

/-- The value of a polynomial given by the list of its coefficients. -/
def listEval (r : F) (l : List F) : F := l.foldr (fun a v => a + v * r) 0

lemma horner_spec (r a : F) (l : List F) :
    horner (ringOps F) r a l = ⟨listEval r (a :: l), 2 * l.length⟩ := by
  induction l generalizing a with
  | nil => simp [horner, pure, listEval]
  | cons b l ih => rw [horner, ih]; simp [bind, listEval]; ring

omit [DecidableEq F] in
lemma listEval_ofFn (r : F) (v : Fin d → F) :
    listEval r (List.ofFn v) = ∑ k, v k * r ^ k.val := by
  induction d with
  | zero => simp [listEval]
  | succ d ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change _ + listEval r (List.ofFn _) * r = _
    rw [ih, sum_mul]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_assoc]

/-- The rounds from the place `k` on, as the verifier sees them. -/
def rounds (P : Prover F n d) (r : Fin n → F) : List (F × List F × F) :=
  List.ofFn fun i => (P i (before r i) 0, List.ofFn fun k : Fin d => P i (before r i) k.succ, r i)

/-- The elements of `F` that the prover sends in all rounds. -/
def messages (P : Prover F n d) (r : Fin n → F) : List F :=
  (List.ofFn fun i => List.ofFn (P i (before r i))).flatten

lemma oneRound_spec (c a : F) (l : List F) (r : F) :
    (oneRound (ringOps F) c a l r).val = (if listEval 0 (a :: l) + listEval 1 (a :: l) = c then
      (true, listEval r (a :: l)) else (false, c)) ∧
    (oneRound (ringOps F) c a l r).ops ≤ 3 * l.length + 2 := by
  have h₀ : listEval 0 (a :: l) = a := by simp [listEval]
  have h₁ : listEval 1 (a :: l) = a + l.sum := by
    have (l : List F) : listEval 1 l = l.sum := by
      induction l with
      | nil => rfl
      | cons b l ih => simp only [listEval, List.foldr_cons, mul_one, List.sum_cons] at *; rw [ih]
    rw [this, List.sum_cons]
  rw [h₀, h₁, oneRound, sumUp_spec]
  by_cases h : a + (a + l.sum) = c
  · simp [h, horner_spec]; omega
  · simp [h]; omega

lemma verify_spec (z c : F) (n : ℕ) (a : Fin n → F) (l : Fin n → List F) (r : Fin n → F)
    (hl : ∀ i, (l i).length = d) :
    let v (i : Fin n) (t : F) := listEval t (a i :: l i)
    let cl : Fin (n + 1) → F := Fin.cases c fun i => v i (r i)
    let V := verify (ringOps F) z c (List.ofFn fun i => (a i, l i, r i))
    (V.val = true ↔ (∀ i : Fin n, v i 0 + v i 1 = cl i.castSucc) ∧ z = cl (Fin.last n)) ∧
      V.ops ≤ n * (3 * d + 2) + 1 := by
  induction n generalizing c with
  | zero => simp [verify]
  | succ n ih =>
    obtain ⟨h, h'⟩ := oneRound_spec c (a 0) (l 0) (r 0)
    obtain ⟨i, i'⟩ := ih (listEval (r 0) (a 0 :: l 0)) (fun i => a i.succ) (fun i => l i.succ)
      (fun i => r i.succ) fun i => hl _
    rw [hl] at h'
    intro v cl V
    have hV : V = (oneRound (ringOps F) c (a 0) (l 0) (r 0) >>= fun p => if p.1 then
        verify (ringOps F) z p.2 (List.ofFn fun i : Fin n => (a i.succ, l i.succ, r i.succ))
        else pure false) := by
      simp only [V, List.ofFn_succ, verify]
    have e : ∀ k : Fin (n + 1), cl k.succ = (Fin.cases (listEval (r 0) (a 0 :: l 0))
        (fun i => listEval (r i.succ) (a i.succ :: l i.succ)) k : F) := by
      refine Fin.cases rfl fun k => rfl
    rw [hV, bind_val, bind_ops, h, Fin.forall_fin_succ, ← Fin.succ_last, e]
    by_cases t : listEval 0 (a 0 :: l 0) + listEval 1 (a 0 :: l 0) = c
    · rw [ite_eq_left t]
      simp only [ite_true]
      refine ⟨i.trans ?_, by rw [Nat.succ_mul]; omega⟩
      refine and_congr_left fun _ => ⟨fun h => ⟨t, fun k => ?_⟩, fun h k => ?_⟩
      · exact (h k).trans (e k.castSucc).symm
      · exact (h.2 k).trans (e k.castSucc)
    · rw [ite_eq_right t]
      simp only [Bool.false_eq_true, ite_false, pure_val, pure_ops, false_iff]
      exact ⟨fun h => t h.1.1, by rw [Nat.succ_mul]; omega⟩

/-- Step 5. The procedure `verify` gives the answer of the protocol, and it needs at most
`n (3 d + 2) + 1` operations. -/
theorem verify_rounds (g : MvPolynomial (Fin n) F) (c : F) (P : Prover F n d) (r : Fin n → F) :
    ((verify (ringOps F) (MvPolynomial.eval r g) c (rounds P r)).val = true ↔ Accepts g c P r) ∧
      (verify (ringOps F) (MvPolynomial.eval r g) c (rounds P r)).ops ≤ n * (3 * d + 2) + 1 := by
  have h := verify_spec (d := d) (MvPolynomial.eval r g) c n (fun i => P i (before r i) 0)
    (fun i => List.ofFn fun k : Fin d => P i (before r i) k.succ) r fun i => List.length_ofFn
  have e (i : Fin n) (t : F) : listEval t (P i (before r i) 0 ::
      List.ofFn fun k : Fin d => P i (before r i) k.succ) = (sent P r i).eval t := by
    rw [← List.ofFn_succ (f := P i (before r i)), listEval_ofFn, sent, eval_toPoly]
  simp only [e] at h
  exact h

end cost

open Classical in
/-- logic.interactive.sum-check.proof. Let `F` be a finite field, `n, d ≥ 1`, and let `g` have degree
at most `d` in each variable. (a) The honest prover convinces the verifier of a true claim for all
random values. (b) A false claim is accepted with probability at most `nd/q`, whatever the prover
does, also if he uses random numbers `w` himself. (c) The prover sends `n (d + 1)` elements of `F`,
and the explicit procedure `verify`, which gets the value `g(r)`, decides as the protocol says with
at most `5nd + 5n` additions, multiplications and comparisons in `F`. -/
theorem sum_check (F : Type) [Field F] [Fintype F] (n d : ℕ) (hn : 1 ≤ n) (_hd : 1 ≤ d)
    (g : MvPolynomial (Fin n) F) (hg : ∀ i, g.degreeOf i ≤ d) (c : F) :
    (∑ x ∈ Fintype.piFinset fun _ : Fin n => ({0, 1} : Finset F), MvPolynomial.eval x g = c →
      ∀ r, Accepts g c (honest d g) r) ∧
    (∑ x ∈ Fintype.piFinset fun _ : Fin n => ({0, 1} : Finset F), MvPolynomial.eval x g ≠ c →
      (∀ P : Prover F n d, chance (Accepts g c P) ≤ n * d / Fintype.card F) ∧
      ∀ (Ω : Type) [Fintype Ω] (P : Ω → Prover F n d),
        (chance fun p : (Fin n → F) × Ω => Accepts g c (P p.2) p.1) ≤ n * d / Fintype.card F) ∧
    ∀ (P : Prover F n d) (r : Fin n → F),
      (messages P r).length = n * (d + 1) ∧
      let V := verify (ringOps F) (MvPolynomial.eval r g) c (rounds P r)
      (V.val = true ↔ Accepts g c P r) ∧ V.ops ≤ 5 * n * d + 5 * n := by
  refine ⟨?_, fun h => ?_, fun P r => ⟨?_, ?_⟩⟩
  · rintro rfl r
    exact complete g hg r
  · have s := sound g hn hg (Ne.symm h)
    exact ⟨s, fun Ω _ P => chance_slices (by positivity) fun w => s (P w)⟩
  · simp [messages, List.length_flatten, List.map_ofFn, Function.comp_def]
  · obtain ⟨h₁, h₂⟩ := verify_rounds g c P r
    exact ⟨h₁, h₂.trans (by nlinarith)⟩

end Arche.Lessons.SumCheck.Protocol
