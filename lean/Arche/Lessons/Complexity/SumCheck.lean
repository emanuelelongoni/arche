import Arche.Lessons.Rings.PolynomialRootCount

/-!
The sum-check protocol. `F` is a finite field with `q` elements and `g ∈ F[X_0, …, X_{n-1}]`
has degree at most `d` in each variable (rounds and variables are counted from `0` here, from
`1` in the prose). The random numbers `r_0, …, r_{n-1}` are a uniform `r : Fin n → F`; a
probability is a count of such `r` divided by `q^n`. They are read as `ρ : ℕ → F` (zero beyond
`n`). A prover is an arbitrary function `P i ρ` that depends only on `r_0, …, r_{i-1}` (the
transcript before round `i`; `g` and `a` are fixed) and sends polynomials of degree at most `d`,
the format of the protocol. A prover that uses its own random choices is a mixture of such
deterministic provers and is not treated separately. Part (c) counts the operations of the
verifier in one round in an explicit straight-line model (Horner's scheme, the sum of the
coefficients, one addition and one comparison).
-/

namespace Arche.Lessons.Complexity.SumCheck

open Polynomial Finset Classical

variable {F : Type} [Field F] {n : ℕ} (g : MvPolynomial (Fin n) F)

/-- `tail j ρ`: the sum of `g(ρ_0, …, ρ_{j-1}, x_j, …, x_{n-1})` over all `x_j, …, x_{n-1} ∈ {0,1}`. -/
noncomputable def tail (j : ℕ) (ρ : ℕ → F) : F :=
  if j < n then tail (j + 1) (Function.update ρ j 0) + tail (j + 1) (Function.update ρ j 1)
  else MvPolynomial.eval (fun v : Fin n => ρ v) g
termination_by n - j

/-- The same sum with polynomial values. -/
noncomputable def tailP (j : ℕ) (σ : ℕ → F[X]) : F[X] :=
  if j < n then tailP (j + 1) (Function.update σ j (C 0)) + tailP (j + 1) (Function.update σ j (C 1))
  else MvPolynomial.aeval (fun v : Fin n => σ v) g
termination_by n - j

lemma tail_lt {j : ℕ} (hj : j < n) (ρ : ℕ → F) :
    tail g j ρ = tail g (j + 1) (Function.update ρ j 0) + tail g (j + 1) (Function.update ρ j 1) := by
  rw [tail, ite_eq_left hj]

lemma tail_ge {j : ℕ} (hj : ¬ j < n) (ρ : ℕ → F) : tail g j ρ = MvPolynomial.eval (fun v : Fin n => ρ v) g := by
  rw [tail, ite_eq_right hj]

lemma tailP_lt {j : ℕ} (hj : j < n) (σ : ℕ → F[X]) :
    tailP g j σ = tailP g (j + 1) (Function.update σ j (C 0)) + tailP g (j + 1) (Function.update σ j (C 1)) := by
  rw [tailP, ite_eq_left hj]

lemma tailP_ge {j : ℕ} (hj : ¬ j < n) (σ : ℕ → F[X]) :
    tailP g j σ = MvPolynomial.aeval (fun v : Fin n => σ v) g := by
  rw [tailP, ite_eq_right hj]

/-- `g_i(T)`: the sum over `x_{i+1}, …, x_{n-1}` of `g(r_0, …, r_{i-1}, T, x_{i+1}, …)`. -/
noncomputable def gi (i : ℕ) (ρ : ℕ → F) : F[X] := tailP g (i + 1) (fun j => if j = i then X else C (ρ j))

lemma eval_aeval (σ : Fin n → F[X]) (c : F) :
    (MvPolynomial.aeval σ g).eval c = MvPolynomial.eval (fun v => (σ v).eval c) g := by
  rw [MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left,
    MvPolynomial.eval]
  congr 1
  ext a; simp

lemma eval_tailP (c : F) (j : ℕ) (σ : ℕ → F[X]) :
    (tailP g j σ).eval c = tail g j (fun v => (σ v).eval c) := by
  induction j, σ using tailP.induct with
  | case1 j σ hj ih0 ih1 =>
    rw [tailP_lt g hj, tail_lt g hj, eval_add, ih0, ih1]
    congr 2 <;> funext v <;> by_cases hv : v = j <;> simp [Function.update, hv]
  | case2 j σ hj =>
    rw [tailP_ge g hj, tail_ge g hj, eval_aeval]

lemma tail_congr (j : ℕ) (ρ ρ' : ℕ → F) (h : ∀ v < j, ρ v = ρ' v) : tail g j ρ = tail g j ρ' := by
  induction j, ρ using tail.induct generalizing ρ' with
  | case1 j ρ hj ih0 ih1 =>
    rw [tail_lt g hj, tail_lt g hj]
    congr 1
    · exact ih0 _ (fun v hv => by
        by_cases e : v = j
        · simp [Function.update, e]
        · simp [Function.update, e, h v (by omega)])
    · exact ih1 _ (fun v hv => by
        by_cases e : v = j
        · simp [Function.update, e]
        · simp [Function.update, e, h v (by omega)])
  | case2 j ρ hj =>
    rw [tail_ge g hj, tail_ge g hj,
      show (fun v : Fin n => ρ v) = (fun v : Fin n => ρ' v) from funext (fun v => h v (by omega))]

lemma tailP_congr (j : ℕ) (σ σ' : ℕ → F[X]) (h : ∀ v < j, σ v = σ' v) : tailP g j σ = tailP g j σ' := by
  induction j, σ using tailP.induct generalizing σ' with
  | case1 j σ hj ih0 ih1 =>
    rw [tailP_lt g hj, tailP_lt g hj]
    congr 1
    · exact ih0 _ (fun v hv => by
        by_cases e : v = j
        · simp [Function.update, e]
        · simp [Function.update, e, h v (by omega)])
    · exact ih1 _ (fun v hv => by
        by_cases e : v = j
        · simp [Function.update, e]
        · simp [Function.update, e, h v (by omega)])
  | case2 j σ hj =>
    rw [tailP_ge g hj, tailP_ge g hj,
      show (fun v : Fin n => σ v) = (fun v : Fin n => σ' v) from funext (fun v => h v (by omega))]

/-- `g_i` depends only on `r_0, …, r_{i-1}`. -/
lemma gi_congr (i : ℕ) (ρ ρ' : ℕ → F) (h : ∀ v < i, ρ v = ρ' v) : gi g i ρ = gi g i ρ' :=
  tailP_congr g _ _ _ (fun v hv => by
    by_cases e : v = i
    · simp [e]
    · simp [e, h v (by omega)])

lemma gi_eval (i : ℕ) (ρ : ℕ → F) (c : F) : (gi g i ρ).eval c = tail g (i + 1) (Function.update ρ i c) := by
  rw [gi, eval_tailP]
  congr 1; funext v; by_cases e : v = i <;> simp [Function.update, e]

/-- The claim `(∗_i)` at `i < n` is `g_i(0) + g_i(1) = a_i`. -/
lemma tail_split (i : ℕ) (hi : i < n) (ρ : ℕ → F) :
    tail g i ρ = (gi g i ρ).eval 0 + (gi g i ρ).eval 1 := by
  rw [gi_eval, gi_eval, tail_lt g hi]

/-- The claim `(∗_{i+1})` is `g_i(r_i) = a_{i+1}`. -/
lemma tail_next (i : ℕ) (ρ : ℕ → F) : tail g (i + 1) ρ = (gi g i ρ).eval (ρ i) := by
  rw [gi_eval, Function.update_eq_self]

/-- `g_i` has degree at most `d`: each monomial of `g` contributes `T^(s_i)` with `s_i ≤ d`. -/
lemma natDegree_aeval (i : Fin n) (d : ℕ) (hg : MvPolynomial.degreeOf i g ≤ d) (σ : Fin n → F[X])
    (hσ : σ i = X) (hc : ∀ v ≠ i, (σ v).natDegree = 0) :
    (MvPolynomial.aeval σ g).natDegree ≤ d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ (fun s hs => ?_)
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ v, (σ v ^ s v).natDegree ≤ ∑ v, (if v = i then s v else 0) := sum_le_sum (fun v _ => by
          refine natDegree_pow_le.trans ?_
          by_cases e : v = i
          · subst e; simp [hσ]
          · simp [e, hc v e])
    _ = s i := by simp
    _ ≤ d := (MvPolynomial.monomial_le_degreeOf i hs).trans hg

lemma natDegree_tailP (i : ℕ) (hi : i < n) (d : ℕ) (hg : ∀ v, MvPolynomial.degreeOf v g ≤ d)
    (j : ℕ) (hj : i < j) (σ : ℕ → F[X]) (hσ : σ i = X) (hc : ∀ v ≠ i, (σ v).natDegree = 0) :
    (tailP g j σ).natDegree ≤ d := by
  induction j, σ using tailP.induct with
  | case1 j σ hjn ih0 ih1 =>
    rw [tailP_lt g hjn]
    refine (natDegree_add_le _ _).trans (max_le (ih0 (by omega) ?_ ?_) (ih1 (by omega) ?_ ?_))
    · simp [Function.update, show i ≠ j by omega, hσ]
    · intro v hv; by_cases e : v = j <;> simp [Function.update, e, hc v hv]
    · simp [Function.update, show i ≠ j by omega, hσ]
    · intro v hv; by_cases e : v = j <;> simp [Function.update, e, hc v hv]
  | case2 j σ hjn =>
    rw [tailP_ge g hjn]
    exact natDegree_aeval g ⟨i, hi⟩ d (hg _) _ hσ (fun v hv => hc v (fun e => hv (Fin.ext e)))

lemma natDegree_gi (d : ℕ) (hg : ∀ v, MvPolynomial.degreeOf v g ≤ d) (i : ℕ) (hi : i < n) (ρ : ℕ → F) :
    (gi g i ρ).natDegree ≤ d :=
  natDegree_tailP g i hi d hg (i + 1) (by omega) _ (by simp)
    (fun v hv => by simp [hv])

/-! ### The protocol -/

/-- A prover: in round `i` a polynomial of degree at most `d` that depends only on `r_0, …, r_{i-1}`. -/
structure Prover (F : Type) [Field F] (d : ℕ) where
  send : ℕ → (ℕ → F) → F[X]
  degree : ∀ i ρ, (send i ρ).natDegree ≤ d
  causal : ∀ i ρ ρ', (∀ v < i, ρ v = ρ' v) → send i ρ = send i ρ'

variable {d : ℕ}

/-- `a_0 = a`, `a_{i+1} = h_i(r_i)`. -/
def claim (P : Prover F d) (a : F) : ℕ → (ℕ → F) → F
  | 0, _ => a
  | i + 1, ρ => (P.send i ρ).eval (ρ i)

lemma claim_congr (P : Prover F d) (a : F) (i : ℕ) (ρ ρ' : ℕ → F) (h : ∀ v < i, ρ v = ρ' v) :
    claim P a i ρ = claim P a i ρ' := by
  cases i with
  | zero => rfl
  | succ i => simp only [claim, P.causal i ρ ρ' (fun v hv => h v (by omega)), h i (by omega)]

/-- The verifier accepts: no round rejects, and `g(r) = a_n`. -/
def accepts (P : Prover F d) (a : F) (ρ : ℕ → F) : Prop :=
  (∀ i < n, (P.send i ρ).eval 0 + (P.send i ρ).eval 1 = claim P a i ρ) ∧
  MvPolynomial.eval (fun v : Fin n => ρ v) g = claim P a n ρ

/-- Read `r : Fin n → F` as `ρ : ℕ → F`. -/
def ext (r : Fin n → F) : ℕ → F := fun j => if h : j < n then r ⟨j, h⟩ else 0

/-- Step 1. The honest prover sends `h_i = g_i`; then every `(∗_i)` holds and the verifier
accepts. -/
lemma honest (hg : ∀ v, MvPolynomial.degreeOf v g ≤ d) (a : F) (ha : tail g 0 (fun _ => 0) = a) :
    ∃ P : Prover F d, ∀ ρ : ℕ → F, accepts g P a ρ := by
  let P : Prover F d :=
    { send := fun i ρ => if i < n then gi g i ρ else 0
      degree := fun i ρ => by split_ifs with h; exacts [natDegree_gi g d hg i h ρ, by simp]
      causal := fun i ρ ρ' h => by simp only [gi_congr g i ρ ρ' h] }
  refine ⟨P, fun ρ => ?_⟩
  have claims : ∀ i ≤ n, tail g i ρ = claim P a i ρ := by
    intro i hi
    cases i with
    | zero => rw [← ha]; exact tail_congr g 0 _ _ (by simp)
    | succ i => simp only [claim, P, ite_eq_left (show i < n by omega)]; exact tail_next g i ρ
  refine ⟨fun i hi => ?_, ?_⟩
  · simp only [P, ite_eq_left hi]; rw [← tail_split g i hi, claims i hi.le]
  · have := claims n le_rfl
    rw [tail_ge g (lt_irrefl n)] at this; exact this

variable [Fintype F]

/-- Step 2. If `(∗_i)` is false and round `i` does not reject, `(∗_{i+1})` holds for at most `d`
of the `q` values of `r_i`, whatever `r_j` (`j ≠ i`) are: `r_i` is then a root of the nonzero
polynomial `h_i - g_i`, which is fixed before `r_i` is chosen. -/
lemma one_round (hg : ∀ v, MvPolynomial.degreeOf v g ≤ d) (P : Prover F d) (a : F) (i : Fin n) :
    (univ.filter (fun r : Fin n → F => tail g i (ext r) ≠ claim P a i (ext r) ∧
      (P.send i (ext r)).eval 0 + (P.send i (ext r)).eval 1 = claim P a i (ext r) ∧
      tail g (i + 1) (ext r) = claim P a (i + 1) (ext r))).card ≤ d * Fintype.card F ^ (n - 1) := by
  set S := univ.filter (fun r : Fin n → F => tail g i (ext r) ≠ claim P a i (ext r) ∧
      (P.send i (ext r)).eval 0 + (P.send i (ext r)).eval 1 = claim P a i (ext r) ∧
      tail g (i + 1) (ext r) = claim P a (i + 1) (ext r))
  -- the other numbers `r_j`, `j ≠ i`
  let π : (Fin n → F) → ({j // j ≠ i} → F) := fun r j => r j
  rw [card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => mem_univ _)]
  have each : ∀ b : {j // j ≠ i} → F, (S.filter (fun r => π r = b)).card ≤ d := by
    intro b
    rcases (S.filter (fun r => π r = b)).eq_empty_or_nonempty with h | ⟨r₀, h₀⟩
    · rw [h]; simp
    have agree : ∀ r ∈ S.filter (fun r => π r = b), ∀ v < (i : ℕ), ext r v = ext r₀ v := by
      intro r hr v hv
      have e1 := (mem_filter.1 hr).2
      have e2 := (mem_filter.1 h₀).2
      have : r ⟨v, by omega⟩ = r₀ ⟨v, by omega⟩ := by
        have := congrFun (e1.trans e2.symm) ⟨⟨v, by omega⟩, fun e => by
          have := congrArg Fin.val e; simp at this; omega⟩
        exact this
      simp only [ext, dite_eq_left (show v < n by omega), this]
    set ρ₀ := ext r₀
    set H := P.send i ρ₀
    set G := gi g i ρ₀
    have hext : ∀ r : Fin n → F, ext r i = r i := fun r => by simp [ext]
    -- for `r` in the fiber, `(∗_{i+1})` says that `r_i` is a root of `H - G`
    have root : ∀ r ∈ S.filter (fun r => π r = b), (H - G).eval (r i) = 0 := by
      intro r hr
      have hS := (mem_filter.1 (mem_filter.1 hr).1).2
      have hP : P.send i (ext r) = H := P.causal i _ _ (agree r hr)
      have hG : gi g i (ext r) = G := gi_congr g i _ _ (agree r hr)
      have := hS.2.2
      rw [tail_next, hG, claim, hP, hext] at this
      rw [eval_sub, this, sub_self]
    have ne : H - G ≠ 0 := by
      have hS := (mem_filter.1 (mem_filter.1 h₀).1).2
      have hA := claim_congr P a i (ext r₀) ρ₀ (fun _ _ => rfl)
      intro e
      have : H = G := sub_eq_zero.1 e
      apply hS.1
      rw [tail_split g i i.2, ← hS.2.1]
      simp only [H, G] at this
      rw [this]
    have deg : (H - G).natDegree ≤ d :=
      (natDegree_sub_le _ _).trans (max_le (P.degree _ _) (natDegree_gi g d hg i i.2 _))
    have inj : Set.InjOn (fun r : Fin n → F => r i) (S.filter (fun r => π r = b) : Set (Fin n → F)) := by
      intro r hr r' hr' e
      funext j
      by_cases hj : j = i
      · subst hj; exact e
      · have h1 := (mem_filter.1 hr).2
        have h2 := (mem_filter.1 hr').2
        exact congrFun (h1.trans h2.symm) ⟨j, hj⟩
    rw [← card_image_of_injOn inj]
    refine (card_le_card (t := (H - G).roots.toFinset) (fun c hc => ?_)).trans
      ((Multiset.toFinset_card_le _).trans (Arche.RightDivision.bound _ d ne deg).2)
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hc
    exact Multiset.mem_toFinset.2 ((mem_roots ne).2 (root r hr))
  calc ∑ b : {j // j ≠ i} → F, (S.filter (fun r => π r = b)).card
      ≤ ∑ _b : {j // j ≠ i} → F, d := sum_le_sum (fun b _ => each b)
    _ = d * Fintype.card F ^ (n - 1) := by
      rw [sum_const, card_univ, Fintype.card_fun, smul_eq_mul, mul_comm]
      congr 2
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]

/-- Step 3, the first false claim followed by a true one. -/
lemma first_true (Q : ℕ → Prop) (n : ℕ) (h0 : ¬ Q 0) (hn : Q n) : ∃ i < n, ¬ Q i ∧ Q (i + 1) := by
  induction n with
  | zero => exact absurd hn h0
  | succ n ih =>
    by_cases h : Q n
    · obtain ⟨i, hi, h1, h2⟩ := ih h; exact ⟨i, by omega, h1, h2⟩
    · exact ⟨n, by omega, h, hn⟩

/-! ### Part (c): the operations of one round -/

/-- Horner's scheme for the coefficients `c_0, c_1, …` at `r`, with the number of operations. -/
def horner (r : F) : List F → F × ℕ
  | [] => (0, 0)
  | [c] => (c, 0)
  | c :: cs => ((horner r cs).1 * r + c, (horner r cs).2 + 2)

/-- The sum of the coefficients, with the number of additions. -/
def coeffSum : List F → F × ℕ
  | [] => (0, 0)
  | [c] => (c, 0)
  | c :: cs => (c + (coeffSum cs).1, (coeffSum cs).2 + 1)

/-- The value of the coefficient list `c_0, c_1, …` at `r`. -/
def value (r : F) (cs : List F) : F := ∑ j ∈ range cs.length, cs.getD j 0 * r ^ j

omit [Fintype F] in
lemma value_cons (r c : F) (cs : List F) : value r (c :: cs) = c + value r cs * r := by
  unfold value
  rw [List.length_cons, sum_range_succ', add_comm]
  simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ, sum_mul, mul_assoc]

omit [Fintype F] in
lemma horner_spec (r : F) (cs : List F) (hc : cs ≠ []) :
    horner r cs = (value r cs, 2 * (cs.length - 1)) := by
  induction cs with
  | nil => exact absurd rfl hc
  | cons c cs ih =>
    cases cs with
    | nil => simp [horner, value]
    | cons c' cs =>
      simp only [horner, ih (List.cons_ne_nil _ _), value_cons r c, List.length_cons, Prod.mk.injEq]
      exact ⟨add_comm _ _, by omega⟩

omit [Fintype F] in
lemma coeffSum_spec (cs : List F) (hc : cs ≠ []) :
    coeffSum cs = (value 1 cs, cs.length - 1) := by
  induction cs with
  | nil => exact absurd rfl hc
  | cons c cs ih =>
    cases cs with
    | nil => simp [coeffSum, value]
    | cons c' cs =>
      simp only [coeffSum, ih (List.cons_ne_nil _ _), value_cons 1 c, List.length_cons, Prod.mk.injEq,
        mul_one]
      exact ⟨trivial, by omega⟩

/-- One round of the verifier for `h` given by `d + 1` coefficients: `h(r)` by Horner,
`h(1)` as the sum of the coefficients, `h(0)` as the first one, one addition, one comparison. -/
def round (cs : List F) (r b : F) : Prop × F × ℕ :=
  (cs.headD 0 + (coeffSum cs).1 = b, (horner r cs).1, (horner r cs).2 + (coeffSum cs).2 + 2)

omit [Fintype F] in
lemma round_spec (cs : List F) (hc : cs.length = d + 1) (r b : F) :
    round cs r b = (value 0 cs + value 1 cs = b, value r cs, 3 * d + 2) := by
  have ne : cs ≠ [] := by intro e; rw [e] at hc; simp at hc
  obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil ne
  have h0 : value 0 (c :: cs') = c := by rw [value_cons]; simp
  rw [round, horner_spec _ _ ne, coeffSum_spec _ ne, h0]
  simp only [List.headD_cons, hc, Prod.mk.injEq, true_and]
  omega

/-! ### The theorem -/

/-- logic.complexity.sum-check.proof. (a) If `(∗)` holds, the honest prover makes the verifier
accept for all `r`. (b) If `(∗)` is false, every prover makes it accept for at most
`n d q^(n-1)` of the `q^n` choices of `r`, a probability of at most `n d / q`.
(c) One round costs `3d + 2` operations in the model above, and `n (3d+2) ≤ 4nd + 4n`. -/
theorem certificate (hg : ∀ v, MvPolynomial.degreeOf v g ≤ d) (a : F) :
    (tail g 0 (fun _ => 0) = a → ∃ P : Prover F d, ∀ r : Fin n → F, accepts g P a (ext r)) ∧
    (tail g 0 (fun _ => 0) ≠ a → ∀ P : Prover F d,
      ((univ.filter (fun r : Fin n → F => accepts g P a (ext r))).card : ℝ) / Fintype.card F ^ n
        ≤ n * d / Fintype.card F) ∧
    (∀ cs : List F, cs.length = d + 1 → ∀ r b : F,
      round cs r b = (value 0 cs + value 1 cs = b, value r cs, 3 * d + 2)) ∧
    n * (3 * d + 2) ≤ 4 * n * d + 4 * n := by
  refine ⟨fun ha => ?_, fun ha P => ?_, fun cs hc r b => round_spec cs hc r b, by nlinarith⟩
  · obtain ⟨P, hP⟩ := honest g hg a ha
    exact ⟨P, fun r => hP _⟩
  · -- Step 3.
    let B : Fin n → Finset (Fin n → F) := fun i => univ.filter (fun r : Fin n → F =>
      tail g i (ext r) ≠ claim P a i (ext r) ∧
      (P.send i (ext r)).eval 0 + (P.send i (ext r)).eval 1 = claim P a i (ext r) ∧
      tail g (i + 1) (ext r) = claim P a (i + 1) (ext r))
    have sub : univ.filter (fun r : Fin n → F => accepts g P a (ext r)) ⊆ univ.biUnion B := by
      intro r hr
      have acc := (mem_filter.1 hr).2
      obtain ⟨i, hi, h1, h2⟩ := first_true (fun k => tail g k (ext r) = claim P a k (ext r)) n
        (fun e => ha ((tail_congr g 0 _ _ (by simp)).trans e))
        (by rw [tail_ge g (lt_irrefl n)]; exact acc.2)
      exact mem_biUnion.2 ⟨⟨i, hi⟩, mem_univ _, mem_filter.2 ⟨mem_univ _, h1, acc.1 i hi, h2⟩⟩
    have count : (univ.filter (fun r : Fin n → F => accepts g P a (ext r))).card ≤
        n * (d * Fintype.card F ^ (n - 1)) := by
      refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
      calc ∑ i, (B i).card ≤ ∑ _i : Fin n, d * Fintype.card F ^ (n - 1) :=
            sum_le_sum (fun i _ => one_round g hg P a i)
        _ = n * (d * Fintype.card F ^ (n - 1)) := by simp
    have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : (univ.filter (fun r : Fin 0 → F => accepts g P a (ext r))).card = 0 := by simpa using count
      rw [this]; simp
    rw [div_le_div_iff₀ (by positivity) hq]
    have : (Fintype.card F : ℝ) ^ n = Fintype.card F ^ (n - 1) * Fintype.card F := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [this]
    have c : ((univ.filter (fun r : Fin n → F => accepts g P a (ext r))).card : ℝ) ≤
        n * (d * (Fintype.card F : ℝ) ^ (n - 1)) := by exact_mod_cast count
    nlinarith [pow_pos hq (n - 1)]

end Arche.Lessons.Complexity.SumCheck
