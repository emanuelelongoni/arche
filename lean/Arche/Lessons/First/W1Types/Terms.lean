import Arche.Lessons.Approximation.Logarithm
import Arche.Lessons.Lambda.Kripke

/-!
Types and terms with functions, pairs, sums, a one-point type and an empty type, as in
`logic.typed.types`, and the theorem that a type has an element exactly if its formula has an
intuitionistic deduction.

A variable is written as its position in the context, so that `lam t` and the two branches of `cases`
bind position `0`. The variables of a context are then different by themselves.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W1Types.Terms

open Arche.Lessons.Lambda.Kripke (F D neg)

/-- The types: basic types, the empty type, the one-point type, functions, pairs and sums. -/
inductive Ty where
  | base : ℕ → Ty
  | zero : Ty
  | one : Ty
  | arr : Ty → Ty → Ty
  | prod : Ty → Ty → Ty
  | sum : Ty → Ty → Ty

/-- `¬ A` is `A → 0`. -/
def Ty.not (A : Ty) : Ty := .arr A .zero

/-- The terms, before one asks for their types. -/
inductive Tm where
  | var : ℕ → Tm
  | lam : Tm → Tm
  | app : Tm → Tm → Tm
  | pair : Tm → Tm → Tm
  | fst : Tm → Tm
  | snd : Tm → Tm
  | inl : Tm → Tm
  | inr : Tm → Tm
  | cases : Tm → Tm → Tm → Tm
  | star : Tm
  | abort : Tm → Tm

open Ty Tm

/-- `Has Γ t A` is the judgement `Γ ⊢ t : A`, with one rule for each entry of the table. -/
inductive Has : List Ty → Tm → Ty → Prop
  | var {Γ : List Ty} {i : ℕ} {A : Ty} : Γ[i]? = some A → Has Γ (var i) A
  | lam {Γ : List Ty} {t : Tm} {A B : Ty} : Has (A :: Γ) t B → Has Γ (lam t) (arr A B)
  | app {Γ : List Ty} {f a : Tm} {A B : Ty} : Has Γ f (arr A B) → Has Γ a A → Has Γ (app f a) B
  | pair {Γ : List Ty} {a b : Tm} {A B : Ty} : Has Γ a A → Has Γ b B → Has Γ (pair a b) (prod A B)
  | fst {Γ : List Ty} {p : Tm} {A B : Ty} : Has Γ p (prod A B) → Has Γ (fst p) A
  | snd {Γ : List Ty} {p : Tm} {A B : Ty} : Has Γ p (prod A B) → Has Γ (snd p) B
  | inl {Γ : List Ty} {a : Tm} {A B : Ty} : Has Γ a A → Has Γ (inl a) (sum A B)
  | inr {Γ : List Ty} {b : Tm} {A B : Ty} : Has Γ b B → Has Γ (inr b) (sum A B)
  | cases {Γ : List Ty} {c t u : Tm} {A B C : Ty} :
      Has Γ c (sum A B) → Has (A :: Γ) t C → Has (B :: Γ) u C → Has Γ (cases c t u) C
  | star {Γ : List Ty} : Has Γ star one
  | abort {Γ : List Ty} {z : Tm} {C : Ty} : Has Γ z zero → Has Γ (abort z) C

/-- The formula `|A|` of a type `A`. -/
def form : Ty → F
  | base i => .p i
  | zero => .bot
  | one => .imp .bot .bot
  | arr A B => .imp (form A) (form B)
  | prod A B => .conj (form A) (form B)
  | sum A B => .disj (form A) (form B)

/-- The set of the formulas `|A₁|, …, |Aₙ|` of a context. -/
def forms (Γ : List Ty) : Set F := {x | x ∈ Γ.map form}

lemma forms_cons (A : Ty) (Γ : List Ty) : forms (A :: Γ) = insert (form A) (forms Γ) := by
  ext x
  simp [forms]

/-! ### Step 1: leave out the terms -/

/-- Step 1. Every rule for terms becomes a rule for formulas. -/
theorem erase {Γ : List Ty} {t : Tm} {A : Ty} (h : Has Γ t A) : D (forms Γ) (form A) := by
  induction h with
  | var e => exact .hyp (List.mem_map_of_mem (List.mem_of_getElem? e))
  | lam _ i => exact .intro (forms_cons _ _ ▸ i)
  | app _ _ i j => exact .mp i j
  | pair _ _ i j => exact .pair i j
  | fst _ i => exact .fst i
  | snd _ i => exact .snd i
  | inl _ i => exact .left i
  | inr _ i => exact .right i
  | cases _ _ _ i j k => exact .casesOnOr i (forms_cons _ _ ▸ j) (forms_cons _ _ ▸ k)
  | star => exact .intro (.hyp (Set.mem_insert _ _))
  | abort _ i => exact .absurd i

/-! ### Step 2: write down the terms -/

/-- A formula regarded as a type, with `⊥` as `0`. -/
def type : F → Ty
  | .p i => base i
  | .bot => zero
  | .conj x y => prod (type x) (type y)
  | .disj x y => sum (type x) (type y)
  | .imp x y => arr (type x) (type y)

/-- The formula of the type of a formula is this formula. -/
lemma form_type (x : F) : form (type x) = x := by
  induction x <;> simp_all [form, type]

/-- The closed terms from `A` to `|A|` (for `true`) and back (for `false`). For the type `1` they are
`λx.λz.z` and `λx.⋆`. For the other types they are put together from the terms for the parts. -/
def conv : Bool → Ty → Tm
  | _, base _ => lam (var 0)
  | _, zero => lam (var 0)
  | true, one => lam (lam (var 0))
  | false, one => lam star
  | b, arr A B => lam (lam (app (conv b B) (app (var 1) (app (conv (!b) A) (var 0)))))
  | b, prod A B => lam (pair (app (conv b A) (fst (var 0))) (app (conv b B) (snd (var 0))))
  | b, sum A B => lam (cases (var 0) (inl (app (conv b A) (var 0))) (inr (app (conv b B) (var 0))))

/-- Step 2. There are terms from `A` to `|A|` and back, in every context. -/
theorem conv_has (A : Ty) (Γ : List Ty) :
    Has Γ (conv true A) (arr A (type (form A))) ∧ Has Γ (conv false A) (arr (type (form A)) A) := by
  induction A generalizing Γ with
  | base i => exact ⟨.lam (.var rfl), .lam (.var rfl)⟩
  | zero => exact ⟨.lam (.var rfl), .lam (.var rfl)⟩
  | one => exact ⟨.lam (.lam (.var rfl)), .lam .star⟩
  | arr A B i j =>
    exact ⟨.lam (.lam (.app (j _).1 (.app (.var rfl) (.app (i _).2 (.var rfl))))),
      .lam (.lam (.app (j _).2 (.app (.var rfl) (.app (i _).1 (.var rfl)))))⟩
  | prod A B i j =>
    exact ⟨.lam (.pair (.app (i _).1 (.fst (.var rfl))) (.app (j _).1 (.snd (.var rfl)))),
      .lam (.pair (.app (i _).2 (.fst (.var rfl))) (.app (j _).2 (.snd (.var rfl))))⟩
  | sum A B i j =>
    exact ⟨.lam (.cases (.var rfl) (.inl (.app (i _).1 (.var rfl))) (.inr (.app (j _).1 (.var rfl)))),
      .lam (.cases (.var rfl) (.inl (.app (i _).2 (.var rfl))) (.inr (.app (j _).2 (.var rfl))))⟩

/-- Step 2, the induction. A formula deduced from `|A₁|, …, |Aₙ|`, regarded as a type, has a term in
the context `A₁, …, Aₙ`. An assumption is a variable, brought from `Aᵢ` to `|Aᵢ|`. -/
theorem decorate {g : Set F} {x : F} (d : D g x) :
    ∀ Γ : List Ty, g = forms Γ → ∃ t, Has Γ t (type x) := by
  induction d with
  | hyp m =>
    rintro Γ rfl
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp m
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hA
    exact ⟨_, .app (conv_has A Γ).1 (.var hi)⟩
  | pair _ _ i j =>
    intro Γ e
    obtain ⟨c, hc⟩ := i Γ e
    obtain ⟨d, hd⟩ := j Γ e
    exact ⟨_, .pair hc hd⟩
  | fst _ i => exact fun Γ e => (i Γ e).elim fun _ h => ⟨_, .fst h⟩
  | snd _ i => exact fun Γ e => (i Γ e).elim fun _ h => ⟨_, .snd h⟩
  | left _ i => exact fun Γ e => (i Γ e).elim fun _ h => ⟨_, .inl h⟩
  | right _ i => exact fun Γ e => (i Γ e).elim fun _ h => ⟨_, .inr h⟩
  | @casesOnOr g a b _ _ _ _ i j k =>
    intro Γ e
    obtain ⟨c, hc⟩ := i Γ e
    obtain ⟨t, ht⟩ := j (type a :: Γ) (by rw [forms_cons, form_type, e])
    obtain ⟨u, hu⟩ := k (type b :: Γ) (by rw [forms_cons, form_type, e])
    exact ⟨_, .cases hc ht hu⟩
  | @intro g a _ _ i =>
    intro Γ e
    obtain ⟨t, ht⟩ := i (type a :: Γ) (by rw [forms_cons, form_type, e])
    exact ⟨_, .lam ht⟩
  | mp _ _ i j =>
    intro Γ e
    obtain ⟨f, hf⟩ := i Γ e
    obtain ⟨a, ha⟩ := j Γ e
    exact ⟨_, .app hf ha⟩
  | absurd _ i => exact fun Γ e => (i Γ e).elim fun _ h => ⟨_, .abort h⟩

/-! ### Step 3 -/

/-- Step 3. A type has an element in a context exactly if its formula can be deduced. -/
theorem term_iff_deduction (Γ : List Ty) (B : Ty) : (∃ t, Has Γ t B) ↔ D (forms Γ) (form B) := by
  constructor
  · rintro ⟨t, h⟩
    exact erase h
  · intro d
    obtain ⟨t, h⟩ := decorate d Γ rfl
    exact ⟨_, .app (conv_has B Γ).2 h⟩

/-- There is no deduction of `⊥` without assumptions: in a model with one state it is not true. -/
theorem no_proof_of_false : ¬ D ∅ F.bot := fun d =>
  Lambda.Kripke.sound (W := Unit) ⟨fun _ _ => True, fun _ _ _ _ h => h⟩ d () (by simp)

/-- `λf.(λx.f(inl x), λy.f(inr y))`. -/
def refuteBoth : Tm :=
  lam (pair (lam (app (var 1) (inl (var 0)))) (lam (app (var 1) (inr (var 0)))))

/-! ### A proof of another kind -/

/-- `c ^ √2 = √2 ^ 2 = 2` for `c = √2 ^ √2`. -/
theorem power_of_power : ((√2 : ℝ) ^ (√2 : ℝ)) ^ (√2 : ℝ) = 2 := by
  rw [← Real.rpow_mul (Real.sqrt_nonneg 2), Real.mul_self_sqrt (by norm_num), Real.rpow_two,
    Real.sq_sqrt (by norm_num)]

/-- There are irrational `a` and `b` with `a ^ b` rational, by asking whether `√2 ^ √2` is rational. -/
theorem irrational_powers : ∃ a b : ℝ, Irrational a ∧ Irrational b ∧ ∃ r : ℚ, (r : ℝ) = a ^ b := by
  by_cases h : ∃ r : ℚ, (r : ℝ) = (√2 : ℝ) ^ (√2 : ℝ)
  · exact ⟨√2, √2, irrational_sqrt_two, irrational_sqrt_two, h⟩
  · exact ⟨(√2 : ℝ) ^ (√2 : ℝ), √2, h, irrational_sqrt_two, 2, by rw [power_of_power]; norm_num⟩

/-- The other proof names the numbers `√2` and `2 log₂ 3`. -/
theorem named_powers : Irrational √2 ∧ Irrational (2 * Real.logb 2 3) ∧
    (√2 : ℝ) ^ (2 * Real.logb 2 3) = 3 := by
  have e : Real.logb 2 9 = 2 * Real.logb 2 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.logb_pow]
    norm_num
  obtain ⟨_, h, k, l⟩ := Approximation.Logarithm.witness
  exact ⟨h, e ▸ k, e ▸ l⟩

/-- **logic.typed.proofs.proof.** For all types `A₁, …, Aₙ` and `B` there is a term `t` with
`x₁ : A₁, …, xₙ : Aₙ ⊢ t : B` if and only if `|B|` can be deduced from `|A₁|, …, |Aₙ|` by the
intuitionistic rules. There is no proof of `⊥`, and no term of type `0`, without assumptions. The term
of the example has the type `¬(A + B) → ¬A × ¬B`. There are irrational `a` and `b` with `a ^ b`
rational; `(√2 ^ √2) ^ √2 = 2`; and `√2` and `2 log₂ 3` are irrational with `√2 ^ (2 log₂ 3) = 3`. -/
theorem proofs_are_elements :
    (∀ (Γ : List Ty) (B : Ty), (∃ t, Has Γ t B) ↔ D {x | x ∈ Γ.map form} (form B)) ∧
    (¬ D ∅ F.bot ∧ ¬ ∃ t, Has [] t zero) ∧
    (∀ A B : Ty, Has [] refuteBoth (arr (sum A B).not (prod A.not B.not))) ∧
    (∃ a b : ℝ, Irrational a ∧ Irrational b ∧ ∃ r : ℚ, (r : ℝ) = a ^ b) ∧
    ((√2 : ℝ) ^ (√2 : ℝ)) ^ (√2 : ℝ) = 2 ∧
    Irrational √2 ∧ Irrational (2 * Real.logb 2 3) ∧ (√2 : ℝ) ^ (2 * Real.logb 2 3) = 3 := by
  refine ⟨term_iff_deduction, ⟨no_proof_of_false, ?_⟩, fun A B => ?_,
    irrational_powers, power_of_power, named_powers⟩
  · intro h
    have d := (term_iff_deduction [] zero).mp h
    have e : forms [] = ∅ := by simp [forms]
    exact no_proof_of_false (e ▸ d)
  · exact .lam (.pair (.lam (.app (.var rfl) (.inl (.var rfl))))
      (.lam (.app (.var rfl) (.inr (.var rfl)))))

end Arche.Lessons.First.W1Types.Terms
