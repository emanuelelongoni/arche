import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Foundations.BinaryOperations

-- grp.foundations.neutral-element-unique.proof-evaluate-the-product-of-the-two
theorem leftNeutral_eq_rightNeutral {A : Type*} (op : A → A → A) {l r : A}
    (hl : ∀ a, op l a = a) (hr : ∀ a, op a r = a) : l = r :=
  (hr l).symm.trans (hl r)

theorem neutral_elements_unique {A : Type*} (op : A → A → A) {l r : A}
    (hl : ∀ a, op l a = a) (hr : ∀ a, op a r = a) :
    (∀ a, op l a = a ∧ op a l = a) ∧
    (∀ l', (∀ a, op l' a = a) → l' = l) ∧
    (∀ r', (∀ a, op a r' = a) → r' = l) := by
  have he := leftNeutral_eq_rightNeutral op hl hr
  subst r
  exact ⟨fun a => ⟨hl a, hr a⟩, fun _ h => leftNeutral_eq_rightNeutral op h hr,
    fun _ h => (leftNeutral_eq_rightNeutral op hl h).symm⟩

/-- Each tree specifies the ordered list of factors, without permitting an empty factor. -/
inductive Bracketing (A : Type*) : List A → Type _
  | leaf (a : A) : Bracketing A [a]
  | join {xs ys : List A} : Bracketing A xs → Bracketing A ys → Bracketing A (xs ++ ys)

def Bracketing.eval {A : Type*} [Mul A] {xs : List A} : Bracketing A xs → A
  | .leaf a => a
  | .join left right => left.eval * right.eval

def leftNorm {A : Type*} [Mul A] (a : A) (xs : List A) : A :=
  xs.foldl (· * ·) a

-- grp.foundations.generalised-associativity.proof-induction-on-the-last-product
private theorem append_leftNorm {A : Type*} [Semigroup A] (a : A) (xs : List A)
    (b : A) (ys : List A) :
    leftNorm a xs * leftNorm b ys = leftNorm a (xs ++ b :: ys) := by
  induction ys using List.reverseRecOn with
  | nil => simp [leftNorm, List.foldl_append]
  | append_singleton ys y ih =>
    simp only [leftNorm, List.foldl_append, List.foldl_cons] at ih
    simp [leftNorm, List.foldl_append, mul_assoc, ← ih]

theorem bracketing_eq_leftNorm {A : Type*} [Semigroup A] {xs : List A}
    (tree : Bracketing A xs) : ∃ a tail, xs = a :: tail ∧ tree.eval = leftNorm a tail := by
  induction tree with
  | leaf a => exact ⟨a, [], rfl, rfl⟩
  | join left right ihL ihR =>
    obtain ⟨a, tailL, rfl, hL⟩ := ihL
    obtain ⟨b, tailR, rfl, hR⟩ := ihR
    exact ⟨a, tailL ++ b :: tailR, rfl, by rw [Bracketing.eval, hL, hR, append_leftNorm]⟩

theorem same_bracketed_product_leftNorm {A : Type*} [Semigroup A] {xs : List A}
    (left right : Bracketing A xs) : left.eval = right.eval := by
  obtain ⟨a, as, ha, hl⟩ := bracketing_eq_leftNorm left
  obtain ⟨b, bs, hb, hr⟩ := bracketing_eq_leftNorm right
  have eq := List.cons.inj (ha.symm.trans hb)
  rcases eq with ⟨rfl, rfl⟩
  exact hl.trans hr.symm

-- grp.foundations.generalised-associativity.proof-compose-left-translations
private theorem left_translation {A : Type*} [Semigroup A] {xs : List A}
    (tree : Bracketing A xs) (x : WithOne A) :
    (↑tree.eval : WithOne A) * x = (xs.map (↑)).foldr (· * ·) x := by
  induction tree generalizing x with
  | leaf => rfl
  | join left right hl hr =>
    rw [Bracketing.eval, WithOne.coe_mul, mul_assoc, hr, hl, List.map_append,
      List.foldr_append]

theorem same_bracketed_product_translation {A : Type*} [Semigroup A] {xs : List A}
    (left right : Bracketing A xs) : left.eval = right.eval := by
  have hl := left_translation left (1 : WithOne A)
  have hr := left_translation right (1 : WithOne A)
  rw [mul_one] at hl hr
  exact WithOne.coe_injective (hl.trans hr.symm)

-- grp.foundations.powers-in-a-monoid.proof-induction-on-the-exponent
private theorem power_add_induction {M : Type*} [Monoid M] (a : M) (m n : ℕ) :
    a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, pow_succ, ih, pow_succ, mul_assoc]

theorem power_mul_induction {M : Type*} [Monoid M] (a : M) (m n : ℕ) :
    (a ^ m) ^ n = a ^ (m * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.mul_succ, power_add_induction]

theorem power_product_induction {M : Type*} [Monoid M] {a b : M}
    (h : a * b = b * a) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n := by
  have commute : ∀ j : ℕ, b * a ^ j = a ^ j * b := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← h, ← mul_assoc]
  induction n with
  | zero => simp
  | succ j ih =>
    calc
      (a * b) ^ (j + 1) = (a * b) * (a * b) ^ j := by
        rw [Nat.add_comm, power_add_induction, pow_one]
      _ = a * (b * a ^ j) * b ^ j := by rw [ih]; simp only [mul_assoc]
      _ = a * (a ^ j * b) * b ^ j := by rw [commute]
      _ = a ^ (j + 1) * b ^ (j + 1) := by
        rw [Nat.add_comm j 1, power_add_induction, power_add_induction, pow_one, pow_one]
        simp only [mul_assoc]

-- grp.foundations.powers-in-a-monoid.proof-count-the-factors
theorem power_add_count {M : Type*} [Monoid M] (a : M) (m n : ℕ) :
    a ^ (m + n) = a ^ m * a ^ n := by
  rw [← List.prod_replicate, List.replicate_add, List.prod_append,
    List.prod_replicate, List.prod_replicate]

theorem power_mul_count {M : Type*} [Monoid M] (a : M) (m n : ℕ) :
    (a ^ m) ^ n = a ^ (m * n) := by
  have blocks : (List.replicate n (List.replicate m a)).flatten =
      List.replicate (m * n) a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm,
        List.replicate_add]
  calc
    (a ^ m) ^ n = ((List.replicate n (List.replicate m a)).map List.prod).prod := by
      simp [List.map_replicate, List.prod_replicate]
    _ = (List.replicate n (List.replicate m a)).flatten.prod := by
      clear blocks
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, List.map_cons, List.flatten_cons, List.prod_cons,
          List.prod_append, ih]
    _ = a ^ (m * n) := by rw [blocks, List.prod_replicate]

/-- Every step replaces one adjacent pair `b, a` by `a, b`. -/
private inductive Bubble {M : Type*} (a b : M) : List M → List M → Prop
  | refl (xs) : Bubble a b xs xs
  | step (before after) :
      Bubble a b (before ++ b :: a :: after) (before ++ a :: b :: after)
  | trans {xs ys zs} : Bubble a b xs ys → Bubble a b ys zs → Bubble a b xs zs

private theorem Bubble.pad {M : Type*} {a b : M} {xs ys : List M}
    (h : Bubble a b xs ys) (before after : List M) :
    Bubble a b (before ++ xs ++ after) (before ++ ys ++ after) := by
  induction h with
  | refl => exact .refl _
  | step l r =>
    simpa [List.append_assoc] using (Bubble.step (a := a) (b := b) (before ++ l) (r ++ after))
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

private theorem Bubble.prod_eq {M : Type*} [Monoid M] {a b : M}
    (hab : a * b = b * a) {xs ys : List M} (h : Bubble a b xs ys) :
    xs.prod = ys.prod := by
  induction h with
  | refl => rfl
  | step l r =>
    simp only [List.prod_append, List.prod_cons]
    rw [← mul_assoc b a, ← hab, mul_assoc a b]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem move_across_copies {M : Type*} (a b : M) (n : ℕ) :
    Bubble a b (List.replicate n b ++ [a]) (a :: List.replicate n b) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [List.replicate_succ]
    have h₁ := ih.pad [b] []
    have h₂ := Bubble.step (a := a) (b := b) [] (List.replicate n b)
    exact .trans (by simpa using h₁) (by simpa using h₂)

private theorem sort_alternating {M : Type*} (a b : M) (n : ℕ) :
    Bubble a b (List.replicate n [a, b]).flatten (List.replicate n a ++ List.replicate n b) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have h₂ := (move_across_copies a b n).pad (List.replicate n a) [b]
    -- Place the final pair after the alternating before, then move its `a` left.
    have hrepl : List.replicate (n + 1) [a, b] =
        List.replicate n [a, b] ++ [[a, b]] := by
      rw [List.replicate_add]
      rfl
    rw [hrepl, List.flatten_append]
    change Bubble a b ((List.replicate n [a, b]).flatten ++ [a, b])
      (List.replicate (n + 1) a ++ List.replicate (n + 1) b)
    have hStart := ih.pad [] [a, b]
    have hEnd : List.replicate (n + 1) a ++ List.replicate (n + 1) b =
        (List.replicate n a ++ a :: List.replicate n b) ++ [b] := by
      rw [List.replicate_add, List.replicate_add]
      simp [List.append_assoc]
    rw [hEnd]
    exact .trans (by simpa using hStart) (by simpa [List.append_assoc] using h₂)

theorem power_product_count {M : Type*} [Monoid M] {a b : M}
    (hab : a * b = b * a) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n := by
  have h : (List.replicate n [a, b]).flatten.prod = (a * b) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.prod_append, ih, pow_succ']
      simp
  rw [← h, (sort_alternating a b n).prod_eq hab, List.prod_append,
    List.prod_replicate, List.prod_replicate]

-- grp.foundations.inverse-in-a-monoid-unique.proof-bracket-three-factors-two-ways
theorem leftInverse_eq_rightInverse {M : Type*} [Monoid M] {a b c : M}
    (hl : b * a = 1) (hr : a * c = 1) : b = c := by
  calc
    b = b * 1 := (mul_one b).symm
    _ = b * (a * c) := by rw [hr]
    _ = (b * a) * c := (mul_assoc b a c).symm
    _ = 1 * c := by rw [hl]
    _ = c := one_mul c

theorem productInverse {M : Type*} [Monoid M] {a b a' b' : M}
    (ha : a * a' = 1 ∧ a' * a = 1) (hb : b * b' = 1 ∧ b' * b = 1) :
    (a * b) * (b' * a') = 1 ∧ (b' * a') * (a * b) = 1 := by
  constructor
  · calc
      (a * b) * (b' * a') = a * (b * b') * a' := by simp only [mul_assoc]
      _ = 1 := by rw [hb.1, mul_one, ha.1]
  · calc
      (b' * a') * (a * b) = b' * (a' * a) * b := by simp only [mul_assoc]
      _ = 1 := by rw [ha.2, mul_one, hb.2]

-- grp.foundations.closed-subset.proof-restrict-the-equation
inductive Expression (V : Type*) where
  | var (v : V)
  | constant
  | unary (x : Expression V)
  | binary (left right : Expression V)

def Expression.eval {V A : Type*} (c : A) (f : A → A) (op : A → A → A)
    (env : V → A) : Expression V → A
  | .var v => env v
  | .constant => c
  | .unary t => f (t.eval c f op env)
  | .binary s t => op (s.eval c f op env) (t.eval c f op env)

theorem restricted_evaluation {V A : Type*} {B : Set A} {c : A} {f : A → A}
    {op : A → A → A} (hc : c ∈ B) (hf : ∀ x ∈ B, f x ∈ B)
    (hop : ∀ x ∈ B, ∀ y ∈ B, op x y ∈ B) (env : V → B) (t : Expression V) :
    (t.eval (A := B) ⟨c, hc⟩ (fun x => ⟨f x, hf x x.property⟩)
       (fun x y => ⟨op x y, hop x x.property y y.property⟩) env).val =
      t.eval c f op (fun v => (env v : A)) := by
  induction t with
  | var => rfl
  | constant => rfl
  | unary _ ih => exact congrArg f ih
  | binary _ _ ihL ihR => exact congrArg₂ op ihL ihR

theorem restricted_equation {V A : Type*} {B : Set A} {c : A} {f : A → A}
    {op : A → A → A} (hc : c ∈ B) (hf : ∀ x ∈ B, f x ∈ B)
    (hop : ∀ x ∈ B, ∀ y ∈ B, op x y ∈ B) (s t : Expression V)
    (law : ∀ env, s.eval c f op env = t.eval c f op env) (env : V → B) :
    s.eval (⟨c, hc⟩ : B) (fun x => ⟨f x, hf x x.property⟩)
      (fun x y => ⟨op x y, hop x x.property y y.property⟩) env =
    t.eval (⟨c, hc⟩ : B) (fun x => ⟨f x, hf x x.property⟩)
      (fun x y => ⟨op x y, hop x x.property y y.property⟩) env := by
  apply Subtype.ext
  exact (restricted_evaluation hc hf hop env s).trans
    ((law _).trans (restricted_evaluation hc hf hop env t).symm)

private def Associative {X : Type*} (op : X → X → X) : Prop :=
  ∀ x y z, op (op x y) z = op x (op y z)

private def Commutative {X : Type*} (op : X → X → X) : Prop :=
  ∀ x y, op x y = op y x

-- grp.foundations.pair-adding-and-composing
private def f3 : Fin 3 → Fin 3 := ![1, 2, 0]
private def g3 : Fin 3 → Fin 3 := ![0, 0, 2]
private def h3 : Fin 3 → Fin 3 := ![2, 1, 1]

theorem opening_cases :
    (2 + 3 + 4 : ℤ) = 9 ∧ (2 + (3 + 4) : ℤ) = 9 ∧
    g3 ∘ h3 = ![2, 0, 0] ∧ f3 ∘ g3 = ![1, 1, 0] ∧
    f3 ∘ (g3 ∘ h3) = ![0, 1, 1] ∧ (f3 ∘ g3) ∘ h3 = ![0, 1, 1] ∧
    g3 ∘ f3 = ![0, 2, 0] ∧ g3 ∘ f3 ≠ f3 ∘ g3 := by decide

-- grp.foundations.eg-integers-as-two-monoids
theorem integer_inverse_example (a b : ℤ) (hab : a * b = 1) : a = 1 ∨ a = -1 := by
  have hn := congrArg Int.natAbs hab
  rw [Int.natAbs_mul] at hn
  have ha := Nat.dvd_one.mp (show a.natAbs ∣ 1 from ⟨b.natAbs, hn.symm⟩)
  omega

theorem natural_additive_unit_example (a b : ℕ) (h : a + b = 0) : a = 0 := by omega

-- grp.foundations.eg-maps-of-a-set-under-composition
theorem composition_associative_example {X : Type*} (f g h : X → X) :
    (f ∘ g) ∘ h = f ∘ (g ∘ h) := by
  funext x
  show f (g (h x)) = f (g (h x))
  rfl

theorem composition_noncommutative_example {X : Type*} (u v : X) (h : u ≠ v) :
    (fun _ : X => u) ∘ (fun _ : X => v) ≠ (fun _ : X => v) ∘ (fun _ : X => u) :=
  fun eq => h (congrFun eq u)

open scoped Matrix in
theorem matrix_products_example :
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 0; 1, 0] = !![1, 0; 0, 0] ∧
    (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 0, 0] = !![0, 0; 0, 1] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

-- grp.foundations.eg-cross-product
open scoped Matrix in
theorem cross_product_examples :
    ¬ Commutative ((fun x y : Fin 3 → ℝ => crossProduct x y)) ∧ ¬ Associative ((fun x y : Fin 3 → ℝ => crossProduct x y)) ∧
    (¬ ∃ u : Fin 3 → ℝ, ∀ v, crossProduct u v = v) ∧
    (¬ ∃ u : Fin 3 → ℝ, ∀ v, crossProduct v u = v) := by
  let i : Fin 3 → ℝ := ![1, 0, 0]
  let j : Fin 3 → ℝ := ![0, 1, 0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hh := congrFun (h i j) 2
    norm_num [cross_apply, i, j] at hh
  · intro h
    have hh := congrFun (h i i j) 1
    norm_num [cross_apply, i, j] at hh
  · rintro ⟨u, h⟩
    have hz := dot_cross_self u i
    rw [h] at hz
    norm_num [i, Matrix.vec3_dotProduct] at hz
  · rintro ⟨u, h⟩
    have hz := dot_self_cross i u
    rw [h] at hz
    norm_num [i, Matrix.vec3_dotProduct] at hz

-- grp.foundations.eg-square-then-multiply
private def squareThenMul (a b : ℤ) := a ^ 2 * b

theorem squareThenMul_example :
    ¬ Associative squareThenMul ∧ ¬ Commutative squareThenMul ∧
      (∀ l, (∀ a, squareThenMul l a = a) ↔ l = 1 ∨ l = -1) ∧
      (¬ ∃ r, ∀ a, squareThenMul a r = a) ∧ squareThenMul (-17) 1 = 289 := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro h
    exact (by decide : squareThenMul (squareThenMul 2 1) 1 ≠
      squareThenMul 2 (squareThenMul 1 1)) (h 2 1 1)
  · intro h
    exact (by decide : squareThenMul 2 1 ≠ squareThenMul 1 2) (h 2 1)
  · intro l
    constructor
    · intro h
      have hh := h 1
      simp only [squareThenMul, mul_one] at hh
      exact sq_eq_one_iff.mp hh
    · rintro (rfl | rfl) a <;> norm_num [squareThenMul]
  · rintro ⟨r, hr⟩
    have h₁ := hr 1
    have h₂ := hr (-1)
    norm_num [squareThenMul] at h₁ h₂
    omega

-- grp.foundations.eg-subtraction
theorem integer_subtraction_example :
    ¬ Associative (fun a b : ℤ => a - b) ∧ ¬ Commutative (fun a b : ℤ => a - b) ∧
    (∀ a : ℤ, a - 0 = a) ∧ ¬ ∃ l : ℤ, ∀ a : ℤ, l - a = a := by
  refine ⟨?_, ?_, sub_zero, ?_⟩
  · intro h; have hh := h 1 1 1; norm_num at hh
  · intro h; have hh := h 1 2; norm_num at hh
  · rintro ⟨l, hl⟩
    have h₀ := hl 0
    have h₁ := hl 1
    omega

-- grp.foundations.eg-subsets-of-a-monoid
open scoped Pointwise in
theorem subset_product_example {M : Type*} [Monoid M] (A B C : Set M) :
    (A * B) * C = A * (B * C) ∧ ({1} : Set M) * A = A ∧ A * {1} = A ∧
      (∅ : Set M) * A = ∅ ∧ A * ∅ = ∅ := by
  refine ⟨?_, ?_, ?_, Set.empty_mul, Set.mul_empty⟩
  · ext x
    constructor
    · rintro ⟨y, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact Set.mem_mul.mpr ⟨a, ha, b * c, Set.mul_mem_mul hb hc, (mul_assoc a b c).symm⟩
    · rintro ⟨a, ha, y, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      exact Set.mem_mul.mpr ⟨a * b, Set.mul_mem_mul ha hb, c, hc, mul_assoc a b c⟩
  · rw [Set.singleton_one, one_mul]
  · rw [Set.singleton_one, mul_one]

-- grp.foundations.eg-table-without-neutral-element
private def table (x y : Fin 3) : Fin 3 :=
  (![![0, 2, 1], ![2, 1, 0], ![1, 0, 2]] : Fin 3 → Fin 3 → Fin 3) x y

theorem neutral_free_table_example :
    (∀ x y, table x y = table y x) ∧ (∀ x, table x x = x) ∧
    (∀ x, Function.Bijective (table x)) ∧ (∀ y, Function.Bijective (fun x => table x y)) ∧
    (¬ ∃ l, ∀ x, table l x = x) ∧ (¬ ∃ r, ∀ x, table x r = x) ∧
    table (table 0 0) 1 ≠ table 0 (table 0 1) := by decide

-- grp.foundations.eg-closure-inside-the-reals
theorem rational_image_closed (x y : ℚ) :
    ((↑(x + y) : ℝ) = (x : ℝ) + (y : ℝ)) ∧
    ((↑(-x) : ℝ) = -(x : ℝ)) ∧ ((↑(x * y) : ℝ) = (x : ℝ) * (y : ℝ)) := by
  push_cast
  exact ⟨rfl, rfl, rfl⟩

theorem negative_rational_example {x y : ℚ} (hx : x < 0) (hy : y < 0) :
    x + y < 0 ∧ 0 < -x ∧ 0 < x * y :=
  ⟨add_neg hx hy, neg_pos.mpr hx, mul_pos_of_neg_of_neg hx hy⟩

theorem even_integer_example (x y : ℤ) :
    2*x + 2*y = 2*(x+y) ∧ -(2*x) = 2*(-x) ∧
      (2*x)*(2*y) = 2*(2*x*y) ∧ (¬ ∃ k : ℤ, 2*k = 1) := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  rintro ⟨k, hk⟩
  omega

-- grp.foundations.eg-scalar-multiplication
theorem real_scalar_multiplication_example
    (r s : ℝ) (v : Fin 2 → ℝ) :
    (r * s) • v = r • (s • v) ∧ (1 : ℝ) • v = v :=
  ⟨mul_smul r s v, one_smul ℝ v⟩

-- grp.foundations.false-commutative-implies-associative
private def mean (a b : ℚ) := (a + b) / 2

theorem commutative_mean_example :
    (∀ a b, mean a b = mean b a) ∧ mean (mean 0 0) 4 ≠ mean 0 (mean 0 4) :=
  ⟨fun a b => by rw [mean, mean, add_comm a b], by norm_num [mean]⟩

-- grp.foundations.false-left-neutral-element-is-unique
theorem projection_neutrals {X : Type*} (u v : X) (h : u ≠ v) :
    (∀ l a : X, (fun _ y : X => y) l a = a) ∧
    ¬ ∃ r : X, ∀ a : X, (fun _ y : X => y) a r = a := by
  refine ⟨fun _ _ => rfl, ?_⟩
  rintro ⟨r, hr⟩
  exact h ((hr u).symm.trans (hr v))

-- grp.foundations.false-closed-subset-keeps-the-neutral-element
theorem positive_integer_semigroup_example :
    (∀ a b : ℤ, 0 < a → 0 < b → 0 < a + b) ∧
    ¬ ∃ e : ℤ, 0 < e ∧ ∀ b : ℤ, 0 < b → e + b = b := by
  refine ⟨fun a b ha hb => add_pos ha hb, ?_⟩
  rintro ⟨e, he, h⟩
  have := h 1 (by decide)
  omega

-- grp.foundations.false-one-sided-inverse-is-two-sided
theorem successor_one_sided :
    Nat.pred ∘ Nat.succ = id ∧ ¬ ∃ u : ℕ → ℕ, Nat.succ ∘ u = id := by
  constructor
  · funext n
    exact Nat.pred_succ n
  · rintro ⟨u, h⟩
    have hz : (u 0).succ = 0 := congrFun h 0
    omega

-- grp.foundations.false-powers-of-a-product-split
theorem composition_power_example :
    let a : Fin 2 → Fin 2 := ![1, 0]
    let b : Fin 2 → Fin 2 := ![0, 0]
    (a ∘ b) ∘ (a ∘ b) ≠ (a ∘ a) ∘ (b ∘ b) := by decide

-- grp.foundations.false-inverses-agree-without-associativity
private def inverseTable (x y : Fin 3) : Fin 3 :=
  if x = 0 then y else if y = 0 then x else 0

theorem nonassociative_inverses_example :
    (∀ a, inverseTable 0 a = a ∧ inverseTable a 0 = a) ∧
    inverseTable 1 1 = 0 ∧ inverseTable 1 2 = 0 ∧ inverseTable 2 1 = 0 ∧
    inverseTable (inverseTable 1 1) 2 ≠ inverseTable 1 (inverseTable 1 2) := by decide

-- x.grp.foundations.binary-operations.06
theorem idempotent_with_left_inverse {M : Type*} [Monoid M] {u b : M}
    (hu : u * u = u) (hb : b * u = 1) : u = 1 := by
  calc
    u = 1 * u := (one_mul u).symm
    _ = (b * u) * u := by rw [hb]
    _ = b * (u * u) := mul_assoc _ _ _
    _ = b * u := by rw [hu]
    _ = 1 := hb

theorem idempotent_with_right_inverse {M : Type*} [Monoid M] {u b : M}
    (hu : u * u = u) (hb : u * b = 1) : u = 1 := by
  calc
    u = u * 1 := (mul_one u).symm
    _ = u * (u * b) := by rw [hb]
    _ = (u * u) * b := (mul_assoc _ _ _).symm
    _ = u * b := by rw [hu]
    _ = 1 := hb

-- x.grp.foundations.binary-operations.07
theorem inverse_of_power {M : Type*} [Monoid M] {a b : M}
    (hab : a*b = 1) (hba : b*a = 1) (n : ℕ) :
    a^n * b^n = 1 ∧ b^n * a^n = 1 := by
  have hc := hab.trans hba.symm
  constructor
  · rw [← power_product_induction hc, hab, one_pow]
  · rw [← power_product_induction hc.symm, hba, one_pow]

-- x.grp.foundations.binary-operations.08
theorem commute_powers_in_order {M : Type*} [Monoid M] {a b : M} (h : a*b = b*a) (n : ℕ) :
    b * a^n = a^n * b := by
  induction n with
  | zero => rw [pow_zero, mul_one, one_mul]
  | succ n ih =>
    calc
      b * a^(n+1) = (b * a^n) * a := by rw [pow_succ, mul_assoc]
      _ = a^n * (b*a) := by rw [ih, mul_assoc]
      _ = a^(n+1) * b := by rw [← h, ← mul_assoc, ← pow_succ]

-- x.grp.foundations.binary-operations.09
private def subtractionThree : Fin 3 → ℤ := fun _ => 1

open scoped Matrix in
theorem subtraction_bracketing_counterexample :
    (subtractionThree 0 - (subtractionThree 1 - subtractionThree 2)) ≠
      (subtractionThree 0 - subtractionThree 1) - subtractionThree 2 := by decide

-- x.grp.foundations.binary-operations.10
theorem square_split_does_not_force_commutation :
    let a : Fin 2 → Fin 2 := ![0, 0]
    let b : Fin 2 → Fin 2 := ![1, 0]
    (a ∘ b) ∘ (a ∘ b) = (a ∘ a) ∘ (b ∘ b) ∧ a ∘ b ≠ b ∘ a := by decide

-- x.grp.foundations.binary-operations.11
theorem self_map_left_inverse_iff {X : Type*} (f : X → X) :
    (∃ g : X → X, g ∘ f = id) ↔ Function.Injective f := by
  classical
  constructor
  · rintro ⟨g, hg⟩ a b h
    calc
      a = g (f a) := (congrFun hg a).symm
      _ = g (f b) := congrArg g h
      _ = b := congrFun hg b
  · intro hf
    by_cases h : Nonempty X
    · let defaultValue := Classical.choice h
      let g (y : X) := if hy : ∃ x, f x = y then Classical.choose hy else defaultValue
      refine ⟨g, funext fun x => ?_⟩
      change g (f x) = x
      unfold g
      have hy : ∃ y, f y = f x := ⟨x, rfl⟩
      rw [dite_eq_left hy]
      exact hf (Classical.choose_spec hy)
    · exact ⟨id, funext fun x => (h ⟨x⟩).elim⟩

theorem self_map_right_inverse_iff {X : Type*} (f : X → X) :
    (∃ g : X → X, f ∘ g = id) ↔ Function.Surjective f := by
  constructor
  · rintro ⟨g, hg⟩ x
    exact ⟨g x, congrFun hg x⟩
  · intro h
    exact ⟨fun x => Classical.choose (h x), funext fun x => Classical.choose_spec (h x)⟩

-- x.grp.foundations.binary-operations.12
open scoped Matrix in
theorem corner_matrix_example (x y : ℝ) :
    (!![x, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![y, 0; 0, 0] = !![x*y, 0; 0, 0] ∧
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ≠ 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have hh := congrFun (congrFun h 1) 1
    norm_num at hh

-- x.grp.foundations.binary-operations.13
theorem reverse_inverse_finite_monoid {M : Type*} [Monoid M] [Finite M] {a b : M}
    (hab : a * b = 1) : b * a = 1 := by
  have hinj : Function.Injective (fun c : M => b*c) := by
    intro x y heq
    calc
      x = (a*b)*x := by rw [hab, one_mul]
      _ = a*(b*x) := mul_assoc _ _ _
      _ = a*(b*y) := congrArg (a * ·) heq
      _ = (a*b)*y := (mul_assoc _ _ _).symm
      _ = y := by rw [hab, one_mul]
  obtain ⟨c, hc⟩ := Finite.surjective_of_injective hinj 1
  have h := leftInverse_eq_rightInverse hab hc
  exact h ▸ hc

-- x.grp.foundations.binary-operations.14
open scoped Pointwise in
theorem subset_inverse_example {M : Type*} [Monoid M] (A B : Set M)
    (hAB : A * B = {1}) (hBA : B * A = {1}) :
    ∃ a b : M, A = {a} ∧ B = {b} ∧ a*b = 1 ∧ b*a = 1 := by
  have hOne : (1 : M) ∈ A * B := by rw [hAB]; simp
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hOne
  have both : ∀ x ∈ A, ∀ y ∈ B, x*y = 1 ∧ y*x = 1 := by
    intro x hx y hy
    have h₁ := Set.mul_mem_mul hx hy
    have h₂ := Set.mul_mem_mul hy hx
    rw [hAB] at h₁
    rw [hBA] at h₂
    exact ⟨h₁, h₂⟩
  refine ⟨a, b, ?_, ?_, hab, (both a ha b hb).2⟩
  · apply Set.Subset.antisymm
    · intro x hx
      exact leftInverse_eq_rightInverse (both x hx b hb).1 (both a ha b hb).2
    · simpa using ha
  · apply Set.Subset.antisymm
    · intro y hy
      exact leftInverse_eq_rightInverse (both a ha y hy).2 hab
    · simpa using hb

end Arche.Lessons.Foundations.BinaryOperations
