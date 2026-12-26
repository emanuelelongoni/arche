import Mathlib.ModelTheory.Semantics
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Infinitely many, or one that is new

Certificate for `logic.compact.infinitely-many.proof`. The file also sets up the language with
`+, ·, <, 0, 1`, which the files `Blocks` and `WhichPrimes` use.
-/

namespace Arche.Lessons.Next.N8Compact.InfinitelyMany

open FirstOrder FirstOrder.Language

universe u

/-! ### The language and its structures -/

inductive Fn : ℕ → Type
  | zero : Fn 0
  | one : Fn 0
  | add : Fn 2
  | mul : Fn 2

inductive Rl : ℕ → Type
  | lt : Rl 2

/-- The language with `+, ·, <, 0, 1`. -/
def arith : FirstOrder.Language.{0, 0} := ⟨Fn, Rl⟩

/-- The natural numbers as a structure for this language. -/
instance natStr : arith.Structure ℕ where
  funMap {_} f := match f with
    | .zero => fun _ => 0
    | .one => fun _ => 1
    | .add => fun x => x 0 + x 1
    | .mul => fun x => x 0 * x 1
  RelMap {_} r := match r with
    | .lt => fun x => x 0 < x 1

section Operations

variable (M : Type u) [arith.Structure M]

/-- What the five signs mean in a structure `M`. -/
abbrev zeroOf : Zero M := ⟨Structure.funMap (L := arith) Fn.zero ![]⟩
abbrev oneOf : One M := ⟨Structure.funMap (L := arith) Fn.one ![]⟩
abbrev addOf : Add M := ⟨fun x y => Structure.funMap (L := arith) Fn.add ![x, y]⟩
abbrev mulOf : Mul M := ⟨fun x y => Structure.funMap (L := arith) Fn.mul ![x, y]⟩
abbrev ltOf : LT M := ⟨fun x y => Structure.RelMap (L := arith) Rl.lt ![x, y]⟩

end Operations

attribute [local instance low] zeroOf oneOf addOf mulOf ltOf

/-! ### Terms and formulas -/

section Terms

variable {α : Type}

def tZero : arith.Term α := Constants.term (L := arith) Fn.zero
def tOne : arith.Term α := Constants.term (L := arith) Fn.one
def tAdd (s t : arith.Term α) : arith.Term α := Functions.apply₂ (L := arith) Fn.add s t
def tMul (s t : arith.Term α) : arith.Term α := Functions.apply₂ (L := arith) Fn.mul s t
def fLt {n : ℕ} (s t : arith.Term (α ⊕ Fin n)) : arith.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := arith) Rl.lt s t

/-- The term `1 + ⋯ + 1` with `n` summands, written `(0 + 1) + ⋯ + 1`. -/
def num : ℕ → arith.Term α
  | 0 => tZero
  | n + 1 => tAdd (num n) tOne

/-- A free variable, for formulas with further quantified variables. -/
abbrev fv {k n : ℕ} (i : Fin k) : arith.Term (Fin k ⊕ Fin n) := Term.var (Sum.inl i)

variable {M : Type u} [arith.Structure M]

/-- The value of `1 + ⋯ + 1` with `n` summands in `M`. In this way `ℕ` is regarded as a part of `M`. -/
def val (M : Type u) [arith.Structure M] : ℕ → M
  | 0 => 0
  | n + 1 => val M n + 1

/-- An element of `M` is new if it is not a natural number. -/
def New (c : M) : Prop := c ∉ Set.range (val M)

@[simp] theorem realize_zero (v : α → M) : (tZero : arith.Term α).realize v = 0 := by
  change Structure.funMap (L := arith) (n := 0) Fn.zero _ = Structure.funMap (L := arith) (n := 0) Fn.zero _
  exact congrArg _ (Subsingleton.elim _ _)

@[simp] theorem realize_one (v : α → M) : (tOne : arith.Term α).realize v = 1 := by
  change Structure.funMap (L := arith) (n := 0) Fn.one _ = Structure.funMap (L := arith) (n := 0) Fn.one _
  exact congrArg _ (Subsingleton.elim _ _)

@[simp] theorem realize_add (v : α → M) (s t : arith.Term α) :
    (tAdd s t).realize v = s.realize v + t.realize v :=
  Term.realize_functions_apply₂

@[simp] theorem realize_mul (v : α → M) (s t : arith.Term α) :
    (tMul s t).realize v = s.realize v * t.realize v :=
  Term.realize_functions_apply₂

@[simp] theorem realize_lt {n : ℕ} (v : α → M) (x : Fin n → M) (s t : arith.Term (α ⊕ Fin n)) :
    (fLt s t).Realize v x ↔ s.realize (Sum.elim v x) < t.realize (Sum.elim v x) :=
  BoundedFormula.realize_rel₂

@[simp] theorem realize_num (v : α → M) (n : ℕ) : (num n : arith.Term α).realize v = val M n := by
  induction n with
  | zero => exact realize_zero v
  | succ n ih => rw [num, realize_add, ih, realize_one]; rfl

/-! In `ℕ` the signs have their usual meaning. -/

@[simp] theorem nat_zero : @OfNat.ofNat ℕ 0 (@Zero.toOfNat0 ℕ (zeroOf ℕ)) = (0 : ℕ) := rfl
@[simp] theorem nat_one : @OfNat.ofNat ℕ 1 (@One.toOfNat1 ℕ (oneOf ℕ)) = (1 : ℕ) := rfl
@[simp] theorem nat_add (x y : ℕ) : @HAdd.hAdd ℕ ℕ ℕ (@instHAdd ℕ (addOf ℕ)) x y = x + y := rfl
@[simp] theorem nat_mul (x y : ℕ) : @HMul.hMul ℕ ℕ ℕ (@instHMul ℕ (mulOf ℕ)) x y = x * y := rfl
@[simp] theorem nat_lt (x y : ℕ) : @LT.lt ℕ (ltOf ℕ) x y ↔ x < y := Iff.rfl

@[simp] theorem val_nat (n : ℕ) : val ℕ n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

end Terms

/-! ### Carrying a sentence from `ℕ` to `M` -/

variable {M : Type u} [arith.Structure M]

/-- If a formula is true in `ℕ` for all values of its variables, then this is said by a sentence. So it
is true in `M` for all values. -/
theorem carry (h : M ≅[arith] ℕ) {k : ℕ} (φ : arith.Formula (Fin k))
    (hφ : ∀ x : Fin k → ℕ, φ.Realize x) (x : Fin k → M) : φ.Realize x := by
  let σ : arith.Sentence := (BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) φ).alls
  have h1 : ℕ ⊨ σ := by
    refine BoundedFormula.realize_alls.2 fun y => ?_
    exact (Formula.realize_relabel_sumInr φ).2 (hφ y)
  have h2 : M ⊨ σ := (elementarilyEquivalent_iff.1 h σ).2 h1
  exact (Formula.realize_relabel_sumInr φ).1 (BoundedFormula.realize_alls.1 h2 x)

/-- `<` is a total order in `ℕ`, so it is one in `M`. -/
theorem lt_irrefl' (h : M ≅[arith] ℕ) (x : M) : ¬ x < x := by
  simpa [Formula.Realize] using
    carry h (k := 1) (fLt (fv 0) (fv 0)).not (by simp [Formula.Realize]) ![x]

theorem lt_trans' (h : M ≅[arith] ℕ) {x y z : M} (h1 : x < y) (h2 : y < z) : x < z := by
  have := carry h (k := 3) ((fLt (fv 0) (fv 1)).imp ((fLt (fv 1) (fv 2)).imp (fLt (fv 0) (fv 2))))
    (by simp only [Formula.Realize, BoundedFormula.realize_imp, realize_lt, nat_lt]
        exact fun x => lt_trans) ![x, y, z]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_lt] at this
  exact this h1 h2

theorem lt_total' (h : M ≅[arith] ℕ) (x y : M) : x < y ∨ x = y ∨ y < x := by
  have := carry h (k := 2) (fLt (fv 0) (fv 1) ⊔ (Term.bdEqual (fv 0) (fv 1) ⊔ fLt (fv 1) (fv 0)))
    (by simp only [Formula.Realize, BoundedFormula.realize_sup, realize_lt, nat_lt,
          BoundedFormula.realize_bdEqual]
        exact fun x => lt_trichotomy _ _) ![x, y]
  simp only [Formula.Realize, BoundedFormula.realize_sup, realize_lt,
    BoundedFormula.realize_bdEqual] at this
  exact this

/-- `ℕ`, as a part of `M`, has the same operations and the same order. -/
theorem part (h : M ≅[arith] ℕ) : val M 0 = 0 ∧ val M 1 = 1 ∧
    (∀ m n, val M (m + n) = val M m + val M n) ∧ (∀ m n, val M (m * n) = val M m * val M n) ∧
    (∀ m n, val M m < val M n ↔ m < n) ∧ Function.Injective (val M) := by
  have e (s t : arith.Term (Fin 0 ⊕ Fin 0)) (hst : ∀ v, s.realize (M := ℕ) v = t.realize v) :
      s.realize (Sum.elim ![] default : _ → M) = t.realize (Sum.elim ![] default) := by
    simpa [Formula.Realize] using carry h (k := 0) (Term.bdEqual s t)
      (by simp [Formula.Realize, hst]) ![]
  have hlt (m n : ℕ) : val M m < val M n ↔ m < n := by
    by_cases hmn : m < n
    · have := carry h (k := 0) (fLt (num m) (num n)) (by simpa [Formula.Realize] using hmn) ![]
      simp only [Formula.Realize, realize_lt, realize_num] at this
      exact iff_of_true this hmn
    · have := carry h (k := 0) (fLt (num m) (num n)).not (by simpa [Formula.Realize] using hmn) ![]
      simp only [Formula.Realize, BoundedFormula.realize_not, realize_lt, realize_num] at this
      exact iff_of_false this hmn
  refine ⟨rfl, ?_, fun m n => ?_, fun m n => ?_, hlt, fun m n hmn => ?_⟩
  · simpa using e (num 1) tOne (by simp)
  · simpa using e (num (m + n)) (tAdd (num m) (num n)) (by simp)
  · simpa using e (num (m * n)) (tMul (num m) (num n)) (by simp)
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with k | k
    · exact lt_irrefl' h _ (hmn ▸ (hlt m n).2 k)
    · exact lt_irrefl' h _ (hmn ▸ (hlt n m).2 k)

/-- The formula "`x = 0` or `x = 1` or … or `x = k`". -/
def oneOfThem : ℕ → arith.Formula (Fin 1)
  | 0 => Term.bdEqual (fv 0) (num 0)
  | k + 1 => oneOfThem k ⊔ Term.bdEqual (fv 0) (num (k + 1))

theorem realize_oneOfThem (k : ℕ) (x : Fin 1 → M) :
    (oneOfThem k).Realize x ↔ ∃ i ≤ k, x 0 = val M i := by
  induction k with
  | zero => simp [oneOfThem, Formula.Realize]
  | succ k ih =>
    have : (oneOfThem (k + 1)).Realize x ↔ (oneOfThem k).Realize x ∨ x 0 = val M (k + 1) := by
      simp [oneOfThem, Formula.Realize]
    rw [this, ih]
    constructor
    · rintro (⟨i, hi, e⟩ | e)
      · exact ⟨i, by omega, e⟩
      · exact ⟨k + 1, le_rfl, e⟩
    · rintro ⟨i, hi, e⟩
      rcases Nat.lt_or_ge k i with hk | hk
      · exact .inr (by rwa [show k + 1 = i by omega])
      · exact .inl ⟨i, hk, e⟩

/-- **Step 1.** Part (a): a new element is larger than every natural number `k`. -/
theorem new_large (h : M ≅[arith] ℕ) {c : M} (hc : New c) (k : ℕ) : val M k < c := by
  -- "if `x ≤ k`, then `x = 0` or … or `x = k`" is true in `ℕ`, so in `M`
  have := carry h (k := 1)
    ((fLt (fv 0) (num k) ⊔ Term.bdEqual (fv 0) (num k)).imp (oneOfThem k)) (fun x => by
      have hx : x 0 < k ∨ x 0 = k → (oneOfThem k).Realize x := fun hx =>
        (realize_oneOfThem k x).2 ⟨x 0, by omega, (val_nat _).symm⟩
      simpa [Formula.Realize] using hx) ![c]
  have hx : c < val M k ∨ c = val M k → (oneOfThem k).Realize ![c] := by
    simpa [Formula.Realize] using this
  have hno : ¬ (oneOfThem k).Realize ![c] := fun hk =>
    let ⟨i, _, e⟩ := (realize_oneOfThem k ![c]).1 hk
    hc ⟨i, e.symm⟩
  rcases lt_total' h (val M k) c with h1 | h1 | h1
  · exact h1
  · exact absurd (hx (.inr h1.symm)) hno
  · exact absurd (hx (.inl h1)) hno

/-- An element that is larger than a new one is new. -/
theorem new_of_lt (h : M ≅[arith] ℕ) {c d : M} (hc : New c) (hcd : c < d) : New d := by
  rintro ⟨n, rfl⟩
  exact lt_irrefl' h _ (lt_trans' h (new_large h hc n) hcd)

/-- The formula `∃ x (y < x ∧ φ(x))`, with the free variable `y`. -/
def above (φ : arith.Formula (Fin 1)) : arith.Formula (Fin 1) :=
  BoundedFormula.ex (n := 0) (fLt (fv 0) (Term.var (Sum.inr 0)) ⊓
    (BoundedFormula.relabel (fun _ => Sum.inr 0 : Fin 1 → Fin 1 ⊕ Fin 1) φ :
      arith.BoundedFormula (Fin 1) 1))

theorem realize_above (φ : arith.Formula (Fin 1)) (y : M) :
    (above φ).Realize ![y] ↔ ∃ x, y < x ∧ φ.Realize ![x] := by
  simp only [above, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_lt]
  refine exists_congr fun x => and_congr Iff.rfl ?_
  refine BoundedFormula.realize_relabel.trans (iff_of_eq ?_)
  congr 1
  · funext i; fin_cases i; rfl
  · exact Subsingleton.elim _ _

/-- **Step 2.** If `φ(n)` is true for infinitely many `n`, then `φ(c)` is true for some new `c`. -/
theorem new_of_infinite (h : M ≅[arith] ℕ) (hnew : ∃ c : M, New c) (φ : arith.Formula (Fin 1))
    (hφ : {n : ℕ | φ.Realize ![n]}.Infinite) : ∃ c : M, New c ∧ φ.Realize ![c] := by
  obtain ⟨y, hy⟩ := hnew
  have hM : (above φ).Realize ![y] := carry h (above φ) (fun x => by
    rw [show x = ![x 0] from funext fun i => by fin_cases i; rfl, realize_above]
    obtain ⟨n, hn, hlt⟩ := hφ.exists_gt (x 0)
    exact ⟨n, hlt, hn⟩) ![y]
  -- the element that one gets is larger than the new element `y`
  obtain ⟨x, hx, hφx⟩ := (realize_above φ y).1 hM
  exact ⟨x, new_of_lt h hy hx, hφx⟩

/-- **Step 3.** If `φ(n)` is true for only finitely many `n`, then `φ(c)` is true for no new `c`. -/
theorem not_new_of_finite (h : M ≅[arith] ℕ) (φ : arith.Formula (Fin 1))
    (hφ : {n : ℕ | φ.Realize ![n]}.Finite) (c : M) (hc : New c) : ¬ φ.Realize ![c] := by
  -- `k` is larger than all of them
  obtain ⟨b, hb⟩ := hφ.bddAbove
  let k := b + 1
  have := carry h (φ.imp (fLt (fv 0) (num k))) (fun x => by
    have hx : φ.Realize x → x 0 < k := fun hx => by
      rw [show x = ![x 0] from funext fun i => by fin_cases i; rfl] at hx
      exact Nat.lt_succ_of_le (hb hx)
    simpa [Formula.Realize] using hx) ![c]
  have hx : φ.Realize ![c] → c < val M k := by simpa [Formula.Realize] using this
  exact fun hφc => lt_irrefl' h _ (lt_trans' h (hx hφc) (new_large h hc k))

/-- The equivalence of part (b), from Steps 2 and 3. -/
theorem infinite_iff (h : M ≅[arith] ℕ) (hnew : ∃ c : M, New c) (φ : arith.Formula (Fin 1)) :
    {n : ℕ | φ.Realize ![n]}.Infinite ↔ ∃ c : M, New c ∧ φ.Realize ![c] :=
  ⟨new_of_infinite h hnew φ, fun ⟨c, hc, hφc⟩ hfin => not_new_of_finite h φ hfin c hc hφc⟩

/-! ### The example on twin primes -/

/-- `x` has no divisors except `1` and itself. -/
def NoDivisors (x : M) : Prop := ∀ y z : M, y * z = x → y = 1 ∨ y = x

/-- The formula "`t` has no divisors except `1` and itself". -/
def fNoDiv (t : arith.Term (Fin 1 ⊕ Fin 2)) : arith.Formula (Fin 1) :=
  BoundedFormula.all (BoundedFormula.all
    ((Term.bdEqual (tMul (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) t).imp
      (Term.bdEqual (Term.var (Sum.inr 0)) tOne ⊔ Term.bdEqual (Term.var (Sum.inr 0)) t)))

def fTwin : arith.Formula (Fin 1) := fNoDiv (fv 0) ⊓ fNoDiv (tAdd (fv 0) (tAdd tOne tOne))

theorem realize_twin {N : Type u} [arith.Structure N] (x : N) :
    fTwin.Realize ![x] ↔ NoDivisors x ∧ NoDivisors (x + (1 + 1)) := by
  simp [fTwin, fNoDiv, Formula.Realize, NoDivisors, Fin.snoc]

theorem noDivisors_nat {n : ℕ} (hn : 2 ≤ n) : NoDivisors n ↔ n.Prime := by
  rw [Nat.prime_def]
  exact ⟨fun h => ⟨hn, fun m ⟨z, hz⟩ => h m z hz.symm⟩, fun h y z hyz => h.2 y ⟨z, hyz.symm⟩⟩

/-- There are infinitely many twin primes if and only if there is a new `c` such that `c` and `c + 2`
have no divisors in `M` except `1` and themselves. -/
theorem twin (h : M ≅[arith] ℕ) (hnew : ∃ c : M, New c) :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite ↔
      ∃ c : M, New c ∧ NoDivisors c ∧ NoDivisors (c + (1 + 1)) := by
  have h1 := infinite_iff h hnew fTwin
  simp only [realize_twin] at h1
  rw [← h1]
  -- the two sets differ at most in the numbers `0` and `1`
  have key (n : ℕ) (hn : 2 ≤ n) : (NoDivisors n ∧ NoDivisors (n + (1 + 1))) ↔
      (n.Prime ∧ (n + 2).Prime) :=
    and_congr (noDivisors_nat hn) (noDivisors_nat (n := n + 2) (by omega))
  constructor
  · intro hi
    refine hi.mono ?_
    rintro p ⟨hp, hp2⟩
    exact (key p hp.two_le).2 ⟨hp, hp2⟩
  · intro hi
    refine (hi.sdiff (Set.finite_lt_nat 2)).mono ?_
    rintro p ⟨hp, hp2⟩
    exact (key p (not_lt.1 hp2)).1 hp

/-- Certifies `logic.compact.infinitely-many.proof`. `M` is a structure for `+, ·, <, 0, 1` in which the
same sentences are true as in `ℕ`, with new elements. First `ℕ` is a part of `M`; then (a), (b) and the
example of the statement. -/
theorem infinitely_many (M : Type u) [arith.Structure M] (h : M ≅[arith] ℕ) (hnew : ∃ c : M, New c) :
    (Function.Injective (val M) ∧ val M 0 = 0 ∧ val M 1 = 1 ∧
      (∀ m n, val M (m + n) = val M m + val M n) ∧ (∀ m n, val M (m * n) = val M m * val M n) ∧
      ∀ m n, val M m < val M n ↔ m < n) ∧
    (∀ c : M, New c → ∀ n, val M n < c) ∧
    (∀ φ : arith.Formula (Fin 1),
      {n : ℕ | φ.Realize ![n]}.Infinite ↔ ∃ c : M, New c ∧ φ.Realize ![c]) ∧
    ({p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite ↔
      ∃ c : M, New c ∧ NoDivisors c ∧ NoDivisors (c + (1 + 1))) :=
  let ⟨p0, p1, pa, pm, pl, pi⟩ := part h
  ⟨⟨pi, p0, p1, pa, pm, pl⟩, fun _ hc => new_large h hc, infinite_iff h hnew, twin h hnew⟩

end Arche.Lessons.Next.N8Compact.InfinitelyMany
