import Arche.Lessons.Nonstandard.Shared
import Arche.Lessons.TruthInStructures.Los

open Filter FirstOrder FirstOrder.Language
open Arche.Lessons.Nonstandard.Shared
namespace Arche.Lessons.Nonstandard.Hyperreals
noncomputable section

/-! ### Step 1: transfer -/

/-- The language with a symbol for each function `ℝᵏ → ℝ` (for `k = 0` a constant for each real
number) and a relation symbol for each set `A ⊆ ℝᵏ`. A function that is defined on a part of `ℝᵏ`
enters by the relation symbol of its graph. -/
abbrev lang : FirstOrder.Language.{0, 0} := ⟨fun k => (Fin k → ℝ) → ℝ, fun k => Set (Fin k → ℝ)⟩

instance : lang.Structure ℝ where
  funMap f x := f x
  RelMap {k} (A : Set (Fin k → ℝ)) x := x ∈ A

variable {U : Ultrafilter ℕ}

/-- `*ℝ` with the extensions of the functions and of the sets. -/
instance : lang.Structure (Hyper U) where
  funMap f x := fnT f x
  RelMap {k} (A : Set (Fin k → ℝ)) x := x ∈ starT A

/-- The class of a sequence in the ultraproduct of Łoś's theorem. -/
def toProduct (U : Ultrafilter ℕ) : Hyper U ≃ (U : Filter ℕ).Product (fun _ => ℝ) := Equiv.refl _

/-- `*ℝ` with the extensions is the ultraproduct of equal structures `ℝ`. -/
def ultraproduct (U : Ultrafilter ℕ) :
    lang.Equiv (Hyper U) ((U : Filter ℕ).Product (fun _ => ℝ)) where
  toEquiv := toProduct U
  map_fun' {k} f x := by
    obtain ⟨a, rfl⟩ := exists_tuple x
    change toProduct U (fnT f (tuple a)) = _
    rw [fnT_tuple]
    exact (Ultraproduct.funMap_cast (u := U) (M := fun _ => ℝ) (L := lang) f a).symm
  map_rel' {k} A x := by
    obtain ⟨a, rfl⟩ := exists_tuple x
    exact Iff.trans (relMap_quotient_mk' (L := lang) (s := (U : Filter ℕ).productSetoid (fun _ => ℝ))
      (r := A) (x := a)) (mem_starT (U := U) (A := A) (a := a)).symm

/-- Łoś's theorem for `*ℝ`: a formula holds for `[a], [b], …` if and only if it holds for
`aₙ, bₙ, …` for almost all `n`. -/
theorem los {β : Type*} (φ : lang.Formula β) (a : β → ℕ → ℝ) :
    φ.Realize (fun i => (mk (a i) : Hyper U)) ↔
      ∀ᶠ n in (U : Filter ℕ), φ.Realize fun i => a i n :=
  (StrongHomClass.realize_formula (ultraproduct U) φ).symm.trans
    (TruthInStructures.Los.los (u := U) (M := fun _ => ℝ) φ a)

/-- Transfer for a formula with real numbers in the place of its free variables: the set of the
indices is `ℕ` or `∅`. -/
theorem transfer {β : Type*} (φ : lang.Formula β) (r : β → ℝ) :
    φ.Realize (fun i => (r i : Hyper U)) ↔ φ.Realize r :=
  (los φ fun i _ => r i).trans eventually_const

/-- Transfer for sentences. -/
theorem transfer_sentence (φ : lang.Sentence) : Hyper U ⊨ φ ↔ ℝ ⊨ φ := by
  have h := transfer (U := U) φ (default : Empty → ℝ)
  simp only [Sentence.Realize]
  convert h

/-- Transfer for a statement on all numbers. -/
theorem transfer_all {k : ℕ} (φ : lang.Formula (Fin k)) (h : ∀ v : Fin k → ℝ, φ.Realize v)
    (v : Fin k → Hyper U) : φ.Realize v := by
  obtain ⟨a, rfl⟩ := exists_tuple v
  exact (los φ a).mpr (Eventually.of_forall fun n => h fun i => a i n)

/-- The graph of a function that is defined on `A ⊆ ℝᵏ`. -/
def graph {k : ℕ} (A : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → ℝ) : Set (Fin (k + 1) → ℝ) :=
  {z | Fin.init z ∈ A ∧ z (Fin.last k) = f (Fin.init z)}

/-- The extension of the graph of a function on `A` is the graph of its extension on `*A`. -/
theorem star_graph {k : ℕ} (A : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → ℝ)
    (z : Fin (k + 1) → Hyper U) :
    z ∈ starT (graph A f) ↔ Fin.init z ∈ starT A ∧ z (Fin.last k) = fnT f (Fin.init z) := by
  obtain ⟨a, rfl⟩ := exists_tuple z
  have e : (Fin.init (tuple a) : Fin k → Hyper U) = tuple (Fin.init a) := rfl
  rw [e, mem_starT, mem_starT, fnT_tuple]
  exact eventually_and.trans (and_congr Iff.rfl mk_eq.symm)

/-! The ordered field `*ℝ`: each law is a formula, and it is transferred. -/

/-- The laws of an ordered field. -/
structure OrderedField (K : Type) [Add K] [Mul K] [Neg K] [Inv K] [Zero K] [One K] [LE K] :
    Prop where
  add_assoc : ∀ x y z : K, x + y + z = x + (y + z)
  add_comm : ∀ x y : K, x + y = y + x
  add_zero : ∀ x : K, x + 0 = x
  add_neg : ∀ x : K, x + -x = 0
  mul_assoc : ∀ x y z : K, x * y * z = x * (y * z)
  mul_comm : ∀ x y : K, x * y = y * x
  mul_one : ∀ x : K, x * 1 = x
  mul_inv : ∀ x : K, x ≠ 0 → x * x⁻¹ = 1
  mul_add : ∀ x y z : K, x * (y + z) = x * y + x * z
  zero_ne_one : (0 : K) ≠ 1
  le_antisymm : ∀ x y : K, x ≤ y → y ≤ x → x = y
  le_trans : ∀ x y z : K, x ≤ y → y ≤ z → x ≤ z
  le_total : ∀ x y : K, x ≤ y ∨ y ≤ x
  add_le : ∀ x y z : K, x ≤ y → x + z ≤ y + z
  mul_nonneg : ∀ x y : K, 0 ≤ x → 0 ≤ y → 0 ≤ x * y

/-- The operations and the order of `*ℝ` are the extensions of those of `ℝ`. -/
theorem operations (x y : Hyper U) :
    fnT (fun v : Fin 2 → ℝ => v 0 + v 1) ![x, y] = x + y ∧
    fnT (fun v : Fin 2 → ℝ => v 0 * v 1) ![x, y] = x * y ∧
    fnT (fun v : Fin 1 → ℝ => -v 0) ![x] = -x ∧
    fnT (fun v : Fin 1 → ℝ => (v 0)⁻¹) ![x] = x⁻¹ ∧
    (![x, y] ∈ starT {v : Fin 2 → ℝ | v 0 ≤ v 1} ↔ x ≤ y) := by
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  have e2 : (![mk a, mk b] : Fin 2 → Hyper U) = tuple ![a, b] := by
    funext i; fin_cases i <;> rfl
  have e1 : (![mk a] : Fin 1 → Hyper U) = tuple ![a] := by
    funext i; fin_cases i; rfl
  rw [e2, e1, fnT_tuple, fnT_tuple, fnT_tuple, fnT_tuple, mem_starT]
  exact ⟨rfl, rfl, rfl, rfl, mk_le.symm⟩

section Terms
variable {β : Type}
def add (s t : lang.Term β) : lang.Term β := .func (l := 2) (fun v => v 0 + v 1) ![s, t]
def mul (s t : lang.Term β) : lang.Term β := .func (l := 2) (fun v => v 0 * v 1) ![s, t]
def neg (s : lang.Term β) : lang.Term β := .func (l := 1) (fun v => -v 0) ![s]
def inv (s : lang.Term β) : lang.Term β := .func (l := 1) (fun v => (v 0)⁻¹) ![s]
def num (r : ℝ) : lang.Term β := .func (l := 0) (fun _ => r) Fin.elim0
def le (s t : lang.Term β) : lang.Formula β :=
  Relations.formula (L := lang) (n := 2) {v | v 0 ≤ v 1} ![s, t]

variable (s t : lang.Term β)

/-- The operations and the order on terms, in `ℝ`. -/
lemma real_ops (v : β → ℝ) :
    (add s t).realize v = s.realize v + t.realize v ∧
    (mul s t).realize v = s.realize v * t.realize v ∧
    ((le s t).Realize v ↔ s.realize v ≤ t.realize v) :=
  ⟨rfl, rfl, Formula.realize_rel⟩
lemma real_neg (v : β → ℝ) : (neg s).realize v = -s.realize v := rfl
lemma real_inv (v : β → ℝ) : (inv s).realize v = (s.realize v)⁻¹ := rfl
lemma real_num (v : β → ℝ) (r : ℝ) : (num r : lang.Term β).realize v = r := rfl

/-- The operations and the order on terms, in `*ℝ`. -/
lemma hyper_ops (v : β → Hyper U) :
    (add s t).realize v = s.realize v + t.realize v ∧
    (mul s t).realize v = s.realize v * t.realize v ∧
    ((le s t).Realize v ↔ s.realize v ≤ t.realize v) := by
  obtain ⟨h1, h2, -, -, h5⟩ := operations (s.realize v) (t.realize v)
  have e2 : (fun i => (![s, t] i).realize v) = ![s.realize v, t.realize v] := by
    funext i; fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1, ← e2]; rfl
  · rw [← h2, ← e2]; rfl
  · rw [← h5, ← e2]; exact Formula.realize_rel
lemma hyper_neg (v : β → Hyper U) : (neg s).realize v = -s.realize v := by
  rw [← (operations (s.realize v) 0).2.2.1, show ![s.realize v] = fun i => (![s] i).realize v by
    funext i; fin_cases i; rfl]
  rfl
lemma hyper_inv (v : β → Hyper U) : (inv s).realize v = (s.realize v)⁻¹ := by
  rw [← (operations (s.realize v) 0).2.2.2.1, show ![s.realize v] = fun i => (![s] i).realize v by
    funext i; fin_cases i; rfl]
  rfl
lemma hyper_num (v : β → Hyper U) (r : ℝ) : (num r : lang.Term β).realize v = r := rfl
end Terms

/-- Write out what a formula says, without using any law of `ℝ` or `*ℝ`. -/
local macro "evaluate" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [real_ops, real_neg, real_inv, real_num, hyper_ops, hyper_neg, hyper_inv,
    hyper_num, Formula.realize_equal, Formula.realize_imp, Formula.realize_not,
    Formula.realize_sup, Term.realize_var, Matrix.cons_val] $[$l]?)

set_option linter.unusedSimpArgs false in
/-- `*ℝ` is an ordered field, by transfer of the laws. -/
theorem orderedField (U : Ultrafilter ℕ) : OrderedField (Hyper U) := by
  let x : lang.Term (Fin 3) := .var 0
  let y : lang.Term (Fin 3) := .var 1
  let z : lang.Term (Fin 3) := .var 2
  have T : ∀ (φ : lang.Formula (Fin 3)) (a b c : Hyper U),
      (∀ v : Fin 3 → ℝ, φ.Realize v) → φ.Realize ![a, b, c] :=
    fun φ a b c h => transfer_all φ h _
  constructor
  · intro a b c
    have h := T ((add (add x y) z).equal (add x (add y z))) a b c fun v => by
      evaluate
      ring
    evaluate at h
    exact h
  · intro a b
    have h := T ((add x y).equal (add y x)) a b 0 fun v => by
      evaluate
      ring
    evaluate at h
    exact h
  · intro a
    have h := T ((add x (num 0)).equal x) a 0 0 fun v => by
      evaluate
      ring
    evaluate at h
    exact h
  · intro a
    have h := T ((add x (neg x)).equal (num 0)) a 0 0 fun v => by
      evaluate
      ring
    evaluate at h
    exact h
  · intro a b c
    have h := T ((mul (mul x y) z).equal (mul x (mul y z))) a b c fun v => by
      evaluate
      ring
    evaluate at h
    exact h
  · intro a b
    have h := T ((mul x y).equal (mul y x)) a b 0 fun v => by
      evaluate
      ring
    evaluate at h
    exact h
  · intro a
    have h := T ((mul x (num 1)).equal x) a 0 0 fun v => by
      evaluate
      ring
    evaluate at h
    exact h
  · intro a
    have h := T ((∼(x.equal (num 0))).imp ((mul x (inv x)).equal (num 1))) a 0 0 fun v => by
      evaluate
      exact fun h => mul_inv_cancel₀ h
    evaluate at h
    exact h
  · intro a b c
    have h := T ((mul x (add y z)).equal (add (mul x y) (mul x z))) a b c fun v => by
      evaluate
      ring
    evaluate at h
    exact h
  · have h := T (∼((num 0).equal (num 1))) 0 0 0 fun v => by
      evaluate
      exact zero_ne_one
    evaluate at h
    exact h
  · intro a b
    have h := T ((le x y).imp ((le y x).imp (x.equal y))) a b 0 fun v => by
      evaluate
      exact fun h g => le_antisymm h g
    evaluate at h
    exact h
  · intro a b c
    have h := T ((le x y).imp ((le y z).imp (le x z))) a b c fun v => by
      evaluate
      exact fun h g => h.trans g
    evaluate at h
    exact h
  · intro a b
    have h := T ((le x y) ⊔ (le y x)) a b 0 fun v => by
      evaluate
      exact le_total _ _
    evaluate at h
    exact h
  · intro a b c
    have h := T ((le x y).imp (le (add x z) (add y z))) a b c fun v => by
      evaluate
      exact fun h => add_le_add_left h _
    evaluate at h
    exact h
  · intro a b
    have h := T ((le (num 0) x).imp ((le (num 0) y).imp (le (num 0) (mul x y)))) a b 0 fun v => by
      evaluate
      exact fun h g => mul_nonneg h g
    evaluate at h
    exact h

/-! ### The theorem -/

/-- `ω = [1, 2, 3, …]`. -/
def omega (U : Ultrafilter ℕ) : Hyper U := mk fun n => (n : ℝ) + 1

/-- Step 2: for real `r` the set `{n : n > r}` has a finite complement. -/
theorem omega_large (hU : Free U) (r : ℝ) : (r : Hyper U) < omega U := by
  refine mk_lt.mpr ((hU.eventually_ge ⌈r⌉₊).mono fun n hn => ?_)
  exact (Nat.ceil_le.mp hn).trans_lt (lt_add_one _)

/-- The finite numbers form a ring. -/
def finiteNumbers (U : Ultrafilter ℕ) : Subring (Hyper U) where
  carrier := {x | IsFin x}
  mul_mem' := IsFin.mul
  one_mem' := isFin_real 1
  add_mem' := IsFin.add
  zero_mem' := isFin_real 0
  neg_mem' := IsFin.neg

/-- The standard part as a homomorphism of rings. -/
def standardPart (U : Ultrafilter ℕ) : finiteNumbers U →+* ℝ where
  toFun x := st (x : Hyper U)
  map_one' := st_real 1
  map_mul' x y := st_mul x.2 y.2
  map_zero' := st_real 0
  map_add' x y := st_add x.2 y.2

/-- `logic.nonstandard.hyperreals.proof`. The extended real numbers for any ultrafilter `U` on `ℕ`
that contains no finite set: transfer (functions on a part `A` of `ℝᵏ` enter by their graphs, whose
extensions are the graphs of the extensions on `*A`), the laws of an ordered field for operations
that are the extensions of those of `ℝ` by `operations`, the infinite number `ω`, and the standard part. -/
theorem hyperreals (hU : Free U) :
    -- (a)
    ((∀ φ : lang.Sentence, Hyper U ⊨ φ ↔ ℝ ⊨ φ) ∧
      (∀ (k : ℕ) (φ : lang.Formula (Fin k)) (r : Fin k → ℝ),
        φ.Realize (fun i => (r i : Hyper U)) ↔ φ.Realize r) ∧
      (∀ (k : ℕ) (A : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → ℝ) (z : Fin (k + 1) → Hyper U),
        z ∈ starT (graph A f) ↔ Fin.init z ∈ starT A ∧ z (Fin.last k) = fnT f (Fin.init z)) ∧
      OrderedField (Hyper U)) ∧
    -- (b)
    ((∀ r : ℝ, (r : Hyper U) < omega U) ∧ 0 < 1 / omega U ∧
      ∀ r : ℝ, 0 < r → 1 / omega U < r) ∧
    -- (c)
    ((∀ x : Hyper U, IsFin x → ∃! s : ℝ, Near x s) ∧
      (∀ x, x ∈ finiteNumbers U ↔ IsFin x) ∧
      (∀ x : finiteNumbers U, Near (x : Hyper U) (standardPart U x)) ∧
      Monotone (standardPart U) ∧
      ∀ x : finiteNumbers U, x ∈ RingHom.ker (standardPart U) ↔ Infinitesimal (x : Hyper U)) := by
  have pos : 0 < omega U := omega_large hU 0
  refine ⟨⟨transfer_sentence, fun _ => transfer, fun _ => star_graph, orderedField U⟩,
    ⟨omega_large hU, one_div_pos.mpr pos, fun r hr => ?_⟩,
    fun x hx => ⟨st x, near_st hx, fun s hs => (st_eq hs).symm⟩, fun _ => Iff.rfl,
    fun x => near_st x.2, fun x y h => st_mono x.2 y.2 h, fun x => ?_⟩
  · rw [one_div_lt pos ((real_lt (U := U)).mpr hr)]
    exact omega_large hU (1 / r)
  · have h0 : Near (x : Hyper U) ((0 : ℝ) : Hyper U) ↔ Infinitesimal (x : Hyper U) := by
      rw [Near, show ((0 : ℝ) : Hyper U) = 0 from rfl, sub_zero]
    rw [RingHom.mem_ker, ← h0]
    refine ⟨fun h => ?_, fun h => st_eq h⟩
    have := near_st x.2
    rwa [show st (x : Hyper U) = 0 from h] at this

end
end Arche.Lessons.Nonstandard.Hyperreals
