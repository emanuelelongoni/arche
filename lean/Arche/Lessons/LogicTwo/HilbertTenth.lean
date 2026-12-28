import Mathlib
import Arche.Lessons.Undecidable.Listable
import Arche.Lessons.SumsOfSquares.FourSquares

/-!
Hilbert's tenth problem, from the theorem of Davis, Putnam, Robinson and Matiyasevich.

Programs are Mathlib's computable functions, listable sets are `Listed` and the set `K` is the one of
`Arche.Lessons.Undecidable`. A polynomial with integer coefficients in the variables
`z₀, z₁, …` is given to a program as a list of monomials `(a, b, [e₀, …, e_m])`, which stands for
`(a - b) z₀^e₀ ⋯ z_m^e_m`.
-/

namespace Arche.Lessons.LogicTwo.HilbertTenth

open Arche.Lessons.Undecidable Universal Halting Listable
open Arche.Lessons.SumsOfSquares
open MvPolynomial Encodable

/-- The point `(x, y₁, …, y_k)` with integer coordinates. -/
def pt {k : ℕ} (x : ℕ) (y : Fin k → ℕ) : Fin (k + 1) → ℤ := Fin.cons (x : ℤ) fun i => (y i : ℤ)

/-- `S` is Diophantine. -/
def Diophantine (S : ℕ → Prop) : Prop :=
  ∃ k, ∃ p : MvPolynomial (Fin (k + 1)) ℤ, ∀ x, S x ↔ ∃ y : Fin k → ℕ, eval (pt x y) p = 0

/-- The hard direction of the theorem of Davis, Putnam, Robinson and Matiyasevich (quoted). -/
def DPRM : Prop := ∀ S : ℕ → Prop, Listed S → Diophantine S

/-! Step 1. -/

/-- Evaluation of a fixed polynomial with natural coefficients is computable. -/
lemma evalPrim {k : ℕ} (q : MvPolynomial (Fin (k + 1)) ℕ) :
    Primrec fun a : ℕ × (Fin k → ℕ) => eval (Fin.cons a.1 a.2 : Fin (k + 1) → ℕ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using Primrec.const a
  | add p q hp hq => simpa using Primrec.nat_add.comp hp hq
  | mul_X p i hp =>
    simp only [eval_mul, eval_X]
    refine Primrec.nat_mul.comp hp ?_
    cases i using Fin.cases with
    | zero => simpa using Primrec.fst
    | succ j => simpa using Primrec.fin_app.comp Primrec.snd (Primrec.const j)

/-- The positive and the negative part of the coefficients. -/
noncomputable def posPart {σ : Type*} (p : MvPolynomial σ ℤ) : MvPolynomial σ ℕ :=
  ∑ s ∈ p.support, monomial s (p.coeff s).toNat
noncomputable def negPart {σ : Type*} (p : MvPolynomial σ ℤ) : MvPolynomial σ ℕ :=
  ∑ s ∈ p.support, monomial s (-p.coeff s).toNat

lemma coeffPart {σ : Type*} (p : MvPolynomial σ ℤ) (g : ℤ → ℕ) (g0 : g 0 = 0) (t : σ →₀ ℕ) :
    (∑ s ∈ p.support, monomial s (g (p.coeff s))).coeff t = g (p.coeff t) := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, g0]

lemma split {σ : Type*} (p : MvPolynomial σ ℤ) :
    p = map (Nat.castRingHom ℤ) (posPart p) - map (Nat.castRingHom ℤ) (negPart p) := by
  ext s
  simp only [AddMonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply, coeff_map, posPart, negPart]
  rw [coeffPart p _ (by simp), coeffPart p (fun c => (-c).toNat) (by simp)]
  simp only [Nat.coe_castRingHom]
  rw [Int.toNat_sub_toNat_neg]

lemma evalSplit {σ : Type*} (p : MvPolynomial σ ℤ) (v : σ → ℕ) :
    eval (fun i => (v i : ℤ)) p = 0 ↔ eval v (posPart p) = eval v (negPart p) := by
  conv_lhs => rw [split p]
  have h : ∀ q : MvPolynomial σ ℕ, eval (fun i => (v i : ℤ)) (map (Nat.castRingHom ℤ) q) =
      (eval v q : ℤ) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  rw [map_sub, h, h, sub_eq_zero, Nat.cast_inj]

lemma eqPrim {k : ℕ} (p q : MvPolynomial (Fin (k + 1)) ℕ) :
    Primrec fun z : (ℕ × ℕ) × (Fin k → ℕ) =>
      decide (eval (Fin.cons z.1.1 z.2 : Fin (k + 1) → ℕ) p =
        eval (Fin.cons z.1.1 z.2 : Fin (k + 1) → ℕ) q) := by
  have pr : Primrec fun z : (ℕ × ℕ) × (Fin k → ℕ) => (z.1.1, z.2) :=
    (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  have h1 := (evalPrim p).comp pr
  have h2 := (evalPrim q).comp pr
  exact (Primrec.eq (α := ℕ)).decide.comp h1 h2

/-- Step 1, part (a): a Diophantine set is listable. -/
theorem partA (S : ℕ → Prop) (h : Diophantine S) : Listed S := by
  obtain ⟨k, p, hp⟩ := h
  let _ : Encodable (Fin k → ℕ) := Primcodable.finArrow.toEncodable
  let g : ℕ × ℕ → (Fin k → ℕ) → Bool := fun a y =>
    decide (eval (Fin.cons a.1 y : Fin (k + 1) → ℕ) (posPart p) =
      eval (Fin.cons a.1 y : Fin (k + 1) → ℕ) (negPart p))
  let f : ℕ × ℕ → Bool := fun a => Option.casesOn (decode (α := Fin k → ℕ) a.2) false (g a)
  have hg : Primrec₂ g := eqPrim (posPart p) (negPart p)
  have hf : Primrec f :=
    Primrec.option_casesOn ((Primrec.decode (α := Fin k → ℕ)).comp Primrec.snd)
      (Primrec.const false) hg
  let R : ℕ × ℕ → Prop := fun a => f a = true
  have hR : ComputablePred R := ComputablePred.computable_iff.mpr ⟨f, hf.to_comp, rfl⟩
  have pt' : ∀ (x : ℕ) (y : Fin k → ℕ),
      pt x y = fun i => ((Fin.cons x y : Fin (k + 1) → ℕ) i : ℤ) := by
    intro x y; funext i; cases i using Fin.cases <;> simp [pt]
  refine (listable S).2.1.mpr ⟨R, hR, fun x => ⟨fun hx => ?_, fun ⟨t, ht⟩ => ?_⟩⟩
  · obtain ⟨y, hy⟩ := (hp x).mp hx
    refine ⟨encode y, ?_⟩
    simp only [R, f, g, encodek, decide_eq_true_eq]
    rwa [pt', evalSplit] at hy
  · simp only [R, f] at ht
    rcases hd : decode (α := Fin k → ℕ) t with _ | y
    · rw [hd] at ht; exact absurd ht (by simp)
    · rw [hd] at ht
      refine (hp x).mpr ⟨y, ?_⟩
      rw [pt', evalSplit]
      simpa [g] using ht

/-! Step 2. -/

/-- Step 2, part (b): a polynomial whose solvability in natural numbers is undecidable. -/
theorem partB (dprm : DPRM) : ∃ k, ∃ p : MvPolynomial (Fin (k + 1)) ℤ,
    (∀ x, K x ↔ ∃ y : Fin k → ℕ, eval (pt x y) p = 0) ∧
    ¬ ComputablePred fun x => ∃ y : Fin k → ℕ, eval (pt x y) p = 0 := by
  obtain ⟨k, p, hp⟩ := dprm K haltListed.1
  exact ⟨k, p, hp, fun h => diagonal (h.of_eq fun x => (hp x).symm)⟩

/-! Step 3. -/

/-- A monomial `(a, b, [e₀, …, e_m])` stands for `(a - b) z₀^e₀ ⋯ z_m^e_m`. -/
abbrev Mono := ℕ × ℕ × List ℕ

/-- `z_i^e_i ⋯` from the index `i` on. -/
def expVal (z : ℕ → ℤ) : ℕ → List ℕ → ℤ
  | _, [] => 1
  | i, e :: es => z i ^ e * expVal z (i + 1) es

def monoVal (z : ℕ → ℤ) (m : Mono) : ℤ := ((m.1 : ℤ) - m.2.1) * expVal z 0 m.2.2

/-- The value of a polynomial given as a list of monomials. -/
def polyVal (c : List Mono) (z : ℕ → ℤ) : ℤ := (c.map (monoVal z)).sum

/-- The polynomial has a zero with integer coordinates. -/
def HasZero (c : List Mono) : Prop := ∃ z : ℕ → ℤ, polyVal c z = 0

lemma expValOfFn (z : ℕ → ℤ) : ∀ (N i : ℕ) (f : Fin N → ℕ),
    expVal z i (List.ofFn f) = ∏ j : Fin N, z (i + j) ^ f j
  | 0, _, _ => by simp [expVal]
  | N + 1, i, f => by
    rw [List.ofFn_succ, expVal, expValOfFn z N (i + 1), Fin.prod_univ_succ]
    simp [add_assoc, add_comm 1]

lemma powPrim (e : ℕ) : Primrec fun x : ℕ => x ^ e := by
  induction e with
  | zero => simpa using Primrec.const 1
  | succ e ih => simpa [pow_succ] using Primrec.nat_mul.comp ih Primrec.id

lemma codePrim : ∀ D : List (ℕ × ℕ × ℕ × List ℕ),
    Primrec fun x : ℕ => D.map fun d => ((d.1 * x ^ d.2.2.1, d.2.1 * x ^ d.2.2.1, d.2.2.2) : Mono)
  | [] => by simpa using Primrec.const ([] : List Mono)
  | d :: D => by
    simp only [List.map_cons]
    refine Primrec.list_cons.comp ?_ (codePrim D)
    exact (Primrec.nat_mul.comp (Primrec.const _) (powPrim _)).pair
      ((Primrec.nat_mul.comp (Primrec.const _) (powPrim _)).pair (Primrec.const _))

variable {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℤ)

/-- Put `y_i = z_{4i}² + z_{4i+1}² + z_{4i+2}² + z_{4i+3}²`; the variable `none` is `x`. -/
noncomputable def sub : Fin (k + 1) → MvPolynomial (Option ℕ) ℤ :=
  Fin.cons (X none) fun i => ∑ j : Fin 4, X (some (4 * i.val + j.val)) ^ 2

noncomputable def Q : MvPolynomial (Option ℕ) ℤ := aeval (sub (k := k)) p

/-- A bound for the indices of the variables `z` in `Q`. -/
noncomputable def bound : ℕ :=
  (Q p).support.sup fun s => s.support.sup fun o => o.elim 0 (· + 1)

noncomputable def data : List (ℕ × ℕ × ℕ × List ℕ) :=
  (Q p).support.toList.map fun s =>
    ((Q p).coeff s |>.toNat, (-(Q p).coeff s).toNat, s none,
      List.ofFn fun n : Fin (bound p) => s (some n))

/-- The coefficients of `q_x` are computed from `x`. -/
noncomputable def code (x : ℕ) : List Mono :=
  (data p).map fun d => ((d.1 * x ^ d.2.2.1, d.2.1 * x ^ d.2.2.1, d.2.2.2) : Mono)

lemma codeVal (x : ℕ) (z : ℕ → ℤ) :
    polyVal (code p x) z = eval (fun o => o.elim (x : ℤ) z) (Q p) := by
  rw [eval_eq, ← Finset.sum_map_toList, polyVal, code, data, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro s hs
  have hs' : s ∈ (Q p).support := Finset.mem_toList.mp hs
  simp only [Function.comp, monoVal, expValOfFn, zero_add, Nat.cast_mul, Nat.cast_pow]
  have sub : s.support ⊆ insert none ((Finset.range (bound p)).map Function.Embedding.some) := by
    intro o ho
    rcases o with _ | n
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Finset.mem_range.mpr ?_))
      have h1 : (some n : Option ℕ).elim 0 (· + 1) ≤ s.support.sup fun o => o.elim 0 (· + 1) :=
        Finset.le_sup (f := fun o : Option ℕ => o.elim 0 (· + 1)) ho
      have h2 := Finset.le_sup (f := fun s : Option ℕ →₀ ℕ =>
        s.support.sup fun o : Option ℕ => o.elim 0 (· + 1)) hs'
      simp only [Option.elim] at h1
      exact Nat.lt_of_succ_le (h1.trans h2)
  rw [Finset.prod_subset sub (fun o _ ho => by simp [Finsupp.notMem_support_iff.mp ho]),
    Finset.prod_insert (by simp), Finset.prod_map, Finset.prod_range]
  simp only [Option.elim, Function.Embedding.some_apply]
  rw [← sub_mul, ← mul_assoc]
  congr 1
  rw [Int.toNat_sub_toNat_neg]

lemma evalQ (x : ℕ) (z : ℕ → ℤ) : eval (fun o => o.elim (x : ℤ) z) (Q p) =
    eval (Fin.cons (x : ℤ) fun i => ∑ j : Fin 4, z (4 * i.val + j.val) ^ 2) p := by
  rw [Q]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, eval_X, hp]
    congr 1
    cases i using Fin.cases with
    | zero => simp [sub]
    | succ i => simp [sub]

/-- Step 3: by the four squares, `q_x` has an integer zero exactly if `p(x, y) = 0` has a solution
in natural numbers. -/
lemma fourSquares (x : ℕ) :
    HasZero (code p x) ↔ ∃ y : Fin k → ℕ, eval (pt x y) p = 0 := by
  simp only [HasZero, codeVal, evalQ]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨fun i => (∑ j : Fin 4, z (4 * i.val + j.val) ^ 2).toNat, ?_⟩
    convert hz using 3
    simp only [pt]
    congr 1
    funext i
    exact Int.toNat_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)
  · rintro ⟨y, hy⟩
    choose a b c d hsq using fun i => FourSquares.descent (y i)
    let w : Fin k → Fin 4 → ℤ := fun i => ![a i, b i, c i, d i]
    let z : ℕ → ℤ := fun n => if h : n / 4 < k then w ⟨n / 4, h⟩ ⟨n % 4, Nat.mod_lt _ (by omega)⟩
      else 0
    refine ⟨z, ?_⟩
    convert hy using 3
    simp only [pt]
    congr 1
    funext i
    have hz : ∀ j : Fin 4, z (4 * i.val + j.val) = w i j := by
      intro j
      have e1 : (4 * i.val + j.val) / 4 = i.val := by omega
      have e2 : (4 * i.val + j.val) % 4 = j.val := by omega
      simp only [z, e1, i.isLt, dite_true]
      congr 2
    simp only [hz, Fin.sum_univ_four, w]
    rw [hsq i]
    simp

/-- logic.diagonal.hilbert-tenth.proof. (a) Diophantine sets are listable. Under the theorem of
Davis, Putnam, Robinson and Matiyasevich (quoted): (b) some Diophantine set is not decidable, and
(c) no program decides for every polynomial with integer coefficients whether it has an integer
zero. -/
theorem hilbertTenth (dprm : DPRM) :
    (∀ S : ℕ → Prop, Diophantine S → Listed S) ∧
    (∃ k, ∃ p : MvPolynomial (Fin (k + 1)) ℤ,
      ¬ ComputablePred fun x => ∃ y : Fin k → ℕ, eval (pt x y) p = 0) ∧
    ¬ ComputablePred HasZero := by
  obtain ⟨k, p, hp, hb⟩ := partB dprm
  refine ⟨partA, ⟨k, p, hb⟩, ?_⟩
  rintro ⟨dec, hc⟩
  apply hb
  refine ComputablePred.of_eq (p := fun x => HasZero (code p x))
    ⟨fun x => dec (code p x), hc.comp (codePrim (data p)).to_comp⟩ fun x => fourSquares p x

end Arche.Lessons.LogicTwo.HilbertTenth
