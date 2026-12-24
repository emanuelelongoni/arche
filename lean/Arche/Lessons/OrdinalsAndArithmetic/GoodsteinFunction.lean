import Mathlib.Computability.Primrec.List
import Arche.Lessons.OrdinalSets.Goodstein
import Arche.Lessons.OrdinalsAndArithmetic.Shared

/-!
# Goodstein's sequences are primitive recursive

So `PA` has a symbol for the function in `logic.proof-theory.goodstein-unprovable`.
-/

namespace Arche.Lessons.OrdinalsAndArithmetic.GoodsteinFunction
open Arche.Lessons.OrdinalsAndArithmetic.Shared (Sym)
open Arche.Lessons.OrdinalSets.Goodstein (Rep seq change higher natHead measureRep)
open Arche.Lessons.Undecidable.Ackermann (loop)

/-- Every primitive recursive function has a symbol. -/
lemma symbol {n : ℕ} {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) :
    ∃ s : Sym n, ∀ v : List.Vector ℕ n, s.ev v.get = f v := by
  induction h with
  | zero => exact ⟨.zero, fun _ => rfl⟩
  | succ => exact ⟨.succ, fun v => by simp only [Sym.ev, List.Vector.get_zero]⟩
  | get i => exact ⟨.proj i, fun _ => rfl⟩
  | comp g _ _ ihf ihg =>
    obtain ⟨s, hs⟩ := ihf
    choose u hu using ihg
    refine ⟨.comp s u, fun v => ?_⟩
    simp only [Sym.ev, hu]
    rw [← hs]; congr 1; funext i; rw [List.Vector.get_ofFn]
  | @prec n f g _ _ ihf ihg =>
    obtain ⟨s, hs⟩ := ihf
    obtain ⟨t, ht⟩ := ihg
    -- the two recursion arguments have the opposite order
    let u : Fin (n + 2) → Sym (n + 2) :=
      Fin.cons (.proj 1) (Fin.cons (.proj 0) fun i => .proj i.succ.succ)
    refine ⟨.prec s (.comp t u), fun v => ?_⟩
    simp only [Sym.ev]
    have tl : Fin.tail v.get = v.tail.get := by
      funext i; simp only [Fin.tail, List.Vector.get_tail_succ]
    rw [tl, List.Vector.get_zero]
    induction v.head with
    | zero => exact hs _
    | succ i ih =>
      rw [loop, ih]
      refine Eq.trans ?_ (ht (i ::ᵥ (Nat.rec (f v.tail) (fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)) i)
        ::ᵥ v.tail))
      refine congrArg t.ev (funext fun j => ?_)
      refine Fin.cases rfl (fun j => ?_) j
      refine Fin.cases rfl (fun j => ?_) j
      simp only [u, Fin.cons_succ, Sym.ev, List.Vector.get_cons_succ]

/-- The first exponent in base `b`. -/
def lg (b n : ℕ) : ℕ := Nat.findGreatest (fun e => b ^ e ≤ n) n

/-- `n[b]`, by recursion on `n`. -/
def bump (b n : ℕ) : ℕ :=
  if _h : lg b n < n ∧ n % b ^ lg b n < n then
    (b + 1) ^ bump b (lg b n) * (n / b ^ lg b n) + bump b (n % b ^ lg b n)
  else 0
termination_by n
decreasing_by
  · exact _h.1
  · exact _h.2

lemma bump_rep {b n u : ℕ} {A : Ordinal.{0}} (hb : 1 < b) (h : Rep b n A u) : bump b n = u := by
  induction h with
  | zero => rw [bump, dite_eq_right (by simp)]
  | @digit e r E R u v c _ _ hc cb hr _ ie ir =>
    set n := b ^ e * c + r with hn
    have pp : 0 < b ^ e := pow_pos (by omega) _
    have ln : b ^ e ≤ n := natHead hc
    have en : e < n := (Nat.lt_pow_self hb).trans_le ln
    have lge : lg b n = e := by
      rw [lg, Nat.findGreatest_eq_iff]
      refine ⟨en.le, fun _ => ln, fun d hd _ => ?_⟩
      exact not_le.2 (higher hr cb hd)
    have hm : n % b ^ e = r := by rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hd : n / b ^ e = c := by
      rw [hn, Nat.mul_add_div pp, Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [bump, lge, hm, hd, dite_eq_left ⟨en, hr.trans_le ln⟩, ie, ir]

lemma pow_primrec : Primrec₂ fun b e : ℕ => b ^ e := by
  have h : Primrec₂ fun (b : ℕ) (p : ℕ × ℕ) => p.2 * b :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  refine (Primrec.nat_rec (Primrec.const 1) h).of_eq fun b e => ?_
  induction e with
  | zero => rfl
  | succ e ih => rw [pow_succ, ← ih]

lemma lg_primrec : Primrec₂ lg := by
  refine Primrec.nat_findGreatest (f := fun p : ℕ × ℕ => p.2)
    (p := fun (p : ℕ × ℕ) e => p.1 ^ e ≤ p.2) .snd ?_
  exact Primrec.nat_le.comp (pow_primrec.comp (Primrec.fst.comp .fst) .snd)
    (Primrec.snd.comp .fst)

lemma bump_primrec : Primrec₂ bump := by
  -- `bump b n` from the list of the earlier values
  let G : ℕ → List ℕ → ℕ := fun b l =>
    let n := l.length
    if lg b n < n ∧ n % b ^ lg b n < n then
      (b + 1) ^ (l.getD (lg b n) 0) * (n / b ^ lg b n) + l.getD (n % b ^ lg b n) 0
    else 0
  have hG : Primrec₂ G := by
    have b : Primrec fun p : ℕ × List ℕ => p.1 := .fst
    have n : Primrec fun p : ℕ × List ℕ => p.2.length := Primrec.list_length.comp .snd
    have e := lg_primrec.comp b n
    have w := pow_primrec.comp b e
    have r := Primrec.nat_mod.comp n w
    have get := fun {f : ℕ × List ℕ → ℕ} (hf : Primrec f) =>
      (Primrec.list_getD 0).comp (Primrec.snd (α := ℕ) (β := List ℕ)) hf
    exact Primrec.ite ((Primrec.nat_lt.comp e n).and (Primrec.nat_lt.comp r n))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp
        (pow_primrec.comp (Primrec.succ.comp b) (get e)) (Primrec.nat_div.comp n w)) (get r))
      (.const 0)
  refine Primrec.nat_strong_rec bump (g := fun b l => some (G b l))
    (Primrec.option_some.comp hG) fun b n => ?_
  congr 1
  simp only [G, List.length_map, List.length_range]
  conv_rhs => rw [bump]
  by_cases h : lg b n < n ∧ n % b ^ lg b n < n
  · rw [ite_eq_left h, dite_eq_left h]
    simp [List.getD, h.1, h.2]
  · rw [ite_eq_right h, dite_eq_right h]

lemma seq_succ (x k : ℕ) : seq x (k + 1) = bump (k + 2) (seq x k) - 1 := by
  rw [seq, bump_rep (by omega) (measureRep (b := k + 2) (by omega) (seq x k)).choose_spec]; rfl

lemma seq_primrec : Primrec₂ seq := by
  have h : Primrec₂ fun (_ : ℕ) (p : ℕ × ℕ) => bump (p.1 + 2) p.2 - 1 :=
    Primrec.nat_sub.comp (bump_primrec.comp
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (.const 2))
      (Primrec.snd.comp Primrec.snd)) (.const 1)
  refine (Primrec.nat_rec Primrec.id h).of_eq fun x k => ?_
  induction k with
  | zero => rw [seq]; rfl
  | succ k ih => rw [seq_succ, ← ih]

lemma stays (x : ℕ) {j k : ℕ} (h : j ≤ k) (z : seq x j = 0) : seq x k = 0 := by
  induction k, h using Nat.le_induction with
  | base => exact z
  | succ k _ ih => rw [seq_succ, ih, bump_rep (by omega) .zero]

/-- There is a symbol for a function `g` as in the statement. -/
theorem exists_symbol :
    ∃ g : Sym 2, ∀ x y : ℕ, g.ev ![x, y] = 0 ↔ ∃ j ≤ y, seq x j = 0 := by
  obtain ⟨g, hg⟩ := symbol (Nat.Primrec'.prim_iff₂.2 seq_primrec)
  refine ⟨g, fun x y => ?_⟩
  have : g.ev ![x, y] = seq x y := by
    have := hg (x ::ᵥ y ::ᵥ .nil)
    simp only [List.Vector.head_cons, List.Vector.tail_cons] at this
    rw [← this]; congr 1; funext i; fin_cases i <;> rfl
  rw [this]
  exact ⟨fun h => ⟨y, le_rfl, h⟩, fun ⟨j, hj, z⟩ => stays x hj z⟩

end Arche.Lessons.OrdinalsAndArithmetic.GoodsteinFunction
