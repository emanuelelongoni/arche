import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim11

/-!
Certificate for the claim `m11` of `dev.ana.contract.banach.one-proof-many-spaces`, the indented
statement on remainders in the section "Near can mean something else".
-/

open Polynomial

/-- The step with the fixed slope `u`. -/
def step (f : ℤ[X]) (u x : ℤ) : ℤ := x - u * f.eval x

variable {f : ℤ[X]} {p a u : ℤ}

theorem eval_modEq (g : ℤ[X]) {m x y : ℤ} (h : x ≡ y [ZMOD m]) : g.eval x ≡ g.eval y [ZMOD m] :=
  Int.modEq_iff_dvd.2 (h.dvd.trans (sub_dvd_eval_sub y x g))

/-- The step maps the class of `a` modulo `p` to itself. -/
theorem stays (ha : p ∣ f.eval a) {x : ℤ} (hx : x ≡ a [ZMOD p]) :
    step f u x ≡ a [ZMOD p] := by
  have z : f.eval x ≡ 0 [ZMOD p] := (eval_modEq f hx).trans (Int.modEq_zero_iff_dvd.2 ha)
  simpa [step] using hx.sub (z.mul_left u)

/-- The step has the factor `1/p`: one more power of `p`. -/
theorem closer (hu : u * f.derivative.eval a ≡ 1 [ZMOD p]) {x x' : ℤ} (hx : x ≡ a [ZMOD p])
    (hx' : x' ≡ a [ZMOD p]) {k : ℕ} (h : p ^ k ∣ x - x') :
    p ^ (k + 1) ∣ step f u x - step f u x' := by
  obtain ⟨c, hc⟩ := f.binom_expansion x' (x - x')
  rw [add_sub_cancel] at hc
  have e : step f u x - step f u x' =
      (x - x') * ((1 - u * f.derivative.eval x') - u * c * (x - x')) := by
    unfold step
    rw [hc]
    ring
  have one : p ∣ 1 - u * f.derivative.eval x' :=
    (((eval_modEq f.derivative hx').mul_left u).trans hu).dvd
  have two : p ∣ x - x' := (hx'.trans hx.symm).dvd
  rw [e, pow_succ]
  exact mul_dvd_mul h (dvd_sub one (two.mul_left _))

/-- After `k` steps from `a` the value of `f` is divisible by `p ^ (k + 1)`. -/
theorem walk (ha : p ∣ f.eval a) (hu : u * f.derivative.eval a ≡ 1 [ZMOD p]) (k : ℕ) :
    (step f u)^[k] a ≡ a [ZMOD p] ∧ p ^ (k + 1) ∣ f.eval ((step f u)^[k] a) := by
  have cop : IsCoprime p u := by
    obtain ⟨c, hc⟩ := hu.dvd
    exact ⟨c, f.derivative.eval a, by linarith⟩
  have place (k : ℕ) : (step f u)^[k] a ≡ a [ZMOD p] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact stays ha ih
  have length (k : ℕ) : p ^ (k + 1) ∣ (step f u)^[k] a - (step f u)^[k + 1] a := by
    induction k with
    | zero => simpa [step] using ha.mul_left u
    | succ k ih =>
      rw [Function.iterate_succ_apply' _ k, Function.iterate_succ_apply' _ (k + 1)]
      exact closer hu (place k) (place (k + 1)) ih
  refine ⟨place k, cop.pow_left.dvd_of_dvd_mul_left ?_⟩
  have := length k
  rwa [Function.iterate_succ_apply', step, sub_sub_cancel] at this

/-- Two solutions modulo `p ^ n` in the class of `a` agree modulo `p ^ n`. -/
theorem unique (hu : u * f.derivative.eval a ≡ 1 [ZMOD p]) {n : ℕ} {x x' : ℤ}
    (hx : x ≡ a [ZMOD p]) (hx' : x' ≡ a [ZMOD p]) (h : p ^ n ∣ f.eval x)
    (h' : p ^ n ∣ f.eval x') : p ^ n ∣ x - x' := by
  have all (k : ℕ) (hk : k ≤ n) : p ^ k ∣ x - x' := by
    induction k with
    | zero => simp
    | succ k ih =>
      have c := closer hu hx hx' (ih (by omega))
      have e : x - x' = (step f u x - step f u x') + (u * f.eval x - u * f.eval x') := by
        unfold step; ring
      rw [e]
      have q := pow_dvd_pow p hk
      exact dvd_add c (dvd_sub ((q.trans h).mul_left u) ((q.trans h').mul_left u))
  exact all n le_rfl

/-- The claim `m11`. The classes modulo `p ^ n` are the elements of `ZMod (p ^ n)`; `f` acts on them
by its coefficients modulo `p ^ n`, and `ZMod.castHom` gives the remainder modulo `p` of a class. -/
theorem certificate (f : ℤ[X]) (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : (p : ℤ) ∣ f.eval a)
    (hd : ¬ (p : ℤ) ∣ f.derivative.eval a) :
    -- exactly one class
    (∀ (n : ℕ) (hn : 1 ≤ n), ∃! x : ZMod (p ^ n),
      (f.map (Int.castRingHom (ZMod (p ^ n)))).eval x = 0 ∧
        ZMod.castHom (dvd_pow_self p (Nat.one_le_iff_ne_zero.1 hn)) (ZMod p) x = a) ∧
    -- a number `u` as in the text exists
    (∃ u : ℤ, u * f.derivative.eval a ≡ 1 [ZMOD p]) ∧
    -- and for each such `u` the step stays in the class of `a` and has the factor `1/p`
    ∀ u : ℤ, u * f.derivative.eval a ≡ 1 [ZMOD p] →
      (∀ x : ℤ, x ≡ a [ZMOD p] → x - u * f.eval x ≡ a [ZMOD p]) ∧
      ∀ x x' : ℤ, x ≡ a [ZMOD p] → x' ≡ a [ZMOD p] → ∀ k : ℕ, (p : ℤ) ^ k ∣ x - x' →
        (p : ℤ) ^ (k + 1) ∣ (x - u * f.eval x) - (x' - u * f.eval x') := by
  have slope : ∃ u : ℤ, u * f.derivative.eval a ≡ 1 [ZMOD p] := by
    obtain ⟨c, u, h⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd).2 hd
    exact ⟨u, Int.modEq_iff_dvd.2 ⟨c, by linarith⟩⟩
  refine ⟨fun n hn => ?_, slope, fun u hu =>
    ⟨fun x hx => stays ha hx, fun x x' hx hx' k h => closer hu hx hx' h⟩⟩
  obtain ⟨u, hu⟩ := slope
  -- what the two conditions say for a representative
  have zero (x : ℤ) : (f.map (Int.castRingHom (ZMod (p ^ n)))).eval (x : ZMod (p ^ n)) = 0 ↔
      (p : ℤ) ^ n ∣ f.eval x := by
    rw [eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  have rest (x : ℤ) : ZMod.castHom (dvd_pow_self p (Nat.one_le_iff_ne_zero.1 hn)) (ZMod p)
      (x : ZMod (p ^ n)) = a ↔ x ≡ a [ZMOD p] := by
    rw [map_intCast, ZMod.intCast_eq_intCast_iff]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨w1, w2⟩ := walk ha hu m
  refine ⟨(((step f u)^[m] a : ℤ) : ZMod (p ^ (m + 1))), ⟨(zero _).2 w2, (rest _).2 w1⟩, ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective y
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  exact unique hu w1 ((rest x).1 hy.2) w2 ((zero x).1 hy.1)

end Arche.Developments.OneProof.Claim11
