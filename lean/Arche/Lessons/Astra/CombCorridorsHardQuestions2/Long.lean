import Arche.Lessons.Astra.CombCorridorsHardQuestions2.Second
import Arche.Lessons.Astra.CombCorridorsHardQuestions2.Lift
import Arche.Lessons.Astra.CombCorridorsHardQuestions2.Seven

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions2.Long

open Arche.Lessons.Astra.CombCorridorsHardQuestions2.Shared
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cycle
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.CycleMap

open Arche.Lessons.Astra.CombCorridorsHardQuestions2
open Arche.Lessons.Astra.CombCorridorsHardQuestions2.Lift
open Sum

variable {I : Type} {K : Block I} {m n : ℕ}

private abbrev G (K : Block I) := plug triangle K
private abbrev a (K : Block I) : Port ⊕ I := inr (K.pin 0)

private lemma ua (K : Block I) : (G K).Adj (inl 0) (a K) := ⟨0,rfl,rfl⟩

private lemma ends [Finite I] (e : Exact K) :
    Nat.card (Endpoint (G K) (inl 0) (a K)) = 2 := by
  obtain ⟨f, _⟩ := (Closings.correspondence (G K) (Degrees.cubic e Four.four_cubic)
    _ _ (ua K)).2.2
  exact (Nat.card_congr f).trans (Four.counts e).2

/-- Both outside ends can close at u, so these walks really are
the complete walks between the cycles. -/
private lemma forced [Finite I] (e : Exact K) (pass : Passage K m) :
    ∃ (P Q : Endpoint (G K) (inl 0) (a K)) (L : List (Port ⊕ I)),
      P.val.getLast? = some (inl 2) ∧ Q.val.getLast? = some (inl 1) ∧
      Forced (G K) (inl 0) (a K) P Q L ∧ Forced (G K) (inl 0) (a K) Q P L.reverse ∧
      L.length = m := by
  obtain ⟨P,Q,L,p,q,hp,hq,w⟩ := pass
  have c := Degrees.cubic e Four.four_cubic
  let S : Endpoint (G K) (inl 0) (a K) := ⟨P,p,
    (Closings.pivot_count c (ua K) p hp).trans (ite_eq_left (show (G K).Adj (inl 2) (inl 0)
      from (by decide : (2 : Port) ≠ 0)))⟩
  let T : Endpoint (G K) (inl 0) (a K) := ⟨Q,q,
    (Closings.pivot_count c (ua K) q hq).trans (ite_eq_left (show (G K).Adj (inl 1) (inl 0)
      from (by decide : (1 : Port) ≠ 0)))⟩
  have ne : L ≠ [] := by
    rintro rfl
    cases w with
    | nil =>
      have bad : (2 : Port) = 1 := Sum.inl.inj (Option.some.inj (hp.symm.trans hq))
      contradiction
  have r : Route (G K) (inl 0) S.val L T.val := by
    unfold Route
    rw [w.length]
    exact w
  obtain ⟨f,b⟩ := Pairing.full c ne r
  exact ⟨S,T,L,hp,hq,f,b,w.length⟩

/-- Same direction in a graph with just two one-door rooms.
The two descriptions of a passage therefore have the same length. -/
theorem same_length [Finite I] (e : Exact K) (h : Passage K m) (g : Passage K n) : m = n := by
  obtain ⟨P,Q,L,p,q,f,_,l⟩ := forced e h
  obtain ⟨R,S,M,r,_,b,_,s⟩ := forced e g
  have ne (Z : Endpoint (G K) (inl 0) (a K)) (z : Z.val.getLast? = some (inl 2)) : Z ≠ Q := by
    rintro rfl
    have bad : (2 : Port) = 1 := Sum.inl.inj (Option.some.inj (z.symm.trans q))
    contradiction
  obtain rfl : P = R := ((Nat.card_eq_two_iff' Q).mp (ends e)).unique (ne P p) (ne R r)
  have he := (Pairing.unique (Degrees.cubic e Four.four_cubic) f b).1
  exact l.symm.trans ((congrArg List.length he).trans s)

/-- Each layer adds six vertices. Its walk crosses the preceding layer at
least twice, since the *same* insertion charges work for both hosts. -/
theorem layers (n : ℕ) :
    ∃ (I : Type) (_ : Finite I) (K : Block I) (m : ℕ),
      Nat.card I = 6 * n + 1 ∧ Exact K ∧ Passage K m ∧ 2 ^ n ≤ m := by
  induction n with
  | zero =>
    obtain ⟨t, s, _, init, carry⟩ := charges point_exact
    refine ⟨Unit, inferInstance, point, t 0, by simp, point_exact, through carry, ?_⟩
    rw [(init inferInstance 0).1, pow_zero]
  | succ n ih =>
    obtain ⟨I, fin, K, m, size, e, pass, lower⟩ := ih
    obtain ⟨t, s, _, _, carry⟩ := charges e
    have eq : m = t 0 := same_length e pass (through carry)
    refine ⟨Fin 6 ⊕ I, inferInstance, wrap K, _, ?_, Seven.exact_wrap e, twice carry, ?_⟩
    · rw [Nat.card_sum, Nat.card_fin, size]
      omega
    · rw [pow_succ]
      omega

open Filter Asymptotics Polynomial in
/-- Composing with the linear vertex count still gives a polynomial in n. -/
theorem dominates (p : Polynomial ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, p.eval (6 * (n : ℝ) + 4) < 2 ^ n := by
  have small (q : Polynomial ℝ) :
      (fun n : ℕ => q.eval (n : ℝ)) =o[atTop] (fun n => (2 : ℝ) ^ n) := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => simpa only [eval_add, Pi.add_def] using hf.add hg
    | monomial k a =>
      simp only [eval_monomial]
      exact (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
        (by norm_num : (1 : ℝ) < 2)).const_mul_left a
  have h := (small (p.comp (C 6 * X + C 4))).def (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [h] with n hn
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, Real.norm_eq_abs,
    abs_of_pos (show (0 : ℝ) < 2 ^ n by positivity)] at hn
  exact lt_of_le_of_lt (le_abs_self _) (hn.trans_lt
    (by linarith [show (0 : ℝ) < 2 ^ n by positivity]))

/-- The exponentially long corridor, counting cycles by undirected edge sets. -/
theorem certificate :
    (∀ n : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (u v : V),
      Nat.card V = 6 * n + 4 ∧ Cubic G ∧ G.Adj u v ∧
      Nat.card (Cycles G) = 3 ∧ Nat.card (ThroughEdge G u v) = 2 ∧
      ∃ (P Q : Endpoint G u v) (L : List V), around P.val ≠ around Q.val ∧
        Forced G u v P Q L ∧ Forced G u v Q P L.reverse ∧ 2 ^ n ≤ L.length) ∧
    (∀ p : Polynomial ℝ, ∀ᶠ n : ℕ in Filter.atTop, p.eval (6 * (n : ℝ) + 4) < 2 ^ n) := by
  refine ⟨?_, dominates⟩
  intro n
  obtain ⟨I, fin, K, m, size, e, pass, lower⟩ := layers n
  obtain ⟨P,Q,L,p,q,f,b,len⟩ := forced e pass
  obtain ⟨three,two⟩ := Four.counts e
  refine ⟨Port ⊕ I, inferInstance, G K, inl 0, a K, ?_,
    Degrees.cubic e Four.four_cubic, ua K, three, two, P,Q,L,?_,f,b,by omega⟩
  · rw [Nat.card_sum, Nat.card_fin, size]
    omega
  · intro equality
    have same := Closings.room_unique P.property.1 Q.property.1 equality
    have bad : (2 : Port) = 1 := Sum.inl.inj (Option.some.inj
      (p.symm.trans ((congrArg List.getLast? same).trans q)))
    contradiction

end Arche.Lessons.Astra.CombCorridorsHardQuestions2.Long
