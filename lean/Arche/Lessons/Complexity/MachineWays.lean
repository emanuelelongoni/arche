import Arche.Lessons.Complexity.MachineGraph
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Ways in a finite graph, and small facts on programs

`way E n u v` says that there is a way of at most `n` steps from `u` to `v`. In a graph with at
most `N` points a way can be shortened to at most `N` steps.
-/

namespace Arche.Lessons.Complexity.Machine

open Relation

section ways
variable {V : Type} (E : V → V → Prop)

def way : ℕ → V → V → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ t, way n u t ∧ (t = v ∨ E t v)

variable {E}

lemma way_succ {n u v} (h : way E n u v) : way E (n + 1) u v := ⟨v, h, .inl rfl⟩

lemma way_mono {n m u v} (l : n ≤ m) (h : way E n u v) : way E m u v := by
  induction m, l using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact way_succ ih

lemma way_add {n m u v} : way E (n + m) u v ↔ ∃ t, way E n u t ∧ way E m t v := by
  induction m generalizing v with
  | zero => simp [way]
  | succ m ih =>
    rw [← Nat.add_assoc]
    constructor
    · rintro ⟨t, h, e⟩
      obtain ⟨t', h, h'⟩ := ih.mp h
      exact ⟨t', h, t, h', e⟩
    · rintro ⟨t', h, t, h', e⟩
      exact ⟨t, ih.mpr ⟨t', h, h'⟩, e⟩

lemma way_reach {n u v} (h : way E n u v) : ReflTransGen E u v := by
  induction n generalizing v with
  | zero => obtain rfl := h; exact .refl
  | succ n ih =>
    obtain ⟨t, h, rfl | e⟩ := h
    · exact ih h
    · exact (ih h).tail e

/-- A shortest way repeats no point; so its length is less than the number of the points. -/
theorem way_short {num : V → ℕ} (inj : Function.Injective num) {N : ℕ} (hN : ∀ v, num v < N)
    {u v : V} (h : ReflTransGen E u v) : ∃ n < N, way E n u v := by
  classical
  let P : ℕ → Prop := fun n => ∃ f : ℕ → V, f 0 = u ∧ f n = v ∧ ∀ i < n, E (f i) (f (i + 1))
  have ex : ∃ n, P n := by
    induction h with
    | refl => exact ⟨0, fun _ => u, rfl, rfl, by simp⟩
    | @tail b c _ e ih =>
      obtain ⟨n, f, h₀, h₁, h₂⟩ := ih
      refine ⟨n + 1, fun i => if i ≤ n then f i else c, by simp [h₀], by simp, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
      · simpa [l.le, Nat.succ_le_of_lt l] using h₂ i l
      · simpa [h₁] using e
  obtain ⟨f, h₀, h₁, h₂⟩ := Nat.find_spec ex
  have least := fun m (hm : m < Nat.find ex) => Nat.find_min ex hm
  set n := Nat.find ex
  -- a repetition could be cut out
  have rep : ∀ i j, i < j → j ≤ n → f i ≠ f j := by
    intro i j hij hj e
    refine least (n - (j - i)) (by omega)
      ⟨fun t => if t ≤ i then f t else f (t + (j - i)), by simp [h₀], ?_, fun t ht => ?_⟩
    · dsimp only
      split_ifs with k
      · have : n = j := by omega
        rw [show n - (j - i) = i by omega, e, ← this, h₁]
      · rw [show n - (j - i) + (j - i) = n by omega, h₁]
    · rcases lt_trichotomy t i with l | rfl | l
      · simpa [l.le, Nat.succ_le_of_lt l] using h₂ t (by omega)
      · have := h₂ j (by omega)
        rw [← e] at this
        simpa [show t + 1 + (j - t) = j + 1 by omega] using this
      · have := h₂ (t + (j - i)) (by omega)
        simpa [show ¬ t ≤ i by omega, show ¬ t + 1 ≤ i by omega,
          show t + 1 + (j - i) = t + (j - i) + 1 by omega] using this
  have card : n + 1 ≤ N := by
    have : Function.Injective fun i : Fin (n + 1) => (⟨num (f i), hN _⟩ : Fin N) := by
      intro i j e
      have e : f i = f j := inj (congrArg Fin.val e)
      rcases lt_trichotomy i.val j.val with l | l | l
      · exact absurd e (rep _ _ l (by omega))
      · exact Fin.ext l
      · exact absurd e.symm (rep _ _ l (by omega))
    simpa using Fintype.card_le_of_injective _ this
  refine ⟨n, by omega, ?_⟩
  have : ∀ i ≤ n, way E i u (f i) := by
    intro i
    induction i with
    | zero => exact fun _ => h₀.symm
    | succ i ih => exact fun hi => ⟨f i, ih (by omega), .inr (h₂ i (by omega))⟩
  exact h₁ ▸ this n le_rfl

end ways

section programs
variable {X J V : Type} [DecidableEq J] {w : World V}

lemma ins_det (i : Ins X J) (h : i.Det) (s t t' : Regs X J V) (a : i.act w s t)
    (a' : i.act w s t') : t = t' := by
  cases i with
  | coin => exact h.elim
  | guess => exact h.elim
  | pop =>
    obtain ⟨W, S, e, rfl⟩ := a
    obtain ⟨W', S', e', rfl⟩ := a'
    rw [e] at e'; cases e'; rfl
  | _ => exact Eq.trans a (Eq.symm a')

lemma regs_det {P : Prog (Bool × X) (Ins X J)} (h : P.All Ins.Det) {s t t' : Regs X J V}
    (a : RunR w P s t) (a' : RunR w P s t') : t = t' :=
  Prog.run_det (fun i hi => ins_det i hi) P h a a'

def Ins.NoPush : Ins X J → Prop
  | push => False
  | _ => True

/-- Without a push the stack does not grow. -/
lemma no_push {L : ℕ} {P : Prog (Bool × X) (Ins X J)} (h : P.All Ins.NoPush) {s : Regs X J V}
    (hs : s.S.length ≤ L) :
    (∀ t, RunR w P s t → t.S.length ≤ L) ∧ ∀ t, VisR w P s t → t.S.length ≤ L := by
  refine Prog.vis_all (fun t : Regs X J V => t.S.length ≤ L) Ins.NoPush ?_ P h hs
  intro i hi s t hs a
  cases i with
  | push => exact hi.elim
  | pop =>
    obtain ⟨W', S', e, rfl⟩ := a
    rw [e] at hs
    simp only [List.length_cons] at hs
    simp only
    omega
  | coin => obtain ⟨b, rfl⟩ := a; exact hs
  | guess => obtain ⟨b, rfl⟩ := a; exact hs
  | _ => obtain rfl := a; exact hs

/-- How much the stack can grow during a program without loops. -/
def grow : Prog (Bool × X) (Ins X J) → ℕ
  | .atom .push => 1
  | .atom _ => 0
  | .seq p q => grow p + grow q
  | .ite _ p q => max (grow p) (grow q)
  | .loop _ _ => 0

def Flat : Prog (Bool × X) (Ins X J) → Prop
  | .atom _ => True
  | .seq p q => Flat p ∧ Flat q
  | .ite _ p q => Flat p ∧ Flat q
  | .loop _ _ => False

lemma grow_le {P : Prog (Bool × X) (Ins X J)} (h : Flat P) (s : Regs X J V) :
    (∀ t, RunR w P s t → t.S.length ≤ s.S.length + grow P) ∧
      ∀ t, VisR w P s t → t.S.length ≤ s.S.length + grow P := by
  induction P generalizing s with
  | atom i =>
    refine ⟨fun t a => ?_, fun t a => by obtain rfl := a; omega⟩
    cases i with
    | push => obtain rfl := a; exact le_rfl
    | _ => exact ((no_push (P := .atom _) (by trivial) le_rfl).1 t a).trans (by omega)
  | seq p q hp hq =>
    refine ⟨?_, ?_⟩
    · rintro t ⟨u, a, b⟩
      have := (hp h.1 s).1 u a
      have := (hq h.2 u).1 t b
      simp only [grow]; omega
    · rintro t (a | ⟨u, a, b⟩)
      · have := (hp h.1 s).2 t a
        simp only [grow]; omega
      · have := (hp h.1 s).1 u a
        have := (hq h.2 u).2 t b
        simp only [grow]; omega
  | ite c p q hp hq =>
    refine ⟨?_, ?_⟩
    · rintro t (⟨-, a⟩ | ⟨-, a⟩)
      · have := (hp h.1 s).1 t a
        simp only [grow]; omega
      · have := (hq h.2 s).1 t a
        simp only [grow]; omega
    · rintro t (rfl | ⟨-, a⟩ | ⟨-, a⟩)
      · omega
      · have := (hp h.1 s).2 t a
        simp only [grow]; omega
      · have := (hq h.2 s).2 t a
        simp only [grow]; omega
  | loop => exact h.elim

end programs

lemma two_pow_of_log {n s : ℕ} (h : Real.logb 2 (n + 2) ≤ s) : n + 2 ≤ 2 ^ s := by
  have := (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp h
  rw [Real.rpow_natCast] at this
  exact_mod_cast this

end Arche.Lessons.Complexity.Machine
