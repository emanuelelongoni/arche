import Mathlib

namespace Arche.Lessons.Undecidable.Ackermann

lemma growth (m : ℕ) : StrictMono (ack m) ∧ ∀ n, n < ack m n := by
  induction m with
  | zero => simp [ack_zero,StrictMono]
  | succ m ih =>
    have inc : StrictMono (ack (m+1)) := strictMono_nat_of_lt_succ fun n => by
      rw [ack_succ_succ]
      exact ih.2 _
    refine ⟨inc,fun n => ?_⟩
    induction n with
    | zero => rw [ack_succ_zero]; exact lt_trans (by decide : 0 < 1) (ih.2 _)
    | succ n h => exact lt_of_le_of_lt h (inc (Nat.lt_succ_self n))

lemma shift (m n : ℕ) : ack m (n+1) ≤ ack (m+1) n := by
  induction n with
  | zero => rw [ack_succ_zero]
  | succ n ih =>
    rw [ack_succ_succ]
    exact (growth m).1.monotone (le_trans ((growth m).2 _) ih)

lemma level (n : ℕ) : Monotone (fun m => ack m n) :=
  monotone_nat_of_le_succ fun m => ((growth m).1 (Nat.lt_succ_self n)).le.trans (shift m n)

lemma compose (m n : ℕ) : ack m (ack m n) ≤ ack (m+2) n := by
  have h := (growth m).1.monotone (level n (Nat.le_succ m))
  exact h.trans (by rw [← ack_succ_succ]; exact shift _ _)

lemma one (n : ℕ) : ack 1 n = n+2 := by
  induction n with
  | zero => rw [ack_succ_zero,ack_zero]
  | succ n ih => rw [ack_succ_succ,ack_zero,ih]

lemma two (n : ℕ) : ack 2 n = 2*n+3 := by
  induction n with
  | zero => rw [ack_succ_zero,one]
  | succ n ih => rw [ack_succ_succ,one,ih]; omega

abbrev Args (k : ℕ) := Fin k → ℕ
def loop {k : ℕ} (g : Args k → ℕ) (h : Args (k+2) → ℕ) (x : Args k) : ℕ → ℕ
  | 0 => g x
  | i+1 => h (Fin.cons (loop g h x i) (Fin.cons i x))

-- The usual finite-arity presentation, with recursion argument first.
inductive PR : {k : ℕ} → (Args k → ℕ) → Prop
  | zero {k} : PR (k := k) (fun _ => 0)
  | succ : PR (k := 1) (fun x => x 0 + 1)
  | proj {k} (i : Fin k) : PR (fun x => x i)
  | comp {k r} {f : Args r → ℕ} {u : Fin r → Args k → ℕ} :
      PR f → (∀ j, PR (u j)) → PR (fun x => f (fun j => u j x))
  | recn {k} {g : Args k → ℕ} {h : Args (k+2) → ℕ} :
      PR g → PR h → PR (k := k+1) (fun x => loop g h (Fin.tail x) (x 0))

def Bound {k : ℕ} (f : Args k → ℕ) (m : ℕ) :=
  ∀ x n, (∀ j, x j ≤ n) → f x < ack m n

lemma raiseLevel {k a b : ℕ} {f : Args k → ℕ} (hf : Bound f a) (h : a ≤ b) :
    Bound f b := fun x n hn => (hf x n hn).trans_le (level n h)

lemma levels {k : ℕ} {f : Args k → ℕ} (hf : PR f) : ∃ m, Bound f m := by
  induction hf with
  | zero => exact ⟨1,fun _ n _ => by simp only [one]; omega⟩
  | succ => exact ⟨1,fun x n h => by simp only [one]; have := h 0; omega⟩
  | proj i => exact ⟨1,fun x n h => by simp only [one]; have := h i; omega⟩
  | @comp k r f u _ _ outer inner =>
    obtain ⟨a,ha⟩ := outer
    choose b hb using inner
    let m := max a (Finset.univ.sup b)
    refine ⟨m+2,fun x n h => lt_of_lt_of_le ?_ (compose m n)⟩
    apply raiseLevel ha (le_max_left _ _)
    intro j
    have le : b j ≤ m := (Finset.le_sup (f := b) (Finset.mem_univ j)).trans (le_max_right _ _)
    exact (raiseLevel (hb j) le x n h).le
  | @recn k g h _ _ base step =>
    obtain ⟨a,ha⟩ := base
    obtain ⟨b,hb⟩ := step
    let m := max a b
    have aux (x : Args k) (z : ℕ) (hz : ∀ j, x j ≤ z) (i : ℕ) :
        loop g h x i < ack (m+1) (z+i) := by
      induction i with
      | zero => exact raiseLevel ha (le_trans (le_max_left a b) (Nat.le_succ m)) x z hz
      | succ i ih =>
        rw [loop,← Nat.add_assoc,ack_succ_succ]
        apply raiseLevel hb (le_max_right a b)
        intro j
        have big := (growth (m+1)).2 (z+i)
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using ih.le
        simp only [Fin.cons_succ]
        refine Fin.cases ?_ (fun t => ?_) j
        · simp only [Fin.cons_zero]; omega
        simp only [Fin.cons_succ]
        have := hz t
        omega
    let l := max (m+1) 2
    refine ⟨l+2,fun x n hn => ?_⟩
    have hh := aux (Fin.tail x) n (fun j => hn j.succ) (x 0)
    refine hh.trans_le ((level _ (le_max_left (m+1) 2)).trans
      (((growth l).1.monotone ?_).trans (compose l n)))
    apply le_trans _ (level n (le_max_right (m+1) 2))
    simp only [two]
    have := hn 0
    omega

lemma diagonal : ¬ PR (k := 2) (fun x => ack (x 0) (x 1)) := by
  intro h
  have d : PR (k := 1) (fun x => ack (x 0) (x 0)) :=
    PR.comp (u := fun _ => fun x : Args 1 => x 0) h (fun _ => PR.proj 0)
  obtain ⟨m,hm⟩ := levels d
  exact lt_irrefl _ (hm (fun _ => m) m (fun _ => le_rfl))

-- Store the last element first. A finished stack remains fixed.
def step (s : List ℕ) :=
  let n := s.headI
  let m := s.tail.headI
  let r := s.tail.tail
  if s.length < 2 then s else
  if m = 0 then n.succ :: r else
  if n = 0 then 1 :: m.pred :: r else n.pred :: m :: m.pred :: r

open Primrec in
lemma stepPR : Primrec step := by
  have n : Primrec (fun s : List ℕ => s.headI) := list_headI
  have m := n.comp list_tail
  have r := list_tail.comp (list_tail (α := ℕ))
  exact Primrec.ite (nat_lt.comp list_length (const 2)) Primrec.id
    (Primrec.ite (Primrec.eq.comp m (const 0)) (list_cons.comp (succ.comp n) r)
      (Primrec.ite (Primrec.eq.comp n (const 0))
        (list_cons.comp (const 1) (list_cons.comp (pred.comp m) r))
        (list_cons.comp (pred.comp n) (list_cons.comp m (list_cons.comp (pred.comp m) r)))))

lemma finish (m n : ℕ) (s : List ℕ) : ∃ t, step^[t] (n :: m :: s) = ack m n :: s := by
  induction m generalizing n s with
  | zero => exact ⟨1,by simp [step,ack_zero,List.headI]⟩
  | succ m ih =>
    induction n generalizing s with
    | zero =>
      obtain ⟨t,ht⟩ := ih 1 s
      refine ⟨t+1,?_⟩
      rw [Function.iterate_succ_apply,ack_succ_zero]
      simpa [step,List.headI] using ht
    | succ n inner =>
      obtain ⟨a,ha⟩ := inner (m :: s)
      obtain ⟨b,hb⟩ := ih (ack (m+1) n) s
      have first : step ((n+1) :: (m+1) :: s) = n :: (m+1) :: m :: s := by
        simp [step,List.headI]
      exact ⟨b+a+1,by rw [Function.iterate_succ_apply,first,Function.iterate_add_apply,
        ha,hb,ack_succ_succ]⟩

def run (p : ℕ × ℕ) (t : ℕ) := step^[t] [p.2,p.1]

lemma runPR : Primrec₂ run := by
  open Primrec in
    exact nat_iterate (h := fun _ => step) snd
      (list_cons.comp (snd.comp fst) (list_cons.comp (fst.comp fst) (const [])))
      (stepPR.comp snd).to₂

lemma computes : Computable₂ ack := by
  let P (p : ℕ × ℕ) (t : ℕ) := (run p t).length = 1
  have hp : ComputablePred (fun q : (ℕ × ℕ) × ℕ => P q.1 q.2) :=
    ⟨_,(Primrec.eq.comp (Primrec.list_length.comp runPR) (Primrec.const 1)).decide.to_comp⟩
  have ex (p : ℕ × ℕ) : ∃ t, P p t := by
    obtain ⟨t,ht⟩ := finish p.1 p.2 []
    exact ⟨t,by simp [P,run,ht]⟩
  have find := Computable.find (P := P) hp ex
  apply (Primrec.list_headI.to_comp.comp
    (runPR.to_comp.comp Computable.id find)).of_eq
  intro p
  obtain ⟨t,ht⟩ := finish p.1 p.2 []
  have le : Nat.find (ex p) ≤ t := Nat.find_min' (ex p) (by simp [P,run,ht])
  have single : (run p (Nat.find (ex p))).length = 1 := Nat.find_spec (ex p)
  obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp single
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm,Function.iterate_add_apply] at ht
  change step^[d] (run p (Nat.find (ex p))) = _ at ht
  rw [hy,Function.iterate_fixed (show step [y] = [y] by simp [step])] at ht
  change (run p (Nat.find (ex p))).headI = ack p.1 p.2
  rw [hy,ht]
  simp [List.headI]

/-- logic.diagonal.ackermann.proof. Uniform finite-arity levels, diagonal and stack search. -/
theorem certificate :
    (∀ k (f : Args k → ℕ), PR f → ∃ m, ∀ x, f x < ack m (Finset.univ.sup x)) ∧
    Computable₂ ack ∧ ¬ PR (k := 2) (fun x => ack (x 0) (x 1)) := by
  refine ⟨fun k f hf => ?_,computes,diagonal⟩
  obtain ⟨m,hm⟩ := levels hf
  exact ⟨m,fun x => hm x _ (fun j => Finset.le_sup (f := x) (Finset.mem_univ j))⟩
end Arche.Lessons.Undecidable.Ackermann
