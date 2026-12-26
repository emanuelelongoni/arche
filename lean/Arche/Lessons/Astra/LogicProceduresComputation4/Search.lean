import Arche.Lessons.Undecidable.Halting

namespace Arche.Lessons.Astra.LogicProceduresComputation4.Search

open Arche.Lessons.Undecidable.Universal

/-- The search returns the least failed test, regardless of its input. -/
def FirstFailure (P : Set ℕ) (e : ℕ) : Prop :=
  Partrec (φ e) ∧ (∀ x y, φ e x = φ e y) ∧
  ∀ x, (∀ n, n ∈ φ e x ↔ n ∉ P ∧ ∀ m < n, m ∈ P) ∧
    ((φ e x).Dom ↔ ∃ n, n ∉ P) ∧ (¬ (φ e x).Dom ↔ P = Set.univ)

private theorem search (P : Set ℕ) (h : ComputablePred (· ∈ P)) :
    ∃ e, FirstFailure P e := by
  classical
  let t : ℕ →. Bool := fun n => Part.some (decide (n ∉ P))
  have ht : Partrec (fun _ : ℕ => Nat.rfind t) :=
    Partrec.rfind (h.not.decide.comp Computable.snd).partrec
  obtain ⟨e,he⟩ := indexOfPart ht
  have eq (x : ℕ) : φ e x = Nat.rfind t := congrFun he x
  refine ⟨e, he.symm ▸ ht, fun x y => (eq x).trans (eq y).symm, fun x => ?_⟩
  rw [eq]
  have hd : (Nat.rfind t).Dom ↔ ∃ n, n ∉ P := by rw [Nat.rfind_dom]; simp [t]
  refine ⟨fun n => ?_, hd, ?_⟩
  · rw [Nat.mem_rfind]; simp [t]
  · rw [hd]
    simp [Set.eq_univ_iff_forall]

def goldbachTests : Set ℕ :=
  {n | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2*n+4}

private theorem primeTest : PrimrecPred Nat.Prime := by
  open Primrec in
    have hd : PrimrecRel (fun m n : ℕ => m ∣ n → m = 1) := by
      have h : PrimrecRel (fun m n : ℕ => ¬ n % m = 0 ∨ m = 1) :=
        PrimrecPred.or (Primrec.eq.comp (nat_mod.comp snd fst) (const 0)).not
          (Primrec.eq.comp fst (const 1))
      exact h.of_eq fun m n => by rw [← Nat.dvd_iff_mod_eq_zero, imp_iff_not_or]
    exact ((nat_le.comp (const 2) Primrec.id).and (hd.forall_lt.comp Primrec.id Primrec.id)).of_eq
      fun _ => Nat.prime_def_lt.symm

/-- For each possible first summand there is only one possible partner. -/
private theorem goldbachDecidable : ComputablePred (· ∈ goldbachTests) := by
  have hp : PrimrecRel (fun p t : ℕ => p.Prime ∧ (t-p).Prime) :=
    PrimrecPred.and (primeTest.comp Primrec.fst)
      (primeTest.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst))
  have ht : Primrec (fun n : ℕ => 2*n+4) := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 4)
  apply PrimrecPred.computablePred
  apply (hp.exists_lt.comp (Primrec.succ.comp ht) ht).of_eq
  intro n
  constructor
  · rintro ⟨p,hp',h₁,h₂⟩
    exact ⟨p,_,h₁,h₂,by omega⟩
  · rintro ⟨p,q,h₁,h₂,hpq⟩
    exact ⟨p, by omega, h₁, by rwa [show 2*n+4-p = q by omega]⟩

/-- The strong Goldbach statement, without asserting its truth. -/
def Goldbach : Prop :=
  ∀ k : ℕ, 2 < k → Even k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = k

private theorem all_tests : Goldbach ↔ goldbachTests = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  constructor
  · exact fun h n => h (2*n+4) (by omega) ⟨n+2, by omega⟩
  · rintro h k hk ⟨m, hm⟩
    obtain ⟨p,q,hp,hq,he⟩ := h (m-2)
    exact ⟨p,q,hp,hq,by omega⟩

/-- Goldbach is equivalent to nonhalting, with neither side assumed. The last two clauses
explain what a universal test would answer and rule out such a program. -/
theorem open_question :
    (∀ P : Set ℕ, ComputablePred (· ∈ P) → ∃ e, FirstFailure P e) ∧
    ComputablePred (· ∈ goldbachTests) ∧
    (∃ e, FirstFailure goldbachTests e ∧ (Goldbach ↔ ∀ x, ¬ (φ e x).Dom)) ∧
    (∀ H : ℕ × ℕ → Prop, (∀ e x, H (e,x) ↔ (φ e x).Dom) →
      ∀ P e, FirstFailure P e → ∀ x, ¬ H (e,x) ↔ P = Set.univ) ∧
    ¬ ComputablePred (fun p : ℕ × ℕ => (φ p.1 p.2).Dom) := by
  refine ⟨search, goldbachDecidable, ?_, ?_, Arche.Lessons.Undecidable.Halting.general⟩
  · obtain ⟨e,he⟩ := search _ goldbachDecidable
    refine ⟨e,he,all_tests.trans ⟨fun h x => (he.2.2 x).2.2.mpr h,
      fun h => (he.2.2 0).2.2.mp (h 0)⟩⟩
  · exact fun H h P e he x => (not_congr (h e x)).trans (he.2.2 x).2.2

end Arche.Lessons.Astra.LogicProceduresComputation4.Search
