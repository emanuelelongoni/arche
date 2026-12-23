import Mathlib

namespace Arche.Lessons.Colourings.CycleColourings

open Finset
open scoped Fin.CommRing
open scoped Classical
noncomputable section

-- A path colouring is built one vertex at a time, retaining both endpoints.
structure Paths (q : ℕ) where
  T : Type
  fin : Fintype T
  first : T → Fin q
  last : T → Fin q

attribute [instance] Paths.fin
variable {q : ℕ}

def extend (p : Paths q) : Paths q where
  T := Σ x : p.T, {y : Fin q // y ≠ p.last x}
  fin := inferInstance
  first x := p.first x.1
  last x := x.2.val

def paths (q : ℕ) : ℕ → Paths q
  | 0 => ⟨Fin q,inferInstance,id,id⟩
  | m+1 => extend (paths q m)

abbrev closed (p : Paths q) := {x : p.T // p.last x ≠ p.first x}
abbrev equalEnds (p : Paths q) := {x : p.T // p.last x = p.first x}
def count (q m : ℕ) : ℤ := Fintype.card (closed (paths q m))

lemma pathCount (q m : ℕ) : (Fintype.card (paths q m).T : ℤ) = q * ((q : ℤ)-1)^m := by
  induction m with
  | zero => simp [paths]; exact Fintype.card_fin _
  | succ m ih =>
    rw [paths]
    change (Fintype.card (Σ x : (paths q m).T, {y : Fin q // y ≠ (paths q m).last x}) : ℤ) = _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin,
      sum_const,card_univ,smul_eq_mul,Nat.cast_mul,ih]
    by_cases h : q = 0
    · simp [h]
    rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,pow_succ,mul_assoc]

lemma contract (p : Paths q) : Fintype.card (equalEnds (extend p)) = Fintype.card (closed p) := by
  let f : closed p → equalEnds (extend p) := fun x =>
    ⟨⟨x.val,⟨p.first x.val,x.property.symm⟩⟩,rfl⟩
  symm
  refine Fintype.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro x y h
    exact Subtype.ext (congrArg (fun z : equalEnds (extend p) => z.val.1) h)
  · rintro ⟨⟨x,⟨y,hy⟩⟩,eq⟩
    change y = p.first x at eq
    subst y
    exact ⟨⟨x,hy.symm⟩,rfl⟩

lemma deletion (q m : ℕ) : count q (m+1) = q * ((q : ℤ)-1)^(m+1) - count q m := by
  let p := paths q (m+1)
  have split : Fintype.card (closed p) + Fintype.card (equalEnds p) = Fintype.card p.T := by
    unfold closed equalEnds
    rw [Fintype.card_subtype,Fintype.card_subtype,add_comm,card_filter_add_card_filter_not,card_univ]
  have h := congrArg (Nat.cast : ℕ → ℤ) split
  rw [Nat.cast_add,show Fintype.card (equalEnds p) = _ from contract (paths q m),
    show (Fintype.card p.T : ℤ) = _ from pathCount q (m+1)] at h
  exact eq_sub_of_add_eq h

def P (n : ℕ) (z : ℤ) := (z-1)^n + (-1)^n*(z-1)

lemma formula (q m : ℕ) (hm : 2 ≤ m) : count q m = P (m+1) q := by
  induction m,hm using Nat.le_induction with
  | base =>
    have zero : count q 0 = 0 := by
      simp [count,closed,paths]
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun x => x.property rfl⟩
    have triangle : count q 2 = q * ((q : ℤ)-1) * (q-2) := by
      rw [deletion,deletion,zero]; ring
    rw [triangle]; unfold P; ring
  | succ m _ ih =>
    rw [deletion,ih]
    unfold P
    rw [pow_succ _ (m+1),pow_succ (-1 : ℤ) (m+1)]
    ring

-- Edge i runs from i to i+1 modulo n when its bit is true.
-- In a directed circuit every used edge continues through its terminal
-- vertex, and has a predecessor through its initial vertex. On a
-- two-regular graph this means the two incident bits agree at every
-- visited vertex, and either both incident edges are used or neither is.
def circuit {n : ℕ} [NeZero n] (d : Fin n → Bool) :=
  ∃ S : Finset (Fin n), S.Nonempty ∧ ∀ i : Fin n,
    (i ∈ S ↔ i+1 ∈ S) ∧ (i ∈ S → d i = d (i+1))

lemma around {n : ℕ} [NeZero n] (d : Fin n → Bool) :
    circuit d ↔ ∃ b, d = fun _ => b := by
  constructor
  · rintro ⟨S,⟨i,hi⟩,h⟩
    refine ⟨d i,?_⟩
    have step (k : ℕ) : i + (k : Fin n) ∈ S ∧ d (i+k) = d i := by
      induction k with
      | zero => simpa using hi
      | succ k ih =>
        rw [Nat.cast_succ,← add_assoc]
        exact ⟨(h _).1.mp ih.1,((h _).2 ih.1).symm.trans ih.2⟩
    funext j
    simpa using (step (j-i).val).2
  · rintro ⟨b,rfl⟩
    exact ⟨univ,univ_nonempty,by simp⟩

def orientations (n : ℕ) [NeZero n] := Fintype.card {d : Fin n → Bool // ¬circuit d}

lemma direct (n : ℕ) [NeZero n] : orientations n = 2^n-2 := by
  have two : Fintype.card {d : Fin n → Bool // circuit d} = 2 := by
    let f : Bool → {d : Fin n → Bool // circuit d} :=
      fun b => ⟨fun _ => b,(around _).mpr ⟨b,rfl⟩⟩
    have bij : Function.Bijective f := by
      constructor
      · exact fun _ _ h => congrFun (congrArg Subtype.val h) 0
      · rintro ⟨d,h⟩
        obtain ⟨b,rfl⟩ := (around d).mp h
        exact ⟨b,rfl⟩
    rw [← Fintype.card_congr (Equiv.ofBijective f bij),Fintype.card_bool]
  unfold orientations
  rw [Fintype.card_subtype_compl,two,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

/-- x.comb.chromatic.cycle.solution. The signed evaluation is the
orientation count by the cited reciprocity theorem. -/
theorem cycle (m : ℕ) (hm : 2 ≤ m) :
    (∀ q, count q m = P (m+1) q) ∧
    (-1 : ℤ)^(m+1)*P (m+1) (-1) = 2^(m+1)-2 ∧
    orientations (m+1) = 2^(m+1)-2 := by
  refine ⟨fun q => formula q m hm,?_,direct _⟩
  unfold P
  rw [mul_add,← mul_pow,← mul_assoc,← mul_pow]
  norm_num
  ring
end

end Arche.Lessons.Colourings.CycleColourings
