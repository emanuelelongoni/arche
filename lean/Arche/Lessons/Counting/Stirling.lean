import Mathlib
import Arche.Lessons.Counting.Derangements

namespace Arche.Lessons.Counting.Stirling
noncomputable section
open scoped Classical
open Finset Function

abbrev Onto (n : ℕ) (B : Type) := {f : Fin n → B // Surjective f}

local instance (n : ℕ) : Finite (Setoid (Fin n)) :=
  Finite.of_injective (fun r => r.r) (by intro a b e; cases a; cases b; congr)

abbrev Parts (n k : ℕ) := {r : Setoid (Fin n) // Nat.card (Quotient r) = k}
def S (n k : ℕ) := Nat.card (Parts n k)

variable {n k : ℕ} {B : Type} [Fintype B]

def partition (f : Onto n B) : Parts n (Fintype.card B) :=
  ⟨Setoid.ker f.val, by
    rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ f.property),
      Nat.card_eq_fintype_card]⟩

def label (r : Parts n (Fintype.card B)) (e : Quotient r.val ≃ B) :
    {f : Onto n B // partition f = r} := by
  refine ⟨⟨fun i => e (Quotient.mk r.val i), e.surjective.comp Quotient.mk_surjective⟩,
    Subtype.ext ?_⟩
  apply Setoid.ext
  intro i j
  change e (Quotient.mk r.val i) = e (Quotient.mk r.val j) ↔ _
  rw [e.injective.eq_iff, Quotient.eq]

lemma labels (r : Parts n (Fintype.card B)) : Bijective (label (B := B) r) := by
  constructor
  · intro e d h
    ext q
    induction q using Quotient.inductionOn with
    | _ i => exact congrArg (fun f => f.val.val i) h
  · rintro ⟨f, hf⟩
    subst r
    exact ⟨Setoid.quotientKerEquivOfSurjective _ f.property, by
      apply Subtype.ext
      apply Subtype.ext
      funext i
      rfl⟩

lemma ontoCount (n : ℕ) (B : Type) [Fintype B] :
    Nat.card (Onto n B) = (Fintype.card B).factorial * S n (Fintype.card B) := by
  let _ := Fintype.ofFinite (Parts n (Fintype.card B))
  have fiber (r : Parts n (Fintype.card B)) :
      Fintype.card {f : Onto n B // partition f = r} = (Fintype.card B).factorial := by
    let _ := Fintype.ofFinite (Quotient r.val)
    have c : Fintype.card (Quotient r.val) = Fintype.card B := by
      rw [← Nat.card_eq_fintype_card]; exact r.property
    rw [← Fintype.card_congr (Equiv.ofBijective _ (labels r)),
      Fintype.card_equiv (Fintype.equivOfCardEq c), c]
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv partition),
    Fintype.card_sigma]
  simp only [fiber, sum_const, card_univ, smul_eq_mul, S, Nat.card_eq_fintype_card]
  exact mul_comm _ _

lemma missing (n k : ℕ) (t : Finset (Fin k)) :
    Nat.card {f : Fin n → Fin k // ∀ i ∈ t, ∀ x, f x ≠ i} = (k-t.card)^n := by
  let e : (Fin n → {i // i ∉ t}) ≃
      {f : Fin n → Fin k // ∀ i ∈ t, ∀ x, f x ≠ i} :=
    { toFun := fun f => ⟨fun x => (f x).val, fun _ hi x h => (f x).property (by rw [show (f x).val = _ from h]; exact hi)⟩
      invFun := fun f x => ⟨f.val x, fun h => f.property _ h x rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]

/-- comb.count.stirling.proof (a). Label the quotient blocks and exclude missed labels. -/
theorem surjections (n k : ℕ) :
    Nat.card (Onto n (Fin k)) = k.factorial * S n k ∧
    (k.factorial : ℤ) * S n k =
      ∑ j ∈ range (k+1), (-1 : ℤ)^j * k.choose j * ↑((k-j)^n : ℕ) := by
  have count := ontoCount n (Fin k)
  rw [Fintype.card_fin] at count
  refine ⟨count, ?_⟩
  have e := Derangements.avoid k (fun i (f : Fin n → Fin k) => ∀ x, f x ≠ i)
    (fun j => (k-j)^n) (missing n k)
  simp only [not_forall, ne_eq, not_not] at e
  change (Nat.card (Onto n (Fin k)) : ℤ) = _ at e
  rw [count, Nat.cast_mul] at e
  rw [e]
  apply sum_congr rfl
  intros
  ring


def imageOf (f : Fin n → B) := univ.image f

omit [Fintype B] in
lemma memImage (f : Fin n → B) (b : B) : b ∈ imageOf f ↔ ∃ i, f i = b := by
  simp [imageOf]

omit [Fintype B] in
lemma exactImage (n : ℕ) (t : Finset B) :
    Nat.card {f : Fin n → B // imageOf f = t} = t.card.factorial * S n t.card := by
  let e : Onto n t → {f : Fin n → B // imageOf f = t} := fun f =>
    ⟨fun i => (f.val i).val, by
      ext b
      rw [memImage]
      constructor
      · rintro ⟨i,rfl⟩
        exact (f.val i).property
      · intro hb
        obtain ⟨i,hi⟩ := f.property ⟨b,hb⟩
        exact ⟨i, congrArg Subtype.val hi⟩⟩
  have bij : Bijective e := by
    constructor
    · intro f g h
      exact Subtype.ext (funext fun i => Subtype.ext (congrArg (fun z => z.val i) h))
    · rintro ⟨f,h⟩
      subst t
      refine ⟨⟨fun i => ⟨f i, (memImage _ _).mpr ⟨i,rfl⟩⟩, ?_⟩, rfl⟩
      rintro ⟨b,hb⟩
      obtain ⟨i,hi⟩ := (memImage _ _).mp hb
      exact ⟨i, Subtype.ext hi⟩
  rw [← Nat.card_congr (Equiv.ofBijective e bij),
    ontoCount, Fintype.card_coe]

lemma allMaps (m n : ℕ) :
    m^n = ∑ k ∈ range (n+1), S n k * m.descFactorial k := by
  have sorted : m^n = ∑ k ∈ range (m+1), S n k * m.descFactorial k := by
    calc
      _ = Fintype.card (Fin n → Fin m) := by simp
      _ = ∑ t : Finset (Fin m), t.card.factorial * S n t.card := by
        rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv imageOf), Fintype.card_sigma]
        apply sum_congr rfl
        intro t _
        rw [← Nat.card_eq_fintype_card, exactImage]
      _ = _ := by
        have E := sum_powerset_apply_card (x := (univ : Finset (Fin m)))
          (fun k => k.factorial * S n k)
        simp only [powerset_univ, card_univ, Fintype.card_fin, smul_eq_mul] at E
        rw [E]
        apply sum_congr rfl
        intro k _
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        ring
  rw [sorted]
  rcases le_total m n with h|h
  · apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro k _ hk
    simp [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_eq_zero_of_lt
      (show m < k by simp at hk; omega)]
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro k _ hk
    have z : IsEmpty (Onto n (Fin k)) := by
      refine ⟨fun f => ?_⟩
      have := Fintype.card_le_of_surjective f.val f.property
      simp at this hk
      omega
    have q := (surjections n k).1
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero] at q
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    rw [← mul_assoc, mul_comm (S n k), ← q, zero_mul]

open Polynomial in
/-- comb.count.stirling.proof (b). Compare the polynomials on all natural inputs. -/
theorem powers (n : ℕ) :
    (X : ℤ[X])^n = ∑ k ∈ range (n+1), C (S n k : ℤ) * descPochhammer ℤ k := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono
  rintro _ ⟨m,rfl⟩
  simp only [Set.mem_ofPred_eq, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
    descPochhammer_eval_eq_descFactorial]
  exact_mod_cast allMaps m n


-- Label the distinguished block b. The remaining image either lacks b or is full.
lemma removePoint (n k : ℕ) (b : Fin (k+1)) :
    Fintype.card {f : Onto (n+1) (Fin (k+1)) // f.val 0 = b} =
      k.factorial * S n k + (k+1).factorial * S n (k+1) := by
  let T := (univ : Finset (Fin (k+1))).erase b
  let P (f : Fin n → Fin (k+1)) := imageOf f = T
  let Q (f : Fin n → Fin (k+1)) := imageOf f = univ
  have split (f : Fin n → Fin (k+1)) :
      Surjective (Fin.cons b f : Fin (n+1) → Fin (k+1)) ↔ P f ∨ Q f := by
    constructor
    · intro H
      have other (y : Fin (k+1)) (hy : y ≠ b) : y ∈ imageOf f := by
        obtain ⟨i,hi⟩ := H y
        cases i using Fin.cases with
        | zero => simp at hi; exact (hy hi.symm).elim
        | succ i => exact (memImage _ _).mpr ⟨i, by simpa using hi⟩
      by_cases a : b ∈ imageOf f
      · right
        exact eq_univ_of_forall (fun y => if e : y = b then e.symm ▸ a else other y e)
      · left
        unfold P T
        ext y
        by_cases e : y = b
        · simp [e,a]
        · simp [e,other y e]
    · intro H y
      by_cases e : y = b
      · exact ⟨0, by simp [e]⟩
      have mem : y ∈ imageOf f := by
        rcases H with h|h
        · rw [show imageOf f = T from h]; simp [T,e]
        · rw [show imageOf f = univ from h]; simp
      obtain ⟨i,hi⟩ := (memImage _ _).mp mem
      exact ⟨i.succ, by simpa using hi⟩
  let e : {f : Fin n → Fin (k+1) // P f ∨ Q f} ≃
      {f : Onto (n+1) (Fin (k+1)) // f.val 0 = b} :=
    { toFun := fun f => ⟨⟨Fin.cons b f.val, (split _).mpr f.property⟩, by simp⟩
      invFun := fun f => ⟨fun i => f.val.val i.succ, (split _).mp (by
        have E : (Fin.cons b (fun i : Fin n => f.val.val i.succ) : Fin (n+1) → Fin (k+1)) = f.val.val := by
          funext i
          cases i using Fin.cases <;> simp [f.property]
        rw [E]
        exact f.val.property)⟩
      left_inv := fun f => by ext; simp
      right_inv := fun f => by
        apply Subtype.ext
        apply Subtype.ext
        funext i
        cases i using Fin.cases <;> simp [f.property] }
  have dis : Disjoint (univ.filter P) (univ.filter Q) := by
    rw [disjoint_left]
    intro f hp hq
    have d : T = (univ : Finset (Fin (k+1))) :=
      (show imageOf f = T from (mem_filter.mp hp).2).symm.trans (mem_filter.mp hq).2
    have : b ∈ T := d.symm ▸ mem_univ b
    simp [T] at this
  have ct : T.card = k := by simp [T, card_erase_of_mem]
  have A := exactImage n T
  have B' := exactImage n (univ : Finset (Fin (k+1)))
  rw [ct, Nat.card_eq_fintype_card, Fintype.card_subtype] at A
  rw [card_univ, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_subtype] at B'
  rw [← Fintype.card_congr e, Fintype.card_subtype, filter_or, card_union_of_disjoint dis]
  exact congrArg₂ (· + ·) A B'

/-- comb.count.stirling.proof (c). Delete the distinguished point, then forget labels. -/
theorem recurrence (n k : ℕ) :
    S (n+1) (k+1) = S n k + (k+1)*S n (k+1) := by
  have c := (surjections (n+1) (k+1)).1
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr
    (Equiv.sigmaFiberEquiv (fun f : Onto (n+1) (Fin (k+1)) => f.val 0)),
    Fintype.card_sigma] at c
  simp only [removePoint, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at c
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (k+1))
  rw [← c, Nat.factorial_succ]
  ring


abbrev Map32 := Fin 3 → Fin 2

def cut (f : Map32) :=
  (f 0 ≠ f 1 ∧ f 1 = f 2) ∨ (f 0 = f 1 ∧ f 1 ≠ f 2)

def skipped (f : Map32) := f 0 = f 2 ∧ f 0 ≠ f 1

/-- comb.count.false-surjections.witness. The two cuts omit the alternating maps. -/
theorem counterexample :
    2 * Nat.choose 2 1 = 4 ∧ Fintype.card Map32 = 8 ∧
    Nat.card {f : Map32 // ¬ Surjective f} = 2 ∧ Nat.card (Onto 3 (Fin 2)) = 6 ∧
    (∀ f : Map32, (Surjective f ∧ ¬ cut f) ↔ skipped f) ∧
    Nat.card {f : Map32 // skipped f} = 2 ∧ S 3 2 = 3 ∧ 2 * S 3 2 = 6 := by
  have all : Fintype.card Map32 = 8 := by simp [Map32]
  have bad : Nat.card {f : Map32 // ¬ Surjective f} = 2 := by
    have e : Fin 2 ≃ {f : Map32 // ¬ Surjective f} :=
      { toFun := fun b => ⟨fun _ => b, by
          intro h
          obtain ⟨i,hi⟩ := h (b+1)
          change b = b+1 at hi
          fin_cases b <;> revert hi <;> decide⟩
        invFun := fun f => f.val 0
        left_inv := fun _ => rfl
        right_inv := fun f => by
          apply Subtype.ext
          funext i
          change f.val 0 = f.val i
          by_contra ne
          apply f.property
          intro b
          have d : ∀ a c y : Fin 2, a ≠ c → a = y ∨ c = y := by decide
          exact (d _ _ b ne).elim (fun h => ⟨0,h⟩) (fun h => ⟨i,h⟩) }
    rw [← Nat.card_congr e]; simp
  have six : Nat.card (Onto 3 (Fin 2)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, all] at bad
    unfold Onto
    rw [← Nat.card_eq_fintype_card (α := {f : Map32 // Surjective f})] at bad
    change 8 - Nat.card {f : Fin 3 → Fin 2 // Surjective f} = 2 at bad
    omega
  have missed : ∀ f : Map32, (Surjective f ∧ ¬ cut f) ↔ skipped f := by
    unfold Surjective cut skipped Map32
    decide
  have two : Nat.card {f : Map32 // skipped f} = 2 := by
    let P (f : Map32) := f 0 = f 2 ∧ f 0 ≠ f 1
    change Nat.card {f : Map32 // P f} = 2
    rw [Nat.card_eq_fintype_card]
    unfold P Map32
    decide
  have c := (surjections 3 2).1
  rw [six, show Nat.factorial 2 = 2 by decide] at c
  exact ⟨by decide, all, bad, six, missed, two, by omega, c.symm⟩

/-- comb.count.stirling.proof. Parts (a), (b) and (c) together. -/
theorem stirling (n k : ℕ) :
    (Nat.card (Onto n (Fin k)) = k.factorial * S n k ∧
     (k.factorial : ℤ) * S n k =
       ∑ j ∈ range (k+1), (-1 : ℤ)^j * k.choose j * ↑((k-j)^n : ℕ)) ∧
    ((Polynomial.X : Polynomial ℤ)^n =
      ∑ j ∈ range (n+1), Polynomial.C (S n j : ℤ) * descPochhammer ℤ j) ∧
    S (n+1) (k+1) = S n k + (k+1)*S n (k+1) :=
  ⟨surjections n k, powers n, recurrence n k⟩

end
end Arche.Lessons.Counting.Stirling
