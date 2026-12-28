import Mathlib

/-! Count the two possible common signs of the product of the linear factors.
Read from the right. A zero switches the required sign, while a free place
is permitted only when the required sign is positive. Thus after a free
place zeros come in pairs, except possibly at an end. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsPolytopes1.CurvesCount

open Finset

variable {n : ℕ}

/-- Sign at a free position of a monic polynomial with the indicated roots. -/
def polarity (S : Finset (Fin n)) (j : Fin n) : ℝ :=
  ∏ i ∈ S, if j < i then (-1 : ℝ) else 1

def patterns (n d : ℕ) (r : ℝ) : Set (Finset (Fin n)) :=
  {S | S.card = d ∧ ∀ j ∉ S, polarity S j = r}

def old (S : Finset (Fin n)) := S.image Fin.castSucc
def mark (S : Finset (Fin n)) := insert (Fin.last n) (old S)

@[simp] lemma old_mem (S : Finset (Fin n)) (j : Fin n) : j.castSucc ∈ old S ↔ j ∈ S := by
  simp [old]

@[simp] lemma old_last (S : Finset (Fin n)) : Fin.last n ∉ old S := by
  intro h
  obtain ⟨i, _, e⟩ := mem_image.mp h
  exact (Fin.castSucc_lt_last i).ne e

lemma cases_last (S : Finset (Fin (n+1))) :
    ∃ T : Finset (Fin n), S = old T ∨ S = mark T := by
  let T : Finset (Fin n) := univ.filter fun i => i.castSucc ∈ S
  refine ⟨T, ?_⟩
  by_cases h : Fin.last n ∈ S
  · right
    ext i
    cases i using Fin.lastCases with
    | last => simp [mark, h]
    | cast j => simp [mark, T, (Fin.castSucc_lt_last j).ne]
  · left
    ext i
    cases i using Fin.lastCases <;> simp [T, h]

lemma old_inj : Function.Injective (@old n) := by
  intro S T h
  ext i
  rw [← old_mem, h, old_mem]

lemma mark_inj : Function.Injective (@mark n) := by
  intro S T h
  apply old_inj
  simpa [mark] using congrArg (fun A => A.erase (Fin.last n)) h

lemma old_sign (S : Finset (Fin n)) (j : Fin n) :
    polarity (old S) j.castSucc = polarity S j := by
  rw [polarity, old, prod_image Fin.castSucc_injective.injOn]
  simp [polarity]

lemma at_last (S : Finset (Fin n)) : polarity (old S) (Fin.last n) = 1 := by
  exact prod_eq_one fun i _ => ite_eq_right (not_lt.mpr (Fin.le_last i))

lemma old_iff (S : Finset (Fin n)) (d : ℕ) (r : ℝ) :
    old S ∈ patterns (n + 1) d r ↔ r = 1 ∧ S ∈ patterns n d r := by
  have hc : (old S).card = S.card := card_image_of_injective _ Fin.castSucc_injective
  constructor
  · rintro ⟨h, a⟩
    refine ⟨(a _ (old_last S)).symm.trans (at_last S), hc.symm.trans h, fun i hi => ?_⟩
    rw [← old_sign]
    exact a _ (by simpa)
  · rintro ⟨rfl, h, a⟩
    refine ⟨hc.trans h, fun i hi => ?_⟩
    cases i using Fin.lastCases with
    | last => exact at_last S
    | cast j => exact (old_sign S j).trans (a j (by simpa using hi))

lemma mark_iff (S : Finset (Fin n)) (d : ℕ) (r : ℝ) :
    mark S ∈ patterns (n + 1) (d + 1) r ↔ S ∈ patterns n d (-r) := by
  have hc : (old S).card = S.card := card_image_of_injective _ Fin.castSucc_injective
  have sign (i : Fin n) : polarity (mark S) i.castSucc = -polarity S i := by
    rw [polarity, mark, prod_insert (old_last S), ite_eq_left (Fin.castSucc_lt_last i),
      neg_one_mul, ← old_sign]
    rfl
  have sz : (mark S).card = S.card + 1 := by rw [mark, card_insert_of_notMem (old_last _), hc]
  constructor
  · rintro ⟨h, a⟩
    refine ⟨by omega, fun i hi => ?_⟩
    have v := a i.castSucc (by simp [mark, (Fin.castSucc_lt_last i).ne, hi])
    rw [sign] at v
    exact neg_eq_iff_neg_eq.mp v
  · rintro ⟨h, a⟩
    refine ⟨by omega, fun i hi => ?_⟩
    cases i using Fin.lastCases with
    | last => simp [mark] at hi
    | cast j =>
      rw [sign, a j (by intro e; exact hi (mem_insert_of_mem ((old_mem _ _).mpr e))), neg_neg]

abbrev count (n d : ℕ) (r : ℝ) := (patterns n d r).ncard

lemma positive (n d : ℕ) :
    count (n+1) (d+1) 1 = count n (d+1) 1 + count n d (-1) := by
  have eq : patterns (n+1) (d+1) 1 =
      old '' patterns n (d+1) 1 ∪ mark '' patterns n d (-1) := by
    ext S
    constructor
    · intro h
      obtain ⟨T, rfl|rfl⟩ := cases_last S
      · exact Or.inl ⟨T, ((old_iff _ _ _).mp h).2, rfl⟩
      · exact Or.inr ⟨T, (mark_iff _ _ _).mp h, rfl⟩
    · rintro (⟨T,h,rfl⟩|⟨T,h,rfl⟩)
      · exact (old_iff _ _ _).mpr ⟨rfl, h⟩
      · exact (mark_iff _ _ _).mpr h
  have dis : Disjoint (old '' patterns n (d+1) 1) (mark '' patterns n d (-1)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨S, _, rfl⟩ ⟨T, _, he⟩
    exact old_last S (he ▸ (mem_insert_self (Fin.last n) (old T) : Fin.last n ∈ mark T))
  rw [count, eq, Set.ncard_union_eq dis, Set.ncard_image_of_injective _ old_inj,
    Set.ncard_image_of_injective _ mark_inj]

lemma negative (n d : ℕ) : count (n+1) (d+1) (-1) = count n d 1 := by
  have eq : patterns (n+1) (d+1) (-1) = mark '' patterns n d 1 := by
    ext S
    constructor
    · intro h
      obtain ⟨T, rfl|rfl⟩ := cases_last S
      · have := ((old_iff _ _ _).mp h).1
        norm_num at this
      · exact ⟨T, by simpa using (mark_iff _ _ _).mp h, rfl⟩
    · rintro ⟨T,h,rfl⟩
      exact (mark_iff _ _ _).mpr (by simpa)
  rw [count, eq, Set.ncard_image_of_injective _ mark_inj]
