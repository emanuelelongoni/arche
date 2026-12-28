import Arche.Lessons.Astra.LinearPslSimple1.Small
import Arche.Lessons.CertFour.LinBasics.Centre

open scoped MatrixGroups
open Finset Arche.Lessons.CertFour.LinBasics.Centre

namespace Arche.Lessons.Astra.LinearPslSimple1.Orders

variable {F : Type*} [Field F] [Finite F] {n q : ℕ}

def gl (n q : ℕ) := ∏ i ∈ range n, (q^n - q^i)
def ord (n q : ℕ) := gl n q / (q-1) / Nat.gcd n (q-1)

theorem formula (F : Type*) [Field F] [Finite F] (hn : 2 ≤ n) :
    Nat.card PSL(n,F) = Nat.card SL(n,F) / Nat.gcd n (Nat.card F-1) ∧
    Nat.card PSL(n,F) = ord n (Nat.card F) := by
  let := Fintype.ofFinite F
  have : NeZero n := ⟨by omega⟩
  have h : Nat.card PSL(n,F) * Nat.card (Subgroup.center SL(n,F)) = Nat.card SL(n,F) :=
    (Subgroup.center SL(n,F)).index_mul_card
  rw [((byTransvections F n (by omega)).2.2 inferInstance).2] at h
  have hp : 0 < Nat.gcd n (Nat.card F-1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have e := congrArg (fun k => k / Nat.gcd n (Nat.card F-1)) h
  rw [Nat.mul_div_cancel _ hp] at e
  refine ⟨e, e.trans ?_⟩
  rw [Matrix.card_SL_field, ← Nat.card_eq_fintype_card]
  unfold ord gl
  rw [← Fin.prod_univ_eq_prod_range]

lemma step (n q : ℕ) : gl (n+1) q = (q^(n+1)-1) * (q^n * gl n q) := by
  unfold gl
  rw [prod_range_succ',pow_zero]
  simp_rw [pow_succ' q, ← Nat.mul_sub_left_distrib]
  rw [prod_mul_distrib,prod_const,card_range,mul_comm]

lemma two (hq : 2 ≤ q) : ord 2 q = q*(q^2-1) / Nat.gcd 2 (q-1) := by
  unfold ord
  rw [step 1, show gl 1 q = q-1 by simp [gl],pow_one,← mul_assoc,mul_comm (_ - 1) q,
    Nat.mul_div_cancel _ (by omega)]

lemma three (hq : 2 ≤ q) :
    ord 3 q = q^3*(q^3-1)*(q^2-1) / Nat.gcd 3 (q-1) := by
  unfold ord
  rw [step 2, step 1, show gl 1 q = q-1 by simp [gl],pow_one]
  congr 1
  apply Nat.div_eq_of_eq_mul_left (by omega)
  ring

lemma largeThree (hq : 5 ≤ q) : 124000 ≤ ord 3 q := by
  rw [three (by omega),Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left _ (by decide))]
  calc
    _ ≤ 124000 * 3 := Nat.mul_le_mul_left _ (Nat.gcd_le_left _ (by decide))
    _ = 5^3*(5^3-1)*(5^2-1) := by decide
    _ ≤ _ := by gcongr

lemma largeFour (hn : 4 ≤ n) (hq : 2 ≤ q) : 20160 ≤ ord n q := by
  have h : gl 4 q ≤ gl n q := by
    refine le_trans (b := ∏ i ∈ range 4, (q^n-q^i)) ?_ ?_
    · unfold gl
      gcongr
    · apply prod_le_prod_of_subset_of_one_le₀ (range_mono hn) (by simp)
      intro i hi _
      have := Nat.pow_lt_pow_right (by omega : 1 < q) (mem_range.mp hi)
      omega
  have m : gl 4 q = q^6*(q^4-1)*(q^3-1)*(q+1)*(q-1)*(q-1) := by
    rw [step 3,step 2,step 1,show gl 1 q = q-1 by simp [gl],pow_one,
      show q^2-1 = (q+1)*(q-1) by
        rw [Nat.mul_sub_left_distrib, mul_one, add_mul, one_mul, sq]; omega]
    ring
  unfold ord
  rw [Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left _ (by omega)),
    Nat.le_div_iff_mul_le (by omega)]
  refine le_trans ?_ h
  rw [m]
  have le := Nat.gcd_le_right n (show 0 < q-1 by omega)
  rw [show 20160 = 2^6*(2^4-1)*(2^3-1)*(2+1) by decide]
  gcongr

lemma largeTwo (hq : 17 ≤ q) : 2448 ≤ ord 2 q := by
  rw [two (by omega),Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left _ (by decide))]
  calc
    _ ≤ 2448 * 2 := Nat.mul_le_mul_left _ (Nat.gcd_le_left _ (by decide))
    _ = 17*(17^2-1) := by decide
    _ ≤ _ := by gcongr

lemma parity (hq : 2 ≤ q) :
    Nat.gcd 2 (q-1) = if q % 2 = 0 then 1 else 2 := by
  rw [Nat.gcd_rec]
  split
  · rw [show (q-1)%2 = 1 by omega]; rfl
  · rw [show (q-1)%2 = 0 by omega]; rfl

def table : List (ℕ × ℕ × ℕ) :=
  [(2,4,60),(2,5,60),(2,7,168),(2,8,504),(2,9,360),(2,11,660),(2,13,1092),
   (3,2,168),(3,3,5616),(3,4,20160),(4,2,20160)]

def below : List (ℕ × ℕ) :=
  [(2,4),(2,5),(2,7),(3,2),(2,9),(2,8),(2,11),(2,13)]

lemma entries : ∀ t ∈ table, 2 ≤ t.1 ∧ (t.1 = 2 → 4 ≤ t.2.1) ∧ ord t.1 t.2.1 = t.2.2 := by
  decide +kernel

lemma eight : below.map (fun t => ord t.1 t.2) = [60,60,168,168,360,504,660,1092] ∧
    (table.map (·.2.2)).count 20160 = 2 ∧ Nat.factorial 8 / 2 = 20160 ∧
    ord 2 16 = 4080 ∧ ord 2 17 = 2448 := by decide +kernel

theorem tabulated {m : ℕ} (h : (n,Nat.card F,m) ∈ table) :
    Nat.card PSL(n,F) = m ∧ IsSimpleGroup PSL(n,F) := by
  obtain ⟨hn,hq,hm⟩ := entries _ h
  refine ⟨(formula F hn).2.trans hm, Shared.simple hn ?_⟩
  intro h2
  have : 4 ≤ Nat.card F := hq h2
  omega

lemma smallTwo : ∀ q : Fin 17, 4 ≤ q.val → IsPrimePow q.val →
    (ord 2 q.val < 2000 ↔ (2,q.val) ∈ below) := by decide +kernel

theorem classify (F : Type*) [Field F] [Finite F] (hn : 2 ≤ n) :
    (Nat.card PSL(n,F) < 2000 ∧ IsSimpleGroup PSL(n,F)) ↔ (n,Nat.card F) ∈ below := by
  let := Fintype.ofFinite F
  have pp : IsPrimePow (Nat.card F) := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.isPrimePow_card F
  have hq : 2 ≤ Nat.card F := pp.two_le
  rw [(formula F hn).2]
  constructor
  · rintro ⟨lt,hs⟩
    rcases hn.eq_or_lt with e|gt
    · subst n
      have big : 4 ≤ Nat.card F := by
        by_contra! hl
        exact Small.bad (by omega) hs
      have ub : Nat.card F < 17 := by
        by_contra! hu
        have := largeTwo hu
        omega
      exact (smallTwo ⟨Nat.card F,ub⟩ big pp).mp lt
    · by_cases e : n = 3
      · subst n
        have ub : Nat.card F < 5 := by
          by_contra! hu
          have := largeThree hu
          omega
        generalize Nat.card F = q at hq ub lt ⊢
        interval_cases q
        · decide
        · exact absurd lt (by decide +kernel)
        · exact absurd lt (by decide +kernel)
      · have := largeFour (by omega : 4 ≤ n) hq
        omega
  · intro h
    have all : ∀ t ∈ below, ord t.1 t.2 < 2000 ∧ (t.1 = 2 → 4 ≤ t.2) := by decide +kernel
    obtain ⟨lt,hg⟩ := all _ h
    refine ⟨lt,Shared.simple hn ?_⟩
    intro h2
    have : 4 ≤ Nat.card F := hg h2
    omega

lemma increasing {r : ℕ} (hq : 2 ≤ q) (hr : q < r) (same : q % 2 = r % 2) :
    ord 2 q < ord 2 r := by
  rw [two hq,two (by omega),parity hq,parity (by omega),same]
  have hsq : 4 ≤ r^2 := by nlinarith
  have hp : 2 ≤ r^2-1 := by omega
  have inc : q*(q^2-1)+2 ≤ r*(r^2-1) := by
    calc
      _ ≤ q*(r^2-1) + (r^2-1) := by gcongr
      _ = (q+1)*(r^2-1) := by ring
      _ ≤ _ := by gcongr; omega
  split <;> omega

theorem orders (F : Type*) [Field F] [Finite F] (hn : 2 ≤ n) :
    Nat.card PSL(n,F) = Nat.card SL(n,F) / Nat.gcd n (Nat.card F-1) ∧
    Nat.card PSL(2,F) = Nat.card F * (Nat.card F ^ 2 - 1) / Nat.gcd 2 (Nat.card F-1) ∧
    below.map (fun t => ord t.1 t.2) = [60,60,168,168,360,504,660,1092] ∧
    (table.map (·.2.2)).count 20160 = 2 ∧ Nat.factorial 8 / 2 = 20160 ∧
    (∀ m, (n,Nat.card F,m) ∈ table → Nat.card PSL(n,F) = m ∧ IsSimpleGroup PSL(n,F)) ∧
    ((Nat.card PSL(n,F) < 2000 ∧ IsSimpleGroup PSL(n,F)) ↔ (n,Nat.card F) ∈ below) :=
  ⟨(formula F hn).1, ((formula F (le_refl 2)).2).trans (two (Nat.succ_le_of_lt
    (Finite.one_lt_card_iff_nontrivial.mpr inferInstance))), eight.1, eight.2.1,
    eight.2.2.1, fun _ h => tabulated h,classify F hn⟩

end Arche.Lessons.Astra.LinearPslSimple1.Orders
