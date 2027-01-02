import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopChoicesClassesPaperRings1.Ring

variable {m : ℕ}
abbrev Signs (m : ℕ) := Fin (m+1) → ℤˣ

/-- b i is -1 when strip i is turned. Joint i joins strip i to its cyclic successor. -/
def turn (b e : Signs m) : Signs m :=
  fun i => b i * b (finRotate (m+1) i) * e i

def negatives (e : Signs m) := (Finset.univ.filter fun i => e i = -1).card

lemma square (u : ℤˣ) : u*u = 1 := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> rfl

lemma invariant (b e : Signs m) : ∏ i, turn b e i = ∏ i, e i := by
  unfold turn
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Equiv.prod_comp,square,one_mul]

lemma last_agrees {e f : Signs m} (h : ∏ i, e i = ∏ i, f i)
    (pre : ∀ i : Fin m, e i.castSucc = f i.castSucc) : e = f := by
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc f,funext pre] at h
  exact funext (Fin.lastCases (mul_left_cancel h) pre)

lemma reachable (e f : Signs m) :
    (∃ b, turn b e = f) ↔ ∏ i, e i = ∏ i, f i := by
  constructor
  · rintro ⟨b,rfl⟩
    exact (invariant b e).symm
  intro eq
  let b : Signs m := Fin.induction (motive := fun _ => ℤˣ) 1
    (fun i z => z * e i.castSucc * f i.castSucc)
  refine ⟨b,last_agrees ((invariant b e).trans eq) ?_⟩
  intro i
  have rot : finRotate (m+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  have step : b i.succ = b i.castSucc * e i.castSucc * f i.castSucc :=
    Fin.induction_succ (motive := fun _ => ℤˣ) 1 _ i
  rw [turn,rot,step]
  calc
    _ = (b i.castSucc * b i.castSucc) * (e i.castSucc * e i.castSucc) * f i.castSucc := by ac_rfl
    _ = _ := by rw [square,square,one_mul,one_mul]

lemma parity (e : Signs m) :
    ((∏ i, e i) = 1 ↔ Even (negatives e)) ∧ ((∏ i, e i) = -1 ↔ Odd (negatives e)) := by
  have hp : (∏ i, e i) = (-1 : ℤˣ) ^ negatives e := by
    unfold negatives
    rw [← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases Int.units_eq_one_or (e i) with h|h <;> rw [h] <;> decide
  rw [hp]
  rcases Nat.even_or_odd (negatives e) with h|h
  · rw [h.neg_one_pow]
    simp [h, Nat.not_odd_iff_even.mpr h]
  · rw [h.neg_one_pow]
    simp [h, Nat.not_even_iff_odd.mpr h]

lemma count (s : ℤˣ) :
    Nat.card {e : Signs m // (∏ i, e i) = s} = 2^m := by
  let drop : {e : Signs m // (∏ i, e i) = s} → Fin m → ℤˣ := fun e i => e.val i.castSucc
  have bij : Function.Bijective drop := by
    constructor
    · intro e f eq
      exact Subtype.ext (last_agrees (e.property.trans f.property.symm) (congrFun eq))
    · intro u
      let v : Signs m := Fin.snoc (α := fun _ => ℤˣ) u ((∏ i, u i)⁻¹ * s)
      refine ⟨⟨v,?_⟩,?_⟩
      · rw [Fin.prod_univ_castSucc]
        simp [v,← mul_assoc]
      · funext i; simp [drop,v]
  rw [Nat.card_congr (Equiv.ofBijective drop bij),Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

/-- The ring has n = m + 1 strips. -/
theorem certificate (m : ℕ) (_hm : 3 ≤ m+1) :
    (∀ e f : Signs m, (∃ b, turn b e = f) ↔
      (Even (negatives e) ∧ Even (negatives f)) ∨ (Odd (negatives e) ∧ Odd (negatives f))) ∧
    Nat.card {e : Signs m // Even (negatives e)} = 2^m ∧
    Nat.card {e : Signs m // Odd (negatives e)} = 2^m ∧
    (∀ e : Signs m, (∃ b, turn b e = fun _ => 1) ↔ Even (negatives e)) ∧
    ∀ e : Signs m, Odd (negatives e) →
      ∃ b, (∀ i : Fin m, turn b e i.castSucc = 1) ∧ turn b e (Fin.last m) = -1 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e f
    rw [reachable,← (parity e).1,← (parity e).2,← (parity f).1,← (parity f).2]
    rcases Int.units_eq_one_or (∏ i, e i) with h|h <;> rw [h] <;> simp [eq_comm]
  · have eq := funext fun e : Signs m => propext (parity e).1.symm
    rw [eq]; exact count 1
  · have eq := funext fun e : Signs m => propext (parity e).2.symm
    rw [eq]; exact count (-1)
  · intro e
    rw [reachable,Finset.prod_const_one,(parity e).1]
  · intro e odd
    let f : Signs m := Fin.snoc (α := fun _ => ℤˣ) (fun _ => 1) (-1)
    have h : (∏ i, e i) = ∏ i, f i := by
      rw [(parity e).2.mpr odd,Fin.prod_univ_castSucc f]
      simp [f]
    obtain ⟨b,hb⟩ := (reachable e f).mpr h
    exact ⟨b,by simp [hb,f],by simp [hb,f]⟩

example : turn ![-1,1,1] ![1,1,1] = ![-1,1,-1] := by
  funext i; fin_cases i <;> decide

end Arche.Lessons.Astra.ClaimsDevTopChoicesClassesPaperRings1.Ring
