import Arche.Lessons.Next.N1Factoring.Unity

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations1.Cards
open Polynomial Arche.Lessons.Next.N1Factoring.Count Arche.Lessons.Next.N1Factoring.Unity

theorem coprime : Nat.Coprime 2 51 := by decide

private theorem o1 : orderOf (2 : ZMod 1) = 1 := by
  rw [orderOf_eq_iff (by decide : 0 < 1)]
  exact ⟨by decide,by omega⟩

private theorem o3 : orderOf (2 : ZMod 3) = 2 := by
  rw [orderOf_eq_iff (by decide : 0 < 2)]
  exact ⟨by decide,by intro m h k; interval_cases m; decide⟩

private theorem o17 : orderOf (2 : ZMod 17) = 8 := by
  rw [orderOf_eq_iff (by decide : 0 < 8)]
  exact ⟨by decide,by intro m h k; interval_cases m <;> decide⟩

private theorem o51 : orderOf (2 : ZMod 51) = 8 := by
  rw [orderOf_eq_iff (by decide : 0 < 8)]
  exact ⟨by decide,by intro m h k; interval_cases m <;> decide⟩

theorem shuffle : orderOf (times coprime) = 8 := by
  rw [orderOf_eq_iff (by decide : 0 < 8)]
  constructor
  · ext i
    rw [times_pow, show ((2 : ℕ) : ZMod 51)^8 = 1 by decide, one_mul]
    rfl
  · intro m h k e
    have H := DFunLike.congr_fun e (1 : ZMod 51)
    rw [times_pow,mul_one] at H
    exact (orderOf_eq_iff (by decide : 0 < 8)).mp o51 |>.2 m h k (by simpa using H)

def profile {α : Type} (size : α → ℕ) : Prop :=
  Nat.card α = 8 ∧ Nat.card {i // size i = 1} = 1 ∧ Nat.card {i // size i = 2} = 1 ∧
    Nat.card {i // size i = 8} = 6

private theorem divisors : Nat.divisors 51 = {1,3,17,51} := by decide

private theorem total : Nat.card (Orbits coprime) = 8 := by
  rw [orbits_sum,divisors]
  norm_num [Finset.sum_insert, o1,o3,o17,o51,show Nat.totient 3 = 2 by decide,
    show Nat.totient 17 = 16 by decide,show Nat.totient 51 = 32 by decide]

/-- Count cycles of a specified length by splitting them according to additive order. -/
theorem counts (k : ℕ) :
    Nat.card {x : Orbits coprime // (elements x).ncard = k} =
      (if 1 = k then 1 else 0) + ((if 2 = k then 1 else 0) +
        ((if 8 = k then 2 else 0) + (if 8 = k then 4 else 0))) := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := order coprime) (t := Nat.divisors 51) ?_]
  · have C (d : ℕ) (hd : d ∈ Nat.divisors 51) :
        ((Finset.univ.filter fun x : Orbits coprime => (elements x).ncard = k).filter
          fun x => order coprime x = d).card =
        if orderOf ((2 : ℕ) : ZMod d) = k then d.totient / orderOf ((2 : ℕ) : ZMod d) else 0 := by
      have h := Nat.dvd_of_mem_divisors hd
      have : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
      split_ifs with e
      · rw [Nat.div_eq_of_eq_mul_left (order_pos (coprime.coprime_dvd_right h))
          (fibre coprime h).symm]
        congr 1
        ext x
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,elements_card]
        exact ⟨And.right,fun hx => ⟨by rw [hx,e],hx⟩⟩
      · apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,elements_card] at hx
        exact e (by rw [← hx.2,hx.1])
    rw [Finset.sum_congr rfl C,divisors]
    norm_num [Finset.sum_insert,o1,o3,o17,o51,show Nat.totient 3 = 2 by decide,
      show Nat.totient 17 = 16 by decide,show Nat.totient 51 = 32 by decide]
  · intro x _
    obtain ⟨i,rfl⟩ := Quotient.exists_rep x
    exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨dvd_n i,by decide⟩)

theorem cycles : profile (fun x : Orbits coprime => (elements x).ncard) := by
  exact ⟨total,by simpa using counts 1,by simpa using counts 2,by simpa using counts 8⟩

theorem cards :
    orderOf (times coprime) = 8 ∧
    profile (fun x : Orbits coprime => (elements x).ncard) ∧
    NoSquare (X ^ 51 - 1 : (ZMod 2)[X]) ∧
    profile (fun g : factors (X ^ 51 - 1 : (ZMod 2)[X]) => g.val.natDegree) := by
  have hc : (Fintype.card (ZMod 2)).Coprime 51 := by rw [ZMod.card]; exact coprime
  refine ⟨shuffle,cycles,noSquare hc,?_⟩
  have H : profile (fun x : Orbits hc => (elements x).ncard) := by
    revert hc
    rw [ZMod.card]
    intro h
    exact cycles
  obtain ⟨e,he⟩ := (rootsOfUnity.1 (ZMod 2) 51 hc).2.2.1
  have E (k : ℕ) : Nat.card {g : factors (X ^ 51 - 1 : (ZMod 2)[X]) // g.val.natDegree = k} =
      Nat.card {x : Orbits hc // (elements x).ncard = k} :=
    Nat.card_congr (e.subtypeEquiv fun g => by simp only [he])
  exact ⟨(Nat.card_congr e).trans H.1,(E 1).trans H.2.1,(E 2).trans H.2.2.1,
    (E 8).trans H.2.2.2⟩

end Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations1.Cards
