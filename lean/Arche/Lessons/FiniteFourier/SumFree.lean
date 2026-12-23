import Mathlib
noncomputable section
open Finset ComplexConjugate
namespace Arche.Lessons.FiniteFourier.SumFree
lemma factor (l : List ℕ) (h : l.prod % 3 = 2) : ∃ p ∈ l, p % 3 = 2 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.prod_cons,Nat.mul_mod] at h
    by_cases ha : a % 3 = 2
    · exact ⟨a,by simp,ha⟩
    have e : a % 3 = 0 ∨ a % 3 = 1 := by omega
    rcases e with e|e
    · simp [e] at h
    simp [e] at h
    obtain ⟨p,hp,r⟩ := ih h
    exact ⟨p,List.mem_cons_of_mem _ hp,r⟩

lemma prime (M : ℕ) : ∃ p k : ℕ, p.Prime ∧ M < p ∧ p = 3*k+2 := by
  let N := 3*M.factorial-1
  have pos := Nat.factorial_pos M
  have hn : N+1 = 3*M.factorial := by unfold N; omega
  obtain ⟨p,mem,r⟩ := factor N.primeFactorsList (by
    rw [Nat.prod_primeFactorsList (by omega)]; omega)
  have hp := Nat.prime_of_mem_primeFactorsList mem
  refine ⟨p,p/3,hp,?_,by omega⟩
  by_contra! h
  have a : p ∣ N+1 := hn.symm ▸ dvd_mul_of_dvd_right (hp.dvd_factorial.mpr h) 3
  exact hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_of_mem_primeFactorsList mem)).mp a)

variable {p k : ℕ} [Fact p.Prime]

def middle (p k : ℕ) [NeZero p] := univ.filter (fun x : ZMod p => k < x.val ∧ x.val ≤ 2*k+1)

lemma size (h : p = 3*k+2) : #(middle p k) = k+1 := by
  have e : middle p k = (Icc (k+1) (2*k+1)).image (Nat.cast : ℕ → ZMod p) := by
    ext x
    simp only [middle,mem_filter,mem_univ,true_and,mem_image,mem_Icc]
    constructor
    · exact fun a => ⟨x.val,by omega,ZMod.natCast_zmod_val x⟩
    rintro ⟨i,hi,rfl⟩
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  rw [e,card_image_of_injOn,Nat.card_Icc]
  · omega
  intro i hi j hj eq
  simp at hi hj
  simpa only [ZMod.val_natCast_of_lt (by omega : i < p),
    ZMod.val_natCast_of_lt (by omega : j < p)] using congrArg ZMod.val eq

lemma avoid (h : p = 3*k+2) {x y : ZMod p} (a : x ∈ middle p k)
    (b : y ∈ middle p k) : x+y ∉ middle p k := by
  simp [middle,ZMod.val_add] at *
  by_cases lt : x.val+y.val < p
  · rw [Nat.mod_eq_of_lt lt]; omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

/-- ana.finfourier.sum-free.proof -/
theorem sumFree (A : Finset ℤ) (ha : A.Nonempty) (hz : 0 ∉ A) :
    ∃ B ⊆ A, #A < 3*#B ∧ ∀ x ∈ B, ∀ y ∈ B, x+y ∉ B := by
  obtain ⟨p,k,hp,big,h⟩ := prime (max 2 (A.sup Int.natAbs))
  let : Fact p.Prime := ⟨hp⟩
  let R := (univ : Finset (ZMod p)).erase 0
  let B := fun r : ZMod p => A.filter fun (x : ℤ) => r*(x : ZMod p) ∈ middle p k
  have count (x : ℤ) (hx : x ∈ A) :
      ∑ r ∈ R, (if r*(x : ZMod p) ∈ middle p k then 1 else 0 : ℕ) = k+1 := by
    have nx : (x : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro dvd
      have low := Int.natAbs_le_of_dvd_ne_zero dvd (show x ≠ 0 by rintro rfl; contradiction)
      have := le_sup (f := Int.natAbs) hx
      simp only [Int.natAbs_natCast] at low
      omega
    let e := Equiv.mulRight₀ (x : ZMod p) nx
    have s := Fintype.sum_equiv e (fun r => if r*(x : ZMod p) ∈ middle p k then 1 else 0 : ZMod p → ℕ)
      (fun r => if r ∈ middle p k then 1 else 0) (fun _ => rfl)
    unfold R
    have q := sum_erase_add (univ : Finset (ZMod p)) (fun r => if r*(x : ZMod p) ∈ middle p k then 1 else 0 : ZMod p → ℕ) (mem_univ 0)
    rw [s] at q
    have t : (∑ r : ZMod p, if r ∈ middle p k then 1 else 0 : ℕ) = k+1 := by
      rw [← card_filter]; simpa using size h
    simpa [middle] using q.trans t

  have avg : ∑ r ∈ R, #(B r) = #A*(k+1) := by
    simp only [B,card_filter]
    rw [sum_comm]
    rw [sum_congr rfl count,sum_const,smul_eq_mul]
  have ex : ∃ r ∈ R, #A < 3*#(B r) := by
    by_contra! no
    have le := sum_le_sum no
    have sr : #R = 3*k+1 := by simp [R,ZMod.card,h]
    rw [← mul_sum,avg,sum_const,smul_eq_mul,sr] at le
    nlinarith [card_pos.mpr ha]
  obtain ⟨r,_,hr⟩ := ex
  refine ⟨B r,filter_subset _ _,hr,fun x hx y hy hz' => ?_⟩
  have z := (mem_filter.mp hz').2
  rw [Int.cast_add,mul_add] at z
  exact avoid h (mem_filter.mp hx).2 (mem_filter.mp hy).2 z

