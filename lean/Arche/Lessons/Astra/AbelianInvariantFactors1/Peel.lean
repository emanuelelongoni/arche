import Mathlib
import Arche.Lessons.CertFour.AbFinite.InvariantFactors
namespace Arche.Lessons.Astra.AbelianInvariantFactors1.Peel
open Arche.Lessons.CertFour.AbFinite.InvariantFactors
open Arche.Lessons.CertFour.AbFinite.Shared
open Subgroup Finset
noncomputable section

variable {r s : ℕ}

def count (d : Fin r → ℕ) (k : ℕ) := ∏ i, (d i).gcd k

def Chain (d : Fin r → ℕ) := ∀ i j, i ≤ j → d i ∣ d j

lemma bounded (d : Fin r → ℕ) {k : ℕ} (hk : 0 < k) : count d k ≤ k^r := by
  have h := Finset.prod_le_prod (s := univ) (fun i _ => Nat.gcd_le_right (d i) hk)
  simpa [count] using h

lemma maximal {d : Fin (r+1) → ℕ} (dd : Chain d) {k : ℕ} (hk : 0 < k) :
    count d k = k^(r+1) ↔ k ∣ d 0 := by
  constructor
  · intro eq
    have h : k^(r+1) ≤ (d 0).gcd k * k^r := by
      rw [←eq,count,Fin.prod_univ_succ]
      exact Nat.mul_le_mul_left _ (bounded (fun i : Fin r => d i.succ) hk)
    rw [pow_succ'] at h
    have e := le_antisymm (Nat.gcd_le_right (d 0) hk)
      (Nat.le_of_mul_le_mul_right h (pow_pos hk r))
    exact e ▸ Nat.gcd_dvd_left (d 0) k
  · intro h
    have e (i : Fin (r+1)) := Nat.gcd_eq_right (h.trans (dd 0 i (Fin.zero_le _)))
    simp [count,e]

lemma length_le {d : Fin r → ℕ} {e : Fin s → ℕ}
    (hd : ∀ i, 1 < d i) (dd : Chain d) (same : ∀ k, count d k = count e k) :
    r ≤ s := by
  cases r with
  | zero => omega
  | succ r =>
    apply (Nat.pow_le_pow_iff_right (hd 0)).mp
    rw [←(maximal dd (by exact Nat.zero_lt_of_lt (hd 0))).mpr dvd_rfl,same]
    exact bounded _ (Nat.zero_lt_of_lt (hd 0))

/-- The order d₀ is removed from each entry, with the initial 1 dropped.
Later leading ones are permitted and will be removed at the next steps. -/
def reduced (d : Fin (r+1) → ℕ) (i : Fin r) := d i.succ / d 0

lemma reduced_pos {d : Fin (r+1) → ℕ} (hd : ∀ i, 0 < d i) (dd : Chain d) :
    ∀ i, 0 < reduced d i :=
  fun i => Nat.div_pos (Nat.le_of_dvd (hd i.succ) (dd _ _ (Fin.zero_le _))) (hd 0)

lemma reduced_chain {d : Fin (r+1) → ℕ} (dd : Chain d) : Chain (reduced d) :=
  fun i j h => Nat.div_dvd_div (dd _ _ (Fin.zero_le i.succ)) (dd _ _ (show i.succ ≤ j.succ from Nat.succ_le_succ h))

lemma recover {d : Fin (r+1) → ℕ} (dd : Chain d) (i : Fin r) :
    d 0 * reduced d i = d i.succ := Nat.mul_div_cancel' (dd _ _ (Fin.zero_le _))

/-- Passing to the subgroup of d₀-th powers on the level of killed counts. -/
lemma peel {d : Fin (r+1) → ℕ} (dd : Chain d) (k : ℕ) :
    count d (d 0*k) = d 0^(r+1) * count (reduced d) k := by
  have eq (i : Fin r) : (d i.succ).gcd (d 0*k) = d 0 * (reduced d i).gcd k := by
    rw [←Nat.gcd_mul_left,recover dd]
  rw [count,Fin.prod_univ_succ,Nat.gcd_eq_left (dvd_mul_right _ _)]
  simp_rw [eq]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_succ',mul_assoc]
  rfl

lemma equalChain {d e : Fin r → ℕ} (hd : ∀ i, 0 < d i) (dd : Chain d)
    (he : ∀ i, 0 < e i) (de : Chain e) (same : ∀ k, count d k = count e k) :
    d = e := by
  induction r with
  | zero => exact funext fun i => Fin.elim0 i
  | succ r ih =>
    have eq : d 0 = e 0 := by
      apply Nat.dvd_antisymm
      · rw [←maximal de (hd 0),←same]
        exact (maximal dd (hd 0)).mpr dvd_rfl
      · rw [←maximal dd (he 0),same]
        exact (maximal de (he 0)).mpr dvd_rfl
    have smaller : ∀ k, count (reduced d) k = count (reduced e) k := by
      intro k
      have h := same (d 0*k)
      rw [peel dd,eq,peel de] at h
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (he 0) _) h
    have h := ih (reduced_pos hd dd) (reduced_chain dd)
      (reduced_pos he de) (reduced_chain de) smaller
    funext i
    refine Fin.cases eq (fun j => ?_) i
    rw [←recover dd j,←recover de j,eq,h]

theorem unique {r s : ℕ} (d : Fin r → ℕ) (e : Fin s → ℕ)
    (hd : ∀ i, 1 < d i) (dd : ∀ i j, i ≤ j → d i ∣ d j)
    (he : ∀ i, 1 < e i) (de : ∀ i j, i ≤ j → e i ∣ e j)
    (iso : (∀ i, C (d i)) ≃* ∀ j, C (e j)) :
    (⟨r,d⟩ : Σ r, Fin r → ℕ) = ⟨s,e⟩ := by
  have pd (i) := Nat.zero_lt_of_lt (hd i)
  have pe (i) := Nat.zero_lt_of_lt (he i)
  have same (k : ℕ) : count d k = count e k := by
    rw [count,count,←card_killed_pi d (fun i => (pd i).ne'),←card_killed_pi e (fun i => (pe i).ne')]
    let equiv : killed (∀ i, C (d i)) k ≃ killed (∀ i, C (e i)) k := {
      toFun := fun x => ⟨iso x.val,mem_killed.mpr (by rw [←map_pow,mem_killed.mp x.property,map_one])⟩
      invFun := fun x => ⟨iso.symm x.val,mem_killed.mpr (by rw [←map_pow,mem_killed.mp x.property,map_one])⟩
      left_inv := fun _ => Subtype.ext (iso.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (iso.apply_symm_apply _) }
    exact Nat.card_congr equiv
  have h := Nat.le_antisymm (length_le hd dd same) (length_le he de (fun k => (same k).symm))
  subst s
  rw [equalChain pd dd pe de same]

end
end Arche.Lessons.Astra.AbelianInvariantFactors1.Peel
