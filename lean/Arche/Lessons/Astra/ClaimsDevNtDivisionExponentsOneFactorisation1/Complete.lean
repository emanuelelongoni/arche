import Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Enumerate
import Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Peel

namespace Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Complete
open Shared Enumerate

lemma noTrial {m n : ℕ} (h : atom m n) : trials m n = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d hd
  simp only [trials, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  obtain ⟨-, ⟨⟨⟨hd,hm⟩,hz⟩,hq⟩,hr⟩ := hd
  exact h.2.2 ⟨d,n/d,⟨by omega,hm⟩,⟨by omega,hr⟩,hd,hq,
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hz)⟩

lemma complete {m n fuel lo : ℕ} {l : Multiset ℕ} (h : productOf m n l)
    (hn : 0 < n) (bound : n < 2^fuel) (low : ∀ a ∈ l, lo ≤ a) :
    ∃ L ∈ ways m fuel n lo, (↑L : Multiset ℕ) = l := by
  induction fuel generalizing n l lo with
  | zero => simp at bound; omega
  | succ f ih =>
    by_cases he : n = 1
    · subst n
      have hl : l = 0 := by
        by_contra ne
        obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero ne
        have : x ≤ 1 := Nat.le_of_dvd (by decide) (h.1 ▸ Multiset.dvd_prod hx)
        exact (h.2 x hx).2.1.not_ge this
      exact ⟨[], by simp [ways], hl.symm⟩
    rw [ways, ite_eq_right (by simpa using he)]
    rcases Peel.peel h (by omega) with ⟨rfl',ha⟩ | ⟨d,t,rfl,ha,hdd,dvd,ht,hm,hlo⟩
    · rw [noTrial ha]
      exact ⟨[n], by simp, rfl'.symm⟩
    have hd := ha.2.1
    have hq := (Nat.le_div_iff_mul_le ha.1.1).mpr hdd
    have mem : d ∈ trials m n := by
      simp only [trials, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq]
      exact ⟨Nat.lt_succ_of_le (Nat.le_sqrt.mpr hdd), ⟨⟨⟨hd,ha.1.2⟩,
        Nat.mod_eq_zero_of_dvd dvd⟩,hd.trans_le hq⟩,hm.2⟩
    have smaller : n/d < 2^f := by
      rw [Nat.div_lt_iff_lt_mul ha.1.1]
      rw [pow_succ] at bound
      exact bound.trans_le (Nat.mul_le_mul_left _ hd)
    obtain ⟨L,hL,rfl⟩ := ih ht hm.1 smaller hlo
    cases e : trials m n with
    | nil => simp [e] at mem
    | cons a as =>
      refine ⟨d :: L, List.mem_flatMap.mpr ⟨d, e ▸ mem, ?_⟩, rfl⟩
      have hl := low d (Multiset.mem_cons_self _ _)
      simp [hl, noTrial ha, hL]

end Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Complete
