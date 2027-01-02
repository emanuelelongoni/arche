import Arche.Lessons.Catalogue.Sylow.SharedS09Blocks
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Sylow subgroups of the symmetric groups, with the factors `p` counted by divisibility -/

namespace Arche.Lessons.Catalogue.Sylow.SymmetricGroupsByLegendre

open Arche.Lessons.Catalogue.Sylow.SharedS09Triangular
open Arche.Lessons.Catalogue.Sylow.SharedS09Blocks
open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime]

/-- `v_p(m)` is the number of `i ≥ 1` with `p ^ i ∣ m`. -/
lemma factorization_count {m r : ℕ} (hm : 1 ≤ m) (h : m < p ^ (r + 1)) :
    m.factorization p = ((Finset.Icc 1 r).filter fun i => p ^ i ∣ m).card := by
  have hm0 : m ≠ 0 := by omega
  have e : (Finset.Icc 1 r).filter (fun i => p ^ i ∣ m) = Finset.Icc 1 (m.factorization p) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc,
      hp.out.pow_dvd_iff_le_factorization hm0]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun hi => ⟨⟨hi.1, ?_⟩, hi.2⟩⟩
    have h1 : p ^ i ≤ m :=
      Nat.le_of_dvd hm ((hp.out.pow_dvd_iff_le_factorization hm0).mpr hi.2)
    exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right hp.out.one_lt).mp (h1.trans_lt h))
  rw [e, Nat.card_Icc, Nat.add_sub_cancel]

/-- The pairs `(m, i)` with `p ^ i ∣ m`, counted by `m` and by `i`. -/
theorem legendre {n r : ℕ} (h : n < p ^ (r + 1)) :
    (n !).factorization p = ∑ i ∈ Finset.Icc 1 r, n / p ^ i := by
  have e1 : (n !).factorization p = ∑ m ∈ Finset.Icc 1 n, m.factorization p := by
    have same : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [← Finset.prod_Ico_id_eq_factorial, same, Nat.factorization_prod fun m hm => by
      have := (Finset.mem_Icc.mp hm).1; omega]
    simp
  rw [e1, Finset.sum_congr rfl fun m hm => factorization_count (p := p) (r := r)
    (Finset.mem_Icc.mp hm).1 ((Finset.mem_Icc.mp hm).2.trans_lt h)]
  refine (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun m i => p ^ i ∣ m)).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  rfl

/-- `W_k` has as many elements as there are choices of the data. -/
theorem order_by_data (k : ℕ) : Nat.card (W p k) = p ^ ∑ i ∈ Finset.range k, p ^ i := by
  rw [← Nat.card_congr (dataEquiv k), Nat.card_pi, ← Finset.prod_pow_eq_pow_sum,
    ← Fin.prod_univ_eq_prod_range fun i => p ^ p ^ i]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- Atom: `grp.sylow.sylow-of-sn.proof-legendre-and-wreath`. -/
theorem certificate (p : ℕ) [hp : Fact p.Prime] : SymmetricSylow p := by
  have general n r a (h : IsDigits p n r a) : (n !).factorization p = exponent p r a := by
    rw [h.floor_sum hp.out.pos, legendre h.lt_pow]
  refine assemble order_by_data (fun k => ?_) general
  rw [general _ k _ (digits_pow hp.out.one_lt k), exponent_pow]

end Arche.Lessons.Catalogue.Sylow.SymmetricGroupsByLegendre
