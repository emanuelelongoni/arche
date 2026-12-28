import Arche.Lessons.Astra.ClaimsDevNtPadicHenselWhatWillLast1.Shift

namespace Arche.Lessons.Astra.ClaimsDevNtPadicHenselWhatWillLast1.Roots
open Finset

/-- Pair the two halves of the interval. -/
lemma split (f : ℤ → ℕ) (d : ℤ) (_hd : 0 ≤ d) :
    ∑ x ∈ Ico 0 (2*d), f x = ∑ x ∈ Ico 0 d, (f x + f (x+d)) := by
  rw [sum_add_distrib, sum_Ico_add', zero_add, two_mul]
  have hu : Ico 0 (d+d) = Ico 0 d ∪ Ico d (d+d) := by
    ext x
    simp only [mem_Ico, mem_union]
    omega
  rw [hu, sum_union]
  exact disjoint_left.mpr fun x hx hy => (mem_Ico.mp hx).2.not_ge (mem_Ico.mp hy).1

lemma sameSquare {d x y : ℤ} (hd : 2 ∣ d) (h : y ≡ x [ZMOD d]) :
    y^2 ≡ x^2 [ZMOD 2*d] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h.symm
  obtain ⟨r,hr⟩ := hd
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(x*k + r*k^2), ?_⟩
  rw [show y = x + d*k by linarith, hr]
  ring

def hit (c d x : ℤ) : ℕ := if x^2 ≡ c [ZMOD d] then 1 else 0

lemma full (c d : ℤ) (hd : 0 ≤ d) (he : 2 ∣ d) :
    ∑ x ∈ Ico 0 (2*d), hit c (2*d) x = 2 * ∑ x ∈ Ico 0 d, hit c (2*d) x := by
  rw [split _ _ hd, two_mul (∑ x ∈ Ico 0 d, hit c (2*d) x), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h : (x+d)^2 ≡ x^2 [ZMOD 2*d] :=
    sameSquare he (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)
  have iff : (x+d)^2 ≡ c [ZMOD 2*d] ↔ x^2 ≡ c [ZMOD 2*d] :=
    ⟨h.symm.trans, h.trans⟩
  simp only [hit, iff]

lemma base (c : ℤ) (hc : c ≡ 1 [ZMOD 8]) :
    ∑ x ∈ Ico 0 4, hit c 8 x = 2 := by
  have eq : hit c 8 = hit 1 8 := by
    funext x
    have iff : x^2 ≡ c [ZMOD 8] ↔ x^2 ≡ 1 [ZMOD 8] :=
      ⟨fun h => h.trans hc, fun h => h.trans hc.symm⟩
    simp only [hit, iff]
  rw [eq]
  decide

lemma half (c : ℤ) (hc : c ≡ 1 [ZMOD 8]) (k : ℕ) (hk : 2 ≤ k) :
    ∑ x ∈ Ico 0 (2^k), hit c (2 * 2^k) x = 2 := by
  induction k, hk using Nat.le_induction with
  | base => exact base c hc
  | succ k hk ih =>
    rw [pow_succ', split _ _ (by positivity), show (2:ℤ)*(2*2^k) = 4*2^k by ring]
    refine Eq.trans (sum_congr rfl fun x _ => ?_) ih
    exact Shift.pair c x (2^k) hc (pow_dvd_pow 2 hk) (by positivity)

open scoped Classical in
theorem certificate (c : ℤ) (hc : c ≡ 1 [ZMOD 8]) (n : ℕ) (hn : 3 ≤ n) :
    let roots := (Ico (0 : ℤ) (2^n)).filter (fun x => x^2 ≡ c [ZMOD 2^n])
    roots.card = 4 ∧
    (roots.filter (fun x => ∃ y : ℤ, y ≡ x [ZMOD 2^n] ∧ y^2 ≡ c [ZMOD 2^(n+1)])).card = 2 := by
  dsimp only
  constructor
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [card_filter]
    change ∑ x ∈ Ico 0 (2^(k+1)), hit c (2^(k+1)) x = 4
    rw [pow_succ', full c _ (by positivity) (dvd_pow_self 2 (by omega)), half c hc k (by omega)]
  · rw [pow_succ' (2:ℤ) n, filter_filter, card_filter]
    refine Eq.trans (sum_congr rfl fun x _ => ?_) (half c hc n (by omega))
    have iff : (x^2 ≡ c [ZMOD 2^n] ∧
        ∃ y : ℤ, y ≡ x [ZMOD 2^n] ∧ y^2 ≡ c [ZMOD 2*2^n]) ↔ x^2 ≡ c [ZMOD 2*2^n] := by
      constructor
      · rintro ⟨_,y,hy,hc'⟩
        exact (sameSquare (dvd_pow_self 2 (by omega)) hy).symm.trans hc'
      · exact fun h => ⟨h.of_dvd (dvd_mul_left _ _), x, Int.ModEq.refl _, h⟩
    simp only [iff, hit]

end Arche.Lessons.Astra.ClaimsDevNtPadicHenselWhatWillLast1.Roots
