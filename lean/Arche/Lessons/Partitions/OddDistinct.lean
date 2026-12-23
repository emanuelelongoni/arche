import Mathlib
import Arche.Lessons.Partitions.Basic

namespace Arche.Lessons.Partitions.OddDistinct
noncomputable section

open PowerSeries PowerSeries.WithPiTopology Finset Nat.Partition

lemma cancelMultiples (d : ℕ) (hd : 0 < d) :
    (∏' i : ℕ, if ¬ d ∣ i+1 then ∑' j : ℕ, (X : ℤ⟦X⟧)^((i+1)*j) else 1) *
      (∏' i : ℕ, (1-X^(i+1))) = ∏' i : ℕ, (1-X^((i+1)*d)) := by
  rw [← (multipliable_powerSeriesMk_card_restricted ℤ (¬ d ∣ ·)).tprod_mul
    (multipliable_one_sub_X_pow _)]
  simp_rw [ite_not, ite_mul, pow_mul]
  conv in fun b ↦ _ =>
    ext b
    rw [tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)]
  refine tprod_eq_tprod_of_ne_one_bij (fun i ↦ (i.val+1)*d-1) ?_ ?_ ?_
  · intro a b h
    rw [tsub_left_inj (by nlinarith) (by nlinarith), mul_left_inj' hd.ne', add_left_inj] at h
    exact SetCoe.ext h
  · suffices ∀ i : ℕ, d ∣ i+1 → ∃ j ≠ 0, j*d-1=i by simpa
    intro i hi
    obtain ⟨j,hj⟩ := hi
    exact ⟨j, by grind, by rw [mul_comm, ← hj]; omega⟩
  · intro i
    have e : (i.val+1)*d-1+1=(i.val+1)*d := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hd)
    simp [e, pow_mul]

lemma productCount (d n : ℕ) (hd : 0 < d) :
    #(restricted n (¬ d ∣ ·)) = #(countRestricted n d) := by
  have O := powerSeriesMk_card_restricted_eq_tprod ℤ (¬ d ∣ ·)
  have D := powerSeriesMk_card_countRestricted_eq_tprod ℤ hd
  have same : (PowerSeries.mk fun k => (#(restricted k (¬ d ∣ ·)) : ℤ)) =
      (PowerSeries.mk fun k => (#(countRestricted k d) : ℤ)) := by
    rw [O,D]
    apply mul_right_cancel₀ (tprod_one_sub_X_pow_ne_zero ℤ)
    rw [cancelMultiples d hd, ← (multipliable_powerSeriesMk_card_countRestricted ℤ d).tprod_mul
      (multipliable_one_sub_X_pow _)]
    exact tprod_congr (fun i => by simp_rw [pow_mul, geom_sum_mul_neg])
  simpa using PowerSeries.ext_iff.mp same n

/-- comb.partitions.odd-distinct.proof-by-products -/
theorem products (n : ℕ) : #(odds n) = #(distincts n) := by
  simp_rw [← countRestricted_two, odds, even_iff_two_dvd]
  exact productCount 2 n (by decide)

/-- Multiplicity coordinates indexed by positive primitive parts up to n. -/
abbrev Roots (d n : ℕ) := {m : ℕ // 0 < m ∧ m ≤ n ∧ ¬ d ∣ m}
instance (d n : ℕ) : Fintype (Roots d n) :=
  Fintype.ofInjective (fun m => (⟨m.val,Nat.lt_succ_of_le m.property.2.1⟩ : Fin (n+1)))
    (by intro a b h; exact Subtype.ext (congrArg Fin.val h))

abbrev Free (d n : ℕ) := {j : Roots d n → ℕ // ∑ m, m.val * j m = n}

/-- Entry a of row m counts copies of m times d^a, with no trailing zeros. -/
abbrev Rows (d n : ℕ) := {r : Roots d n → List ℕ //
  (∀ m, (∀ a ∈ r m, a < d) ∧ (∀ h, (r m).getLast h ≠ 0)) ∧
  ∑ m, m.val * Nat.ofDigits d (r m) = n}

lemma coordinates {d n t : ℕ} (hd : 1 < d) (ht : 0 < t) (hn : t ≤ n) :
    ∃! p : ℕ × Roots d n, t = d^p.1 * p.2.val := by
  obtain ⟨e,m,hm,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht.ne' d hd.ne'
  have mp : 0 < m := Nat.pos_of_ne_zero (fun g => hm (g.symm ▸ dvd_zero d))
  have ml : m ≤ n := (Nat.le_of_dvd ht ⟨d^e,by rw [eq,mul_comm]⟩).trans hn
  refine ⟨(e,⟨m,mp,ml,hm⟩),eq,?_⟩
  rintro ⟨a,u⟩ f
  change t = d^a*u.val at f
  have pos : 0 < d := by omega
  have aux (i j x y : ℕ) (g : d^i*x=d^j*y) (ne : ¬ d ∣ x) : j ≤ i := by
    by_contra! h
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [pow_add,mul_assoc] at g
    have r := Nat.eq_of_mul_eq_mul_left (pow_pos pos i) g
    exact ne (r.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self d (by omega : b ≠ 0)) y)
  have ae := le_antisymm (aux e a m _ (eq.symm.trans f) hm)
    (aux a e _ m (f.symm.trans eq) u.property.2.2)
  subst a
  exact Prod.ext rfl (Subtype.ext (Nat.eq_of_mul_eq_mul_left (pow_pos pos e) (f.symm.trans eq)))

lemma weight {d n : ℕ} (r : Rows d n) :
    ∑ m, m.val * ((r.val m).mapIdx (fun i a => a * d^i)).sum = n := by
  simp_rw [← Nat.ofDigits_eq_sum_mapIdx]
  exact r.property.2

instance finiteFree (d n : ℕ) : Finite (Free d n) := by
  have bound (j : Free d n) (m : Roots d n) : j.val m ≤ n := by
    have h := single_le_sum (f := fun u : Roots d n => u.val*j.val u)
      (fun _ _ => Nat.zero_le _) (mem_univ m)
    rw [j.property] at h
    exact (Nat.le_mul_of_pos_left _ m.property.1).trans h
  exact Finite.of_injective (fun j : Free d n => fun m =>
    (⟨j.val m,Nat.lt_succ_of_le (bound j m)⟩ : Fin (n+1)))
    (fun _ _ e => Subtype.ext (funext fun m => congrArg Fin.val (congrFun e m)))

def splitRows (d n : ℕ) (hd : 1 < d) : Free d n ≃ Rows d n where
  toFun j := ⟨fun m => d.digits (j.val m), fun m =>
    ⟨fun _ h => Nat.digits_lt_base hd h, fun h =>
      Nat.getLast_digit_ne_zero d (Nat.digits_ne_nil_iff_ne_zero.mp h)⟩,
    by simpa only [Nat.ofDigits_digits] using j.property⟩
  invFun r := ⟨fun m => Nat.ofDigits d (r.val m), r.property.2⟩
  left_inv j := Subtype.ext (funext fun m => Nat.ofDigits_digits d (j.val m))
  right_inv r := Subtype.ext (funext fun m =>
    Nat.digits_ofDigits d hd _ (r.property.1 m).1 (r.property.1 m).2)

/-- comb.partitions.odd-distinct.proof-by-doubling -/
theorem doubling (n : ℕ) : Nat.card (Free 2 n) = Nat.card (Rows 2 n) :=
  Nat.card_congr (splitRows 2 n (by decide))
