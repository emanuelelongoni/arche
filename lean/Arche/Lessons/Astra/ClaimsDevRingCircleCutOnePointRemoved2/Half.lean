import Arche.Lessons.Next.N1Circle.FiveHalf

namespace Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved2.Half

open Arche.Lessons.Next.N1Circle.FiveHalf

private theorem norm_nat (r : R) : ∃ n : ℕ, Complex.normSq (r : ℂ) = n := by
  obtain ⟨a, b, rfl⟩ := exists_el r
  refine ⟨(a ^ 2 + 5 * b ^ 2).toNat, ?_⟩
  have hn := normSq_add (a : ℝ) (b : ℝ)
  push_cast at hn
  change Complex.normSq ((a : ℂ) + b * w) = _
  rw [hn, ← Int.cast_natCast, Int.toNat_of_nonneg (by positivity)]
  push_cast
  rfl

private theorem norm_unit (r : R) (hu : IsUnit (inc r)) :
    ∃ k : ℕ, Complex.normSq (r : ℂ) = 2 ^ k := by
  obtain ⟨x, hx⟩ := hu.exists_right_inv
  obtain ⟨s, k, hk⟩ := exists_inc x
  have he : inc r * inc s = 2 ^ k := by rw [← hk, mul_left_comm, hx, mul_one]
  have hc : (r : ℂ) * (s : ℂ) = 2 ^ k :=
    congrArg (Subtype.val : H → ℂ) he
  obtain ⟨m, hm⟩ := norm_nat r
  obtain ⟨n, hn⟩ := norm_nat s
  have h := congrArg Complex.normSq hc
  rw [map_mul, hm, hn, map_pow, show Complex.normSq 2 = 2 ^ 2 by norm_num,
    ← pow_mul] at h
  have hd : m ∣ 2 ^ (2 * k) := ⟨n, by exact_mod_cast h.symm⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨j, by rw [hm, hj]; push_cast; rfl⟩

private theorem hu : IsUnit (2 : H) ∧ IsUnit half :=
  (Commute.all (2 : H) half).isUnit_mul_iff.mp (by rw [two_half]; exact isUnit_one)

private theorem nonunit {x y z : H} (he : x = y * z) (hp : Prime z) : ¬ IsUnit x := by
  rw [he, (Commute.all y z).isUnit_mul_iff]
  exact fun h => hp.not_isUnit h.2

theorem units :
    IsUnit (2 : H) ∧ IsUnit (-4 : H) ∧ ¬ IsUnit (3 : H) ∧ ¬ IsUnit (1 + wH) ∧
    IsUnit (half ^ 3) ∧ ((half ^ 3 : H) : ℂ) = 1 / 8 ∧ ¬ IsUnit (7 : H) ∧
    (∀ r : R, IsUnit (inc r) → ∃ k : ℕ, Complex.normSq (r : ℂ) = 2 ^ k) ∧
    Complex.normSq ((3 : H) : ℂ) = 9 ∧ Complex.normSq ((1 + wH : H) : ℂ) = 6 ∧
    Complex.normSq ((7 : H) : ℂ) = 49 := by
  obtain ⟨⟨a,b,_,d⟩, ⟨_,e,f,_,_⟩, _⟩ := fiveHalf.2.2
  refine ⟨hu.1, ?_, nonunit e b, a.not_isUnit, hu.2.pow 3, ?_, nonunit f d, norm_unit,
    ?_, ?_, ?_⟩
  · rw [show (-4 : H) = -(2 ^ 2) by ring]
    exact (hu.1.pow 2).neg
  · norm_num [half]
  · change Complex.normSq 3 = 9; norm_num
  · have h := normSq_add 1 1; norm_num at h; simpa [wH, el] using h
  · change Complex.normSq 7 = 49; norm_num

private theorem composite {x u y z : H} (he : x = u * y * z) (hp : Prime y) (hq : Prime z) :
    ¬ Prime x := by
  intro hx
  rcases hx.irreducible.isUnit_or_isUnit he with h | h
  · exact nonunit rfl hp h
  · exact hq.not_isUnit h

theorem split :
    ¬ Prime (3 : H) ∧ ¬ Prime (7 : H) ∧ Prime (1 + wH) ∧ ¬ Prime (1 + 2 * wH) ∧
    Prime (3 + wH) ∧ Prime (1 - wH) ∧ Prime (3 - wH) ∧ IsUnit half ∧ IsUnit (-half) ∧
    3 = half * (1 + wH) * (1 - wH) ∧ 7 = half * (3 + wH) * (3 - wH) ∧
    1 + 2 * wH = -half * (1 - wH) * (3 - wH) := by
  obtain ⟨⟨a,b,c,d⟩, ⟨_,e,f,_,g⟩, _⟩ := fiveHalf.2.2
  exact ⟨composite e a b, composite f c d, a, composite g b d, c, b, d, hu.2, hu.2.neg, e, f, g⟩

end Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved2.Half
