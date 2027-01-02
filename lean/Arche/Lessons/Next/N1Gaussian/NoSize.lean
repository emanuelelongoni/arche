import Arche.Lessons.Next.N1Gaussian.Discs
import Arche.Lessons.Next.N1Gaussian.ResidueCount
import Arche.Lessons.Rings.UniqueDivision
import Arche.Lessons.Rings.FactorChains

/-!
# When no size at all allows division
-/

namespace Arche.Lessons.Next.N1Gaussian.NoSize

open QuadraticAlgebra Shared Arche.Lessons.Rings.Euclid Discs

/-- `A` is a Euclidean domain: an integral domain with some function `δ` on the nonzero elements,
with values in `ℕ`, such that `δ(a) ≤ δ(ab)` and division with remainder is possible. -/
def Euclidean (A : Type*) [CommRing A] : Prop := ∃ _ : IsDomain A, IsEuclideanDomain A

/-- `ring.euclid.side-minimum` for this definition: a Euclidean domain that is not a field has a
nonzero nonunit `z` such that each class modulo `z` contains `0` or a unit. -/
theorem side {A : Type*} [CommRing A] (E : Euclidean A) (nf : ¬ IsField A) :
    ∃ z : A, Arche.Division.Side z := by
  classical
  obtain ⟨_, δ, hn, hd⟩ := E
  let d : A → ℕ := fun x => if h : x ≠ 0 then δ ⟨x, h⟩ else 0
  have hdx (x : A) (h : x ≠ 0) : d x = δ ⟨x, h⟩ := dite_eq_left h
  have D : Arche.Division.Pair d := by
    refine ⟨?_, fun a b ha => ?_⟩
    · rintro a _ ⟨c, rfl⟩ h
      rw [hdx _ h, hdx a (left_ne_zero_of_mul h)]
      exact hn ⟨a, left_ne_zero_of_mul h⟩ ⟨c, right_ne_zero_of_mul h⟩
    · obtain ⟨q, r, e, hr⟩ := hd ⟨a, ha⟩ b
      refine ⟨q, r, e, hr.imp_right ?_⟩
      rintro ⟨h, lt⟩
      rwa [hdx r h, hdx a ha]
  obtain ⟨z, hz, _⟩ := (Arche.Division.leastAndExists D).2 nf
  exact ⟨z, hz⟩

/-! ## Step 1: small elements -/

/-- If `4k - t² ≥ 15`, then the only elements with `N(z) ≤ 3` are `0`, `1` and `-1`. -/
theorem small {t k : ℤ} (h : 15 ≤ 4 * k - t ^ 2) {z : R t k} (hz : norm z ≤ 3) :
    z = 0 ∨ z = 1 ∨ z = -1 := by
  rw [norm_eq] at hz
  -- an element that is not real has a norm greater than `3`
  have hy : z.im = 0 := by
    by_contra h0
    have h1 : 1 ≤ z.im ^ 2 := by have := pow_pos (abs_pos.2 h0) 2; rw [sq_abs] at this; omega
    nlinarith [sq_nonneg (2 * z.re + t * z.im),
      mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 4 * k - t ^ 2)]
  have hx : z.re ^ 2 ≤ 3 := by simpa [hy] using hz
  have h1 : z.re < 2 := by nlinarith
  have h2 : -2 < z.re := by nlinarith
  obtain e | e | e : z.re = 0 ∨ z.re = 1 ∨ z.re = -1 := by omega
  · exact Or.inl (QuadraticAlgebra.ext e hy)
  · exact Or.inr (Or.inl (QuadraticAlgebra.ext (by simpa using e) (by simpa using hy)))
  · exact Or.inr (Or.inr (QuadraticAlgebra.ext (by simpa using e) (by simpa using hy)))

/-- The norm of an integer. -/
theorem norm_two (t k : ℤ) : norm (2 : R t k) = 4 := by
  have := norm_natCast (R := ℤ) (a := -k) (b := t) 2
  simpa using this

/-! ## Step 2: three classes are too few -/

theorem large {t k : ℤ} (h : 15 ≤ 4 * k - t ^ 2) : ¬ Euclidean (R t k) := by
  classical
  intro E
  have hd : t ^ 2 < 4 * k := by linarith
  have nf : ¬ IsField (R t k) := by
    intro F
    have h2 : (2 : R t k) ≠ 0 := fun h0 => by
      have := norm_two t k
      rw [h0, QuadraticAlgebra.norm_zero] at this
      omega
    obtain ⟨b, hb⟩ := F.mul_inv_cancel h2
    have := (isUnit_iff hd).1 (IsUnit.of_mul_eq_one b hb)
    rw [norm_two] at this
    omega
  obtain ⟨z, h0, hu, cl⟩ := side E nf
  -- the classes are those of `0`, `1` and `-1`
  have cover : Set.range (Ideal.Quotient.mk (Ideal.span {z})) ⊆
      (({0, 1, -1} : Finset (R t k)).image (Ideal.Quotient.mk (Ideal.span {z})) : Set _) := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨q, r, e, hr⟩ := cl b
    have hr' : r = 0 ∨ r = 1 ∨ r = -1 := by
      rcases hr with h' | h'
      · exact Or.inl h'
      · exact small h (by rw [(isUnit_iff hd).1 h']; norm_num)
    have : Ideal.Quotient.mk (Ideal.span {z}) b = Ideal.Quotient.mk (Ideal.span {z}) r := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨q, by rw [e]; ring⟩
    rw [this]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by simpa using hr'))
  have three : Nat.card (R t k ⧸ Ideal.span {z}) ≤ 3 := by
    rw [Set.range_eq_univ.2 Ideal.Quotient.mk_surjective] at cover
    rw [← Set.ncard_univ]
    refine (Set.ncard_le_ncard cover (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans Finset.card_le_three
  obtain ⟨θ, hθ⟩ := exists_root t k
  have hN : norm z ≤ 3 := by
    rw [← (ResidueCount.residue_count hd hθ z h0).2.1]
    exact_mod_cast three
  rcases small h hN with e | e | e
  · exact h0 e
  · exact hu (e ▸ isUnit_one)
  · exact hu (e ▸ isUnit_one.neg)

/-! ## Step 3: the ring with the square root of `-3` -/

/-- If no element has the norm `2`, then each element of norm `4` or `8` is irreducible: a proper
factorisation would have a factor of norm `2`. -/
theorem irreducible {t k : ℤ} (hd : t ^ 2 < 4 * k) (two : ∀ z : R t k, norm z ≠ 2) {z : R t k}
    (hz : norm z = 4 ∨ norm z = 8) : Irreducible z := by
  refine ⟨fun u => ?_, fun a b e => ?_⟩
  · have := (isUnit_iff hd).1 u
    omega
  · rw [isUnit_iff hd, isUnit_iff hd]
    have hN : norm z = norm a * norm b := by rw [e, map_mul]
    have ha := norm_nonneg hd a
    have hb := norm_nonneg hd b
    have h2a := two a
    have h2b := two b
    have hle : norm a ≤ 8 := by
      have : norm b ≠ 0 := fun h => by rw [h, mul_zero] at hN; omega
      have := le_mul_of_one_le_right ha (show 1 ≤ norm b by omega)
      omega
    generalize norm a = s at *
    generalize norm b = r at *
    interval_cases s <;> omega

/-- If every ideal has one generator, factorisation is unique, as for a Euclidean domain. -/
theorem unique {A : Type*} [CommRing A] (E : Euclidean A) :
    ∃ _ : IsDomain A, UniqueFactorizationMonoid A := by
  obtain ⟨hA, E⟩ := E
  have : IsPrincipalIdealRing A := ⟨fun I => by
    obtain ⟨a, ha, _⟩ := (generator A).2 E I
    exact ⟨a, ha⟩⟩
  exact ⟨hA, Arche.FactorChains.pid A⟩

theorem three : ¬ Euclidean (R 0 3) := by
  intro E
  obtain ⟨_, _⟩ := unique E
  have hd : (0 : ℤ) ^ 2 < 4 * 3 := by norm_num
  have hN (z : R 0 3) : norm z = z.re ^ 2 + 3 * z.im ^ 2 := by rw [norm_eq]; ring
  -- `x² + 3y² = 2` has no solution, and `x² + 3y² = 1` only `(±1, 0)`
  have hy (z : R 0 3) (h : norm z ≤ 2) : z.im = 0 := by
    rw [hN] at h
    by_contra h0
    have := pow_pos (abs_pos.2 h0) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg z.re]
  have no2 (z : R 0 3) : norm z ≠ 2 := by
    intro h
    have h0 := hy z h.le
    rw [hN, h0] at h
    have h1 : z.re < 2 := by nlinarith
    have h2 : -2 < z.re := by nlinarith
    generalize z.re = x at *
    interval_cases x <;> omega
  let u := theta 0 3
  have eq : (2 : R 0 3) * 2 = (1 + u) * (1 - u) := by ext <;> simp [u]
  have n1 : norm (1 + u) = 4 := by rw [hN]; simp [u]
  have n2 : norm (1 - u) = 4 := by rw [hN]; simp [u]
  have i0 := irreducible hd no2 (Or.inl (norm_two 0 3))
  have i1 := irreducible hd no2 (Or.inl n1)
  have i2 := irreducible hd no2 (Or.inl n2)
  -- an associate of `2` has the coefficient `0` at `u`
  have na (z : R 0 3) (h : Associated 2 z) : z.im = 0 := by
    obtain ⟨v, rfl⟩ := h
    have := hy v (by rw [(isUnit_iff hd).1 v.isUnit]; norm_num)
    simp [this]
  have rel : Multiset.Rel Associated ({2, 2} : Multiset (R 0 3)) {1 + u, 1 - u} := by
    apply UniqueFactorizationMonoid.factors_unique
    · simpa using i0
    · simpa using ⟨i1, i2⟩
    · simp [eq]
  obtain ⟨b, hb, h⟩ := Multiset.exists_mem_of_rel_of_mem rel (a := 2) (by simp)
  have := na b h
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> simp [u] at this

/-! ## Step 4: the five rings -/

/-- `ring.quadratic.no-size.proof`. The ring `ℤ + ℤ i√n` is `R 0 n`, and for `m ≡ 3` modulo `4` the
ring `ℤ + ℤ (1 + i√m)/2` is `R 1 ((m + 1)/4)`. The rings with `n ≥ 3` or `m ≥ 15` are not Euclidean
domains, for any Euclidean norm. So exactly those with `n = 1, 2` and `m = 3, 7, 11` are Euclidean
domains, and for these the squared absolute value `size` is a Euclidean norm with division. -/
theorem no_size :
    (∀ n : ℕ, 3 ≤ n → ¬ Euclidean (R 0 n)) ∧
    (∀ m : ℕ, 15 ≤ m → m % 4 = 3 → ¬ Euclidean (R 1 ((m + 1) / 4 : ℕ))) ∧
    (∀ n : ℕ, 1 ≤ n → (Euclidean (R 0 n) ↔ n = 1 ∨ n = 2)) ∧
    (∀ m : ℕ, 3 ≤ m → m % 4 = 3 →
      (Euclidean (R 1 ((m + 1) / 4 : ℕ)) ↔ m = 3 ∨ m = 7 ∨ m = 11)) ∧
    (∀ n : ℕ, n = 1 ∨ n = 2 → ∃ _ : IsDomain (R 0 n), IsPair (size 0 n)) ∧
    (∀ m : ℕ, m = 3 ∨ m = 7 ∨ m = 11 →
      ∃ _ : IsDomain (R 1 ((m + 1) / 4 : ℕ)), IsPair (size 1 ((m + 1) / 4 : ℕ))) := by
  have p1 : ∀ n : ℕ, 3 ≤ n → ¬ Euclidean (R 0 n) := by
    intro n hn
    obtain rfl | h : n = 3 ∨ 4 ≤ n := by omega
    · exact three
    · exact large (by push_cast; omega)
  have p2 : ∀ m : ℕ, 15 ≤ m → m % 4 = 3 → ¬ Euclidean (R 1 ((m + 1) / 4 : ℕ)) :=
    fun m h1 h2 => large (by omega)
  have p5 : ∀ n : ℕ, n = 1 ∨ n = 2 → ∃ _ : IsDomain (R 0 n), IsPair (size 0 n) := fun n hn =>
    have hd : (0 : ℤ) ^ 2 < 4 * n := by omega
    ⟨isDomain hd, without_halves hn hd⟩
  have p6 : ∀ m : ℕ, m = 3 ∨ m = 7 ∨ m = 11 →
      ∃ _ : IsDomain (R 1 ((m + 1) / 4 : ℕ)), IsPair (size 1 ((m + 1) / 4 : ℕ)) := fun m hm =>
    have h4 : m % 4 = 3 := by omega
    ⟨isDomain (disc h4), (discs h4).2.2.2.mpr hm⟩
  refine ⟨p1, p2, fun n hn => ⟨fun E => ?_, fun h => ?_⟩, fun m _ h4 => ⟨fun E => ?_, fun h => ?_⟩,
    p5, p6⟩
  · by_contra h
    exact p1 n (by omega) E
  · obtain ⟨i, P⟩ := p5 n h
    exact ⟨i, _, P⟩
  · by_contra h
    exact p2 m (by omega) h4 E
  · obtain ⟨i, P⟩ := p6 m h
    exact ⟨i, _, P⟩

end Arche.Lessons.Next.N1Gaussian.NoSize
