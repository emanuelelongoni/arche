import Arche.Lessons.Diophantine.Factor

namespace Arche.Lessons.Diophantine.RamanujanNagell
open QuadraticAlgebra Factor

/-- The ring of integers for `√-7`. -/
abbrev S := R (-2) 1
abbrev α : S := ω
abbrev β : S := star ω
/-- The root `√-7 = α - β`. -/
abbrev r : S := α - β

lemma sum : α + β = 1 := by ext <;> simp
lemma prod : α * β = 2 := by ext <;> simp
lemma r_sq : r ^ 2 = -7 := by ext <;> simp [pow_two]
lemma two_α : 2 * α = 1 + r := by linear_combination sum
lemma two_β : 2 * β = 1 - r := by linear_combination sum
lemma star_r : star r = -r := by simp
lemma star_α_pow (m : ℕ) : star (α ^ m) = β ^ m := star_pow _ _
lemma star_β_pow (m : ℕ) : star (β ^ m) = α ^ m := by rw [star_pow, star_star]

lemma norm_dvd {x y : S} (k : x ∣ y) : x.norm ∣ y.norm := map_dvd QuadraticAlgebra.norm k

/-- Step 1: even exponents. -/
lemma evenExponent {x k : ℕ} (h : x ^ 2 + 7 = 2 ^ (2 * k)) : x = 3 ∧ k = 2 := by
  have h' : ((2 : ℤ) ^ k - x) * (2 ^ k + x) = 7 := by
    have : (x : ℤ) ^ 2 + 7 = 2 ^ (2 * k) := by exact_mod_cast h
    rw [mul_comm 2 k, pow_mul] at this; linear_combination -this
  have p : (0 : ℤ) < 2 ^ k + x := by positivity
  have q : (0 : ℤ) < 2 ^ k - x := (mul_pos_iff_of_pos_right p).mp (by rw [h']; norm_num)
  have d := (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp
    (show ((2 : ℤ) ^ k - x).natAbs ∣ 7 from Int.natAbs_dvd_natAbs.mpr ⟨_, h'.symm⟩)
  have x0 : (0 : ℤ) ≤ x := by positivity
  rcases d with d | d
  · have e : (2 : ℤ) ^ k - x = 1 := by omega
    rw [e] at h'
    have k4 : (2 : ℤ) ^ k = 2 ^ 2 := by linarith
    have : k = 2 := by
      have : (2 : ℕ) ^ k = 2 ^ 2 := by exact_mod_cast k4
      exact Nat.pow_right_injective le_rfl this
    exact ⟨by omega, this⟩
  · exfalso
    have e : (2 : ℤ) ^ k - x = 7 := by omega
    rw [e] at h'; omega

lemma α_prime : Prime α := by
  rw [← irreducible_iff_prime]
  have n : α.norm = 2 := by simp [norm_def]
  refine ⟨fun u => by rw [unit_norm, n] at u; norm_num at u, fun x y e => ?_⟩
  have := congrArg QuadraticAlgebra.norm e
  rw [n, map_mul] at this
  rw [unit_norm, unit_norm]
  have px := Factor.norm_nonneg x
  have py := Factor.norm_nonneg y
  rcases (Int.prime_two.irreducible.isUnit_or_isUnit this) with k | k <;>
    rcases Int.isUnit_iff.mp k with k | k <;> omega

/-- A factor that `α` divides is `α ^ m` up to the sign. -/
lemma power {G : S} {m : ℕ} (hG : G * star G = α ^ m * β ^ m)
    (cop : ∀ d, d ∣ G → d ∣ star G → IsUnit d) (h : α ∣ G) : G = α ^ m ∨ G = -α ^ m := by
  have nd : ¬ α ∣ star G := fun k => α_prime.not_isUnit (cop _ h k)
  obtain ⟨c, hc⟩ := α_prime.pow_dvd_of_dvd_mul_right m nd (by rw [hG]; exact dvd_mul_right _ _)
  have ne : α ^ m ≠ 0 := pow_ne_zero _ α_prime.ne_zero
  have nb : β ^ m ≠ 0 := by rw [← star_α_pow]; simpa using ne
  have u : c * star c = 1 := by
    rw [hc, star_mul, star_α_pow] at hG
    apply mul_left_cancel₀ (mul_ne_zero ne nb); linear_combination hG
  rcases (units_small (by norm_num) c).mp (IsUnit.of_mul_eq_one _ u) with rfl | rfl
  · left; rw [hc, mul_one]
  · right; rw [hc]; ring

/-- Step 2: odd exponents give a power in the ring. -/
lemma inRing {x m : ℕ} (hm : m ≠ 0) (h : x ^ 2 + 7 = 2 ^ (m + 2)) :
    α ^ m - β ^ m = r ∨ α ^ m - β ^ m = -r := by
  have ox : Odd x := by
    by_contra k
    obtain ⟨j, rfl⟩ := Nat.not_odd_iff_even.mp k
    rw [pow_add] at h; ring_nf at h; omega
  obtain ⟨j, rfl⟩ := ox
  let F : S := ⟨j, 1⟩
  have nF : F.norm = 2 ^ m := by
    have : (2 * (j : ℤ) + 1) ^ 2 + 7 = 2 ^ (m + 2) := by exact_mod_cast h
    rw [pow_add] at this
    simp only [F, norm_def]; linarith
  have FF : F * star F = α ^ m * β ^ m := by
    rw [← algebraMap_norm_eq_mul_star, nF, map_pow, ← mul_pow, prod]; rfl
  have dF : F - star F = r := by ext <;> simp [F]
  have cop (d : S) (h1 : d ∣ F) (h2 : d ∣ star F) : IsUnit d := by
    have k1 := norm_dvd h1
    have k2 := norm_dvd (dvd_sub h1 h2)
    have n7 : r.norm = 7 := by simp [norm_def]
    rw [dF, n7] at k2
    rw [nF] at k1
    have c : IsCoprime ((2 : ℤ) ^ m) 7 := IsCoprime.pow_left ⟨-3, 1, by norm_num⟩
    rw [unit_norm]
    have := Factor.norm_nonneg d
    rcases Int.isUnit_iff.mp (c.isUnit_of_dvd' k1 k2) with e | e <;> omega
  have dv : α ∣ F * star F := by rw [FF]; exact (dvd_pow_self _ hm).mul_right _
  rcases α_prime.dvd_or_dvd dv with k | k
  · rcases power FF cop k with e | e
    · left; rw [← dF, e, star_α_pow]
    · right; rw [← dF, e, star_neg, star_α_pow]; ring
  · have := power (G := star F) (by rw [star_star, mul_comm, FF])
      (fun d a b => cop d (by simpa using b) a) k
    rcases this with e | e
    · right
      have e' : F = β ^ m := by rw [← star_star F, e, star_α_pow]
      rw [← dF, e', star_β_pow]; ring
    · left
      have e' : F = -β ^ m := by rw [← star_star F, e, star_neg, star_α_pow]
      rw [← dF, e', star_neg, star_β_pow]; ring

/-- Step 3: the sign is `-1`. -/
lemma sign {m : ℕ} (ho : Odd m) (h1 : 1 < m) : α ^ m - β ^ m ≠ r := by
  intro h
  obtain ⟨j, rfl⟩ := ho
  have sq : α ^ 2 - 1 = β ^ 2 * (1 - α) := by
    -- `α² = (1 - β)² = 1 - 2β + β² = 1 - αβ² + β²`
    linear_combination (α + 1 - β) * sum + β * prod
  have d1 : β ^ 2 ∣ α ^ (2 * j + 1) - α := by
    have : α ^ (2 * j + 1) - α = α * ((α ^ 2) ^ j - 1 ^ j) := by rw [← pow_mul]; ring
    rw [this]
    exact ((Dvd.intro _ sq.symm).trans (sub_dvd_pow_sub_pow _ _ j)).mul_left _
  have d2 : β ^ 2 ∣ β ^ (2 * j + 1) := pow_dvd_pow _ (by omega)
  have d3 : β ^ 2 ∣ β := by
    have k := dvd_sub d1 d2
    have : (α ^ (2 * j + 1) - α) - β ^ (2 * j + 1) = -β := by linear_combination h
    rw [this] at k
    exact (dvd_neg.mp k)
  have := norm_dvd d3
  rw [map_pow] at this
  simp [norm_def] at this

/-- The binomial expansion of `(1 + √-7) ^ m`, with the coefficient of `√-7` modulo `7`. -/
lemma expansion (m : ℕ) : ∃ U V : ℤ, (1 + r) ^ m = (1 + 7 * U : ℤ) + (m + 7 * V : ℤ) * r := by
  induction m with
  | zero => exact ⟨0, 0, by simp⟩
  | succ m ih =>
    obtain ⟨U, V, h⟩ := ih
    refine ⟨U - m - 7 * V, U + V, ?_⟩
    rw [pow_succ, h]; push_cast
    linear_combination ((m : S) + 7 * V) * r_sq

/-- Step 4: three classes modulo `42`. -/
lemma classes {m : ℕ} (ho : Odd m) (h : α ^ m - β ^ m = -r) :
    m % 42 = 3 ∨ m % 42 = 5 ∨ m % 42 = 13 := by
  obtain ⟨U, V, e⟩ := expansion m
  have e' : (1 - r) ^ m = (1 + 7 * U : ℤ) - (m + 7 * V : ℤ) * r := by
    have := congrArg star e
    rw [star_pow, star_add, star_one, star_r, ← sub_eq_add_neg, star_add, star_mul, star_intCast,
      star_intCast, star_r] at this
    rw [this]; ring
  rw [← two_α, mul_pow] at e
  rw [← two_β, mul_pow] at e'
  have r0 : r ≠ 0 := by intro e; have := r_sq; rw [e] at this; norm_num at this
  have key : ((-2 ^ m : ℤ) : S) * r = ((2 * (m + 7 * V) : ℤ) : S) * r := by
    push_cast at *; linear_combination e - e' - 2 ^ m * h
  have im : -(2 : ℤ) ^ m = 2 * (m + 7 * V) := Int.cast_injective (mul_right_cancel₀ r0 key)
  obtain ⟨j, rfl⟩ := ho
  have main : -(2 : ℤ) ^ (2 * j) = (2 * j + 1 : ℕ) + 7 * V := by
    rw [pow_succ] at im; linarith
  have p : ∀ a b : ℕ, (2 : ℤ) ^ (3 * a + b) % 7 = 2 ^ b % 7 := by
    intro a b
    have := ((show (2 : ℤ) ^ 3 ≡ 1 [ZMOD 7] by decide).pow a).mul_right (2 ^ b)
    rw [one_pow, one_mul, ← pow_mul, ← pow_add] at this
    exact this
  have hj : j = 3 * (j / 3) + j % 3 := by omega
  have q := p (2 * (j / 3)) (2 * (j % 3))
  rw [show 3 * (2 * (j / 3)) + 2 * (j % 3) = 2 * j by omega] at q
  have : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases this with c | c | c <;> rw [c] at q <;> norm_num at q <;> push_cast at main <;> omega

lemma seven_pow (v : ℕ) : 2 * (v + 1) + 5 ≤ 7 ^ (v + 1) := by
  induction v with
  | zero => norm_num
  | succ v ih => rw [pow_succ]; omega

/-- The terms of degree at least two in Step 5. -/
lemma term {d l k : ℕ} (hd : 7 ^ l ∣ d) (d0 : 0 < d) (hk : 2 ≤ k) :
    (7 : S) ^ (l + 1) ∣ r ^ k * (d.choose k : S) := by
  obtain ⟨v, k', nk, ek⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) 7 (by norm_num)
  have big : 2 * (v + 1) ≤ k := by
    have k0 : 0 < k' := Nat.pos_of_ne_zero (by rintro rfl; simp at nk)
    have : 7 ^ v ≤ k := by rw [ek]; exact Nat.le_mul_of_pos_right _ k0
    rcases v with _ | v
    · omega
    · have := seven_pow v; omega
  have d1 : (7 : S) ^ (v + 1) ∣ r ^ k := by
    refine dvd_trans ?_ (pow_dvd_pow r big)
    rw [pow_mul, r_sq]; exact pow_dvd_pow_of_dvd (dvd_neg.mpr dvd_rfl) _
  -- `k C(d,k) = d C(d-1,k-1)`
  have d2 : 7 ^ l ∣ d.choose k * 7 ^ v := by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have c : Nat.Coprime (7 ^ l) k' :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr nk)
    refine c.dvd_of_dvd_mul_right ?_
    rw [mul_assoc, ← ek, ← Nat.add_one_mul_choose_eq]
    exact hd.mul_right _
  rcases le_or_gt v l with vl | vl
  · have d3 : 7 ^ (l - v) ∣ d.choose k := by
      apply Nat.dvd_of_mul_dvd_mul_right (pow_pos (by norm_num : 0 < 7) v)
      rwa [← pow_add, Nat.sub_add_cancel vl]
    have d3 : (7 : S) ^ (l - v) ∣ (d.choose k : S) := by
      have := Nat.cast_dvd_cast (α := S) d3
      simpa using this
    have := mul_dvd_mul d1 d3
    rwa [← pow_add, show v + 1 + (l - v) = l + 1 by omega] at this
  · exact ((pow_dvd_pow _ (by omega)).trans d1).mul_right _

/-- `(1 + √-7) ^ d` is `1 + d√-7` modulo `7 ^ (l + 1)`. -/
lemma binomial {d l : ℕ} (hd : 7 ^ l ∣ d) (d2 : 2 ≤ d) :
    (7 : S) ^ (l + 1) ∣ (1 + r) ^ d - 1 - d * r := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have : (1 + r) ^ (e + 2) - 1 - (e + 2 : ℕ) * r =
      ∑ k ∈ Finset.range (e + 1), r ^ (k + 2) * ((e + 2).choose (k + 2) : S) := by
    rw [add_comm 1 r, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
    simp; ring
  rw [this]
  exact Finset.dvd_sum fun k _ => term hd (by omega) (by omega)

lemma dvd_star {M x : S} (h : M ∣ x) : star M ∣ star x := by
  obtain ⟨c, rfl⟩ := h; exact ⟨star c, by rw [star_mul, mul_comm]⟩

/-- Step 5: two solutions in one class are equal. -/
lemma unique {m₁ d : ℕ} (hd : 0 < d) (h42 : 42 ∣ d) (h1 : α ^ m₁ - β ^ m₁ = -r)
    (h2 : α ^ (m₁ + d) - β ^ (m₁ + d) = -r) : False := by
  obtain ⟨l, e, ne, ed⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 7 (by norm_num)
  have e6 : 6 ∣ e := by
    have : 6 ∣ 7 ^ l * e := by rw [← ed]; exact Dvd.dvd.trans (by norm_num) h42
    exact (Nat.Coprime.pow_right l (by norm_num : Nat.Coprime 6 7)).dvd_of_dvd_mul_left this
  obtain ⟨f, rfl⟩ := e6
  set M : S := 7 ^ (l + 1)
  have two : M ∣ 2 ^ d - 1 := by
    have a : ((7 : ℕ) : S) ∣ 2 ^ 6 - 1 := ⟨9, by norm_num⟩
    have b := dvd_sub_pow_of_dvd_sub a l
    have c := b.trans (sub_dvd_pow_sub_pow _ _ f)
    rw [one_pow, one_pow, ← pow_mul, ← pow_mul] at c
    rw [ed, show 7 ^ l * (6 * f) = 6 * (7 ^ l * f) by ring]
    push_cast at c
    exact c
  have bin := binomial (l := l) (Dvd.intro _ ed.symm)
    ((Nat.le_of_dvd hd h42).trans' (by norm_num))
  have a1 : M ∣ α ^ d - 1 - d * r := by
    have := dvd_sub bin (two.mul_right (α ^ d))
    rw [← two_α, mul_pow] at this
    convert this using 1; ring
  -- `2 ^ m₁ (α ^ m - α ^ m₁)` is `d√-7`
  have a2 : M ∣ 2 ^ m₁ * (α ^ (m₁ + d) - α ^ m₁) - d * r := by
    obtain ⟨g, hg⟩ : r ∣ (1 + r) ^ m₁ - 1 ^ m₁ :=
      (show r ∣ (1 + r) - 1 by simp).trans (sub_dvd_pow_sub_pow _ _ _)
    rw [one_pow, ← two_α, mul_pow] at hg
    have k : M ∣ (d : S) * r ^ 2 := by
      rw [r_sq, ed]; exact ⟨-(6 * f : ℕ), by simp only [M]; push_cast; ring⟩
    convert dvd_add (a1.mul_left (2 ^ m₁ * α ^ m₁)) (k.mul_right g) using 1
    rw [pow_add]; linear_combination ((d : S) * r) * hg
  have a3 : M ∣ 2 ^ m₁ * (β ^ (m₁ + d) - β ^ m₁) + d * r := by
    have := dvd_star a2
    have sM : star M = M := by simp [M]
    rw [sM, star_sub, star_mul, star_sub, star_α_pow, star_α_pow, star_mul, star_r, star_pow,
      star_ofNat, star_natCast] at this
    convert this using 1; ring
  have a4 : M ∣ 2 * d * r := by
    have := dvd_sub a3 a2
    convert this using 1; linear_combination (2 ^ m₁) * (h2 - h1)
  -- compare the norms
  have n := norm_dvd a4
  have nr : r.norm = 7 := by simp [norm_def]
  have nM : M.norm = 7 ^ (2 * (l + 1)) := by
    have : (7 : S).norm = 7 ^ 2 := by exact_mod_cast QuadraticAlgebra.norm_natCast (a := (-2 : ℤ)) (b := 1) 7
    simp only [M]; rw [map_pow, this, ← pow_mul]
  have n2 : (2 : S).norm = 2 ^ 2 := by
    exact_mod_cast QuadraticAlgebra.norm_natCast (a := (-2 : ℤ)) (b := 1) 2
  rw [map_mul, map_mul, nr, nM, n2, QuadraticAlgebra.norm_natCast] at n
  have n' : 7 ^ (2 * (l + 1)) ∣ 2 ^ 2 * d ^ 2 * 7 := by exact_mod_cast n
  have : 7 ^ (2 * l + 1) * 7 ∣ 7 ^ (2 * l + 1) * (4 * (6 * f) ^ 2) := by
    convert n' using 1
    · ring
    · rw [ed]; ring
  have := Nat.dvd_of_mul_dvd_mul_left (by positivity) this
  have p7 : Nat.Prime 7 := by norm_num
  rcases p7.dvd_mul.mp this with k | k
  · norm_num at k
  · exact ne (p7.dvd_of_dvd_pow k)

lemma negative {x m : ℕ} (ho : Odd m) (h1 : 1 < m) (h : x ^ 2 + 7 = 2 ^ (m + 2)) :
    α ^ m - β ^ m = -r :=
  (inRing (by omega) h).resolve_left (sign ho h1)

/-- The first number of a class is the only solution in it. -/
lemma first {m m₀ : ℕ} (c : m % 42 = m₀) (h0 : α ^ m₀ - β ^ m₀ = -r)
    (h : α ^ m - β ^ m = -r) : m = m₀ := by
  by_contra ne
  exact unique (m₁ := m₀) (d := m - m₀) (by omega) (by omega) h0
    (by rwa [show m₀ + (m - m₀) = m by omega])

/-- nt.diophantine.ramanujan-nagell.proof -/
theorem ramanujanNagell (x n : ℕ) (hx : 0 < x) (hn : 0 < n) :
    x ^ 2 + 7 = 2 ^ n ↔ (x = 1 ∧ n = 3) ∨ (x = 3 ∧ n = 4) ∨ (x = 5 ∧ n = 5) ∨
      (x = 11 ∧ n = 7) ∨ (x = 181 ∧ n = 15) := by
  constructor
  swap
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  intro h
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨rfl, rfl⟩ := evenExponent h; simp
  have k1 : k ≠ 0 := by rintro rfl; norm_num at h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hm : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by ring
  rw [hm] at h ⊢
  have om : Odd (2 * j + 1) := ⟨j, rfl⟩
  have root {y : ℕ} (e : x ^ 2 = y ^ 2) : x = y := Nat.pow_left_injective (by norm_num) e
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · left; exact ⟨root (by norm_num at h ⊢; omega), rfl⟩
  have D := negative om (by omega) h
  rcases classes om D with c | c | c
  · have e := first c (negative (x := 5) (by decide) (by norm_num) (by norm_num)) D
    rw [e] at h ⊢
    exact Or.inr (Or.inr (Or.inl ⟨root (by omega), rfl⟩))
  · have e := first c (negative (x := 11) (by decide) (by norm_num) (by norm_num)) D
    rw [e] at h ⊢
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨root (by omega), rfl⟩)))
  · have e := first c (negative (x := 181) (by decide) (by norm_num) (by norm_num)) D
    rw [e] at h ⊢
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨root (by omega), rfl⟩)))

end Arche.Lessons.Diophantine.RamanujanNagell
