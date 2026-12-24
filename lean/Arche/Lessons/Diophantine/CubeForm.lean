import Arche.Lessons.Diophantine.Factor

namespace Arche.Lessons.Diophantine.CubeForm
open QuadraticAlgebra Factor

/-- The ring `ℤ[ω]`. -/
abbrev E := R (-1) (-1)

/-- `p + q √-3`, where `√-3 = 1 + 2ω`. -/
def root (p q : ℤ) : E := ⟨p + q, 2 * q⟩

lemma root_eq (p q : ℤ) : root p q = (p : E) + (q : E) * (1 + 2 * ω) := by
  ext <;> simp [root] ; ring

lemma sqrt_sq : (1 + 2 * ω : E) ^ 2 = -3 := by
  ext <;> simp [pow_two]

lemma star_root (p q : ℤ) : star (root p q) = root p (-q) := by
  ext <;> simp [root]; ring

lemma norm_root (p q : ℤ) : (root p q).norm = p ^ 2 + 3 * q ^ 2 := by
  simp [root, norm_def]; ring

/-- Step 1. -/
lemma coprimeFactors {p q s : ℤ} (hc : IsCoprime p q) (ho : Odd (p + q))
    (h : p ^ 2 + 3 * q ^ 2 = s ^ 3) (d : E) (h1 : d ∣ root p q) (h2 : d ∣ star (root p q)) :
    IsUnit d := by
  have so : Odd (s ^ 3) := by
    rw [← h]
    have : p ^ 2 + 3 * q ^ 2 = (p + q) ^ 2 + 2 * (q ^ 2 - p * q) := by ring
    rw [this]; exact ho.pow.add_even (even_two_mul _)
  have nd {x y : E} (k : x ∣ y) : x.norm ∣ y.norm := map_dvd QuadraticAlgebra.norm k
  have n0 : d.norm ∣ s ^ 3 := by rw [← h, ← norm_root]; exact nd h1
  have n1 : d.norm ∣ 4 * p ^ 2 := by
    have := nd (dvd_add h1 h2)
    rw [star_root] at this
    convert this using 1; simp [root, norm_def]; ring
  have n2 : d.norm ∣ 4 * (3 * q ^ 2) := by
    have := nd (dvd_sub h1 h2)
    rw [star_root] at this
    convert this using 1; simp [root, norm_def]; ring
  have od : IsCoprime d.norm 4 := by
    have : ¬ (2 : ℤ) ∣ d.norm := fun k => by
      obtain ⟨x, hx⟩ := k.trans n0
      obtain ⟨y, hy⟩ := so
      omega
    simpa using ((Int.prime_two.coprime_iff_not_dvd.mpr this).symm).pow_right (n := 2)
  have m1 := od.dvd_of_dvd_mul_left n1
  have m2 := od.dvd_of_dvd_mul_left n2
  have m3 : d.norm ∣ 3 := by
    obtain ⟨x, y, e⟩ := hc.pow (m := 2) (n := 2)
    have : (3 : ℤ) = 3 * x * p ^ 2 + y * (3 * q ^ 2) := by linear_combination -3 * e
    rw [this]; exact dvd_add (m1.mul_left _) (m2.mul_left _)
  have : d.norm = 1 ∨ d.norm = 3 := by
    have := Int.le_of_dvd (by norm_num) m3
    have := (Factor.norm_nonneg d).lt_of_ne' (by rintro e; rw [e] at m3; norm_num at m3)
    interval_cases d.norm <;> simp_all
  rcases this with e | e
  · exact unit_norm.mpr e
  · exfalso
    have p3 : Prime (3 : ℤ) := Int.prime_three
    rw [e] at n0
    have s3 := p3.dvd_of_dvd_pow n0
    have hp : (3 : ℤ) ∣ p := p3.dvd_of_dvd_pow (by rw [e] at m1; exact m1)
    have hq : (3 : ℤ) ∣ q := by
      obtain ⟨x, rfl⟩ := s3
      obtain ⟨y, rfl⟩ := hp
      exact p3.dvd_of_dvd_pow (n := 2) ⟨3 * x ^ 3 - y ^ 2, by linarith⟩
    exact p3.not_isUnit (hc.isUnit_of_dvd' hp hq)

/-- One of the three numbers with the same cube has the form `a + b √-3`. -/
lemma chooseRoot (v : E) :
    ∃ a b : ℤ, v ^ 3 = root a b ^ 3 := by
  have w3 : (ω : E) ^ 3 = 1 := by ext <;> simp [pow_succ]
  have form (x : E) (h : Even x.im) : ∃ a b, x = root a b := by
    obtain ⟨b, hb⟩ := h
    exact ⟨x.re - b, b, by ext <;> simp [root]; omega⟩
  rcases Int.even_or_odd v.im with i | i
  · obtain ⟨a, b, e⟩ := form v i
    exact ⟨a, b, by rw [e]⟩
  rcases Int.even_or_odd v.re with r | r
  · -- `v ≡ ω`, and `ω² v` is `1` modulo `2`
    obtain ⟨a, b, e⟩ := form (ω ^ 2 * v) (by simpa [pow_two] using r.neg)
    exact ⟨a, b, by rw [← e, mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, w3]; simp⟩
  · -- `v ≡ ω²`, and `ω v` is `1` modulo `2`
    obtain ⟨a, b, e⟩ := form (ω * v) (by
      simpa [sub_eq_add_neg] using r.add_odd i.neg)
    exact ⟨a, b, by rw [← e, mul_pow, w3, one_mul]⟩

lemma root_cube (a b : ℤ) :
    root a b ^ 3 = root (a ^ 3 - 9 * a * b ^ 2) (3 * a ^ 2 * b - 3 * b ^ 3) := by
  ext <;> simp [root, pow_succ] <;> ring

/-- Step 2: the unit is one. -/
lemma isCube {p q s : ℤ} (hc : IsCoprime p q) (ho : Odd (p + q))
    (h : p ^ 2 + 3 * q ^ 2 = s ^ 3) : ∃ a b : ℤ, root p q = root a b ^ 3 := by
  have hn : Odd (root p q).norm := by
    rw [norm_root]
    have : p ^ 2 + 3 * q ^ 2 = (p + q) ^ 2 + 2 * (q ^ 2 - p * q) := by ring
    rw [this]; exact ho.pow.add_even (even_two_mul _)
  have prod : root p q * star (root p q) = (s : E) ^ 3 := by
    rw [← algebraMap_norm_eq_mul_star, norm_root, h, map_pow]; rfl
  have ne : (s : E) ^ 3 ≠ 0 := by
    intro e
    rw [← prod] at e
    have : (root p q).norm = 0 := by
      rcases mul_eq_zero.mp e with e | e
      · rw [e]; exact QuadraticAlgebra.norm_zero
      · rw [← QuadraticAlgebra.norm_star, e]; exact QuadraticAlgebra.norm_zero
    rw [this] at hn; exact absurd hn (by decide)
  obtain ⟨ε, v, e⟩ := powers prod ne (coprimeFactors hc ho h)
  have vo : Odd v.norm := by
    rw [e, map_mul, unit_norm.mp ε.isUnit, one_mul, map_pow] at hn
    exact (Int.odd_pow' (by norm_num)).mp hn
  -- `-1` is a cube, so the unit may be taken from `1, ω, ω²`
  have red : ∃ (w : E), (w = 1 ∨ w = ω ∨ w = ω ^ 2) ∧
      ∃ v' : E, Odd v'.norm ∧ root p q = w * v' ^ 3 := by
    rcases (units_eisenstein ε).mp ε.isUnit with u | u | u | u | u | u <;> rw [u] at e
    · exact ⟨1, by simp, v, vo, e⟩
    · exact ⟨1, by simp, -v, by simpa using vo, by rw [e]; ring⟩
    · exact ⟨ω, by simp, v, vo, e⟩
    · exact ⟨ω, by simp, -v, by simpa using vo, by rw [e]; ring⟩
    · exact ⟨ω ^ 2, by simp, v, vo, e⟩
    · exact ⟨ω ^ 2, by simp, -v, by simpa using vo, by rw [e]; ring⟩
  obtain ⟨w, hw, v', vo', e'⟩ := red
  obtain ⟨a, b, c⟩ := chooseRoot v'
  refine ⟨a, b, ?_⟩
  rw [c] at e'
  -- compare modulo `2`
  have cn : Odd (root a b ^ 3).norm := by rw [← c, map_pow]; exact vo'.pow
  rw [root_cube] at e' cn ⊢
  rw [norm_root] at cn
  set A := a ^ 3 - 9 * a * b ^ 2
  set B := 3 * a ^ 2 * b - 3 * b ^ 3
  have AB : Odd (A + B) := by
    have : A ^ 2 + 3 * B ^ 2 = (A + B) ^ 2 + 2 * (B ^ 2 - A * B) := by ring
    rw [this] at cn
    have := (Int.odd_add.mp cn).mpr (even_two_mul _)
    exact (Int.odd_pow' (by norm_num)).mp this
  have im := congrArg QuadraticAlgebra.im e'
  rcases hw with rfl | rfl | rfl
  · rw [e', one_mul]
  · simp [root] at im
    obtain ⟨k, hk⟩ := AB; omega
  · simp [root, pow_two] at im
    obtain ⟨k, hk⟩ := AB; omega

/-- nt.diophantine.cube-form.proof -/
theorem cubeForm {p q : ℤ} (hc : IsCoprime p q)
    (par : (Even p ∧ ¬ Even q) ∨ (¬ Even p ∧ Even q)) (h : ∃ s : ℤ, p ^ 2 + 3 * q ^ 2 = s ^ 3) :
    ∃ a b : ℤ, p = a * (a - 3 * b) * (a + 3 * b) ∧ q = 3 * b * (a - b) * (a + b) ∧
      IsCoprime a b ∧ ((Even a ∧ ¬ Even b) ∨ (¬ Even a ∧ Even b)) := by
  obtain ⟨s, h⟩ := h
  have ho : Odd (p + q) := by
    rw [← Int.not_even_iff_odd, Int.even_add]; tauto
  obtain ⟨a, b, e⟩ := isCube hc ho h
  rw [root_cube] at e
  have e2 := congrArg QuadraticAlgebra.im e
  have e1 := congrArg QuadraticAlgebra.re e
  simp only [root] at e1 e2
  have hq : q = 3 * b * (a - b) * (a + b) := by linarith
  have hp : p = a * (a - 3 * b) * (a + 3 * b) := by linarith
  refine ⟨a, b, hp, hq, ?_, ?_⟩
  · obtain ⟨x, y, k⟩ := hc
    exact ⟨x * ((a - 3 * b) * (a + 3 * b)), y * (3 * (a - b) * (a + b)), by
      rw [hp, hq] at k; linear_combination k⟩
  · by_contra k
    have ev : Even (a + b) := by rw [Int.even_add]; tauto
    have : Even q := by rw [hq]; exact ev.mul_left _
    have : Even p := by
      rw [hp]
      have : a + 3 * b = (a + b) + 2 * b := by ring
      rw [this]; exact (ev.add (even_two_mul _)).mul_left _
    tauto

end Arche.Lessons.Diophantine.CubeForm
