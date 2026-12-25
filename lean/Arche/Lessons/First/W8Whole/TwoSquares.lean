import Arche.Lessons.First.W8Whole.GaussianExamples

/-! # All ways to write 1105 as a sum of two squares -/

namespace Arche.Lessons.First.W8Whole.TwoSquares
open Arche.Gauss Zsqrtd GaussianTable GaussianExamples

/-- One member of the pair `z`, `z̄`. -/
def pick (z : G) (b : Bool) : G := if b then z else star z

/-- The product of one member of each of the three pairs. -/
def prod (c : Bool × Bool × Bool) : G :=
  pick (2 + i) c.1 * pick (3 + 2 * i) c.2.1 * pick (4 + i) c.2.2

theorem pick_norm (z : G) (b : Bool) : N (pick z b) = N z := by
  cases b <;> simp [pick, normFormula]

/-- The three pairs consist of Gaussian primes that are not associated, over `5`, `13` and `17`. -/
theorem pairs : ∀ z ∈ ({2 + i, 3 + 2 * i, 4 + i} : Set G),
    (N z).Prime ∧ N z % 4 = 1 ∧ Prime z ∧ ¬ Associated z (star z) := by
  have key (z : G) (h : (N z).Prime) (h1 : N z % 4 = 1) :
      (N z).Prime ∧ N z % 4 = 1 ∧ Prime z ∧ ¬ Associated z (star z) :=
    ⟨h, h1, normPrime h, not_associated h h1 (normPrime h) rfl⟩
  rintro z (rfl | rfl | rfl)
  · exact key _ (by rw [show N (2 + i) = 5 by decide]; norm_num) (by decide)
  · exact key _ (by rw [show N (3 + 2 * i) = 13 by decide]; norm_num) (by decide)
  · exact key _ (by rw [show N (4 + i) = 17 by decide]; norm_num) (by decide)

theorem pick_prime {z : G} (hz : z ∈ ({2 + i, 3 + 2 * i, 4 + i} : Set G)) (b : Bool) :
    Prime (pick z b) := normPrime (by rw [pick_norm]; exact (pairs z hz).1)

/-- Step 1. A Gaussian prime that divides `1105` is associated to one of the six numbers. -/
theorem six {ρ : G} (hρ : Prime ρ) (d : ρ ∣ (1105 : G)) :
    ∃ z ∈ ({2 + i, 3 + 2 * i, 4 + i} : Set G), ∃ b, Associated ρ (pick z b) := by
  have one (z : G) (hz : z ∈ ({2 + i, 3 + 2 * i, 4 + i} : Set G)) (d : ρ ∣ (N z : G)) :
      ∃ b, Associated ρ (pick z b) := by
    obtain ⟨p, m, q, -⟩ := pairs z hz
    rcases primes_over p m q (conjugate z) hρ d with a | a
    · exact ⟨true, a⟩
    · exact ⟨false, a⟩
  have e : (1105 : G) = N (2 + i) * N (3 + 2 * i) * N (4 + i) := by decide
  rw [e] at d
  rcases hρ.dvd_or_dvd d with d | d
  · rcases hρ.dvd_or_dvd d with d | d
    · exact ⟨_, by simp, one _ (by simp) d⟩
    · exact ⟨_, by simp, one _ (by simp) d⟩
  · exact ⟨_, by simp, one _ (by simp) d⟩

/-- Step 1. If the norm of a divisor `w` of `1105` is divisible by the norm of one of the three
numbers `z`, one of the prime factors of `w` lies over it, since the product of their norms is `N w`. -/
theorem factor_over {w z : G} (hw : w ∣ (1105 : G)) (hz : z ∈ ({2 + i, 3 + 2 * i, 4 + i} : Set G))
    (d : N z ∣ N w) : ∃ b, pick z b ∣ w := by
  let _ : UniqueFactorizationMonoid G := Arche.QuadraticNorm.unique
  have w0 : w ≠ 0 := by rintro rfl; revert hw; rw [zero_dvd_iff]; decide
  obtain ⟨s, hs, a⟩ := UniqueFactorizationMonoid.exists_prime_factors w w0
  have pz := (pairs z hz).1
  rw [← norm_associated a, norm_prod] at d
  obtain ⟨ρ, hρ, dρ⟩ := pz.prime.exists_mem_multiset_map_dvd d
  have ρw : ρ ∣ w := (Multiset.dvd_prod hρ).trans a.dvd
  obtain ⟨z', hz', b, a'⟩ := six (hs ρ hρ) (ρw.trans hw)
  rw [norm_associated a', pick_norm, Nat.prime_dvd_prime_iff_eq pz (pairs z' hz').1] at dρ
  have : z = z' := by
    rcases hz with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl <;>
      first | rfl | exact absurd dρ (by decide)
  exact ⟨b, this ▸ a'.symm.dvd.trans ρw⟩

/-- Step 1. A number of norm `1105` is one of the products, up to a unit. -/
theorem eight {w : G} (h : N w = 1105) : ∃ c, Associated w (prod c) := by
  have hw : w ∣ (1105 : G) := by
    have := conjugate w
    rw [h] at this
    exact ⟨star w, by exact_mod_cast this⟩
  obtain ⟨b, w₁, rfl⟩ := factor_over (z := 2 + i) hw (by simp) (by rw [h]; decide)
  have h₁ : N w₁ = 221 := by
    rw [normMul, pick_norm, show N (2 + i) = 5 by decide] at h; omega
  have hw₁ := (dvd_mul_left w₁ _).trans hw
  obtain ⟨b', w₂, rfl⟩ := factor_over (z := 3 + 2 * i) hw₁ (by simp) (by rw [h₁]; decide)
  have h₂ : N w₂ = 17 := by
    rw [normMul, pick_norm, show N (3 + 2 * i) = 13 by decide] at h₁; omega
  have hw₂ := (dvd_mul_left w₂ _).trans hw₁
  obtain ⟨b'', u, rfl⟩ := factor_over (z := 4 + i) hw₂ (by simp) (by rw [h₂]; decide)
  have hu : IsUnit u := unit.mp (by
    rw [normMul, pick_norm, show N (4 + i) = 17 by decide] at h₂; omega)
  refine ⟨(b, b', b''), ?_⟩
  rw [← mul_assoc, ← mul_assoc]
  exact (associated_mul_unit_right _ u hu).symm

theorem prod_norm (c) : N (prod c) = 1105 := by
  simp only [prod, normMul, pick_norm]; decide

/-- Step 1. Different choices give numbers that are not associated: each prime factor of one
product is associated to a factor of the other one, and the norm tells to which. -/
theorem choices {c c' : Bool × Bool × Bool} (a : Associated (prod c) (prod c')) : c = c' := by
  have same (z : G) (hz : z ∈ ({2 + i, 3 + 2 * i, 4 + i} : Set G)) (b b' : Bool)
      (a : Associated (pick z b) (pick z b')) : b = b' := by
    have no := (pairs z hz).2.2.2
    cases b <;> cases b'
    · rfl
    · exact absurd a.symm no
    · exact absurd a no
    · rfl
  have find (z : G) (hz : z ∈ ({2 + i, 3 + 2 * i, 4 + i} : Set G)) (b : Bool)
      (d : pick z b ∣ prod c') : ∃ z' ∈ ({2 + i, 3 + 2 * i, 4 + i} : Set G), ∃ b',
        Associated (pick z b) (pick z' b') ∧ (z' = 2 + i ∧ b' = c'.1 ∨
          z' = 3 + 2 * i ∧ b' = c'.2.1 ∨ z' = 4 + i ∧ b' = c'.2.2) := by
    have h := pick_prime hz b
    have irr := h.irreducible
    rcases h.dvd_or_dvd d with d | d
    · rcases h.dvd_or_dvd d with d | d
      · exact ⟨_, by simp, _, h.associated_of_dvd (pick_prime (by simp) _) d, by simp⟩
      · exact ⟨3 + 2 * i, by simp, _, h.associated_of_dvd (pick_prime (by simp) _) d,
          .inr (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨4 + i, by simp, _, h.associated_of_dvd (pick_prime (by simp) _) d,
        .inr (.inr ⟨rfl, rfl⟩)⟩
  have n5 : N (2 + i) = 5 := by decide
  have n13 : N (3 + 2 * i) = 13 := by decide
  have n17 : N (4 + i) = 17 := by decide
  have d1 : pick (2 + i) c.1 ∣ prod c := ⟨_, mul_assoc _ _ _⟩
  have d2 : pick (3 + 2 * i) c.2.1 ∣ prod c := (dvd_mul_left _ _).mul_right _
  have d3 : pick (4 + i) c.2.2 ∣ prod c := dvd_mul_left _ _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · obtain ⟨z', -, b', e, h⟩ := find _ (by simp) _ (d1.trans a.dvd)
    have n := norm_associated e
    rw [pick_norm, pick_norm] at n
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact same _ (by simp) _ _ e
    all_goals omega
  · obtain ⟨z', -, b', e, h⟩ := find _ (by simp) _ (d2.trans a.dvd)
    have n := norm_associated e
    rw [pick_norm, pick_norm] at n
    rcases h with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · omega
    · exact same _ (by simp) _ _ e
    · omega
  · obtain ⟨z', -, b', e, h⟩ := find _ (by simp) _ (d3.trans a.dvd)
    have n := norm_associated e
    rw [pick_norm, pick_norm] at n
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · omega
    · omega
    · exact same _ (by simp) _ _ e

/-- The four units. -/
def four : Fin 4 → G := ![1, -1, i, -i]

theorem four_unit (k) : IsUnit (four k) := unit.mp (by revert k; decide)

theorem four_injective : ∀ k k', four k = four k' → k = k' := by decide

/-- The pairs with signs and in any order. -/
def Signed : Set (ℤ × ℤ) := {q | q.1 ^ 2 + q.2 ^ 2 = 1105}

/-- The pairs in the problem. -/
def Ordered : Set (ℤ × ℤ) := {q | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 = 1105}

theorem norm_int (z : G) : (N z : ℤ) = z.re ^ 2 + z.im ^ 2 := by
  rw [normFormula]; push_cast; simp

/-- Step 2. The `8 * 4` products with units are the pairs, and they are different. -/
theorem step2 : Signed.ncard = 32 := by
  let F : (Bool × Bool × Bool) × Fin 4 → ℤ × ℤ :=
    fun t => ((four t.2 * prod t.1).re, (four t.2 * prod t.1).im)
  have inj : Function.Injective F := by
    rintro ⟨c, k⟩ ⟨c', k'⟩ h
    have e : four k * prod c = four k' * prod c' :=
      Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    have a : Associated (prod c) (prod c') :=
      (associated_unit_mul_right _ _ (four_unit k)).trans
        (e ▸ (associated_unit_mul_right _ _ (four_unit k')).symm)
    obtain rfl := choices a
    have nz : prod c ≠ 0 := fun h => by
      have := prod_norm c; rw [h] at this; exact absurd this (by decide)
    have := mul_right_cancel₀ nz e
    rw [four_injective k k' this]
  have im : Signed = Set.range F := by
    ext ⟨x, y⟩
    constructor
    · intro h
      let w : G := ⟨x, y⟩
      have n : N w = 1105 := by
        have := norm_int w
        rw [show w.re ^ 2 + w.im ^ 2 = 1105 from h] at this
        exact_mod_cast this
      obtain ⟨c, a⟩ := eight n
      have : ∃ k, w = four k * prod c := by
        rcases (associated_iff _ _).mp a.symm with e | e | e | e
        · exact ⟨0, by simpa [four] using e⟩
        · exact ⟨1, by simpa [four] using e⟩
        · exact ⟨2, by simpa [four] using e⟩
        · exact ⟨3, by simpa [four] using e⟩
      obtain ⟨k, e⟩ := this
      exact ⟨(c, k), by simp only [F, ← e]; rfl⟩
    · rintro ⟨⟨c, k⟩, h⟩
      have n : N (four k * prod c) = 1105 := by
        rw [normMul, unit.mpr (four_unit k), prod_norm]
      have := norm_int (four k * prod c)
      rw [n] at this
      rw [← h]
      exact this.symm
  rw [im, ← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ]
  simp

/-- `1105` is not a square and not twice a square, so the coordinates are not `0` and have different
absolute values. -/
theorem generic {x y : ℤ} (h : x ^ 2 + y ^ 2 = 1105) : x ≠ 0 ∧ y ≠ 0 ∧ |x| ≠ |y| := by
  have no (z : ℤ) : z ^ 2 ≠ 1105 := by
    intro e
    have : |z| < 34 := abs_lt_of_sq_lt_sq (by omega) (by norm_num)
    have : 33 < |z| := lt_of_pow_lt_pow_left₀ 2 (abs_nonneg z) (by rw [sq_abs]; omega)
    omega
  refine ⟨?_, ?_, fun e => ?_⟩
  · rintro rfl; exact no y (by linarith)
  · rintro rfl; exact no x (by linarith)
  · have := (sq_eq_sq_iff_abs_eq_abs x y).mpr e
    omega

/-- A sign. -/
def sg (b : Bool) (x : ℤ) : ℤ := if b then x else -x

/-- Changing the signs and the order. -/
def change (t : (ℤ × ℤ) × Bool × Bool × Bool) : ℤ × ℤ :=
  if t.2.2.2 then (sg t.2.1 t.1.1, sg t.2.2.1 t.1.2) else (sg t.2.1 t.1.2, sg t.2.2.1 t.1.1)

/-- Step 3. Each pair with signs arises from exactly one ordered pair in exactly one way. -/
theorem step3 : Signed.ncard = Ordered.ncard * 8 := by
  have im : Signed = change '' (Ordered ×ˢ Set.univ) := by
    ext ⟨x, y⟩
    constructor
    · intro h
      have h' : x ^ 2 + y ^ 2 = 1105 := h
      obtain ⟨-, -, ne⟩ := generic h'
      have sgn (z : ℤ) : sg (decide (0 ≤ z)) |z| = z := by
        by_cases hz : 0 ≤ z
        · simp [sg, hz, abs_of_nonneg hz]
        · simp [sg, hz, abs_of_neg (not_le.mp hz)]
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact ⟨((|x|, |y|), decide (0 ≤ x), decide (0 ≤ y), true),
          ⟨⟨abs_nonneg x, lt.le, by simpa using h'⟩, trivial⟩, by simp [change, sgn]⟩
      · exact ⟨((|y|, |x|), decide (0 ≤ x), decide (0 ≤ y), false),
          ⟨⟨abs_nonneg y, lt.le, by simpa [add_comm] using h'⟩, trivial⟩, by simp [change, sgn]⟩
    · rintro ⟨⟨⟨a, b⟩, s, t, o⟩, ⟨⟨-, -, h⟩, -⟩, e⟩
      rw [← e]
      have h : a ^ 2 + b ^ 2 = 1105 := h
      cases s <;> cases t <;> cases o <;> simp [change, sg, Signed] <;> linarith
  have inj : Set.InjOn change (Ordered ×ˢ Set.univ) := by
    rintro ⟨⟨a, b⟩, s, t, o⟩ ⟨⟨h0, h1, h⟩, -⟩ ⟨⟨a', b'⟩, s', t', o'⟩ ⟨⟨h0', h1', h'⟩, -⟩ e
    simp only at h0 h1 h h0' h1' h'
    obtain ⟨g1, g2, g3⟩ := generic h
    obtain ⟨g1', g2', g3'⟩ := generic h'
    rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)] at g3
    rw [abs_of_nonneg h0', abs_of_nonneg (h0'.trans h1')] at g3'
    clear h h'
    cases s <;> cases t <;> cases o <;> cases s' <;> cases t' <;> cases o' <;>
      simp [change, sg] at e ⊢ <;> omega
  rw [im, inj.ncard_image, Set.ncard_prod, Set.ncard_univ]
  simp

/-- Step 3. Four of the products, multiplied out. -/
theorem products : (2 + i) * (3 + 2 * i) * (4 + i) = 9 + 32 * i ∧
    (2 + i) * (3 + 2 * i) * (4 - i) = 23 + 24 * i ∧
    (2 + i) * (3 - 2 * i) * (4 + i) = 33 + 4 * i ∧
    (2 + i) * (3 - 2 * i) * (4 - i) = 31 - 12 * i := by decide

/-- Step 3. These are the products with the member `2 + i` of the first pair. -/
theorem first_half : prod (true, true, true) = (2 + i) * (3 + 2 * i) * (4 + i) ∧
    prod (true, true, false) = (2 + i) * (3 + 2 * i) * (4 - i) ∧
    prod (true, false, true) = (2 + i) * (3 - 2 * i) * (4 + i) ∧
    prod (true, false, false) = (2 + i) * (3 - 2 * i) * (4 - i) := by decide

/-- Step 3. The products with the other member `2 - i` are the conjugates of these. -/
theorem second_half (b c : Bool) : prod (false, !b, !c) = star (prod (true, b, c)) := by
  revert b c; decide

/-- x.nt.whole.two-squares.solution. The four pairs, and the three steps. -/
theorem two_squares :
    (1105 : ℕ) = 5 * 13 * 17 ∧
    -- step 1
    ((∀ w : G, N w = 1105 ↔ ∃ c, Associated w (prod c)) ∧
      (∀ c c', Associated (prod c) (prod c') → c = c') ∧
      Fintype.card (Bool × Bool × Bool) = 8) ∧
    -- steps 2 and 3
    {q : ℤ × ℤ | q.1 ^ 2 + q.2 ^ 2 = 1105}.ncard = 32 ∧
    {q : ℤ × ℤ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 = 1105}.ncard = 4 ∧
    -- the products, multiplied out
    (((2 + i) * (3 + 2 * i) * (4 + i) = 9 + 32 * i ∧
        (2 + i) * (3 + 2 * i) * (4 - i) = 23 + 24 * i ∧
        (2 + i) * (3 - 2 * i) * (4 + i) = 33 + 4 * i ∧
        (2 + i) * (3 - 2 * i) * (4 - i) = 31 - 12 * i) ∧
      (prod (true, true, true) = (2 + i) * (3 + 2 * i) * (4 + i) ∧
        prod (true, true, false) = (2 + i) * (3 + 2 * i) * (4 - i) ∧
        prod (true, false, true) = (2 + i) * (3 - 2 * i) * (4 + i) ∧
        prod (true, false, false) = (2 + i) * (3 - 2 * i) * (4 - i)) ∧
      ∀ b c, prod (false, !b, !c) = star (prod (true, b, c))) ∧
    -- the answer
    {q : ℤ × ℤ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 = 1105} =
      {(4, 33), (9, 32), (12, 31), (23, 24)} := by
  have c4 : Ordered.ncard = 4 := by have := step2; rw [step3] at this; omega
  refine ⟨by norm_num, ⟨fun w => ⟨eight, fun ⟨c, a⟩ => (norm_associated a).trans (prod_norm c)⟩,
    fun _ _ => choices, by decide⟩, step2, c4, ⟨products, first_half, second_half⟩, ?_⟩
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_of_ncard_ne_zero (s := Ordered) (by omega))
  · rintro q (rfl | rfl | rfl | rfl) <;> norm_num
  · change Ordered.ncard ≤ _
    rw [c4, show ({(4, 33), (9, 32), (12, 31), (23, 24)} : Set (ℤ × ℤ)) =
      (({(4, 33), (9, 32), (12, 31), (23, 24)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) by simp,
      Set.ncard_coe_finset]
    decide

end Arche.Lessons.First.W8Whole.TwoSquares
