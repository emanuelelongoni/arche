import Mathlib
import Arche.Lessons.GenusTheory.SharedForms
import Arche.Lessons.GenusTheory.Classes

/-! Where congruences stop: the discriminants `-23` and `-56`. -/

namespace Arche.Lessons.GenusTheory.TwoDiscriminants
open Arche.Lessons.QuadraticIdeals.Forms (Form eval equivalent)
open Shared SharedForms SharedSigns Classes
noncomputable section

/-- Two classes have the same signs at all primes that divide the discriminant. -/
def SameGenus {d k : ℤ} [Disc d k] (c c' : ClassGroup (R d k)) : Prop :=
  ∀ p : T d k, ∀ n ∈ W c, ∀ n' ∈ W c', eps (d ^ 2 - 4 * k) p n = eps (d ^ 2 - 4 * k) p n'

lemma sameGenus {d k : ℤ} [Disc d k] {c c' : ClassGroup (R d k)} :
    SameGenus c c' ↔ chi c = chi c' := by
  constructor
  · intro h
    obtain ⟨n, hn, -⟩ := W_values c 1 le_rfl
    obtain ⟨n', hn', -⟩ := W_values c' 1 le_rfl
    funext p
    rw [← chi_eq hn, ← chi_eq hn', h p n hn n' hn']
  · intro h p n hn n' hn'
    rw [chi_eq hn, chi_eq hn', h]

/-- Members of `W(c)` as values of the form. -/
lemma W_cls {d k : ℤ} [Disc d k] (f : Form (d ^ 2 - 4 * k)) (n : ℤ) :
    n ∈ W (cls f) ↔ 0 < n ∧ IsCoprime n (d ^ 2 - 4 * k) ∧ ∃ x y : ℤ, eval f x y = n := by
  obtain ⟨I, hI⟩ := realize f
  rw [← cls_eq hI]; exact classes.1 I f hI n

lemma zero_of_sq {y : ℤ} (h : y ^ 2 < 1) : y = 0 :=
  pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by omega) (sq_nonneg y))

lemma sq_cases {n : ℤ} (x : ℤ) (B : ℕ) (h : x ^ 2 = n) (hB : n < (B : ℤ) ^ 2) :
    -(B : ℤ) < x ∧ x < B := abs_lt.mp (abs_lt_of_sq_lt_sq (h ▸ hB) (by positivity))

/-! ### The discriminant `-23` -/

instance disc23 : Disc 1 6 where
  neg := by norm_num
  fund := by
    refine ⟨by norm_num, fun x hx => by omega, fun p hp _ hd => ?_⟩
    have h : p ^ 2 ∣ 23 := by
      have : ((p ^ 2 : ℕ) : ℤ) ∣ ((23 : ℕ) : ℤ) := by push_cast; simpa using hd
      exact_mod_cast this
    have := Nat.le_of_dvd (by norm_num) h
    have : p < 5 := by nlinarith
    have := hp.two_le
    interval_cases p <;> omega

/-- `x² + xy + 6y²`, `2x² + xy + 3y²`, `2x² - xy + 3y²`. -/
def a1 : Form (1 ^ 2 - 4 * 6) := ⟨1, 1, 6, by norm_num, by norm_num⟩
def a2 : Form (1 ^ 2 - 4 * 6) := ⟨2, 1, 3, by norm_num, by norm_num⟩
def a3 : Form (1 ^ 2 - 4 * 6) := ⟨2, -1, 3, by norm_num, by norm_num⟩

lemma ext_form {D : ℤ} {f g : Form D} (a : f.a = g.a) (b : f.b = g.b) (c : f.c = g.c) : f = g := by
  cases f; cases g; simp_all

lemma list23 (f : Form (1 ^ 2 - 4 * 6)) : cls f = cls a1 ∨ cls f = cls a2 ∨ cls f = cls a3 := by
  obtain ⟨g, e, h1, h2⟩ := reduction (by norm_num) _ f rfl
  rw [← cls_iff.mpr e]
  have p := g.pos
  have D := g.disc
  obtain ⟨l, r⟩ := abs_le.mp h1
  have m : g.a < 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr r) (by linarith : 0 ≤ g.a + g.b)]
  have ha : g.a = 1 ∨ g.a = 2 := by omega
  rcases ha with ha | ha <;> rw [ha] at D l r
  · have hb : g.b = 1 ∨ g.b = -1 ∨ g.b = 0 := by omega
    rcases hb with hb | hb | hb <;> rw [hb] at D
    · left; rw [ext_form (g := a1) ha hb (by simp only [a1]; omega)]
    · left
      -- `x² - xy + 6y²` becomes the first form for `x ↦ x + y`
      refine cls_iff.mpr ⟨⟨1, 0, -1, 1⟩, by simp [QuadraticIdeals.Forms.det], fun x y => ?_⟩
      simp only [eval, a1, ha, hb, show g.c = 6 by omega]; ring
    · omega
  · have hb : g.b = 1 ∨ g.b = -1 ∨ g.b = 0 ∨ g.b = 2 ∨ g.b = -2 := by omega
    rcases hb with hb | hb | hb | hb | hb <;> rw [hb] at D
    · right; left; rw [ext_form (g := a2) ha hb (by simp only [a2]; omega)]
    · right; right; rw [ext_form (g := a3) ha hb (by simp only [a3]; omega)]
    all_goals omega

lemma distinct23 : cls a1 ≠ cls a2 ∧ cls a1 ≠ cls a3 ∧ cls a2 ≠ cls a3 := by
  have no (f : Form (1 ^ 2 - 4 * 6)) (h : cls a1 = cls f) (ha : f.a = 2) (hc : f.c = 3)
      (hb : f.b ^ 2 = 1) : False := by
    obtain ⟨x, y, e⟩ := values_cls h (n := 1) ⟨1, 0, by simp [eval, a1]⟩
    simp only [eval, ha, hc] at e
    have e' : (4 * x + f.b * y) ^ 2 + 23 * y ^ 2 = 8 := by linear_combination 8 * e + y ^ 2 * hb
    have : y ^ 2 < 1 := by nlinarith [sq_nonneg (4 * x + f.b * y)]
    have y0 : y = 0 := zero_of_sq this
    rw [y0] at e; ring_nf at e; omega
  refine ⟨fun h => no a2 h rfl rfl (by norm_num [a2]), fun h => no a3 h rfl rfl (by norm_num [a3]),
    fun h => ?_⟩
  obtain ⟨⟨x, y, z, w⟩, dm, e⟩ := cls_iff.mp h
  -- the vectors of value `2` and `3` of the third form
  have e1 := e 1 0
  have e2 := e 0 1
  have e3 := e 1 1
  simp [eval, a2, a3] at e1 e2 e3
  have y0 : y = 0 := by
    have q : (4 * x - y) ^ 2 + 23 * y ^ 2 = 16 := by linear_combination -8 * e1
    exact zero_of_sq (by nlinarith [sq_nonneg (4 * x - y)])
  subst y0
  have hw : (4 * z - w) ^ 2 + 23 * w ^ 2 = 24 := by linear_combination -8 * e2
  have w1 : -2 < w ∧ w < 2 := by constructor <;> nlinarith [sq_nonneg (4 * z - w)]
  have x1 : -2 < x ∧ x < 2 := by constructor <;> nlinarith
  have z1 : -3 < z ∧ z < 3 := by constructor <;> nlinarith
  obtain ⟨w1, w2⟩ := w1
  obtain ⟨x1, x2⟩ := x1
  obtain ⟨z1, z2⟩ := z1
  simp [QuadraticIdeals.Forms.det] at dm
  interval_cases w <;> interval_cases x <;> interval_cases z <;> omega

lemma one23 (c c' : ClassGroup (R 1 6)) : SameGenus c c' := by
  have pf : ((1 : ℤ) ^ 2 - 4 * 6).natAbs.primeFactors = {23} := by
    simpa using Nat.Prime.primeFactors (by norm_num : Nat.Prime 23)
  have triv (c : ClassGroup (R 1 6)) : chi c = 1 := by
    funext p
    have h := chi_prod c
    have : Subsingleton (T 1 6) := ⟨fun a b => Subtype.ext (by
      have ha := (Finset.ext_iff.mp pf a.1).mp a.2
      have hb := (Finset.ext_iff.mp pf b.1).mp b.2
      rw [Finset.mem_singleton] at ha hb; rw [ha, hb])⟩
    rwa [Fintype.prod_subsingleton _ p] at h
  rw [sameGenus, triv, triv]

/-! ### The discriminant `-56` -/

instance disc56 : Disc 0 14 where
  neg := by norm_num
  fund := by
    refine ⟨by norm_num, fun x hx => by omega, fun p hp o hd => ?_⟩
    have h : p ^ 2 ∣ 56 := by
      have : ((p ^ 2 : ℕ) : ℤ) ∣ ((56 : ℕ) : ℤ) := by push_cast; simpa using hd
      exact_mod_cast this
    have := Nat.le_of_dvd (by norm_num) h
    have : p < 8 := by nlinarith
    have := hp.two_le
    interval_cases p <;> first | omega | (revert o; decide)

/-- `x² + 14y²`, `2x² + 7y²`, `3x² + 2xy + 5y²`, `3x² - 2xy + 5y²`. -/
def b1 : Form (0 ^ 2 - 4 * 14) := ⟨1, 0, 14, by norm_num, by norm_num⟩
def b2 : Form (0 ^ 2 - 4 * 14) := ⟨2, 0, 7, by norm_num, by norm_num⟩
def b3 : Form (0 ^ 2 - 4 * 14) := ⟨3, 2, 5, by norm_num, by norm_num⟩
def b4 : Form (0 ^ 2 - 4 * 14) := ⟨3, -2, 5, by norm_num, by norm_num⟩

lemma list56 (f : Form (0 ^ 2 - 4 * 14)) :
    cls f = cls b1 ∨ cls f = cls b2 ∨ cls f = cls b3 ∨ cls f = cls b4 := by
  obtain ⟨g, e, h1, h2⟩ := reduction (by norm_num) _ f rfl
  rw [← cls_iff.mpr e]
  have p := g.pos
  have D := g.disc
  obtain ⟨l, r⟩ := abs_le.mp h1
  have m : g.a < 5 := by nlinarith [mul_nonneg (sub_nonneg.mpr r) (by linarith : 0 ≤ g.a + g.b)]
  have hb : -5 < g.b ∧ g.b < 5 := by omega
  obtain ⟨t, ht⟩ := parity g
  have key : (g.a = 1 ∧ g.b = 0 ∧ g.c = 14) ∨ (g.a = 2 ∧ g.b = 0 ∧ g.c = 7) ∨
      (g.a = 3 ∧ g.b = 2 ∧ g.c = 5) ∨ (g.a = 3 ∧ g.b = -2 ∧ g.c = 5) := by
    generalize g.a = a at *
    generalize g.b = b at *
    generalize g.c = c at *
    obtain ⟨b1, b2⟩ := hb
    interval_cases a <;> interval_cases b <;> omega
  rcases key with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
  · left; rw [ext_form (g := b1) x y z]
  · right; left; rw [ext_form (g := b2) x y z]
  · right; right; left; rw [ext_form (g := b3) x y z]
  · right; right; right; rw [ext_form (g := b4) x y z]

lemma distinct56 : cls b1 ≠ cls b2 ∧ cls b1 ≠ cls b3 ∧ cls b1 ≠ cls b4 ∧ cls b2 ≠ cls b3 ∧
    cls b2 ≠ cls b4 ∧ cls b3 ≠ cls b4 := by
  -- the forms `3x² ± 2xy + 5y²` have neither the value `1` nor the value `2`
  have no (f : Form (0 ^ 2 - 4 * 14)) (ha : f.a = 3) (hc : f.c = 5) (hb : f.b ^ 2 = 4) (n : ℤ)
      (hn : n = 1 ∨ n = 2) (h : ∃ x y : ℤ, eval f x y = n) : False := by
    obtain ⟨x, y, e⟩ := h
    simp only [eval, ha, hc] at e
    have e' : (6 * x + f.b * y) ^ 2 + 56 * y ^ 2 = 12 * n := by linear_combination 12 * e + y ^ 2 * hb
    have y0 : y = 0 := zero_of_sq (by
      have : n ≤ 2 := by omega
      nlinarith [sq_nonneg (6 * x + f.b * y)])
    rw [y0] at e; ring_nf at e; omega
  have v1 : ∃ x y : ℤ, eval b1 x y = 1 := ⟨1, 0, by simp [eval, b1]⟩
  have v2 : ∃ x y : ℤ, eval b2 x y = 2 := ⟨1, 0, by simp [eval, b2]⟩
  refine ⟨fun h => ?_, fun h => no b3 rfl rfl (by norm_num [b3]) 1 (.inl rfl) (values_cls h v1),
    fun h => no b4 rfl rfl (by norm_num [b4]) 1 (.inl rfl) (values_cls h v1),
    fun h => no b3 rfl rfl (by norm_num [b3]) 2 (.inr rfl) (values_cls h v2),
    fun h => no b4 rfl rfl (by norm_num [b4]) 2 (.inr rfl) (values_cls h v2), fun h => ?_⟩
  · obtain ⟨x, y, e⟩ := values_cls h v1
    simp [eval, b2] at e
    have y0 : y = 0 := zero_of_sq (by nlinarith [sq_nonneg x])
    rw [y0] at e; ring_nf at e; omega
  obtain ⟨⟨x, y, z, w⟩, dm, e⟩ := cls_iff.mp h
  -- the vectors of value `3` and `5` of the fourth form
  have e1 := e 1 0
  have e2 := e 0 1
  have e3 := e 1 1
  simp [eval, b3, b4] at e1 e2 e3
  have y0 : y = 0 := zero_of_sq (by
    have q : (3 * x - y) ^ 2 + 14 * y ^ 2 = 9 := by linear_combination -3 * e1
    nlinarith [sq_nonneg (3 * x - y)])
  subst y0
  have hw : (3 * z - w) ^ 2 + 14 * w ^ 2 = 15 := by linear_combination -3 * e2
  have w1 : -2 < w ∧ w < 2 := by constructor <;> nlinarith [sq_nonneg (3 * z - w)]
  have x1 : -2 < x ∧ x < 2 := by constructor <;> nlinarith
  have z1 : -3 < z ∧ z < 3 := by constructor <;> nlinarith
  obtain ⟨w1, w2⟩ := w1
  obtain ⟨x1, x2⟩ := x1
  obtain ⟨z1, z2⟩ := z1
  simp [QuadraticIdeals.Forms.det] at dm
  interval_cases w <;> interval_cases x <;> interval_cases z <;> omega

lemma pf56 : ((0 : ℤ) ^ 2 - 4 * 14).natAbs.primeFactors = {2, 7} := by
  have e : ((0 : ℤ) ^ 2 - 4 * 14).natAbs = 2 ^ 3 * 7 := by norm_num
  rw [e, Nat.primeFactors_mul (by norm_num)
    (by norm_num), Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.Prime.primeFactors (by norm_num)]; rfl

lemma mem56 (p : T 0 14) : p.1 = 2 ∨ p.1 = 7 := by
  simpa using (Finset.ext_iff.mp pf56 p.1).mp p.2

def two : T 0 14 := ⟨2, by rw [pf56]; simp⟩
def seven : T 0 14 := ⟨7, by rw [pf56]; simp⟩

lemma prod56 (c : ClassGroup (R 0 14)) : chi c two * chi c seven = 1 := by
  classical
  have h := chi_prod c
  have u : (Finset.univ : Finset (T 0 14)) = {two, seven} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (mem56 p).imp Subtype.ext Subtype.ext
  rwa [u, Finset.prod_pair (by simp [two, seven])] at h

/-- The sign for `7` decides the genus. -/
lemma by_seven {c c' : ClassGroup (R 0 14)} : SameGenus c c' ↔ chi c seven = chi c' seven := by
  rw [sameGenus]
  refine ⟨fun h => by rw [h], fun h => funext fun p => ?_⟩
  have h1 := prod56 c
  have h2 := prod56 c'
  rcases mem56 p with e | e
  · rw [show p = two from Subtype.ext e, eq_inv_of_mul_eq_one_left h1, eq_inv_of_mul_eq_one_left h2, h]
  · rw [show p = seven from Subtype.ext e, h]

/-- The sign for `7` from one value. -/
lemma seven_sign (f : Form (0 ^ 2 - 4 * 14)) (n : ℤ) (pos : 0 < n) (cop : IsCoprime n (0 ^ 2 - 4 * 14))
    (h : ∃ x y : ℤ, eval f x y = n) : chi (cls f) seven = 1 ↔ IsSquare (n : ZMod 7) := by
  rw [← chi_eq ((W_cls f n).mpr ⟨pos, cop, h⟩) seven]
  exact (classes.2.2.2.1 seven n cop).1 (by simp [seven])

lemma signs56 : chi (cls b1) seven = 1 ∧ chi (cls b2) seven = 1 ∧ chi (cls b3) seven = -1 ∧
    chi (cls b4) seven = -1 := by
  have nsq : ¬ IsSquare ((3 : ℤ) : ZMod 7) := by decide
  have c3 : IsCoprime (3 : ℤ) (0 ^ 2 - 4 * 14) := ⟨19, 1, by norm_num⟩
  refine ⟨(seven_sign b1 1 (by norm_num) isCoprime_one_left ⟨1, 0, by simp [eval, b1]⟩).mpr (by decide),
    (seven_sign b2 9 (by norm_num) ⟨25, 4, by norm_num⟩ ⟨1, 1, by simp [eval, b2]⟩).mpr (by decide),
    (Int.units_eq_one_or _).resolve_left fun h => nsq ((seven_sign b3 3 (by norm_num) c3
      ⟨1, 0, by simp [eval, b3]⟩).mp h),
    (Int.units_eq_one_or _).resolve_left fun h => nsq ((seven_sign b4 3 (by norm_num) c3
      ⟨1, 0, by simp [eval, b4]⟩).mp h)⟩

lemma all56 (c : ClassGroup (R 0 14)) : c = cls b1 ∨ c = cls b2 ∨ c = cls b3 ∨ c = cls b4 := by
  obtain ⟨f, rfl⟩ := cls_surj c; exact list56 f

lemma unit56 : cls b1 = 1 := by
  obtain ⟨n1, n2, n3, -⟩ := distinct56
  have v1 : ∃ x y : ℤ, eval b1 x y = 1 := ⟨1, 0, by simp [eval, b1]⟩
  -- the class `1` has the value `1`, and only the first form has it
  obtain ⟨f, hf⟩ := cls_surj (1 : ClassGroup (R 0 14))
  have h1 : chi (1 : ClassGroup (R 0 14)) seven = 1 := by rw [map_one]; rfl
  obtain ⟨s1, s2, s3, s4⟩ := signs56
  rcases all56 1 with h | h | h | h
  · exact h.symm
  · exfalso
    obtain ⟨x, y, e⟩ := cls_one h.symm
    simp [eval, b2] at e
    have y0 : y = 0 := zero_of_sq (by nlinarith [sq_nonneg x])
    rw [y0] at e; ring_nf at e; omega
  · rw [h, s3] at h1; exact absurd h1 (by decide)
  · rw [h, s4] at h1; exact absurd h1 (by decide)

/-- The squares are the classes of the first genus. -/
lemma squares56 (c : ClassGroup (R 0 14)) : IsSquare c ↔ c = cls b1 ∨ c = cls b2 := by
  obtain ⟨s1, s2, s3, s4⟩ := signs56
  have h : IsSquare c ↔ chi c seven = 1 := by
    rw [← kernel, ← map_one chi, ← sameGenus, by_seven, map_one]; rfl
  rw [h]
  constructor
  · intro hc
    rcases all56 c with rfl | rfl | rfl | rfl
    · simp
    · simp
    · rw [s3] at hc; exact absurd hc (by decide)
    · rw [s4] at hc; exact absurd hc (by decide)
  · rintro (rfl | rfl) <;> assumption

lemma card56 : Nat.card (ClassGroup (R 0 14)) = 4 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := distinct56
  have : Function.Bijective ![cls b1, cls b2, cls b3, cls b4] := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> tauto
    · intro c
      rcases all56 c with h | h | h | h
      exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩]
  rw [← Nat.card_congr (Equiv.ofBijective _ this)]; simp

/-- The class of `2x² + 7y²` is the square of that of `3x² + 2xy + 5y²`. -/
lemma square56 : cls b2 = cls b3 ^ 2 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := distinct56
  have u := unit56
  have sq (c : ClassGroup (R 0 14)) : c ^ 2 = cls b1 ∨ c ^ 2 = cls b2 :=
    (squares56 _).mp ⟨c, sq c⟩
  obtain ⟨b, hb⟩ := (squares56 (cls b2)).mpr (.inr rfl)
  rw [← _root_.sq] at hb
  have two' : cls b2 ^ 2 = 1 := by
    rcases sq (cls b2) with h | h
    · rw [h, u]
    · exfalso; rw [_root_.sq] at h; exact n1 (u.trans (mul_eq_left.mp h).symm)
  rcases all56 b with rfl | rfl | rfl | rfl
  · rw [u, one_pow] at hb; exact absurd (u.trans hb.symm) n1
  · rw [two'] at hb; exact absurd (u.trans hb.symm) n1
  · exact hb
  · -- the inverse of the class of `b4` is not itself, so it is the class of `b3`
    have inv : cls b3 = (cls b4)⁻¹ := by
      have key : (cls b4)⁻¹ ≠ cls b4 := fun h => n1 (by
        rw [hb, _root_.sq]; nth_rw 1 [← h]; rw [inv_mul_cancel, u])
      rcases all56 (cls b4)⁻¹ with h | h | h | h
      · rw [u, inv_eq_one] at h; exact absurd (u.trans h.symm) n3
      · have : cls b4 = cls b2 := by
          rw [← inv_inv (cls b4), h]
          exact inv_eq_of_mul_eq_one_left (by rw [← _root_.sq, two'])
        exact absurd this.symm n5
      · exact h.symm
      · exact absurd h key
    rw [inv, inv_pow, ← hb]
    exact (inv_eq_of_mul_eq_one_left (by rw [← _root_.sq, two'])).symm

lemma cyclic56 : orderOf (cls b3) = 4 := by
  have := orderOf_eq_prime_pow (x := cls b3) (p := 2) (n := 1)
    (by rw [pow_one, ← square56, ← unit56]; exact distinct56.1.symm)
    (by
      rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, ← square56]
      rcases (squares56 (cls b2 ^ 2)).mp ⟨_, sq _⟩ with h | h
      · rw [h, unit56]
      · exfalso; rw [sq] at h; exact distinct56.1 (unit56.trans (mul_eq_left.mp h).symm))
  simpa using this

/-- nt.genus.eg-two-discriminants, the discriminant `-23`. -/
theorem minus23 :
    -- the classes
    (∀ c : ClassGroup (R 1 6), c = cls a1 ∨ c = cls a2 ∨ c = cls a3) ∧
    (cls a1 ≠ cls a2 ∧ cls a1 ≠ cls a3 ∧ cls a2 ≠ cls a3) ∧
    ((1 : ℤ) ^ 2 - 4 * 6 = -23 ∧ (-23 : ℤ).natAbs.primeFactors = {23}) ∧
    (∀ c c' : ClassGroup (R 1 6), SameGenus c c') ∧
    -- the odd values of the first form
    (∀ n : ℤ, n % 2 = 1 → ((∃ x y : ℤ, x ^ 2 + x * y + 6 * y ^ 2 = n) ↔
      ∃ x y : ℤ, x ^ 2 + 23 * y ^ 2 = n)) ∧
    -- the primes 13 and 59
    (Nat.Prime 13 ∧ Nat.Prime 59 ∧ (13 : ℤ) ≡ 59 [ZMOD 23] ∧ (59 : ℤ) = 6 ^ 2 + 23 * 1 ^ 2 ∧
      (13 : ℤ) = 2 * 2 ^ 2 + 2 * 1 + 3 * 1 ^ 2 ∧ ¬ ∃ x y : ℤ, x ^ 2 + 23 * y ^ 2 = 13) ∧
    -- no modulus helps
    ∀ m : ℕ, 1 ≤ m → ∀ n : ℤ, (∃ x y : ℤ, 2 * x ^ 2 + x * y + 3 * y ^ 2 = n) →
      IsCoprime n (23 * m) → ∃ n' : ℤ, (∃ x y : ℤ, x ^ 2 + x * y + 6 * y ^ 2 = n') ∧
        IsCoprime n' 23 ∧ n' ≡ n [ZMOD m] := by
  refine ⟨fun c => ?_, distinct23, ⟨by norm_num, by
      simpa using Nat.Prime.primeFactors (by norm_num : Nat.Prime 23)⟩, one23, fun n hn => ⟨?_, ?_⟩,
    ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, ?_⟩, fun m hm n h cop => ?_⟩
  · obtain ⟨f, rfl⟩ := cls_surj c; exact list23 f
  · rintro ⟨x, y, e⟩
    rcases Int.even_or_odd' y with ⟨w, rfl | rfl⟩
    · exact ⟨x + w, w, by linear_combination e⟩
    · exfalso
      have ev : x * (x + 1) % 2 = 0 := by
        rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [Int.mul_emod, Int.add_emod, h]
      have : n = x * (x + 1) + 2 * (x * w + 3 * (2 * w + 1) ^ 2) := by rw [← e]; ring
      omega
  · rintro ⟨x, y, e⟩; exact ⟨x - y, 2 * y, by linear_combination e⟩
  · rintro ⟨x, y, e⟩
    have y0 : y = 0 := zero_of_sq (by nlinarith [sq_nonneg x])
    subst y0
    obtain ⟨l, r⟩ := sq_cases x 4 (by linear_combination e : x ^ 2 = 13) (by norm_num)
    push_cast at l r
    interval_cases x <;> omega
  · have pos : 0 < n := by
      obtain ⟨x, y, e⟩ := h
      have := Composition.eval_pos (d := 1) (k := 6) a2 (x := x) (y := y) (by
        rintro ⟨rfl, rfl⟩
        have u := cop.of_mul_right_left
        rw [← e] at u; norm_num at u)
      simp only [eval, a2] at this; linarith
    have c23 : IsCoprime n ((1 : ℤ) ^ 2 - 4 * 6) := by
      rw [show ((1 : ℤ) ^ 2 - 4 * 6) = -23 by norm_num]; exact cop.of_mul_right_left.neg_right
    have mem : n ∈ W (cls a2) := (W_cls a2 n).mpr ⟨pos, c23, by
      obtain ⟨x, y, e⟩ := h; exact ⟨x, y, by simp only [eval, a2]; linarith⟩⟩
    obtain ⟨n', h', e'⟩ := other_modulus (sameGenus.mp (one23 (cls a2) (cls a1))) hm mem
    obtain ⟨-, c', x, y, v⟩ := (W_cls a1 n').mp h'
    refine ⟨n', ⟨x, y, by simp only [eval, a1] at v; linarith⟩, ?_, e'⟩
    rw [show ((1 : ℤ) ^ 2 - 4 * 6) = -23 by norm_num] at c'
    exact (IsCoprime.neg_right_iff _ _).mp c'

/-- nt.genus.eg-two-discriminants, the discriminant `-56`. -/
theorem minus56 :
    -- the classes
    (∀ c : ClassGroup (R 0 14), c = cls b1 ∨ c = cls b2 ∨ c = cls b3 ∨ c = cls b4) ∧
    (cls b1 ≠ cls b2 ∧ cls b1 ≠ cls b3 ∧ cls b1 ≠ cls b4 ∧ cls b2 ≠ cls b3 ∧ cls b2 ≠ cls b4 ∧
      cls b3 ≠ cls b4) ∧
    ((0 : ℤ) ^ 2 - 4 * 14 = -56 ∧ (-56 : ℤ).natAbs.primeFactors = {2, 7}) ∧
    -- the signs for 7 and the genera
    ((∃ x y : ℤ, eval b3 x y = 3) ∧ ¬ IsSquare (3 : ZMod 7) ∧ chi (cls b3) seven = -1) ∧
    ((∃ x y : ℤ, eval b2 x y = 9) ∧ IsSquare (9 : ZMod 7) ∧ chi (cls b2) seven = 1) ∧
    (∀ c, (SameGenus c (cls b1) ↔ c = cls b1 ∨ c = cls b2) ∧
      (SameGenus c (cls b3) ↔ c = cls b3 ∨ c = cls b4)) ∧
    -- residues modulo 56 separate the genera, and no modulus separates more
    (∀ c c' : ClassGroup (R 0 14), ∀ n ∈ W c, ∀ n' ∈ W c', n ≡ n' [ZMOD 56] → SameGenus c c') ∧
    (∀ c c' : ClassGroup (R 0 14), SameGenus c c' → ∀ m : ℕ, 1 ≤ m → ∀ n ∈ W c,
      ∃ n' ∈ W c', n' ≡ n [ZMOD m]) ∧
    -- the primes 23 and 79
    (Nat.Prime 23 ∧ Nat.Prime 79 ∧ (23 : ℤ) ≡ 79 [ZMOD 56] ∧ (23 : ℤ) = 3 ^ 2 + 14 * 1 ^ 2 ∧
      (79 : ℤ) = 2 * 6 ^ 2 + 7 * 1 ^ 2 ∧ ¬ ∃ x y : ℤ, x ^ 2 + 14 * y ^ 2 = 79) ∧
    -- the class group
    Nat.card {c : ClassGroup (R 0 14) // IsSquare c} = 2 ∧
    IsCyclic (ClassGroup (R 0 14)) ∧ Nat.card (ClassGroup (R 0 14)) = 4 ∧
    cls b2 = cls b3 ^ 2 := by
  obtain ⟨s1, s2, s3, s4⟩ := signs56
  refine ⟨all56, distinct56, ⟨by norm_num, by simpa using pf56⟩,
    ⟨⟨1, 0, by simp [eval, b3]⟩, by decide, s3⟩, ⟨⟨1, 1, by simp [eval, b2]⟩, by decide, s2⟩,
    fun c => ⟨?_, ?_⟩, fun c c' n hn n' hn' e => ?_, fun c c' h m hm n hn =>
      other_modulus (sameGenus.mp h) hm hn,
    ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, ?_⟩, ?_, ?_, card56, square56⟩
  · rw [by_seven, s1]
    constructor
    · intro h
      rcases all56 c with rfl | rfl | rfl | rfl
      · simp
      · simp
      · rw [s3] at h; exact absurd h (by decide)
      · rw [s4] at h; exact absurd h (by decide)
    · rintro (rfl | rfl) <;> assumption
  · rw [by_seven, s3]
    constructor
    · intro h
      rcases all56 c with rfl | rfl | rfl | rfl
      · rw [s1] at h; exact absurd h (by decide)
      · rw [s2] at h; exact absurd h (by decide)
      · simp
      · simp
    · rintro (rfl | rfl) <;> assumption
  · rw [sameGenus]; funext p
    rw [← chi_eq hn, ← chi_eq hn']
    exact eps_congr hn.2.1 (by simpa [Int.ModEq] using e) p
  · rintro ⟨x, y, e⟩
    have hy : -3 < y ∧ y < 3 := by constructor <;> nlinarith [sq_nonneg x]
    have hx : -9 < x ∧ x < 9 := by constructor <;> nlinarith [sq_nonneg y]
    obtain ⟨y1, y2⟩ := hy
    obtain ⟨x1, x2⟩ := hx
    interval_cases y <;> interval_cases x <;> omega
  · rw [Nat.card_congr (Equiv.subtypeEquivRight squares56)]
    have := Set.ncard_pair distinct56.1
    rwa [← Nat.card_coe_set_eq] at this
  · have : Finite (ClassGroup (R 0 14)) := Nat.finite_of_card_ne_zero (by rw [card56]; norm_num)
    exact isCyclic_of_orderOf_eq_card (cls b3) (by rw [cyclic56, card56])

/-- nt.genus.eg-two-discriminants. -/
theorem example_ : type_of% minus23 ∧ type_of% minus56 := ⟨minus23, minus56⟩

end
end Arche.Lessons.GenusTheory.TwoDiscriminants
