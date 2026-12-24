import Mathlib
import Arche.Lessons.GenusTheory.Shared

/-! The Hilbert symbol as far as `nt.genus.classes.proof` cites it: `z² = ax² + by²` over a field,
its solutions over the `p`-adic numbers, and Legendre's theorem. -/

namespace Arche.Lessons.GenusTheory.SharedSymbol

/-- The equation `z² = ax² + by²` has a solution other than `(0,0,0)`; that is `(a,b) = 1`. -/
def Iso (F : Type*) [Field F] (a b : F) : Prop :=
  ∃ x y z : F, ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2

section field
variable {F : Type*} [Field F]

lemma Iso.symm {a b : F} (h : Iso F a b) : Iso F b a := by
  obtain ⟨x, y, z, n, e⟩ := h
  exact ⟨y, x, z, by tauto, by rw [e]; ring⟩

/-- `(a,b) = 1` if and only if `a` is a norm from `F(√b)`. -/
lemma iso_iff [CharZero F] {a b : F} (hb : b ≠ 0) :
    Iso F a b ↔ ∃ u v : F, a = u ^ 2 - b * v ^ 2 := by
  constructor
  · rintro ⟨x, y, z, n, e⟩
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        rintro rfl
        have : z = 0 := by simpa [hx] using e
        exact n ⟨hx, rfl, this⟩
      have hs : b = (z / y) ^ 2 := by rw [div_pow, eq_div_iff (pow_ne_zero 2 hy), e, hx]; ring
      have hz : z / y ≠ 0 := by intro h; rw [h] at hs; simp at hs; exact hb hs
      generalize z / y = s at hs hz
      refine ⟨(a + 1) / 2, (a - 1) / (2 * s), ?_⟩
      rw [hs]; field_simp; ring
    · refine ⟨z / x, y / x, ?_⟩
      field_simp; linear_combination -e
  · rintro ⟨u, v, e⟩
    exact ⟨1, v, u, by simp, by rw [e]; ring⟩

lemma Iso.mul [CharZero F] {a a' b : F} (hb : b ≠ 0) (h : Iso F a b) (h' : Iso F a' b) :
    Iso F (a * a') b := by
  rw [iso_iff hb] at *
  obtain ⟨u, v, rfl⟩ := h
  obtain ⟨u', v', rfl⟩ := h'
  exact ⟨u * u' + b * v * v', u * v' + v * u', by ring⟩

/-- A square factor of the first number does not matter. -/
lemma iso_sq {a b c : F} (hc : c ≠ 0) : Iso F (c ^ 2 * a) b ↔ Iso F a b := by
  constructor
  · rintro ⟨x, y, z, n, e⟩
    exact ⟨c * x, y, z, by simpa [hc] using n, by rw [e]; ring⟩
  · rintro ⟨x, y, z, n, e⟩
    exact ⟨x / c, y, z, by simpa [hc] using n, by rw [e]; field_simp⟩

lemma iso_sq_right {a b c : F} (hc : c ≠ 0) : Iso F a (c ^ 2 * b) ↔ Iso F a b :=
  ⟨fun h => ((iso_sq hc).mp h.symm).symm, fun h => ((iso_sq hc).mpr h.symm).symm⟩

/-- If `aa'` and `a` are norms, so is `a'`. -/
lemma Iso.cancel [CharZero F] {a a' b : F} (hb : b ≠ 0) (ha : a ≠ 0) (h : Iso F (a * a') b)
    (h' : Iso F a b) : Iso F a' b := by
  have := h'.mul hb h
  rwa [← mul_assoc, ← sq, iso_sq ha] at this

lemma iso_square {a b s : F} (hs : s ^ 2 = b) : Iso F a b :=
  ⟨0, 1, s, by simp, by rw [hs]; ring⟩

lemma iso_square_left {a b s : F} (hs : s ^ 2 = a) : Iso F a b :=
  ⟨1, 0, s, by simp, by rw [hs]; ring⟩
end field

lemma iso_real {a b : ℝ} (ha : 0 < a) : Iso ℝ a b := iso_square_left (Real.sq_sqrt ha.le)

/-! ### `p`-adic numbers -/
section padic
variable {p : ℕ} [hp : Fact p.Prime]

/-- Hensel's lemma for squares. -/
lemma hensel (e c : ℤ_[p]) (h : ‖c ^ 2 - e‖ < ‖2 * c‖ ^ 2) : ∃ s : ℤ_[p], s ^ 2 = e := by
  open Polynomial in
  obtain ⟨s, hs, -⟩ := hensels_lemma (R := ℤ_[p]) (F := (X ^ 2 - C e : ℤ_[p][X])) (a := c) (by
    simpa [one_add_one_eq_two] using h)
  exact ⟨s, by simpa [sub_eq_zero] using hs⟩

lemma cast_zero_iff (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ ¬ IsUnit x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

lemma int_unit {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) : IsUnit (a : ℤ_[p]) := by
  by_contra h
  rw [← cast_zero_iff, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact ha h

lemma two_unit (h : p ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  have := int_unit (p := p) (a := 2) (by
    exact_mod_cast (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).not.mpr h)
  exact_mod_cast this

/-- For odd `p` a unit that is a square modulo `p` is a square. -/
lemma square_odd (h2 : p ≠ 2) (e : ℤ_[p]) (he : IsUnit e) (h : IsSquare (PadicInt.toZMod e)) :
    ∃ s : ℤ_[p], s ^ 2 = e := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) c
  have hz : PadicInt.toZMod (c' ^ 2 - e) = 0 := by rw [map_sub, map_pow, hc]; ring
  have uc : IsUnit c' := by
    by_contra n
    rw [← cast_zero_iff] at n
    rw [n, zero_mul, cast_zero_iff] at hc
    exact hc he
  apply hensel e c'
  rw [PadicInt.isUnit_iff.mp ((two_unit h2).mul uc), one_pow]
  exact PadicInt.mem_nonunits.mp ((cast_zero_iff _).mp hz)

/-- A number that is `1` modulo `8` is a `2`-adic square. -/
lemma square_two (e : ℤ) (h : e % 8 = 1) : ∃ s : ℤ_[2], s ^ 2 = e := by
  apply hensel _ 1
  have h2 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by simpa using PadicInt.norm_p (p := 2)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, 1 - e = 8 * m := ⟨(1 - e) / 8, by omega⟩
  have : (1 : ℤ_[2]) ^ 2 - e = 2 ^ 3 * m := by
    have := congrArg (Int.cast : ℤ → ℤ_[2]) hm
    push_cast at this ⊢; rw [one_pow, this]; norm_num
  rw [this, norm_mul, norm_pow, h2, mul_one, h2]
  have := PadicInt.norm_le_one (m : ℤ_[2])
  nlinarith [norm_nonneg (m : ℤ_[2])]

/-- A solution can be scaled to `p`-adic integers of which one is a unit. -/
lemma primitive {a b : ℤ_[p]} (h : Iso ℚ_[p] a b) :
    ∃ x y z : ℤ_[p], (IsUnit x ∨ IsUnit y ∨ IsUnit z) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2 := by
  obtain ⟨x, y, z, n, e⟩ := h
  obtain ⟨w, hw, hx, hy, hz⟩ : ∃ w, (w = x ∨ w = y ∨ w = z) ∧ ‖x‖ ≤ ‖w‖ ∧ ‖y‖ ≤ ‖w‖ ∧ ‖z‖ ≤ ‖w‖ := by
    rcases le_total ‖x‖ ‖y‖ with h1 | h1 <;> rcases le_total ‖y‖ ‖z‖ with h2 | h2 <;>
      rcases le_total ‖x‖ ‖z‖ with h3 | h3
    all_goals first
      | exact ⟨x, by simp, le_rfl, by linarith, by linarith⟩
      | exact ⟨y, by simp, by linarith, le_rfl, by linarith⟩
      | exact ⟨z, by simp, by linarith, by linarith, le_rfl⟩
  have w0 : w ≠ 0 := by
    rintro rfl
    simp at hx hy hz
    exact n ⟨hx, hy, hz⟩
  have pos : 0 < ‖w‖ := norm_pos_iff.mpr w0
  have lift {t : ℚ_[p]} (ht : ‖t‖ ≤ ‖w‖) : ∃ t' : ℤ_[p], (t' : ℚ_[p]) = t / w :=
    ⟨⟨t / w, by change ‖t / w‖ ≤ 1; rwa [norm_div, div_le_one pos]⟩, rfl⟩
  obtain ⟨x', ex⟩ := lift hx
  obtain ⟨y', ey⟩ := lift hy
  obtain ⟨z', ez⟩ := lift hz
  have unit {t : ℚ_[p]} {t' : ℤ_[p]} (h : (t' : ℚ_[p]) = t / w) (e : w = t) : IsUnit t' := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def, h, ← e, div_self w0, norm_one]
  refine ⟨x', y', z', ?_, ?_⟩
  · rcases hw with h | h | h
    exacts [.inl (unit ex h), .inr (.inl (unit ey h)), .inr (.inr (unit ez h))]
  · apply Subtype.coe_injective
    push_cast
    rw [ex, ey, ez, div_pow, div_pow, div_pow, e]; field_simp

/-- If `p` divides `b` exactly once and `(a,b)_p = 1`, then `a` is a square modulo `p`. -/
lemma square_of_iso {a b : ℤ} (hb : (p : ℤ) ∣ b) (hb' : ¬ (p : ℤ) ^ 2 ∣ b) (h : Iso ℚ_[p] a b) :
    IsSquare (a : ZMod p) := by
  obtain ⟨x, y, z, u, e⟩ := primitive (a := (a : ℤ_[p])) (b := (b : ℤ_[p])) (by push_cast; exact h)
  have b0 : (b : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb
  have em := congrArg PadicInt.toZMod e
  simp only [map_pow, map_add, map_mul, map_intCast, b0, zero_mul, add_zero] at em
  by_cases hx : PadicInt.toZMod x = 0
  · exfalso
    have hz : PadicInt.toZMod z = 0 := by simpa [hx] using em
    have uy : IsUnit y := by
      rw [cast_zero_iff] at hx hz; tauto
    have dvd {t : ℤ_[p]} (ht : PadicInt.toZMod t = 0) : (p : ℤ_[p]) ∣ t := by
      rwa [cast_zero_iff, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
        PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at ht
    have : (p : ℤ_[p]) ^ 2 ∣ b * y ^ 2 := by
      have : (b : ℤ_[p]) * y ^ 2 = z ^ 2 - a * x ^ 2 := by rw [e]; ring
      rw [this]
      exact dvd_sub (pow_dvd_pow_of_dvd (dvd hz) 2) ((pow_dvd_pow_of_dvd (dvd hx) 2).mul_left _)
    rw [(uy.pow 2).dvd_mul_right] at this
    apply hb'
    have := (PadicInt.norm_int_le_pow_iff_dvd (p := p) (k := b) (n := 2)).mp
      ((PadicInt.norm_le_pow_iff_mem_span_pow _ 2).mpr (Ideal.mem_span_singleton.mpr this))
    exact_mod_cast this
  · refine ⟨PadicInt.toZMod z / PadicInt.toZMod x, ?_⟩
    field_simp; exact em.symm

/-- The formula for odd `p` and a unit `a`, if `p` divides `b` exactly once. -/
lemma iso_odd (h2 : p ≠ 2) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b)
    (hb' : ¬ (p : ℤ) ^ 2 ∣ b) : Iso ℚ_[p] a b ↔ IsSquare (a : ZMod p) := by
  refine ⟨square_of_iso hb hb', fun h => ?_⟩
  obtain ⟨s, hs⟩ := square_odd h2 (a : ℤ_[p]) (int_unit ha) (by simpa using h)
  exact iso_square_left (s := (s : ℚ_[p])) (by exact_mod_cast congrArg Subtype.val hs)

/-- The symbol of two units is `1` for odd `p`. -/
lemma iso_units (h2 : p ≠ 2) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    Iso ℚ_[p] a b := by
  have ca : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have cb : (b : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  -- `ax² + by²` takes the value `1` modulo `p`
  obtain ⟨x, y, hxy⟩ : ∃ x y : ZMod p, a * x ^ 2 + b * y ^ 2 = 1 := by
    open Polynomial in
    obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic (R := ZMod p)
      (f := C (a : ZMod p) * X ^ 2) (g := C (b : ZMod p) * X ^ 2 - C 1)
      (degree_C_mul_X_pow 2 ca)
      (by rw [degree_sub_C (by rw [degree_C_mul_X_pow 2 cb]; decide), degree_C_mul_X_pow 2 cb]; rfl)
      (by rw [ZMod.card]; exact (hp.out.eq_two_or_odd).resolve_left h2)
    exact ⟨x, y, by simp at h; linear_combination h⟩
  obtain ⟨x', rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) x
  obtain ⟨y', rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) y
  have red : PadicInt.toZMod ((a : ℤ_[p]) * x' ^ 2 + (b : ℤ_[p]) * y' ^ 2) = 1 := by simpa using hxy
  have u : IsUnit ((a : ℤ_[p]) * x' ^ 2 + (b : ℤ_[p]) * y' ^ 2) := by
    by_contra h
    rw [← cast_zero_iff, red] at h
    exact one_ne_zero h
  obtain ⟨s, hs⟩ := square_odd h2 _ u (by rw [red]; exact IsSquare.one)
  refine ⟨x', y', s, ?_, by exact_mod_cast congrArg Subtype.val hs⟩
  rintro ⟨h1, h2, -⟩
  have h1' : x' = 0 := Subtype.ext h1
  have h2' : y' = 0 := Subtype.ext h2
  simp [h1', h2'] at u

end padic

/-! ### The prime `2` -/

/-- A solution of `z² = ax² + by²` in `ℚ_2` gives one modulo `2^m` in which one number is odd. -/
lemma reduce (m : ℕ) {a b : ℤ} (h : Iso ℚ_[2] a b) :
    ∃ x y z : ZMod (2 ^ m), (IsUnit x ∨ IsUnit y ∨ IsUnit z) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2 := by
  obtain ⟨x, y, z, u, e⟩ := primitive (a := (a : ℤ_[2])) (b := (b : ℤ_[2])) (by push_cast; exact h)
  let f := PadicInt.toZModPow (p := 2) m
  exact ⟨f x, f y, f z, u.imp (·.map f) (.imp (·.map f) (·.map f)), by
    simpa using congrArg f e⟩

/-- `ax² + by² ≡ 1` modulo `8` gives a solution in `ℚ_2`. -/
lemma iso_two {a b : ℤ} (x y : ℤ) (h : (a * x ^ 2 + b * y ^ 2) % 8 = 1) : Iso ℚ_[2] a b := by
  obtain ⟨s, hs⟩ := square_two _ h
  refine ⟨x, y, s, ?_, by exact_mod_cast congrArg Subtype.val hs⟩
  rintro ⟨h1, h2, -⟩
  have h1' : x = 0 := by exact_mod_cast h1
  have h2' : y = 0 := by exact_mod_cast h2
  simp [h1', h2'] at h

/-- `(n,D)_2 = 1` for odd `n` and `D ≡ 1` modulo `4`. -/
lemma iso_two_odd {n D : ℤ} (hn : n % 2 = 1) (hD : D % 4 = 1) : Iso ℚ_[2] n D := by
  by_cases h : D % 8 = 1
  · exact iso_two 0 1 (by omega)
  · exact iso_two 2 1 (by omega)

lemma four_mul (n d : ℤ) : Iso ℚ_[2] n ((4 * d : ℤ) : ℚ_[2]) ↔ Iso ℚ_[2] n d := by
  have : ((4 * d : ℤ) : ℚ_[2]) = 2 ^ 2 * d := by push_cast; norm_num
  rw [this, iso_sq_right two_ne_zero]

/-- `D = 4d` with `d ≡ 3` modulo `4`. -/
lemma iso_two_four {n d : ℤ} (hn : n % 2 = 1) (hd : d % 4 = 3) :
    Iso ℚ_[2] n ((4 * d : ℤ) : ℚ_[2]) ↔ n % 4 = 1 := by
  rw [four_mul]
  constructor
  · intro h
    by_contra hn'
    obtain ⟨x, y, z, u, e⟩ := reduce 2 h
    have c (t : ℤ) (ht : t % 4 = 3) : (t : ZMod (2 ^ 2)) = 3 := by
      have : (t : ZMod (2 ^ 2)) = (3 : ℤ) := (ZMod.intCast_eq_intCast_iff _ _ _).mpr ht
      simpa using this
    rw [c n (by omega), c d hd] at e
    revert x y z; decide
  · intro h
    by_cases h8 : n % 8 = 1
    · exact iso_two 1 0 (by omega)
    · exact (four_mul n d).mp (iso_two 1 1 (by omega))

/-- `D = 4d` with `d ≡ 2` modulo `4`. -/
lemma iso_two_eight {n d : ℤ} (hn : n % 2 = 1) (hd : d % 4 = 2) :
    Iso ℚ_[2] n ((4 * d : ℤ) : ℚ_[2]) ↔ n % 8 = 1 ∨ n % 8 = (1 - d) % 8 := by
  rw [four_mul]
  constructor
  · intro h
    obtain ⟨x, y, z, u, e⟩ := reduce 3 h
    have key : ∀ n d : ZMod (2 ^ 3), IsUnit n → (d = 2 ∨ d = 6) → ∀ x y z : ZMod (2 ^ 3),
        (IsUnit x ∨ IsUnit y ∨ IsUnit z) → z ^ 2 = n * x ^ 2 + d * y ^ 2 → n = 1 ∨ n = 1 - d := by
      decide +kernel
    have cu : IsUnit (n : ZMod (2 ^ 3)) := by
      have : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
      have c (t : ℤ) (h : n % 8 = t % 8) : (n : ZMod (2 ^ 3)) = t :=
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
      rcases this with h | h | h | h
      · rw [c 1 h]; decide
      · rw [c 3 h]; decide
      · rw [c 5 h]; decide
      · rw [c 7 h]; decide
    have cd : (d : ZMod (2 ^ 3)) = 2 ∨ (d : ZMod (2 ^ 3)) = 6 := by
      have : d % 8 = 2 ∨ d % 8 = 6 := by omega
      rcases this with h | h
      · left; have := (ZMod.intCast_eq_intCast_iff d 2 (2 ^ 3)).mpr (by change d % 8 = 2 % 8; omega); simpa using this
      · right; have := (ZMod.intCast_eq_intCast_iff d 6 (2 ^ 3)).mpr (by change d % 8 = 6 % 8; omega); simpa using this
    rcases key _ _ cu cd x y z u e with h | h
    · left; exact (ZMod.intCast_eq_intCast_iff n 1 (2 ^ 3)).mp (by simpa using h)
    · right; exact (ZMod.intCast_eq_intCast_iff n (1 - d) (2 ^ 3)).mp (by push_cast; exact h)
  · rintro (h | h)
    · exact iso_two 1 0 (by omega)
    · exact iso_two 1 1 (by omega)

/-! ### Legendre's theorem -/

/-- If the symbols of the integers `a, b ≠ 0` are `1` at all places, there is a rational solution. -/
theorem legendre (m : ℕ) : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → a.natAbs + b.natAbs = m →
    (∀ (p : ℕ) [Fact p.Prime], Iso ℚ_[p] a b) → Iso ℝ a b → Iso ℚ a b := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a b ha hb hm hp hr
  wlog hab : a.natAbs ≤ b.natAbs generalizing a b
  · exact (this b a hb ha (by omega) (fun p _ => (hp p).symm) hr.symm (by omega)).symm
  -- square factors
  by_cases sf : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ 2 ∣ b
  · obtain ⟨p, pp, b', rfl⟩ := sf
    have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast pp.ne_zero
    have b0 : b' ≠ 0 := right_ne_zero_of_mul hb
    have c (F : Type) [Field F] [CharZero F] :
        Iso F a ((p ^ 2 * b' : ℤ) : F) ↔ Iso F a b' := by
      push_cast; exact iso_sq_right (by exact_mod_cast pp.ne_zero)
    have lt : b'.natAbs < ((p : ℤ) ^ 2 * b').natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have := pp.two_le
      have : 0 < b'.natAbs := by omega
      have : 4 ≤ p ^ 2 := by nlinarith
      nlinarith
    exact (c ℚ).mpr (ih _ (by omega) a b' ha b0 rfl (fun q _ => (c _).mp (hp q)) ((c ℝ).mp hr))
  push Not at sf
  by_cases b1 : b.natAbs = 1
  · have a1 : a.natAbs = 1 := by omega
    rcases Int.natAbs_eq a with h | h <;> rw [a1] at h
    · exact iso_square_left (s := 1) (by rw [h]; norm_num)
    rcases Int.natAbs_eq b with h' | h' <;> rw [b1] at h'
    · exact iso_square (s := 1) (by rw [h']; norm_num)
    · exfalso
      obtain ⟨x, y, z, n, e⟩ := hr
      rw [h, h'] at e
      push_cast at e
      have : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have : z ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      simp_all
  -- `a` is a square modulo each prime factor of `b`, hence modulo `b`
  have root (l : ℕ) (hl : l ∈ b.natAbs.primeFactors) : ∃ t : ℤ, (l : ℤ) ∣ t ^ 2 - a := by
    have : Fact l.Prime := ⟨Nat.prime_of_mem_primeFactors hl⟩
    obtain ⟨t, ht⟩ := square_of_iso (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hl))
      (sf l this.out) (hp l)
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective t
    refine ⟨t, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    push_cast; rw [ht]; ring
  choose! g hg using root
  obtain ⟨t₀, ht₀⟩ := Shared.crt b.natAbs.primeFactors (fun l => (l : ℤ)) (fun i hi j hj ne =>
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr ne)) g
  have sqf : Squarefree b.natAbs := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq h
    refine sf q hq (Int.natCast_dvd.mpr ?_ |> fun h => by exact_mod_cast h)
    rwa [sq]
  have dv : b ∣ t₀ ^ 2 - a := by
    rw [← Int.natAbs_dvd, ← Nat.prod_primeFactors_of_squarefree sqf]
    push_cast
    refine Finset.prod_dvd_of_coprime (fun i hi j hj ne => ?_) fun l hl => ?_
    · exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
        (Nat.prime_of_mem_primeFactors hj)).mpr ne)
    · have := ((ht₀ l hl).pow 2).dvd
      have := dvd_sub (hg l hl) this
      simpa using this
  -- a small root `t`
  have Bpos : 0 < b.natAbs := by omega
  let t := t₀.bmod b.natAbs
  have dt : b ∣ t ^ 2 - a := by
    have h : (b.natAbs : ℤ) ∣ t₀ - t := Int.dvd_self_sub_bmod
    rw [Int.natAbs_dvd] at h
    have : t ^ 2 - a = (t₀ ^ 2 - a) - (t₀ - t) * (t₀ + t) := by ring
    rw [this]; exact dvd_sub dv (h.mul_right _)
  have lo : -(b.natAbs : ℤ) ≤ 2 * t := by have := Int.le_bmod (x := t₀) Bpos; omega
  have hi : 2 * t ≤ (b.natAbs : ℤ) := by have := Int.bmod_le (x := t₀) Bpos; omega
  obtain ⟨b', hb'⟩ := dt
  by_cases b0 : b' = 0
  · have : ((t : ℤ) : ℚ) ^ 2 = a := by rw [b0] at hb'; exact_mod_cast (by linarith : t ^ 2 = a)
    exact iso_square_left this
  -- `bb'` is a norm from the field of `√a`
  have key (F : Type) [Field F] [CharZero F] : Iso F a b ↔ Iso F a b' := by
    have a0 : (a : F) ≠ 0 := by exact_mod_cast ha
    have n : Iso F ((b : F) * b') a := by
      rw [iso_iff a0]; exact ⟨t, 1, by exact_mod_cast (by rw [← hb']; ring : b * b' = t ^ 2 - a * 1 ^ 2)⟩
    constructor
    · exact fun h => (n.cancel a0 (by exact_mod_cast hb) h.symm).symm
    · exact fun h => ((mul_comm (b : F) b' ▸ n).cancel a0 (by exact_mod_cast b0) h.symm).symm
  have lt : b'.natAbs < b.natAbs := by
    have e : b.natAbs * b'.natAbs = (t ^ 2 - a).natAbs := by rw [hb', Int.natAbs_mul]
    have e' : ((b.natAbs * b'.natAbs : ℕ) : ℤ) = |t ^ 2 - a| := by rw [e, Int.natCast_natAbs]
    have u : 4 * |t ^ 2 - a| ≤ (b.natAbs : ℤ) ^ 2 + 4 * b.natAbs := by
      have h1 : |t ^ 2 - a| ≤ |t ^ 2| + |a| := abs_sub _ _
      have h2 : |a| ≤ b.natAbs := by rw [Int.abs_eq_natAbs]; exact_mod_cast hab
      rw [abs_of_nonneg (sq_nonneg t)] at h1
      nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
    rw [← e'] at u
    by_contra! h
    have b2 : (2 : ℤ) ≤ b.natAbs := by omega
    have h' : (b.natAbs : ℤ) ≤ b'.natAbs := by exact_mod_cast h
    rw [Nat.cast_mul] at u
    generalize (b.natAbs : ℤ) = B at *
    generalize (b'.natAbs : ℤ) = B' at *
    nlinarith [mul_nonneg (by linarith : 0 ≤ B) (sub_nonneg.mpr h'), mul_nonneg (by linarith : 0 ≤ B) (sub_nonneg.mpr b2)]
  exact (key ℚ).mpr (ih _ (by omega) a b' ha b0 rfl (fun q _ => (key _).mp (hp q)) ((key ℝ).mp hr))

end Arche.Lessons.GenusTheory.SharedSymbol
