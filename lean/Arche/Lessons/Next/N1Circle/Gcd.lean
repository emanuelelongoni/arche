import Arche.Lessons.Next.N1Circle.Ideals

/-!
# Greatest common divisors on the circle, and ideals with two generators
-/

namespace Arche.Lessons.Next.N1Circle.Gcd

open scoped Polynomial LaurentPolynomial ComplexConjugate
open Polynomial hiding C map_ne_zero
open LaurentPolynomial Ideals
open Degree (line deg_line)

noncomputable section

/-- `d` is a greatest common divisor of `f` and `g`. -/
def IsGcd (d f g : Trig) : Prop := d ∣ f ∧ d ∣ g ∧ ∀ e, e ∣ f → e ∣ g → e ∣ d

/-- The ideal `(f, g)` belongs to the list of the common zeros. -/
theorem span_pair {f g : Trig} (hf : f ≠ 0) (hg : g ≠ 0) :
    Ideal.span {f, g} = I (zeros f ∩ zeros g) := by
  rw [Ideal.span_insert, span_eq_I hf, span_eq_I hg, I_sup (zeros_symm hf) (zeros_symm hg)]

/-! ## Step 1: common divisors are symmetric parts with an even number of points on the circle -/

section Steps

variable {f g : Trig} (hf : f ≠ 0) (hg : g ≠ 0)
include hf hg

theorem common_iff {d : Trig} (hd : d ≠ 0) : d ∣ f ∧ d ∣ g ↔ zeros d ≤ zeros f ∩ zeros g := by
  rw [dvd_iff hd hf, dvd_iff hd hg, Multiset.le_inter_iff]

theorem common_symm : Symm (zeros f ∩ zeros g) := (zeros_symm hf).inter (zeros_symm hg)

/-- A greatest common divisor exists if and only if one of the parts contains all the others; its
list is this part. -/
theorem gcd_iff {E : Multiset ℂ} : (∃ d, d ≠ 0 ∧ IsGcd d f g ∧ zeros d = E) ↔
    (Symm E ∧ Even (circ E).card ∧ E ≤ zeros f ∩ zeros g) ∧
      ∀ F, Symm F → Even (circ F).card → F ≤ zeros f ∩ zeros g → F ≤ E := by
  constructor
  · rintro ⟨d, hd, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨⟨zeros_symm hd, (zeros_symm hd).even_iff.mp (even_zeros hd),
      (common_iff hf hg hd).mp ⟨h1, h2⟩⟩, fun F hF he hle => ?_⟩
    obtain ⟨e, he0, rfl⟩ := exists_of_symm hF (hF.even_iff.mpr he)
    obtain ⟨h4, h5⟩ := (common_iff hf hg he0).mpr hle
    exact (dvd_iff he0 hd).mp (h3 e h4 h5)
  · rintro ⟨⟨hE, he, hle⟩, hmax⟩
    obtain ⟨d, hd, rfl⟩ := exists_of_symm hE (hE.even_iff.mpr he)
    obtain ⟨h1, h2⟩ := (common_iff hf hg hd).mpr hle
    refine ⟨d, hd, ⟨h1, h2, fun e h3 h4 => ?_⟩, rfl⟩
    have he0 : e ≠ 0 := by
      rintro rfl
      exact hf (zero_dvd_iff.mp h3)
    exact (dvd_iff he0 hd).mpr (hmax _ (zeros_symm he0)
      ((zeros_symm he0).even_iff.mp (even_zeros he0)) ((common_iff hf hg he0).mp ⟨h3, h4⟩))

omit hg in
theorem gcd_ne_zero {d : Trig} (h : IsGcd d f g) : d ≠ 0 := by
  rintro rfl
  exact hf (zero_dvd_iff.mp h.1)

/-! ## Step 2: an even number of common zeros on the circle -/

theorem even_case (h : Even (circ (zeros f ∩ zeros g)).card) :
    ∃ d, IsGcd d f g ∧ Ideal.span {f, g} = Ideal.span {d} := by
  obtain ⟨d, hd, hgcd, hz⟩ := (gcd_iff hf hg).mpr
    ⟨⟨common_symm hf hg, h, le_rfl⟩, fun F _ _ hF => hF⟩
  exact ⟨d, hgcd, by rw [span_pair hf hg, span_eq_I hd, hz]⟩

/-- The list without one point `p` of the circle. -/
theorem erase_part {p : ℂ} (hp : p ∈ circ (zeros f ∩ zeros g))
    (h : Odd (circ (zeros f ∩ zeros g)).card) :
    Symm ((zeros f ∩ zeros g).erase p) ∧ Even (circ ((zeros f ∩ zeros g).erase p)).card := by
  obtain ⟨hpD, hp1⟩ := mem_circ.mp hp
  have h1 : Symm ((zeros f ∩ zeros g).erase p) := by
    rw [← Multiset.sub_singleton]
    exact (common_symm hf hg).sub (Symm.of_circle (by simp [hp1]))
  refine ⟨h1, ?_⟩
  have h2 : circ (zeros f ∩ zeros g) = p ::ₘ circ ((zeros f ∩ zeros g).erase p) := by
    conv_lhs => rw [← Multiset.cons_erase hpD]
    exact Multiset.filter_cons_of_pos _ hp1
  rw [h2, Multiset.card_cons, Nat.odd_add_one, Nat.not_odd_iff_even] at h
  exact h

/-! ## Step 3: an odd number, at one point -/

theorem one_point (h : Odd (circ (zeros f ∩ zeros g)).card) {p : ℂ}
    (hp : ∀ a ∈ circ (zeros f ∩ zeros g), a = p) :
    (∃ d, IsGcd d f g) ∧ ∀ d, IsGcd d f g → ¬ ∃ x y, d = x * f + y * g := by
  have hpm : p ∈ circ (zeros f ∩ zeros g) := by
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp h.pos
    exact hp a ha ▸ ha
  have hp1 := (mem_circ.mp hpm).2
  constructor
  · obtain ⟨h1, h2⟩ := erase_part hf hg hpm h
    obtain ⟨d, -, hd, -⟩ := (gcd_iff hf hg).mpr ⟨⟨h1, h2, Multiset.erase_le _ _⟩,
      fun F hF he hle => by
        rw [Multiset.le_iff_count]
        intro a
        have hc := Multiset.le_iff_count.mp hle a
        by_cases hap : a = p
        · subst hap
          rw [Multiset.count_erase_self]
          -- on the circle only `p` occurs, so its multiplicities are the two numbers of points
          have h3 : ∀ G ≤ zeros f ∩ zeros g, G.count a = (circ G).card := fun G hG => by
            rw [← Multiset.count_filter_of_pos (p := (‖·‖ = 1)) hp1]
            exact Multiset.count_eq_card.mpr fun b hb =>
              (hp b (Multiset.mem_of_le (Multiset.filter_le_filter _ hG) hb)).symm
          rw [h3 F hle, h3 _ le_rfl] at *
          obtain ⟨i, hi⟩ := he
          obtain ⟨j, hj⟩ := h
          omega
        · rwa [Multiset.count_erase_of_ne hap]⟩
    exact ⟨d, hd⟩
  · rintro d hd ⟨x, y, e⟩
    have hd0 := gcd_ne_zero hf hd
    -- then `(d) ⊆ (f, g) ⊆ (d)`
    have h1 : Ideal.span {f, g} = Ideal.span {d} := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro z (rfl | rfl)
        · exact Ideal.mem_span_singleton.mpr hd.1
        · exact Ideal.mem_span_singleton.mpr hd.2.1
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
        exact ⟨x, y, e.symm⟩
    rw [span_pair hf hg, span_eq_I hd0] at h1
    have h2 := I_injective (common_symm hf hg) (zeros_symm hd0) h1
    rw [h2, ← Nat.not_even_iff_odd] at h
    exact h ((zeros_symm hd0).even_iff.mp (even_zeros hd0))

/-! ## Step 4: an odd number, at two points or more -/

theorem two_points (h : Odd (circ (zeros f ∩ zeros g)).card) {p r : ℂ}
    (hp : p ∈ circ (zeros f ∩ zeros g)) (hr : r ∈ circ (zeros f ∩ zeros g)) (hpr : p ≠ r) :
    ¬ ∃ d, IsGcd d f g := by
  rintro ⟨d, hd⟩
  obtain ⟨⟨hE, he, hle⟩, hmax⟩ :=
    (gcd_iff hf hg).mp ⟨d, gcd_ne_zero hf hd, hd, rfl⟩
  have hne : zeros d ≠ zeros f ∩ zeros g := fun e => by
    rw [← e, ← Nat.not_even_iff_odd] at h
    exact h he
  -- some `q` has fewer copies in the largest part
  obtain ⟨q, hq⟩ : ∃ q, (zeros d).count q < (zeros f ∩ zeros g).count q := by
    by_contra hno
    push Not at hno
    exact hne (le_antisymm hle (Multiset.le_iff_count.mpr hno))
  obtain ⟨q', hq', hqq⟩ : ∃ q' ∈ circ (zeros f ∩ zeros g), q ≠ q' := by
    by_cases hqp : q = p
    · exact ⟨r, hr, hqp ▸ hpr⟩
    · exact ⟨p, hp, hqp⟩
  obtain ⟨h1, h2⟩ := erase_part hf hg hq' h
  have h3 := Multiset.le_iff_count.mp (hmax _ h1 h2 (Multiset.erase_le _ _)) q
  rw [Multiset.count_erase_of_ne hqq] at h3
  omega

end Steps

/-! ## Step 5: the example -/

theorem zeros_of {q : Trig} (hq : deg q = 1) {a b : ℂ} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : ev a ha q = 0) (h2 : ev b hb q = 0) : zeros q = {a, b} := by
  have h0 := Primes.ne_zero_of_deg (q := q) (by omega)
  refine (Multiset.eq_of_le_of_card_le ?_ (by rw [card_zeros h0, hq]; simp)).symm
  rw [Multiset.le_iff_subset (by simpa using hab)]
  intro c hc
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact (mem_zeros h0 ha).mpr h1
  · exact (mem_zeros h0 hb).mpr h2

theorem deg_chord : deg (cos 1 + sin 1 - 1 : Trig) = 1 := by
  have : (cos 1 + sin 1 - 1 : Trig) = line (-1) 1 1 := by simp [line]; ring
  rw [this]
  exact deg_line (by simp)

theorem ev_cos {a : ℂ} (ha : a ≠ 0) : ev a ha (cos 1) = 1 / 2 * (a + a⁻¹) := by
  simp [cos_coe]

theorem ev_sin {a : ℂ} (ha : a ≠ 0) : ev a ha (sin 1) = 1 / (2 * Complex.I) * (a - a⁻¹) := by
  rw [sin_coe, map_mul, map_sub, ev_C, ev_T, ev_T, zpow_neg, zpow_one]

theorem one_ne_neg : (1 : ℂ) ≠ -1 := by norm_num

theorem I_ne_neg : Complex.I ≠ -Complex.I := fun h => by
  have := congrArg Complex.im h
  norm_num at this

theorem one_ne_I : (1 : ℂ) ≠ Complex.I := fun h => by
  have := congrArg Complex.re h
  norm_num at this

theorem zeros_sin : zeros (sin 1) = {1, -1} := by
  refine zeros_of (by rw [Degree.sin_eq_line]; exact deg_line (by simp)) one_ne_neg one_ne_zero
    (by norm_num) ?_ ?_ <;> rw [ev_sin] <;> norm_num

theorem zeros_cos : zeros (cos 1) = {Complex.I, -Complex.I} := by
  refine zeros_of (by rw [Degree.cos_eq_line]; exact deg_line (by simp)) I_ne_neg Complex.I_ne_zero
    (neg_ne_zero.mpr Complex.I_ne_zero) ?_ ?_ <;> rw [ev_cos] <;> simp

theorem zeros_chord : zeros (cos 1 + sin 1 - 1) = {1, Complex.I} := by
  refine zeros_of deg_chord one_ne_I one_ne_zero Complex.I_ne_zero ?_ ?_ <;>
    rw [Subalgebra.coe_sub, Subalgebra.coe_add, map_sub, map_add, ev_cos, ev_sin] <;>
    simp only [Subalgebra.coe_one, map_one]
  · norm_num
  · have := Complex.I_ne_zero
    rw [Complex.inv_I]
    field_simp
    ring

theorem example_common : zeros (sin 1 * cos 1) ∩ zeros (sin 1 * (cos 1 + sin 1 - 1)) =
    {1, Complex.I, -1} := by
  have hs := Primes.ne_zero_of_deg (q := sin 1) (by rw [Degree.sin_eq_line, deg_line] <;> simp)
  have hc := Primes.ne_zero_of_deg (q := cos 1) (by rw [Degree.cos_eq_line, deg_line] <;> simp)
  have hd := Primes.ne_zero_of_deg (q := cos 1 + sin 1 - 1) (by rw [deg_chord]; simp)
  rw [zeros_mul hs hc, zeros_mul hs hd, zeros_sin, zeros_cos, zeros_chord,
    ← Multiset.add_inter_distrib]
  have h1 := one_ne_I
  have h2 := I_ne_neg
  have h3 : ({Complex.I, -Complex.I} : Multiset ℂ) ∩ {1, Complex.I} = {Complex.I} := by
    ext x
    simp only [Multiset.count_inter, Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton]
    by_cases hx : x = Complex.I
    · subst hx
      simp [h1.symm, h2]
    · by_cases hx1 : x = 1
      · subst hx1
        have : (1 : ℂ) ≠ -Complex.I := fun h => by
          have := congrArg Complex.re h
          norm_num at this
        simp [h1, this]
      · simp [hx, hx1]
  rw [h3]
  ext x
  simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton]
  ring

/-- **`ring.circle.gcd`**, with the proof `ring.circle.gcd.proof`. `Df` and `Dg` are the lists of
zeros of `f` and `g`, `Df ∩ Dg` takes the smaller order at each point, and `S` is the part on the
circle, so that `m` is the number of members of `S`. The last part is the example: the common zeros
are `1, i, -1`, the points for `t = 0, π/2, π`. -/
theorem gcd :
    (∀ f g : Trig, f ≠ 0 → g ≠ 0 → ∀ Df Dg S : Multiset ℂ, IsZeros f Df → IsZeros g Dg →
      S = (Df ∩ Dg).filter (‖·‖ = 1) →
      (Even S.card → ∃ d, IsGcd d f g ∧ Ideal.span {f, g} = Ideal.span {d} ∧
        ∃ x y, d = x * f + y * g) ∧
      (Odd S.card → (∃ p, ∀ a ∈ S, a = p) →
        (∃ d, IsGcd d f g) ∧ ∀ d, IsGcd d f g → ¬ ∃ x y, d = x * f + y * g) ∧
      (Odd S.card → (∃ p ∈ S, ∃ r ∈ S, p ≠ r) → ¬ ∃ d, IsGcd d f g)) ∧
    (∃ Df Dg, IsZeros (sin 1 * cos 1 : Trig) Df ∧ IsZeros (sin 1 * (cos 1 + sin 1 - 1) : Trig) Dg ∧
      Df ∩ Dg = {1, Complex.I, -1}) ∧
    ¬ ∃ d, IsGcd d (sin 1 * cos 1) (sin 1 * (cos 1 + sin 1 - 1)) := by
  have hs := Primes.ne_zero_of_deg (q := sin 1) (by rw [Degree.sin_eq_line, deg_line] <;> simp)
  have hc := Primes.ne_zero_of_deg (q := cos 1) (by rw [Degree.cos_eq_line, deg_line] <;> simp)
  have hd := Primes.ne_zero_of_deg (q := cos 1 + sin 1 - 1) (by rw [deg_chord]; simp)
  refine ⟨?_, ⟨_, _, isZeros (mul_ne_zero hs hc), isZeros (mul_ne_zero hs hd), example_common⟩, ?_⟩
  · intro f g hf hg Df Dg S hDf hDg hS
    rw [hDf.unique (isZeros hf), hDg.unique (isZeros hg)] at hS
    subst hS
    refine ⟨fun h => ?_, fun h ⟨p, hp⟩ => one_point hf hg h hp,
      fun h ⟨p, hp, r, hr, hpr⟩ => two_points hf hg h hp hr hpr⟩
    obtain ⟨d, h1, h2⟩ := even_case hf hg h
    refine ⟨d, h1, h2, ?_⟩
    have : d ∈ Ideal.span {f, g} := h2 ▸ Ideal.mem_span_singleton_self d
    obtain ⟨x, y, e⟩ := Ideal.mem_span_pair.mp this
    exact ⟨x, y, e.symm⟩
  · have h : circ ({1, Complex.I, -1} : Multiset ℂ) = {1, Complex.I, -1} :=
      Multiset.filter_eq_self.mpr (by simp)
    refine two_points (mul_ne_zero hs hc) (mul_ne_zero hs hd) (p := 1) (r := Complex.I) ?_ ?_ ?_
      one_ne_I
    all_goals rw [example_common, h]
    · exact ⟨1, by simp⟩
    · simp
    · simp

/-! ## Two chords for one point -/

/-- Step 1: two chords from `a` to different points give all functions that vanish at `a`. -/
theorem two_chords {a b c : ℂ} (ha : a ≠ 0) (hbc : b ≠ c) {f g : Trig} (hf : f ≠ 0) (hg : g ≠ 0)
    (hzf : zeros f = {a, b}) (hzg : zeros g = {a, c}) (h1 : ‖a‖ = 1) (h : Trig) :
    (∃ x y, h = x * f + y * g) ↔ ev a ha h = 0 := by
  have h2 : ({a, b} ∩ {a, c} : Multiset ℂ) = small a := by
    rw [small_circle h1]
    change (({a} : Multiset ℂ) + {b}) ∩ ({a} + {c}) = _
    rw [← Multiset.add_inter_distrib, Multiset.inter_eq_zero_iff_disjoint.mpr (by simpa using hbc.symm),
      add_zero]
  have h3 : h ∈ Ideal.span {f, g} ↔ ev a ha h = 0 := by
    rw [span_pair hf hg, hzf, hzg, h2, I_small ha]
    exact RingHom.mem_ker
  rw [← h3, Ideal.mem_span_pair]
  exact ⟨fun ⟨x, y, e⟩ => ⟨x, y, e.symm⟩, fun ⟨x, y, e⟩ => ⟨x, y, e.symm⟩⟩

/-- Step 3: every ideal has at most two generators. -/
theorem two_generators (J : Ideal Trig) : ∃ f g, J = Ideal.span {f, g} := by
  by_cases hJ : J = ⊥
  · exact ⟨0, 0, by simp [hJ]⟩
  obtain ⟨D, hD, rfl⟩ := exists_I hJ
  by_cases he : Even (circ D).card
  · obtain ⟨f, hf⟩ := (principal_iff hD).mpr he
    exact ⟨f, f, by simpa using hf⟩
  · rw [Nat.not_even_iff_odd] at he
    have key : ∀ b : ℂ, ‖b‖ = 1 → ∃ f : Trig, f ≠ 0 ∧ zeros f = D + {b} := fun b hb => by
      have hs : Symm (D + {b}) := hD.add (Symm.of_circle (by simpa using hb))
      refine exists_of_symm hs (hs.even_iff.mpr ?_)
      have : circ {b} = {b} := Multiset.filter_eq_self.mpr (by simpa using hb)
      rw [circ_add, Multiset.card_add, this, Multiset.card_singleton]
      exact he.add_one
    obtain ⟨f, hf, hzf⟩ := key 1 (by simp)
    obtain ⟨g, hg, hzg⟩ := key Complex.I (by simp)
    refine ⟨f, g, ?_⟩
    rw [span_pair hf hg, hzf, hzg, ← Multiset.add_inter_distrib,
      Multiset.inter_eq_zero_iff_disjoint.mpr (by simpa using one_ne_I.symm), add_zero]

/-- **`x.ring.circle.two-generators`**, with its solution. (a) For a point `a` of the circle there
are functions `f, g` of degree `1` whose combinations are exactly the functions that vanish at `a`:
any two chords from `a` to different further points. For the point `1`, that is `t = 0`, one can
take `sin t` and `cos t + sin t - 1`, and `1 - cos t` is their difference. (b) Every ideal is
generated by two elements. -/
theorem two_generators_solution :
    (∀ a b c : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → b ≠ a → c ≠ a → b ≠ c →
      (∃ f g : Trig, deg f = 1 ∧ deg g = 1 ∧ IsZeros f {a, b} ∧ IsZeros g {a, c}) ∧
      ∀ f g : Trig, deg f = 1 → deg g = 1 → IsZeros f {a, b} → IsZeros g {a, c} →
        ∀ (ha : a ≠ 0) (h : Trig), (∃ x y, h = x * f + y * g) ↔ ev a ha h = 0) ∧
    (∀ a : ℂ, ‖a‖ = 1 → ∃ f g : Trig, deg f = 1 ∧ deg g = 1 ∧
      ∀ (ha : a ≠ 0) (h : Trig), (∃ x y, h = x * f + y * g) ↔ ev a ha h = 0) ∧
    (deg (sin 1) = 1 ∧ deg (cos 1 + sin 1 - 1 : Trig) = 1 ∧
      (∀ h : Trig, (∃ x y, h = x * sin 1 + y * (cos 1 + sin 1 - 1)) ↔ val 0 h = 0) ∧
      (1 - cos 1 : Trig) = 1 * sin 1 + (-1) * (cos 1 + sin 1 - 1)) ∧
    ∀ J : Ideal Trig, ∃ f g, J = Ideal.span {f, g} := by
  have first : ∀ a b c : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → b ≠ a → c ≠ a → b ≠ c →
      (∃ f g : Trig, deg f = 1 ∧ deg g = 1 ∧ IsZeros f {a, b} ∧ IsZeros g {a, c}) ∧
      ∀ f g : Trig, deg f = 1 → deg g = 1 → IsZeros f {a, b} → IsZeros g {a, c} →
        ∀ (ha : a ≠ 0) (h : Trig), (∃ x y, h = x * f + y * g) ↔ ev a ha h = 0 := by
    intro a b c ha hb hc _ _ hbc
    constructor
    · obtain ⟨f, -, hf, hzf⟩ := Zeros.exists_on ha hb
      obtain ⟨g, -, hg, hzg⟩ := Zeros.exists_on ha hc
      exact ⟨f, g, hf, hg, hzf, hzg⟩
    · intro f g hf hg hzf hzg ha0 h
      have hf0 := Primes.ne_zero_of_deg (q := f) (by omega)
      have hg0 := Primes.ne_zero_of_deg (q := g) (by omega)
      exact two_chords ha0 hbc hf0 hg0 ((isZeros hf0).unique hzf) ((isZeros hg0).unique hzg) ha h
  have hds : deg (sin 1) = 1 := by rw [Degree.sin_eq_line]; exact deg_line (by simp)
  refine ⟨first, fun a ha => ?_, ⟨hds, deg_chord, fun h => ?_, by ring⟩, two_generators⟩
  · obtain ⟨b, hb, hba, -⟩ := Primes.exists_third a a
    obtain ⟨c, hc, hca, hcb⟩ := Primes.exists_third a b
    obtain ⟨⟨f, g, hf, hg, hzf, hzg⟩, h⟩ := first a b c ha hb hc hba hca hcb.symm
    exact ⟨f, g, hf, hg, h f g hf hg hzf hzg⟩
  · have h1 : val 0 (h : A) = ev 1 one_ne_zero (h : A) := by simp [val]
    rw [h1]
    refine two_chords one_ne_zero ?_ (Primes.ne_zero_of_deg (by omega))
      (Primes.ne_zero_of_deg (by rw [deg_chord]; simp)) zeros_sin zeros_chord (by simp) h
    intro e
    have := congrArg Complex.re e
    norm_num at this

end

end Arche.Lessons.Next.N1Circle.Gcd
