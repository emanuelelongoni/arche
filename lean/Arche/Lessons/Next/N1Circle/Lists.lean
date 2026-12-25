import Arche.Lessons.Next.N1Circle.Zeros

/-!
# Symmetric lists of zeros

A finite list without order is a multiset. `Symm D` says that `0` is not in `D` and that `a` and
`1/conj a` occur equally often. The file joins the parts of `ring.circle.zeros` with lists:
`zeros f` is the list of the zeros of `f`, and `f` divides `g` exactly for `zeros f ≤ zeros g`.
-/

namespace Arche.Lessons.Next.N1Circle

open scoped Polynomial LaurentPolynomial ComplexConjugate
open Polynomial hiding C map_ne_zero
open LaurentPolynomial Multiset

noncomputable section

export Zeros (refl refl_refl refl_injective refl_ne_zero norm_refl)

/-- `1/conj a = a` exactly for `|a| = 1`. -/
theorem refl_eq_iff {a : ℂ} (ha : a ≠ 0) : refl a = a ↔ ‖a‖ = 1 := by
  have h0 : conj a ≠ 0 := by simpa using ha
  have h1 : refl a = a ↔ conj a * a = 1 :=
    ⟨fun h => by nth_rw 2 [← h]; exact mul_one_div_cancel h0,
      fun h => (eq_one_div_of_mul_eq_one_right h).symm⟩
  rw [h1, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  norm_cast
  exact pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero

theorem ne_zero_of_norm {a : ℂ} (ha : ‖a‖ = 1) : a ≠ 0 := by
  rintro rfl
  simp at ha

/-- A finite list of numbers `a ≠ 0` in which `a` and `1/conj a` occur equally often. -/
structure Symm (D : Multiset ℂ) : Prop where
  zero : 0 ∉ D
  symm : ∀ a, D.count (refl a) = D.count a

theorem Symm.nil : Symm 0 := ⟨by simp, by simp⟩

theorem Symm.add {D E : Multiset ℂ} (hD : Symm D) (hE : Symm E) : Symm (D + E) :=
  ⟨by simp [hD.zero, hE.zero], fun a => by rw [count_add, count_add, hD.symm, hE.symm]⟩

theorem Symm.sub {D E : Multiset ℂ} (hD : Symm D) (hE : Symm E) : Symm (D - E) :=
  ⟨fun h => hD.zero (mem_of_le (Multiset.sub_le_self D E) h),
    fun a => by rw [count_sub, count_sub, hD.symm, hE.symm]⟩

theorem Symm.inter {D E : Multiset ℂ} (hD : Symm D) (hE : Symm E) : Symm (D ∩ E) :=
  ⟨fun h => hD.zero (mem_of_le Multiset.inter_le_left h),
    fun a => by rw [count_inter, count_inter, hD.symm, hE.symm]⟩

theorem Symm.of_circle {D : Multiset ℂ} (hD : ∀ a ∈ D, ‖a‖ = 1) : Symm D := by
  refine ⟨fun h => by simpa using hD 0 h, fun a => ?_⟩
  by_cases h : ‖a‖ = 1
  · rw [(refl_eq_iff (ne_zero_of_norm h)).mpr h]
  · rw [count_eq_zero_of_notMem (fun h' => h (hD a h')), count_eq_zero_of_notMem]
    intro h'
    have := hD _ h'
    rw [norm_refl, inv_eq_one] at this
    exact h this

theorem Symm.sum {M : Multiset (Multiset ℂ)} (h : ∀ s ∈ M, Symm s) : Symm M.sum := by
  induction M using Multiset.induction_on with
  | empty => simpa using Symm.nil
  | cons s M ih =>
    rw [sum_cons]
    exact (h s (by simp)).add (ih fun t ht => h t (by simp [ht]))

theorem Symm.map {D : Multiset ℂ} (hD : Symm D) : D.map refl = D := by
  ext a
  conv_lhs => rw [← refl_refl a, count_map_eq_count' _ _ refl_injective]
  exact hD.symm a

/-- The members of a list on the circle. -/
def circ (D : Multiset ℂ) : Multiset ℂ := D.filter (‖·‖ = 1)

theorem circ_add (D E : Multiset ℂ) : circ (D + E) = circ D + circ E := filter_add _ _ _

theorem mem_circ {D : Multiset ℂ} {a : ℂ} : a ∈ circ D ↔ a ∈ D ∧ ‖a‖ = 1 := mem_filter

/-- The members outside the circle come in pairs. -/
theorem card_symm {D : Multiset ℂ} (hD : Symm D) :
    card D = card (circ D) + 2 * card (D.filter (‖·‖ < 1)) := by
  have h1 : card (D.filter (1 < ‖·‖)) = card (D.filter (‖·‖ < 1)) := by
    conv_lhs => rw [← hD.map, filter_map, card_map]
    refine congrArg Multiset.card (filter_congr fun a ha => ?_)
    have h0 : 0 < ‖a‖ := norm_pos_iff.mpr fun h => hD.zero (h ▸ ha)
    simp only [Function.comp, norm_refl]
    exact one_lt_inv₀ h0
  have h2 : D = circ D + (D.filter (‖·‖ < 1) + D.filter (1 < ‖·‖)) := by
    ext a
    simp only [circ, count_add, count_filter]
    rcases lt_trichotomy ‖a‖ 1 with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  conv_lhs => rw [h2, card_add, card_add, h1]
  ring

theorem Symm.even_iff {D : Multiset ℂ} (hD : Symm D) :
    Even (Multiset.card D) ↔ Even (Multiset.card (circ D)) := by
  rw [card_symm hD, Nat.even_add]
  simp

/-- The small lists: one point of the circle, or one pair `a, 1/conj a`. -/
def small (a : ℂ) : Multiset ℂ := if ‖a‖ = 1 then {a} else {a, refl a}

theorem small_circle {a : ℂ} (ha : ‖a‖ = 1) : small a = {a} := ite_eq_left ha

theorem small_pair {a : ℂ} (ha : ‖a‖ ≠ 1) : small a = {a, refl a} := ite_eq_right ha

theorem count_small {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    (small a).count b = if b = a ∨ b = refl a then 1 else 0 := by
  by_cases h : ‖a‖ = 1
  · rw [small_circle h, (refl_eq_iff ha).mpr h, count_singleton]
    simp
  · have h1 : refl a ≠ a := fun e => h ((refl_eq_iff ha).mp e)
    rw [small_pair h]
    change count b (a ::ₘ {refl a}) = _
    rw [count_cons, count_singleton]
    by_cases h2 : b = a
    · simp [h2, h1.symm]
    · simp [h2]

theorem small_symm {a : ℂ} (ha : a ≠ 0) : Symm (small a) := by
  constructor
  · rw [← count_eq_zero, count_small ha, ite_eq_right]
    rintro (h | h)
    · exact ha h.symm
    · exact refl_ne_zero ha h.symm
  · intro b
    rw [count_small ha, count_small ha]
    refine if_congr ?_ rfl rfl
    rw [refl_injective.eq_iff, or_comm]
    refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, refl_refl]
    · rw [h, refl_refl]

theorem small_eq_iff {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    small a = small b ↔ a = b ∨ a = refl b := by
  constructor
  · intro h
    have h1 : (small b).count a = 1 := by rw [← h, count_small ha]; simp
    rw [count_small hb] at h1
    by_contra h2
    simp [h2] at h1
  · rintro (rfl | rfl)
    · rfl
    · ext c
      simp only [count_small ha, count_small hb, refl_refl, or_comm]

theorem small_le {D : Multiset ℂ} (hD : Symm D) {a : ℂ} (h : a ∈ D) : small a ≤ D := by
  have ha : a ≠ 0 := fun e => hD.zero (e ▸ h)
  rw [le_iff_count]
  intro b
  rw [count_small ha]
  split_ifs with hb
  · rw [one_le_count_iff_mem]
    rcases hb with rfl | rfl
    · exact h
    · rwa [← one_le_count_iff_mem, hD.symm, one_le_count_iff_mem]
  · exact Nat.zero_le _

/-- Every symmetric list is a sum of small lists. -/
theorem exists_small {D : Multiset ℂ} (hD : Symm D) :
    ∃ M : Multiset (Multiset ℂ), (∀ s ∈ M, ∃ a ∈ D, s = small a) ∧ M.sum = D := by
  induction D using Multiset.strongInductionOn with
  | _ D ih =>
    by_cases h0 : D = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    obtain ⟨a, ha⟩ := exists_mem_of_ne_zero h0
    have ha0 : a ≠ 0 := fun e => hD.zero (e ▸ ha)
    have hle := small_le hD ha
    have hlt : D - small a < D := by
      refine lt_of_le_of_ne (Multiset.sub_le_self _ _) fun e => ?_
      have h1 := congrArg (count a) e
      have h2 := one_le_count_iff_mem.mpr ha
      rw [count_sub, count_small ha0] at h1
      simp at h1
      omega
    obtain ⟨M, hM, hs⟩ := ih _ hlt (hD.sub (small_symm ha0))
    refine ⟨small a ::ₘ M, ?_, by rw [sum_cons, hs, add_comm, Multiset.sub_add_cancel hle]⟩
    intro s hs'
    rcases mem_cons.mp hs' with rfl | hs'
    · exact ⟨a, ha, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := hM s hs'
      exact ⟨b, mem_of_le (Multiset.sub_le_self _ _) hb, rfl⟩

/-- The number of the small lists `small a` in a sum is the number of the `a`. -/
theorem count_small_sum {M : Multiset (Multiset ℂ)} (hM : ∀ s ∈ M, ∃ a ≠ 0, s = small a)
    {a : ℂ} (ha : a ≠ 0) : M.count (small a) = M.sum.count a := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons s M ih =>
    obtain ⟨b, hb, rfl⟩ := hM s (by simp)
    rw [count_cons, sum_cons, count_add, ih fun t ht => hM t (by simp [ht]), count_small hb,
      add_comm]
    simp only [small_eq_iff ha hb]

/-- Every symmetric list is a sum of small lists in only one way. -/
theorem small_unique {M N : Multiset (Multiset ℂ)} (hM : ∀ s ∈ M, ∃ a ≠ 0, s = small a)
    (hN : ∀ s ∈ N, ∃ a ≠ 0, s = small a) (h : M.sum = N.sum) : M = N := by
  ext s
  by_cases hs : ∃ a ≠ 0, s = small a
  · obtain ⟨a, ha, rfl⟩ := hs
    rw [count_small_sum hM ha, count_small_sum hN ha, h]
  · rw [count_eq_zero_of_notMem fun h' => hs (hM s h'),
      count_eq_zero_of_notMem fun h' => hs (hN s h')]

/-- A symmetric list with an even number of members, not empty, contains two members which are a
pair `a, 1/conj a` or both lie on the circle. -/
theorem exists_two {D : Multiset ℂ} (hD : Symm D) (h0 : D ≠ 0) (he : Even (Multiset.card D)) :
    ∃ a b, ({a, b} : Multiset ℂ) ≤ D ∧ Symm {a, b} := by
  by_cases h : ∃ a ∈ D, ‖a‖ ≠ 1
  · obtain ⟨a, ha, hn⟩ := h
    have ha0 : a ≠ 0 := fun e => hD.zero (e ▸ ha)
    exact ⟨a, refl a, small_pair hn ▸ small_le hD ha, small_pair hn ▸ small_symm ha0⟩
  · push Not at h
    obtain ⟨a, ha⟩ := exists_mem_of_ne_zero h0
    obtain ⟨E, rfl⟩ := exists_cons_of_mem ha
    obtain ⟨b, hb⟩ : ∃ b, b ∈ E := by
      rw [← card_pos_iff_exists_mem]
      rw [card_cons] at he
      by_contra h1
      simp [show Multiset.card E = 0 by omega] at he
    obtain ⟨F, rfl⟩ := exists_cons_of_mem hb
    refine ⟨a, b, Multiset.le_iff_exists_add.mpr ⟨F, by simp⟩, Symm.of_circle fun c hc => h c ?_⟩
    simp at hc
    rcases hc with rfl | rfl <;> simp

/-! ## The list of the zeros of a function -/

theorem exists_zeros {f : Trig} (hf : f ≠ 0) :
    ∃ Z, IsZeros f Z ∧ Symm Z ∧ Multiset.card Z = 2 * deg f := by
  obtain ⟨Z, hZ, hc, -⟩ := (Zeros.zeros.2.1 f hf).1
  refine ⟨Z, hZ, ⟨hZ.1, fun a => ?_⟩, hc⟩
  by_cases ha : a = 0
  · simp [ha, refl]
  · rw [hZ.2 a ha, hZ.2 _ (refl_ne_zero ha)]
    exact ((Zeros.zeros.2.1 f hf).2 a ha).symm

open Classical in
/-- The list of the zeros of `f ≠ 0`, each as often as its order says. -/
def zeros (f : Trig) : Multiset ℂ := if h : f ≠ 0 then (exists_zeros h).choose else 0

theorem isZeros {f : Trig} (hf : f ≠ 0) : IsZeros f (zeros f) := by
  rw [zeros, dite_eq_left hf]
  exact (exists_zeros hf).choose_spec.1

theorem coe_ne {f : Trig} (hf : f ≠ 0) : (f : A) ≠ 0 := fun h => hf (Subtype.ext h)

theorem count_zeros {f : Trig} (hf : f ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    (zeros f).count a = ord a f := (isZeros hf).2 a ha

theorem zeros_symm {f : Trig} (hf : f ≠ 0) : Symm (zeros f) := by
  rw [zeros, dite_eq_left hf]
  exact (exists_zeros hf).choose_spec.2.1

theorem card_zeros {f : Trig} (hf : f ≠ 0) : Multiset.card (zeros f) = 2 * deg f := by
  rw [zeros, dite_eq_left hf]
  exact (exists_zeros hf).choose_spec.2.2

theorem exists_of_symm {D : Multiset ℂ} (hD : Symm D) (he : Even (Multiset.card D)) :
    ∃ f : Trig, f ≠ 0 ∧ zeros f = D := by
  obtain ⟨n, hn⟩ := he
  obtain ⟨f, ⟨hf, -, h⟩, -⟩ := Zeros.zeros.2.2.1 n D hD.zero (by omega) fun a _ => (hD.symm a).symm
  exact ⟨f, hf, (isZeros hf).unique h⟩

theorem even_zeros {f : Trig} (hf : f ≠ 0) : Even (Multiset.card (zeros f)) :=
  ⟨deg f, by rw [card_zeros hf]; ring⟩

/-- `f` divides `g` exactly if the list of `f` is a part of that of `g`. -/
theorem dvd_iff {f g : Trig} (hf : f ≠ 0) (hg : g ≠ 0) : f ∣ g ↔ zeros f ≤ zeros g := by
  rw [Zeros.zeros.2.2.2 f g hf hg, le_iff_count]
  refine ⟨fun h a => ?_, fun h a ha => ?_⟩
  · by_cases ha : a = 0
    · rw [ha, count_eq_zero_of_notMem (zeros_symm hf).zero]
      exact Nat.zero_le _
    · rw [count_zeros hf ha, count_zeros hg ha]
      exact h a ha
  · rw [← count_zeros hf ha, ← count_zeros hg ha]
    exact h a

theorem zeros_mul {f g : Trig} (hf : f ≠ 0) (hg : g ≠ 0) :
    zeros (f * g) = zeros f + zeros g := by
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  ext a
  by_cases ha : a = 0
  · rw [ha, count_eq_zero_of_notMem (zeros_symm hfg).zero, count_add,
      count_eq_zero_of_notMem (zeros_symm hf).zero, count_eq_zero_of_notMem (zeros_symm hg).zero]
  · rw [count_add, count_zeros hf ha, count_zeros hg ha, count_zeros hfg ha]
    exact ord_mul ha (coe_ne hf) (coe_ne hg)

theorem deg_mul {f g : Trig} (hf : f ≠ 0) (hg : g ≠ 0) :
    deg ((f * g : Trig) : A) = deg f + deg g := (Degree.mul_deg hf hg).2

theorem mem_zeros {f : Trig} (hf : f ≠ 0) {a : ℂ} (ha : a ≠ 0) : a ∈ zeros f ↔ ev a ha f = 0 := by
  rw [← one_le_count_iff_mem, count_zeros hf ha]
  exact ord_pos_iff ha (coe_ne hf)

theorem zeros_one : zeros 1 = 0 := by
  have h := zeros_mul (one_ne_zero (α := Trig)) one_ne_zero
  rw [mul_one] at h
  simpa using h

/-- The units are the functions without a zero. -/
theorem isUnit_iff {f : Trig} (hf : f ≠ 0) : IsUnit f ↔ zeros f = 0 := by
  rw [isUnit_iff_dvd_one, dvd_iff hf one_ne_zero, zeros_one, Multiset.le_zero]

/-- The units are the functions of degree `0`. -/
theorem isUnit_iff_deg {f : Trig} (hf : f ≠ 0) : IsUnit f ↔ deg f = 0 := Degree.unit_iff_deg hf

/-- Two functions with the same zeros differ by a unit. -/
theorem associated_iff {f g : Trig} (hf : f ≠ 0) (hg : g ≠ 0) :
    Associated f g ↔ zeros f = zeros g := by
  rw [← dvd_dvd_iff_associated, dvd_iff hf hg, dvd_iff hg hf]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- The points of the circle are the numbers `e^{it}`. -/
theorem exists_angle {a : ℂ} (ha : ‖a‖ = 1) : ∃ t : ℝ, Complex.exp (t * Complex.I) = a :=
  ⟨a.arg, by simpa [ha] using Complex.norm_mul_exp_arg_mul_I a⟩

/-- The zeros on the circle are the zeros of the function on the real line. -/
theorem mem_circ_zeros {f : Trig} (hf : f ≠ 0) (t : ℝ) :
    Complex.exp (t * Complex.I) ∈ circ (zeros f) ↔ val t f = 0 := by
  rw [mem_circ, mem_zeros hf (Complex.exp_ne_zero _)]
  simp [val, Complex.norm_exp_ofReal_mul_I]

end

end Arche.Lessons.Next.N1Circle
