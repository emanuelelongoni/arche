import Arche.Lessons.Next.N1Circle.Localisation
import Arche.Lessons.Next.N1Circle.Primes

/-!
# Ideals are sets of points with multiplicity
-/

namespace Arche.Lessons.Next.N1Circle.Ideals

open scoped Polynomial LaurentPolynomial ComplexConjugate
open Polynomial hiding C map_ne_zero
open LaurentPolynomial

noncomputable section

/-- `I_D`: the functions that are `0` or have at least the order `D(a)` at every `a ≠ 0`. -/
def I (D : Multiset ℂ) : Ideal Trig where
  carrier := {f | f = 0 ∨ ∀ a, a ≠ 0 → D.count a ≤ ord a f}
  zero_mem' := Or.inl rfl
  add_mem' {f g} hf hg := by
    by_cases hfg : f + g = 0
    · exact Or.inl hfg
    rcases hf with rfl | hf
    · simpa using hg
    rcases hg with rfl | hg
    · exact Or.inr (by simpa using hf)
    by_cases hf0 : f = 0
    · subst hf0; exact Or.inr (by simpa using hg)
    by_cases hg0 : g = 0
    · subst hg0; exact Or.inr (by simpa using hf)
    refine Or.inr fun a ha => ?_
    rw [← pow_dvd_iff ha (coe_ne hfg)]
    exact dvd_add ((pow_dvd_iff ha (coe_ne hf0) _).mpr (hf a ha))
      ((pow_dvd_iff ha (coe_ne hg0) _).mpr (hg a ha))
  smul_mem' c f hf := by
    by_cases hcf : c * f = 0
    · exact Or.inl hcf
    rcases hf with rfl | hf
    · simp at hcf
    refine Or.inr fun a ha => (hf a ha).trans ?_
    change _ ≤ ord a ((c : A) * (f : A))
    rw [ord_mul ha (coe_ne (left_ne_zero_of_mul hcf)) (coe_ne (right_ne_zero_of_mul hcf))]
    exact Nat.le_add_left _ _

theorem mem_I {D : Multiset ℂ} {f : Trig} :
    f ∈ I D ↔ f = 0 ∨ ∀ a, a ≠ 0 → D.count a ≤ ord a f := Iff.rfl

theorem mem_I_iff_le {D : Multiset ℂ} (hD : 0 ∉ D) {f : Trig} (hf : f ≠ 0) :
    f ∈ I D ↔ D ≤ zeros f := by
  rw [mem_I, or_iff_right hf, Multiset.le_iff_count]
  refine ⟨fun h a => ?_, fun h a ha => (h a).trans (count_zeros hf ha).le⟩
  by_cases ha : a = 0
  · rw [ha, Multiset.count_eq_zero_of_notMem hD]
    exact Nat.zero_le _
  · exact (h a ha).trans (count_zeros hf ha).ge

/-! ## Step 1: from ideals of `T` to ideals of `A` -/

/-- Each `h` in `A` is `f + ig` with `f` and `g` in `T`. -/
theorem parts (h : A) : ∃ f g : Trig, h = f + C Complex.I * g ∧
    (f : A) = C (1 / 2) * (h + bar h) ∧ (g : A) = C (1 / (2 * Complex.I)) * (h - bar h) := by
  have e : conj (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by simp [Complex.conj_ofNat]
  refine ⟨⟨C (1 / 2) * (h + bar h), mem_trig_iff_bar.mpr ?_⟩,
    ⟨C (1 / (2 * Complex.I)) * (h - bar h), mem_trig_iff_bar.mpr ?_⟩, ?_, rfl, rfl⟩
  · simp [add_comm, Complex.conj_ofNat]
  · rw [map_mul, bar_C, e, map_sub, bar_bar, map_neg]
    ring
  · change h = C (1 / 2) * (h + bar h) + C Complex.I * (C (1 / (2 * Complex.I)) * (h - bar h))
    have e2 : Complex.I * (1 / (2 * Complex.I)) = 1 / 2 := by
      field_simp
    rw [← mul_assoc, ← map_mul, e2, ← mul_add]
    have e3 : h + bar h + (h - bar h) = C 2 * h := by rw [map_ofNat]; ring
    rw [e3, ← mul_assoc, ← map_mul]
    norm_num

theorem C_I_sq : (C Complex.I : A) * C Complex.I = -1 := by
  rw [← map_mul, Complex.I_mul_I, map_neg, map_one]

theorem bar_parts (f g : Trig) : bar ((f : A) + C Complex.I * g) = f - C Complex.I * g := by
  rw [map_add, map_mul, bar_C, Complex.conj_I, map_neg, mem_trig_iff_bar.mp f.2,
    mem_trig_iff_bar.mp g.2]
  ring

/-- `f` and `g` are determined by `f + ig`. -/
theorem parts_unique {f g f' g' : Trig}
    (h : (f : A) + C Complex.I * g = f' + C Complex.I * g') : f = f' ∧ g = g' := by
  have h1 := congrArg bar h
  rw [bar_parts, bar_parts] at h1
  have h2 : (2 : A) * f = 2 * f' := by linear_combination h + h1
  have h3 : (f : A) = f' := by
    have h4 : (C 2 : A) = 2 := map_ofNat C 2
    refine ((isUnit_iff_ne_zero.mpr (two_ne_zero (α := ℂ))).map (C : ℂ →+* A)).mul_left_cancel ?_
    rw [h4, h2]
  refine ⟨Subtype.ext h3, Subtype.ext ?_⟩
  rw [h3] at h
  linear_combination (-C Complex.I) * h + (g - g' : A) * C_I_sq

/-- `J + iJ`, an ideal of `A` for an ideal `J` of `T`. -/
def ext (J : Ideal Trig) : Ideal A where
  carrier := {h | ∃ f ∈ J, ∃ g ∈ J, h = f + C Complex.I * g}
  zero_mem' := ⟨0, J.zero_mem, 0, J.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, g, hg, rfl⟩ ⟨f', hf', g', hg', rfl⟩
    exact ⟨f + f', J.add_mem hf hf', g + g', J.add_mem hg hg', by push_cast; ring⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨p, q, rfl, -, -⟩ := parts c
    refine ⟨p * f - q * g, J.sub_mem (J.mul_mem_left _ hf) (J.mul_mem_left _ hg),
      p * g + q * f, J.add_mem (J.mul_mem_left _ hg) (J.mul_mem_left _ hf), ?_⟩
    push_cast
    rw [smul_eq_mul]
    linear_combination (q * g : A) * C_I_sq

/-- `J + iJ` is mapped to itself by `h ↦ h*`. -/
theorem bar_mem_ext {J : Ideal Trig} {h : A} (hh : h ∈ ext J) : bar h ∈ ext J := by
  obtain ⟨f, hf, g, hg, rfl⟩ := hh
  exact ⟨f, hf, -g, J.neg_mem hg, by rw [bar_parts]; push_cast; ring⟩

/-- `(J + iJ) ∩ T = J`. -/
theorem coe_mem_ext {J : Ideal Trig} {f : Trig} : (f : A) ∈ ext J ↔ f ∈ J := by
  constructor
  · rintro ⟨p, hp, q, _, h⟩
    have := (parts_unique (f := f) (g := 0) (f' := p) (g' := q) (by simpa using h)).1
    rwa [this]
  · exact fun hf => ⟨f, hf, 0, J.zero_mem, by simp⟩

theorem ext_injective : Function.Injective ext := fun J K h => by
  ext f
  rw [← coe_mem_ext, h, coe_mem_ext]

/-- An ideal `H` of `A` that is mapped to itself is `J + iJ` for `J = H ∩ T`. -/
theorem eq_ext {H : Ideal A} (hH : ∀ h ∈ H, bar h ∈ H) {J : Ideal Trig}
    (hJ : ∀ f : Trig, f ∈ J ↔ (f : A) ∈ H) : H = ext J := by
  ext h
  constructor
  · intro hh
    obtain ⟨f, g, e, hf, hg⟩ := parts h
    refine ⟨f, (hJ f).mpr ?_, g, (hJ g).mpr ?_, e⟩
    · rw [hf]
      exact H.mul_mem_left _ (H.add_mem hh (hH h hh))
    · rw [hg]
      exact H.mul_mem_left _ (H.sub_mem hh (hH h hh))
  · rintro ⟨f, hf, g, hg, rfl⟩
    exact H.add_mem ((hJ f).mp hf) (H.mul_mem_left _ ((hJ g).mp hg))

/-! ## Step 2: the ideals of `A` -/

/-- `h_D`, the product of the `u - a` for `a` in the list `D`. -/
def gen (D : Multiset ℂ) : A := (D.map fun a => (T 1 - C a : A)).prod

@[simp] theorem gen_cons (a : ℂ) (D : Multiset ℂ) : gen (a ::ₘ D) = (T 1 - C a) * gen D := by
  simp [gen]

theorem gen_add (D E : Multiset ℂ) : gen (D + E) = gen D * gen E := by simp [gen]

theorem gen_ne_zero {D : Multiset ℂ} (hD : 0 ∉ D) : gen D ≠ 0 := by
  induction D using Multiset.induction_on with
  | empty => simp [gen]
  | cons a D ih =>
    simp only [Multiset.mem_cons, not_or] at hD
    rw [gen_cons]
    exact mul_ne_zero (linear_prime (Ne.symm hD.1)).ne_zero (ih hD.2)

/-- `h_D` has only the zeros `D`. -/
theorem isZeros_gen {D : Multiset ℂ} (hD : 0 ∉ D) : IsZeros (gen D) D := by
  induction D using Multiset.induction_on with
  | empty => simpa [gen] using Zeros.isZeros_unit one_ne_zero 0
  | cons b D ih =>
    simp only [Multiset.mem_cons, not_or] at hD
    rw [gen_cons]
    exact Zeros.IsZeros.mul (linear_prime (Ne.symm hD.1)).ne_zero (gen_ne_zero hD.2)
      (Zeros.isZeros_linear (Ne.symm hD.1)) (ih hD.2)

theorem ord_gen {D : Multiset ℂ} (hD : 0 ∉ D) {a : ℂ} (ha : a ≠ 0) :
    ord a (gen D) = D.count a := ((isZeros_gen hD).2 a ha).symm

/-- A function with at least the zeros `D` is divisible by all the factors, and conversely. -/
theorem gen_dvd_iff {D : Multiset ℂ} (hD : 0 ∉ D) {g : A} (hg : g ≠ 0) :
    gen D ∣ g ↔ ∀ a, a ≠ 0 → D.count a ≤ ord a g := by
  constructor
  · rintro ⟨h, rfl⟩ a ha
    rw [ord_mul ha (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg), ord_gen hD ha]
    exact Nat.le_add_right _ _
  · induction D using Multiset.induction_on generalizing g with
    | empty => intro _; simp [gen]
    | cons b D ih =>
      intro h
      simp only [Multiset.mem_cons, not_or] at hD
      have hb := Ne.symm hD.1
      obtain ⟨g, rfl⟩ : (T 1 - C b : A) ∣ g := by
        rw [← pow_one (T 1 - C b : A), pow_dvd_iff hb hg]
        have := h b hb
        rw [Multiset.count_cons_self] at this
        omega
      rw [gen_cons]
      refine mul_dvd_mul_left _ (ih hD.2 (right_ne_zero_of_mul hg) fun a ha => ?_)
      have := h a ha
      rw [ord_mul ha (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg), ← (Zeros.isZeros_linear hb).2 a ha,
        Multiset.count_singleton, Multiset.count_cons] at this
      omega

theorem gen_dvd_gen {D E : Multiset ℂ} (hD : 0 ∉ D) (hE : 0 ∉ E) : gen D ∣ gen E ↔ D ≤ E := by
  rw [gen_dvd_iff hD (gen_ne_zero hE), Multiset.le_iff_count]
  refine ⟨fun h a => ?_, fun h a ha => (h a).trans (ord_gen hE ha).ge⟩
  by_cases ha : a = 0
  · rw [ha, Multiset.count_eq_zero_of_notMem hD]
    exact Nat.zero_le _
  · exact (h a ha).trans (ord_gen hE ha).le

/-- `D` is determined by the ideal. -/
theorem span_gen_injective {D E : Multiset ℂ} (hD : 0 ∉ D) (hE : 0 ∉ E)
    (h : Ideal.span {gen D} = Ideal.span {gen E}) : D = E := by
  refine le_antisymm ?_ ?_
  · rw [← gen_dvd_gen hD hE, ← Ideal.span_singleton_le_span_singleton, h]
  · rw [← gen_dvd_gen hE hD, ← Ideal.span_singleton_le_span_singleton, h]

theorem gen_filter (R : Multiset ℂ) :
    Associated (R.map fun a => (T 1 - C a : A)).prod (gen (R.filter (· ≠ 0))) := by
  induction R using Multiset.induction_on with
  | empty => simp [gen]
  | cons a R ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    by_cases ha : a = 0
    · rw [Multiset.filter_cons_of_neg (p := (· ≠ 0)) _ (by simpa using ha), ha, map_zero, sub_zero]
      exact (associated_unit_mul_left _ _ (isUnit_T 1)).trans ih
    · rw [Multiset.filter_cons_of_pos (p := (· ≠ 0)) _ ha, gen_cons]
      exact ih.mul_left _

/-- Each ideal `H ≠ 0` of `A` is generated by an `h_D`. -/
theorem exists_gen {H : Ideal A} (hH : H ≠ ⊥) :
    ∃ D : Multiset ℂ, 0 ∉ D ∧ H = Ideal.span {gen D} := by
  have := (Localisation.laurent_pid ℂ).2
  obtain ⟨h, rfl⟩ := (IsPrincipalIdealRing.principal H).principal
  have h0 : h ≠ 0 := by rintro rfl; exact hH (by simp)
  obtain ⟨c, R, hc, e⟩ := Localisation.split h h0
  refine ⟨R.filter (· ≠ 0), by simp, ?_⟩
  change Ideal.span {h} = _
  rw [Ideal.span_singleton_eq_span_singleton, e]
  exact (associated_unit_mul_left _ _ hc).trans (gen_filter R)

/-! ## Step 3: the ideals of `T` -/

/-- `(u - a)*` is a unit times `u - 1/conj a`. -/
theorem bar_linear {a : ℂ} (ha : a ≠ 0) :
    Associated (bar (T 1 - C a)) (T 1 - C (refl a) : A) := by
  rw [Zeros.bar_linear ha]
  exact associated_mul_unit_left _ _ (((isUnit_iff_ne_zero.mpr (by simpa using ha)).map C).mul
    (isUnit_T _))

theorem bar_gen {D : Multiset ℂ} (hD : 0 ∉ D) : Associated (bar (gen D)) (gen (D.map refl)) := by
  induction D using Multiset.induction_on with
  | empty => simp [gen]
  | cons a D ih =>
    simp only [Multiset.mem_cons, not_or] at hD
    rw [Multiset.map_cons, gen_cons, gen_cons, map_mul]
    exact (bar_linear (Ne.symm hD.1)).mul_mul (ih hD.2)

/-- `h_D A` is mapped to itself by `h ↦ h*` if and only if `D` is symmetric. -/
theorem bar_stable_iff {D : Multiset ℂ} (hD : 0 ∉ D) :
    (∀ h ∈ Ideal.span {gen D}, bar h ∈ Ideal.span {gen D}) ↔ Symm D := by
  have hD' : 0 ∉ D.map refl := by
    intro h
    obtain ⟨a, ha, h0⟩ := Multiset.mem_map.mp h
    exact refl_ne_zero (fun e => hD (e ▸ ha)) h0
  constructor
  · intro h
    have h1 := h _ (Ideal.mem_span_singleton_self _)
    rw [Ideal.mem_span_singleton, (bar_gen hD).dvd_iff_dvd_right, gen_dvd_gen hD hD'] at h1
    have h2 : D = D.map refl := Multiset.eq_of_le_of_card_le h1 (by simp)
    refine ⟨hD, fun a => ?_⟩
    conv_lhs => rw [h2, Multiset.count_map_eq_count' _ _ refl_injective]
  · intro hs h hh
    rw [Ideal.mem_span_singleton] at hh ⊢
    have h1 := map_dvd bar hh
    rwa [(bar_gen hD).dvd_iff_dvd_left, hs.map] at h1

/-- `h_D A ∩ T = I_D`. -/
theorem mem_I_iff_span {D : Multiset ℂ} (hD : 0 ∉ D) (f : Trig) :
    f ∈ I D ↔ (f : A) ∈ Ideal.span {gen D} := by
  rw [Ideal.mem_span_singleton, mem_I]
  by_cases hf : f = 0
  · simp [hf]
  · rw [or_iff_right hf, gen_dvd_iff hD (coe_ne hf)]

theorem ext_I {D : Multiset ℂ} (hD : Symm D) : ext (I D) = Ideal.span {gen D} :=
  (eq_ext ((bar_stable_iff hD.zero).mpr hD) (mem_I_iff_span hD.zero)).symm

theorem I_injective {D E : Multiset ℂ} (hD : Symm D) (hE : Symm E) (h : I D = I E) : D = E :=
  span_gen_injective hD.zero hE.zero (by rw [← ext_I hD, ← ext_I hE, h])

theorem I_ne_bot {D : Multiset ℂ} (hD : Symm D) : I D ≠ ⊥ := by
  intro h
  have h1 : gen D ∈ ext (I D) := by
    rw [ext_I hD]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨f, hf, g, hg, e⟩ := h1
  rw [h, Ideal.mem_bot] at hf hg
  exact gen_ne_zero hD.zero (by simp [e, hf, hg])

theorem exists_I {J : Ideal Trig} (hJ : J ≠ ⊥) : ∃ D, Symm D ∧ I D = J := by
  have h0 : ext J ≠ ⊥ := by
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    intro h
    have := coe_mem_ext.mpr hf
    rw [h, Ideal.mem_bot] at this
    exact coe_ne hf0 this
  obtain ⟨D, hD, h⟩ := exists_gen h0
  refine ⟨D, (bar_stable_iff hD).mp fun x hx => ?_, ?_⟩
  · rw [← h] at hx ⊢
    exact bar_mem_ext hx
  · ext f
    rw [mem_I_iff_span hD, ← h, coe_mem_ext]

/-! ## Step 4: products, sums and principal ideals -/

theorem ext_mono {J K : Ideal Trig} (h : J ≤ K) : ext J ≤ ext K := by
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact ⟨f, h hf, g, h hg, rfl⟩

theorem ext_le {J : Ideal Trig} {H : Ideal A} (h : ∀ f ∈ J, (f : A) ∈ H) : ext J ≤ H := by
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact H.add_mem (h f hf) (H.mul_mem_left _ (h g hg))

theorem ext_mul (J K : Ideal Trig) : ext (J * K) = ext J * ext K := by
  apply le_antisymm
  · have h : J * K ≤ (ext J * ext K).comap Trig.val.toRingHom :=
      Ideal.mul_le.mpr fun f hf g hg =>
        Ideal.mul_mem_mul (coe_mem_ext.mpr hf) (coe_mem_ext.mpr hg)
    exact ext_le fun f hf => h hf
  · rw [Ideal.mul_le]
    rintro _ ⟨f, hf, g, hg, rfl⟩ _ ⟨f', hf', g', hg', rfl⟩
    refine ⟨f * f' - g * g', Ideal.sub_mem _ (Ideal.mul_mem_mul hf hf') (Ideal.mul_mem_mul hg hg'),
      f * g' + g * f', Ideal.add_mem _ (Ideal.mul_mem_mul hf hg') (Ideal.mul_mem_mul hg hf'), ?_⟩
    push_cast
    linear_combination (g * g' : A) * C_I_sq

theorem ext_sup (J K : Ideal Trig) : ext (J ⊔ K) = ext J ⊔ ext K := by
  apply le_antisymm
  · refine ext_le fun f hf => ?_
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hf
    exact Ideal.add_mem _ (Ideal.mem_sup_left (coe_mem_ext.mpr hp))
      (Ideal.mem_sup_right (coe_mem_ext.mpr hq))
  · exact sup_le (ext_mono le_sup_left) (ext_mono le_sup_right)

theorem I_mul {D E : Multiset ℂ} (hD : Symm D) (hE : Symm E) : I D * I E = I (D + E) := by
  apply ext_injective
  rw [ext_mul, ext_I hD, ext_I hE, ext_I (hD.add hE), gen_add, Ideal.span_singleton_mul_span_singleton]

/-- The sum of `h_D A` and `h_E A` belongs to the smaller numbers of repetitions. -/
theorem gen_sup {D E : Multiset ℂ} (hD : 0 ∉ D) (hE : 0 ∉ E) :
    Ideal.span {gen D} ⊔ Ideal.span {gen E} = Ideal.span {gen (D ∩ E)} := by
  have hm : 0 ∉ D ∩ E := fun h => hD (Multiset.mem_of_le Multiset.inter_le_left h)
  have h0 : Ideal.span {gen D} ⊔ Ideal.span {gen E} ≠ ⊥ := by
    intro h
    have := (sup_eq_bot_iff.mp h).1
    rw [Ideal.span_singleton_eq_bot] at this
    exact gen_ne_zero hD this
  obtain ⟨F, hF, h⟩ := exists_gen h0
  have h1 : F ≤ D := by
    rw [← gen_dvd_gen hF hD, ← Ideal.span_singleton_le_span_singleton, ← h]
    exact le_sup_left
  have h2 : F ≤ E := by
    rw [← gen_dvd_gen hF hE, ← Ideal.span_singleton_le_span_singleton, ← h]
    exact le_sup_right
  have h3 : D ∩ E ≤ F := by
    rw [← gen_dvd_gen hm hF, ← Ideal.span_singleton_le_span_singleton, ← h]
    exact sup_le
      (Ideal.span_singleton_le_span_singleton.mpr ((gen_dvd_gen hm hD).mpr Multiset.inter_le_left))
      (Ideal.span_singleton_le_span_singleton.mpr ((gen_dvd_gen hm hE).mpr Multiset.inter_le_right))
  rw [h, le_antisymm (Multiset.le_inter h1 h2) h3]

theorem I_sup {D E : Multiset ℂ} (hD : Symm D) (hE : Symm E) : I D ⊔ I E = I (D ∩ E) := by
  apply ext_injective
  rw [ext_sup, ext_I hD, ext_I hE, ext_I (hD.inter hE), gen_sup hD.zero hE.zero]

theorem span_eq_I {f : Trig} (hf : f ≠ 0) : Ideal.span {f} = I (zeros f) := by
  ext g
  rw [Ideal.mem_span_singleton]
  by_cases hg : g = 0
  · simp [hg]
  · rw [dvd_iff hf hg, mem_I_iff_le (zeros_symm hf).zero hg]

/-! ## Step 5: the prime ideals -/

/-- The ideal of one point of the circle, or of one pair, is the kernel of `f ↦ f(a)`. -/
theorem I_small {a : ℂ} (ha : a ≠ 0) :
    I (small a) = RingHom.ker (Primes.evT a ha : Trig →+* ℂ) := by
  ext f
  rw [RingHom.mem_ker]
  change _ ↔ ev a ha f = 0
  by_cases hf : f = 0
  · simp [hf]
  · rw [mem_I_iff_le (small_symm ha).zero hf, ← mem_zeros hf ha]
    refine ⟨fun h => Multiset.mem_of_le h ?_, small_le (zeros_symm hf)⟩
    rw [← Multiset.one_le_count_iff_mem, count_small ha]
    simp

theorem I_small_prime {a : ℂ} (ha : a ≠ 0) : (I (small a)).IsPrime := by
  rw [I_small ha]
  exact RingHom.ker_isPrime _

theorem I_zero : I 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Or.inr (by simp)

theorem I_sum {M : Multiset (Multiset ℂ)} (hM : ∀ s ∈ M, Symm s) : I M.sum = (M.map I).prod := by
  induction M using Multiset.induction_on with
  | empty => simpa using I_zero
  | cons s M ih =>
    have h1 : ∀ t ∈ M, Symm t := fun t ht => hM t (by simp [ht])
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons, ← ih h1,
      I_mul (hM s (by simp)) (Symm.sum h1)]

theorem I_antitone {D E : Multiset ℂ} (h : D ≤ E) : I E ≤ I D := by
  rintro f (hf | hf)
  · exact Or.inl hf
  · exact Or.inr fun a ha => (Multiset.le_iff_count.mp h a).trans (hf a ha)

theorem prime_iff (P : Ideal Trig) (hP : P ≠ ⊥) : P.IsPrime ↔ ∃ a ≠ 0, P = I (small a) := by
  constructor
  · intro h
    obtain ⟨D, hD, rfl⟩ := exists_I hP
    obtain ⟨M, hM, rfl⟩ := exists_small hD
    have hM' : ∀ s ∈ M, ∃ a ≠ 0, s = small a := fun s hs => by
      obtain ⟨a, ha, e⟩ := hM s hs
      exact ⟨a, fun h0 => hD.zero (h0 ▸ ha), e⟩
    have hle : (M.map I).prod ≤ I M.sum := (I_sum fun s hs => by
      obtain ⟨a, ha, rfl⟩ := hM' s hs
      exact small_symm ha).ge
    obtain ⟨s, hs, h1⟩ := (h.multiset_prod_map_le I).mp hle
    obtain ⟨a, ha, rfl⟩ := hM' s hs
    exact ⟨a, ha, le_antisymm (I_antitone (Multiset.single_le_sum (by simp) _ hs)) h1⟩
  · rintro ⟨a, ha, rfl⟩
    exact I_small_prime ha

/-- Every ideal `≠ 0` is a product of prime ideals `≠ 0` in exactly one way. -/
theorem factor {J : Ideal Trig} (hJ : J ≠ ⊥) :
    ∃! M : Multiset (Ideal Trig), (∀ P ∈ M, P.IsPrime ∧ P ≠ ⊥) ∧ M.prod = J := by
  obtain ⟨D, hD, rfl⟩ := exists_I hJ
  obtain ⟨M, hM, hs⟩ := exists_small hD
  have hM' : ∀ s ∈ M, ∃ a ≠ 0, s = small a := fun s hs => by
    obtain ⟨a, ha, e⟩ := hM s hs
    exact ⟨a, fun h0 => hD.zero (h0 ▸ ha), e⟩
  have symm : ∀ {N : Multiset (Multiset ℂ)}, (∀ s ∈ N, ∃ a ≠ 0, s = small a) → ∀ s ∈ N, Symm s := by
    intro N hN s hs
    obtain ⟨a, ha, rfl⟩ := hN s hs
    exact small_symm ha
  refine ⟨M.map I, ⟨?_, by rw [← I_sum (symm hM'), hs]⟩, ?_⟩
  · intro P hP
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hP
    obtain ⟨a, ha, rfl⟩ := hM' s hs
    exact ⟨I_small_prime ha, I_ne_bot (small_symm ha)⟩
  · rintro N ⟨hN, hprod⟩
    -- each member of `N` is an `I_s` with a small list `s`
    have h1 : ∀ P ∈ N, ∃ s, (∃ a ≠ 0, s = small a) ∧ I s = P := fun P hP => by
      obtain ⟨a, ha, h⟩ := (prime_iff P (hN P hP).2).mp (hN P hP).1
      exact ⟨small a, ⟨a, ha, rfl⟩, h.symm⟩
    choose! s hs1 hs2 using h1
    have h2 : (N.map s).map I = N := by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl hs2).trans (Multiset.map_id _)
    have h3 : ∀ t ∈ N.map s, ∃ a ≠ 0, t = small a := by
      intro t ht
      obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp ht
      exact hs1 P hP
    have h4 : (N.map s).sum = D := by
      refine I_injective (Symm.sum (symm h3)) hD ?_
      rw [I_sum (symm h3), h2, hprod]
    rw [← h2, small_unique h3 hM' (h4.trans hs.symm)]

/-! ## Step 6: single generators -/

theorem principal_iff {D : Multiset ℂ} (hD : Symm D) :
    (∃ f, I D = Ideal.span {f}) ↔ Even (circ D).card := by
  rw [← hD.even_iff]
  constructor
  · rintro ⟨f, h⟩
    have hf : f ≠ 0 := by
      rintro rfl
      exact I_ne_bot hD (by simp [h])
    rw [span_eq_I hf] at h
    rw [I_injective hD (zeros_symm hf) h]
    exact even_zeros hf
  · intro h
    obtain ⟨f, hf, rfl⟩ := exists_of_symm hD h
    exact ⟨f, (span_eq_I hf).symm⟩

/-- **`ring.circle.ideals`**, with the proof `ring.circle.ideals.proof`. (a) The `I_D` for symmetric
lists `D` are exactly the ideals `≠ 0`, each for one list. (b) Products, sums (`D ∩ E` takes the
smaller number of repetitions) and ideals `(f)`. (c) The prime ideals `≠ 0` belong to one point of
the circle or one pair, and every ideal `≠ 0` is a product of them in exactly one way.
(d) `I_D` has a single generator exactly if the number of points on the circle is even. -/
theorem ideals :
    ((∀ D, Symm D → I D ≠ ⊥) ∧ ∀ J : Ideal Trig, J ≠ ⊥ → ∃! D, Symm D ∧ I D = J) ∧
    (∀ D E, Symm D → Symm E → I D * I E = I (D + E) ∧ I D ⊔ I E = I (D ∩ E)) ∧
    (∀ f : Trig, f ≠ 0 → ∃ D, Symm D ∧ IsZeros f D ∧ Ideal.span {f} = I D) ∧
    (∀ P : Ideal Trig, P ≠ ⊥ → (P.IsPrime ↔
      (∃ a, ‖a‖ = 1 ∧ P = I {a}) ∨ ∃ a, a ≠ 0 ∧ a ≠ 1 / conj a ∧ P = I {a, 1 / conj a})) ∧
    (∀ J : Ideal Trig, J ≠ ⊥ →
      ∃! M : Multiset (Ideal Trig), (∀ P ∈ M, P.IsPrime ∧ P ≠ ⊥) ∧ M.prod = J) ∧
    (∀ D, Symm D → ((∃ f, I D = Ideal.span {f}) ↔ Even (D.filter (‖·‖ = 1)).card)) ∧
    (∀ J K : Ideal Trig, (¬ ∃ f, J = Ideal.span {f}) → (¬ ∃ f, K = Ideal.span {f}) →
      ∃ f, J * K = Ideal.span {f}) := by
  refine ⟨⟨fun D => I_ne_bot, fun J hJ => ?_⟩, fun D E hD hE => ⟨I_mul hD hE, I_sup hD hE⟩,
    fun f hf => ⟨zeros f, zeros_symm hf, isZeros hf, span_eq_I hf⟩, fun P hP => ?_,
    fun J => factor, fun D => principal_iff, fun J K hJ hK => ?_⟩
  · obtain ⟨D, hD, h⟩ := exists_I hJ
    exact ⟨D, ⟨hD, h⟩, fun E ⟨hE, h'⟩ => I_injective hE hD (h'.trans h.symm)⟩
  · rw [prime_iff P hP]
    constructor
    · rintro ⟨a, ha, rfl⟩
      by_cases h : ‖a‖ = 1
      · exact Or.inl ⟨a, h, by rw [small_circle h]⟩
      · exact Or.inr ⟨a, ha, fun e => h ((refl_eq_iff ha).mp e.symm), by rw [small_pair h]; rfl⟩
    · rintro (⟨a, h, rfl⟩ | ⟨a, ha, h, rfl⟩)
      · exact ⟨a, ne_zero_of_norm h, by rw [small_circle h]⟩
      · refine ⟨a, ha, ?_⟩
        rw [small_pair fun e => h ((refl_eq_iff ha).mpr e).symm]
        rfl
  · have hJ0 : J ≠ ⊥ := by rintro rfl; exact hJ ⟨0, by simp⟩
    have hK0 : K ≠ ⊥ := by rintro rfl; exact hK ⟨0, by simp⟩
    obtain ⟨D, hD, rfl⟩ := exists_I hJ0
    obtain ⟨E, hE, rfl⟩ := exists_I hK0
    rw [principal_iff hD, Nat.not_even_iff_odd] at hJ
    rw [principal_iff hE, Nat.not_even_iff_odd] at hK
    rw [I_mul hD hE, principal_iff (hD.add hE), circ_add, Multiset.card_add]
    exact hJ.add_odd hK

end

end Arche.Lessons.Next.N1Circle.Ideals
