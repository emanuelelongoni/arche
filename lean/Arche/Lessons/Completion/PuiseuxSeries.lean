import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.Tactic

/-!
# Puiseux series

The model: `HahnSeries ℚ k` holds the series with rational exponents and well-ordered support. The
field `L_m = k((t^(1/m)))` is the image of Mathlib's `LaurentSeries k` under `t ↦ t^(1/m)`, and
`L` is the union of the `L_m`.
-/

namespace Arche.Lessons.Completion.PuiseuxSeries

open HahnSeries

variable {k : Type*} [Field k]

/-- The map of exponents `i ↦ i / m`. -/
def scale (m : ℕ+) : ℤ →+ ℚ where
  toFun i := i / m
  map_zero' := by simp
  map_add' a b := by push_cast; ring

theorem scale_apply (m : ℕ+) (i : ℤ) : scale m i = (i : ℚ) / m := rfl

theorem pos_rat (m : ℕ+) : (0 : ℚ) < m := by exact_mod_cast m.pos

theorem scale_le_iff (m : ℕ+) (i j : ℤ) : scale m i ≤ scale m j ↔ i ≤ j := by
  rw [scale_apply, scale_apply, div_le_div_iff_of_pos_right (pos_rat m)]
  exact Int.cast_le

theorem scale_injective (m : ℕ+) : Function.Injective (scale m) := fun i j h =>
  le_antisymm ((scale_le_iff m i j).mp h.le) ((scale_le_iff m j i).mp h.ge)

/-- The embedding of `k((s))` with `s ↦ t^(1/m)`. -/
noncomputable def embed (k : Type*) [Field k] (m : ℕ+) : LaurentSeries k →+* HahnSeries ℚ k :=
  embDomainRingHom (scale m) (scale_injective m) (scale_le_iff m)

theorem coeff_embed (m : ℕ+) (x : LaurentSeries k) (i : ℤ) :
    (embed k m x).coeff (i / m) = x.coeff i :=
  embDomain_coeff (f := ⟨⟨scale m, scale_injective m⟩, scale_le_iff m _ _⟩) (a := i)

theorem coeff_embed_eq_zero (m : ℕ+) (x : LaurentSeries k) {q : ℚ} (hq : ∀ i : ℤ, q ≠ i / m) :
    (embed k m x).coeff q = 0 :=
  embDomain_of_notMem_range (f := ⟨⟨scale m, scale_injective m⟩, scale_le_iff m _ _⟩)
    (by rintro ⟨i, hi⟩; exact hq i hi.symm)

/-- Well-ordered sets of exponents stay well ordered when the exponents are pulled back. -/
theorem isPWO_preimage {α β : Type*} [LinearOrder α] [LinearOrder β] {s : Set α} (hs : s.IsPWO)
    {f : β → α} (hf : StrictMono f) : (f ⁻¹' s).IsPWO := by
  rw [Set.isPWO_iff_isWF] at hs ⊢
  exact (Set.WellFoundedOn.mapsTo f (Set.mapsTo_preimage f s) hs).mono' fun a _ b _ hab => hf hab

/-- The field `L_m = k((t^(1/m)))`. -/
noncomputable def level (k : Type*) [Field k] (m : ℕ+) : Subfield (HahnSeries ℚ k) :=
  (embed k m).fieldRange

/-- `L_m` consists of the series whose exponents have the denominator `m`. -/
theorem mem_level_iff (m : ℕ+) (x : HahnSeries ℚ k) :
    x ∈ level k m ↔ ∀ q, x.coeff q ≠ 0 → ∃ i : ℤ, q = i / m := by
  constructor
  · rintro ⟨y, rfl⟩ q hq
    by_contra h
    push Not at h
    exact hq (coeff_embed_eq_zero m y h)
  · intro h
    let y : LaurentSeries k := ⟨fun i => x.coeff (i / m), isPWO_preimage (f := scale m) x.isPWO_support fun i j hij =>
      lt_of_le_of_ne ((scale_le_iff m i j).mpr hij.le) fun e => hij.ne (scale_injective m e)⟩
    refine ⟨y, ?_⟩
    ext q
    by_cases hq : ∃ i : ℤ, q = i / m
    · obtain ⟨i, rfl⟩ := hq
      rw [coeff_embed]
    · rw [coeff_embed_eq_zero m y (not_exists.mp hq)]
      by_contra hne
      exact hq (h q (Ne.symm hne))

/-- If `m` divides `m'`, then `L_m ⊆ L_{m'}`. -/
theorem level_mono {m m' : ℕ+} (h : m ∣ m') : level k m ≤ level k m' := by
  intro x hx
  rw [mem_level_iff] at hx ⊢
  intro q hq
  obtain ⟨i, rfl⟩ := hx q hq
  obtain ⟨d, rfl⟩ := h
  refine ⟨i * d, ?_⟩
  have := pos_rat m
  have := pos_rat d
  push_cast
  field_simp

/-- The field `L` of the Puiseux series, the union of all `L_m`. -/
noncomputable def series (k : Type*) [Field k] : Subfield (HahnSeries ℚ k) where
  carrier := {x | ∃ m, x ∈ level k m}
  zero_mem' := ⟨1, zero_mem _⟩
  one_mem' := ⟨1, one_mem _⟩
  add_mem' := by
    rintro x y ⟨m, hx⟩ ⟨m', hy⟩
    exact ⟨m * m', add_mem (level_mono (dvd_mul_right _ _) hx) (level_mono (dvd_mul_left _ _) hy)⟩
  mul_mem' := by
    rintro x y ⟨m, hx⟩ ⟨m', hy⟩
    exact ⟨m * m', mul_mem (level_mono (dvd_mul_right _ _) hx) (level_mono (dvd_mul_left _ _) hy)⟩
  neg_mem' := by rintro x ⟨m, hx⟩; exact ⟨m, neg_mem hx⟩
  inv_mem' := by rintro x ⟨m, hx⟩; exact ⟨m, inv_mem hx⟩

theorem mem_series_iff (x : HahnSeries ℚ k) : x ∈ series k ↔ ∃ m, x ∈ level k m := Iff.rfl

/-- The inclusion `k((t^(1/m))) → L`. -/
noncomputable def incl (k : Type*) [Field k] (m : ℕ+) : LaurentSeries k →+* series k :=
  (embed k m).codRestrict (series k) fun x => ⟨m, x, rfl⟩

/-- `L` as an extension of `k((t))`. -/
noncomputable instance : Algebra (LaurentSeries k) (series k) := (incl k 1).toAlgebra

/-- The power `t ^ q` in `L`. -/
noncomputable def tpow (q : ℚ) : series k := ⟨single q 1, by
  refine ⟨⟨q.den, q.pos⟩, (mem_level_iff _ _).mpr fun r hr => ⟨q.num, ?_⟩⟩
  rw [coeff_single] at hr
  obtain rfl : r = q := by by_contra h; exact hr (ite_eq_right h)
  exact (Rat.num_div_den r).symm⟩

theorem coe_tpow (q : ℚ) : ((tpow q : series k) : HahnSeries ℚ k) = single q 1 := rfl

theorem tpow_add (p q : ℚ) : (tpow (p + q) : series k) = tpow p * tpow q :=
  Subtype.ext (by simp [coe_tpow])

theorem tpow_zero : (tpow 0 : series k) = 1 := Subtype.ext rfl

theorem tpow_pow (q : ℚ) (n : ℕ) : (tpow q : series k) ^ n = tpow (n * q) := by
  induction n with
  | zero => simp [tpow_zero]
  | succ n ih => rw [pow_succ, ih, ← tpow_add]; congr 1; push_cast; ring

/-- The coefficient of `t ^ q` in `t ^ p * c`. -/
theorem coeff_mul_tpow (c : series k) (p q : ℚ) :
    ((c * tpow p : series k) : HahnSeries ℚ k).coeff q = (c : HahnSeries ℚ k).coeff (q - p) := by
  have := coeff_mul_single_add (r := (1 : k)) (x := (c : HahnSeries ℚ k)) (a := q - p) (b := p)
  rw [sub_add_cancel, mul_one] at this
  exact this

/-- The map `k⟦s⟧ → L` with `s ↦ t^(1/m)`. -/
noncomputable def integral (k : Type*) [Field k] (m : ℕ+) : PowerSeries k →+* series k :=
  (incl k m).comp (ofPowerSeries ℤ k)

theorem coeff_integral_zero (m : ℕ+) (F : PowerSeries k) :
    ((integral k m F : series k) : HahnSeries ℚ k).coeff 0 = PowerSeries.constantCoeff F := by
  have h := coeff_embed m (ofPowerSeries ℤ k F) 0
  rw [Int.cast_zero, zero_div] at h
  refine h.trans ?_
  have := ofPowerSeries_apply_coeff (Γ := ℤ) F 0
  simpa using this

/-- An element of `L_m` without negative exponents comes from `k⟦t^(1/m)⟧`. -/
theorem exists_integral {m : ℕ+} {c : series k} (hc : (c : HahnSeries ℚ k) ∈ level k m)
    (h0 : ∀ q < 0, (c : HahnSeries ℚ k).coeff q = 0) : ∃ F, integral k m F = c := by
  obtain ⟨y, hy⟩ := hc
  refine ⟨PowerSeries.mk fun n => y.coeff n, Subtype.ext ?_⟩
  rw [← hy]
  refine congrArg (embed k m) ?_
  ext i
  rcases lt_or_ge i 0 with hi | hi
  · have h1 : y.coeff i = 0 := by
      rw [← coeff_embed m y i]
      have : ((i : ℚ) / m) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hi) (pos_rat m)
      have h2 := h0 _ this
      rwa [← hy] at h2
    rw [h1, ofPowerSeries_apply]
    refine embDomain_of_notMem_range ?_
    rintro ⟨n, hn⟩
    have : ((n : ℕ) : ℤ) = i := hn
    omega
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    exact (ofPowerSeries_apply_coeff _ n).trans (PowerSeries.coeff_mk _ _)

end Arche.Lessons.Completion.PuiseuxSeries
