import Arche.Lessons.DedekindZeta.SharedCharacters

namespace Arche.Lessons.DedekindZeta.GaussSum
open Complex Finset
open Arche.Lessons.DedekindZeta.SharedCharacters
open scoped ComplexConjugate
noncomputable section
variable {m : ℕ} [NeZero m]

/-- A sum over the representatives `1, …, m` is a sum over the classes modulo `m`. -/
lemma sum_classes (f : ZMod m → ℂ) : ∑ a ∈ Icc 1 m, f a = ∑ a : ZMod m, f a := by
  let e : Fin m ≃ ZMod m :=
    ⟨fun n => n.val, fun n => ⟨n.val, n.val_lt⟩,
      fun n => Fin.ext (ZMod.val_natCast_of_lt n.isLt), ZMod.natCast_zmod_val⟩
  have h : ∑ a ∈ Icc 1 m, f a = ∑ a ∈ range m, f ((a + 1 : ℕ) : ZMod m) := by
    rw [range_eq_Ico, sum_Ico_add' (fun a : ℕ => f a) 0 m 1]
    rfl
  rw [h, ← Fin.sum_univ_eq_sum_range (fun a => f ((a + 1 : ℕ) : ZMod m))]
  rw [← (e.trans (Equiv.addRight 1)).sum_comp f]
  exact sum_congr rfl fun a _ => by simp [e]

/-- The additive character `a ↦ e^{2πia/m}` of the classes modulo `m`. -/
local notation "𝐞" => ZMod.stdAddChar (N := m)

variable (χ : DirichletCharacter ℂ m)

/-- The sum on the left of (a), as a function of the class of `n`. -/
def T (n : ZMod m) : ℂ := ∑ a : ZMod m, χ a * 𝐞 (n * a)

omit [NeZero m] in
lemma conj_mul_self {n : ZMod m} (hn : IsUnit n) : conj (χ n) * χ n = 1 := by
  rw [mul_comm, mul_conj, normSq_eq_norm_sq]
  have := χ.unit_norm_eq_one hn.unit
  rw [IsUnit.unit_spec] at this
  rw [this]; norm_num

/-- Step 1. For `n` coprime to `m` substitute `b = na`. -/
lemma T_unit {n : ZMod m} (hn : IsUnit n) : T χ n = conj (χ n) * T χ 1 := by
  rw [T, T, mul_sum, ← Equiv.sum_comp (Units.mulLeft hn.unit) (fun b => conj (χ n) * (χ b * 𝐞 (1 * b)))]
  refine sum_congr rfl fun a _ => ?_
  rw [Units.mulLeft_apply, IsUnit.unit_spec, map_mul χ, one_mul]
  linear_combination (-χ a * 𝐞 (n * a)) * conj_mul_self χ hn

/-- Step 2. For `n` not coprime to `m` the sum is `0`, because `χ` is primitive. -/
lemma T_nonunit (hχ : Primitive χ) (n : ℤ) (hn : ¬ IsCoprime n m) : T χ n = 0 := by
  -- the greatest common divisor `k > 1` and `c = m / k < m`
  have hm := NeZero.pos m
  set k := Int.gcd n m with hk
  have km : k ∣ m := by exact_mod_cast Int.gcd_dvd_right n m
  have k0 : 0 < k := Nat.pos_of_dvd_of_pos km hm
  have k1 : 1 < k := by
    rcases Nat.lt_or_ge 1 k with h | h
    · exact h
    · exact absurd (Int.isCoprime_iff_gcd_eq_one.mpr (by omega)) hn
  obtain ⟨c, hc⟩ := km
  have lt : c < m := by
    have : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp [hc] at hm)
    nlinarith
  have : ∃ b : ℤ, IsCoprime b m ∧ b ≡ 1 [ZMOD c] ∧ χ b ≠ 1 := by
    by_contra! H
    exact hχ c lt ⟨⟨k, by rw [hc, mul_comm]⟩, H⟩
  obtain ⟨b, hb, b1, hne⟩ := this
  -- `n (b - 1)` is divisible by `kc = m`
  have key : (n : ZMod m) * b = n := by
    obtain ⟨x, hx⟩ := Int.modEq_iff_dvd.mp b1
    obtain ⟨y, hy⟩ : (k : ℤ) ∣ n := Int.gcd_dvd_left n m
    rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff]
    refine Int.modEq_iff_dvd.mpr ⟨x * y, ?_⟩
    have hc' : (m : ℤ) = k * c := by exact_mod_cast hc
    rw [hc']
    linear_combination n * hx + c * x * hy
  have u : IsUnit (b : ZMod m) := (ZMod.isUnit_intCast_iff_isCoprime b m).mpr hb.symm
  have rep : T χ n = χ b * T χ n := by
    conv_lhs => rw [T, ← Equiv.sum_comp (Units.mulLeft u.unit)]
    rw [T, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Units.mulLeft_apply, IsUnit.unit_spec, map_mul, ← mul_assoc, key, mul_assoc]
  have : (χ b - 1) * T χ n = 0 := by linear_combination -rep
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

/-- Part (a) for the classes. -/
lemma T_eq (hχ : Primitive χ) (n : ℤ) : T χ n = conj (χ n) * T χ 1 := by
  by_cases h : IsCoprime n m
  · exact T_unit χ ((ZMod.isUnit_intCast_iff_isCoprime n m).mpr h.symm)
  · rw [T_nonunit χ hχ n h, MulChar.map_nonunit χ
      (fun u => h ((ZMod.isUnit_intCast_iff_isCoprime n m).mp u).symm), map_zero, zero_mul]

lemma sum_norm : ∑ a : ZMod m, χ a * conj (χ a) = m.totient := by
  classical
  have (a : ZMod m) : χ a * conj (χ a) = if IsUnit a then 1 else 0 := by
    split_ifs with h
    · rw [mul_comm, conj_mul_self χ h]
    · rw [MulChar.map_nonunit χ h, zero_mul]
  rw [sum_congr rfl fun a _ => this a, sum_boole, ← ZMod.card_units_eq_totient,
    ← Fintype.card_subtype, Fintype.card_congr (Equiv.ofBijective
      (fun u : (ZMod m)ˣ => (⟨u, u.isUnit⟩ : {a : ZMod m // IsUnit a}))
      ⟨fun u v h => Units.ext (congrArg Subtype.val h), fun a => ⟨a.2.unit, by simp⟩⟩)]

/-- Step 3. Compute the sum of the `|T(n)|²` twice. -/
lemma normSq_T (hχ : Primitive χ) : T χ 1 * conj (T χ 1) = m := by
  have one : ∑ n : ZMod m, T χ n * conj (T χ n) = m.totient * (T χ 1 * conj (T χ 1)) := by
    rw [← sum_norm χ, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    have := T_eq χ hχ (n.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at this
    rw [this, map_mul, conj_conj]
    ring
  have two : ∑ n : ZMod m, T χ n * conj (T χ n) = m * m.totient := by
    calc ∑ n : ZMod m, T χ n * conj (T χ n)
        = ∑ n : ZMod m, ∑ a : ZMod m, ∑ b : ZMod m,
            χ a * conj (χ b) * 𝐞 (n * (a - b)) := by
          refine sum_congr rfl fun n _ => ?_
          rw [T, map_sum, sum_mul_sum]
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          rw [map_mul conj, ← AddChar.map_neg_eq_conj, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
          ring
      _ = ∑ a : ZMod m, ∑ b : ZMod m, χ a * conj (χ b) * ∑ n : ZMod m, 𝐞 (n * (a - b)) := by
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun b _ => (mul_sum _ _ _).symm
      _ = ∑ a : ZMod m, ∑ b : ZMod m, if a = b then χ a * conj (χ b) * m else 0 := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m)]
          simp [sub_eq_zero]
      _ = m * m.totient := by
          simp only [sum_ite_eq, mem_univ, ite_true]
          rw [← sum_mul, sum_norm χ, mul_comm]
  have pos : (m.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  exact mul_left_cancel₀ pos (by rw [← one, two, mul_comm])

/-- The Gauss sum of the atom. -/
def g : ℂ := ∑ a ∈ Icc 1 m, χ a * exp (2 * Real.pi * I * a / m)

lemma sum_eq (n : ℤ) : ∑ a ∈ Icc 1 m, χ a * exp (2 * Real.pi * I * n * a / m) = T χ n := by
  rw [T, ← sum_classes]
  refine sum_congr rfl fun a _ => ?_
  have := ZMod.stdAddChar_coe (N := m) (n * a)
  push_cast at this
  rw [this]
  ring_nf

lemma g_eq : g χ = T χ 1 := by
  have := sum_eq χ 1
  push_cast at this
  simpa [g] using this

/-- nt.dedekind-zeta.gauss-sum.proof. Parts (a) and (b). -/
theorem gaussSum (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (hχ : Primitive χ) :
    (∀ n : ℤ, ∑ a ∈ Icc 1 m, χ a * exp (2 * Real.pi * I * n * a / m) = conj (χ n) * g χ) ∧
    ‖g χ‖ = √m := by
  refine ⟨fun n => by rw [sum_eq, g_eq, T_eq χ hχ], ?_⟩
  have h := normSq_T χ hχ
  rw [mul_conj, normSq_eq_norm_sq] at h
  rw [g_eq, eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  exact_mod_cast h.symm

end
end Arche.Lessons.DedekindZeta.GaussSum
