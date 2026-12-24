import Arche.Lessons.First.L1Spaces.Laws
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Fib.Basic

/-!
# Vector spaces: witnesses, an example and two problems

Certificates for the two refuted claims, the example of the recurrence and the solutions of the
problems on the unit law and on the positive numbers, in the cluster `lin-spaces`.
-/

namespace Arche.Lessons.First.L1Spaces.Examples

open Arche.Lessons.First.L1Spaces.Laws

universe u v

/-! ## `lin.spaces.false-every-group` -/

section EveryGroup

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- Doubling is scaling by `2 = 1 + 1`. -/
theorem double (v : V) : v + v = (2 : K) • v := by
  rw [← one_add_one_eq_two, add_smul, one_smul]

/-- If `2 ≠ 0` in `K`, doubling can be undone. -/
theorem undouble (h : (2 : K) ≠ 0) (v : V) : (2 : K) • ((2 : K)⁻¹ • v) = v := by
  rw [← mul_smul, mul_inv_cancel₀ h, one_smul]

/-- If `2 = 0` in `K`, doubling gives zero always. -/
theorem double_zero (h : (2 : K) = 0) (v : V) : v + v = 0 := by
  rw [double (K := K), h, zero_scalar]

/-- The classes modulo `4` are not a vector space over any field. -/
theorem zmod_four (K : Type u) [Field K] : IsEmpty (Module K (ZMod 4)) := by
  refine ⟨fun M => ?_⟩
  have h4 : (2 : K) • ((2 : K) • (1 : ZMod 4)) = 0 := by
    rw [← double, ← double]; decide
  have h2 : (1 : ZMod 4) + 1 = 0 := by
    rcases ((zero_laws (2 : K) 0 ((2 : K) • (1 : ZMod 4)) 0).2.2.1 h4) with h | h
    · exact double_zero h 1
    · rw [double (K := K), h]
  exact absurd h2 (by decide)

/-- The integers are not a vector space over any field. -/
theorem integers (K : Type u) [Field K] : IsEmpty (Module K ℤ) := by
  refine ⟨fun M => ?_⟩
  by_cases h : (2 : K) = 0
  · have h1 : (1 : ℤ) + 1 = 0 := double_zero h 1
    omega
  · have h1 : (2 : K)⁻¹ • (1 : ℤ) + (2 : K)⁻¹ • (1 : ℤ) = 1 := by
      rw [double (K := K), undouble h]
    omega

/-- Certifies `lin.spaces.false-every-group.witness`. For no field is there a scaling that makes
`ℤ/4`, or `ℤ`, with its own addition a vector space; so the claim is false. The pairs of classes
modulo `2` are a vector space over the field with two elements, and they are not `ℤ/4` in another
notation. -/
theorem false_every_group :
    (∀ (K : Type u) [Field K], IsEmpty (Module K (ZMod 4))) ∧
    (∀ (K : Type u) [Field K], IsEmpty (Module K ℤ)) ∧
    (¬ ∀ (A : Type) [AddCommGroup A], ∃ (K : Type u) (_ : Field K), Nonempty (Module K A)) ∧
    (∃ M : Module (ZMod 2) (ZMod 2 × ZMod 2), ∀ r v, M.smul r v = (r * v.1, r * v.2)) ∧
    IsEmpty (ZMod 2 × ZMod 2 ≃+ ZMod 4) := by
  refine ⟨zmod_four, integers, fun h => ?_, ⟨inferInstance, fun _ _ => rfl⟩, ⟨fun e => ?_⟩⟩
  · obtain ⟨K, _, ⟨M⟩⟩ := h (ZMod 4)
    exact (zmod_four K).false M
  · have h1 : e.symm 1 + e.symm 1 = 0 := by generalize e.symm 1 = z; revert z; decide
    rw [← map_add] at h1
    exact absurd ((map_eq_zero_iff e.symm e.symm.injective).mp h1) (by decide)

end EveryGroup

/-! ## `lin.spaces.false-additive` -/

/-- Certifies `lin.spaces.false-additive.witness`. Complex conjugation `x + iy ↦ x - iy` respects
sums, hence whole multiples; but `T(i·1) = -i` and `i T(1) = i`, which differ. It is linear over
`ℝ`. The number `i` is not rational, so sums and quotients of ones do not reach it. -/
theorem false_additive :
    ((∀ a b : ℝ, conj (a + Complex.I * b) = a - Complex.I * b) ∧
      (∀ v w, conj (v + w) = conj v + conj w) ∧
      conj (Complex.I * 1) = -Complex.I ∧ Complex.I * conj 1 = Complex.I ∧
      -Complex.I ≠ Complex.I) ∧
    (¬ ∀ (K V Y : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
      (T : V → Y), (∀ v w, T (v + w) = T v + T w) → ∀ (r : K) v, T (r • v) = r • T v) ∧
    ((∀ (m : ℤ) (v : ℂ), conj ((m : ℂ) * v) = (m : ℂ) * conj v) ∧
      ∀ q : ℚ, (q : ℂ) ≠ Complex.I) ∧
    ∀ (r : ℝ) (v : ℂ), conj ((r : ℂ) * v) = (r : ℂ) * conj v := by
  have hform : ∀ a b : ℝ, conj (a + Complex.I * b) = a - Complex.I * b := fun a b => by
    apply Complex.ext <;> simp [conj]
  have h1 : conj (Complex.I * 1) = -Complex.I := by
    have h := hform 0 1
    simpa using h
  have h2 : Complex.I * conj 1 = Complex.I := by
    have h := hform 1 0
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, add_zero, sub_zero] at h
    rw [h, mul_one]
  have h3 : -Complex.I ≠ Complex.I := by
    intro h
    have h' := congrArg Complex.im h
    norm_num at h'
  refine ⟨⟨hform, conj_add, h1, h2, h3⟩, fun h => ?_,
    ⟨fun m v => whole_multiples (K := ℂ) conj_add m v, fun q h => ?_⟩, conj_real_mul⟩
  · have h' := h ℂ ℂ ℂ conj conj_add Complex.I 1
    rw [smul_eq_mul, smul_eq_mul, h1, h2] at h'
    exact h3 h'
  · have h' := congrArg Complex.im h
    simp at h'

/-! ## `lin.spaces.eg-recurrence` -/

section Recurrence

/-- The sequences with `a (n+2) = a (n+1) + a n` for all `n`. -/
def Rec (K : Type u) [Field K] : Set (ℕ → K) := {a | ∀ n, a (n + 2) = a (n + 1) + a n}

variable {K : Type u} [Field K]

/-- The pair of consecutive terms `(a n, a (n+1))` that the rule gives from the first two. -/
def consecutive (p : K × K) : ℕ → K × K
  | 0 => p
  | n + 1 => ((consecutive p n).2, (consecutive p n).2 + (consecutive p n).1)

theorem rec_subspace : IsSubspace K (Rec K) := by
  rw [subspace_iff]
  refine ⟨⟨0, fun n => (add_zero (0 : K)).symm⟩, fun a ha b hb r n => ?_⟩
  change a (n + 2) + r * b (n + 2) = (a (n + 1) + r * b (n + 1)) + (a n + r * b n)
  rw [ha n, hb n]
  ring

/-- Two numbers know everything: the first two terms determine all others, one after another. -/
theorem rec_ext {a b : ℕ → K} (ha : a ∈ Rec K) (hb : b ∈ Rec K) (h0 : a 0 = b 0)
    (h1 : a 1 = b 1) : a = b := by
  have h : ∀ n, a n = b n ∧ a (n + 1) = b (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, by rw [ha n, hb n, ih.1, ih.2]⟩
  exact funext fun n => (h n).1

/-- The powers of `t` obey the rule exactly if `t² = t + 1`. -/
theorem pow_mem_rec (t : K) : (fun n => t ^ n) ∈ Rec K ↔ t ^ 2 = t + 1 := by
  constructor
  · intro h
    have h0 := h 0
    simpa using h0
  · intro h n
    change t ^ (n + 2) = t ^ (n + 1) + t ^ n
    calc t ^ (n + 2) = t ^ n * t ^ 2 := pow_add _ _ _
      _ = t ^ n * (t + 1) := by rw [h]
      _ = t ^ (n + 1) + t ^ n := by ring

instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

theorem fib_mem : (fun n => (Nat.fib n : ZMod 11)) ∈ Rec (ZMod 11) := by
  intro n
  change (Nat.fib (n + 2) : ZMod 11) = Nat.fib (n + 1) + Nat.fib n
  rw [Nat.fib_add_two, Nat.cast_add, add_comm]

theorem formula_mem : (fun n => 3 * ((8 : ZMod 11) ^ n - 4 ^ n)) ∈ Rec (ZMod 11) := by
  have h4 : (fun n => (4 : ZMod 11) ^ n) ∈ Rec (ZMod 11) := (pow_mem_rec 4).mpr (by decide)
  have h8 : (fun n => (8 : ZMod 11) ^ n) ∈ Rec (ZMod 11) := (pow_mem_rec 8).mpr (by decide)
  obtain ⟨h0, -, hsmul⟩ := rec_subspace (K := ZMod 11)
  have h := hsmul 3 _ (((subspace_iff _).mp rec_subspace).2 _ h8 _ h4 (-1))
  convert h using 1
  funext n
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Certifies `lin.spaces.eg-recurrence`: the solutions of the rule form a subspace of the space of
all sequences; the two sequences named there and their sum; the map `a ↦ (a₀, a₁)` is linear and
bijective; the powers of `t` obey the rule exactly if `t² = t + 1`; and the formula
`3 (8ⁿ - 4ⁿ)` for the Fibonacci numbers modulo `11`. -/
theorem recurrence (K : Type u) [Field K] :
    (IsSubspace K {a : ℕ → K | ∀ n, a (n + 2) = a (n + 1) + a n} ∧
      ∀ a ∈ Rec K, ∀ b ∈ Rec K, a 0 = 1 → a 1 = 1 → b 0 = 2 → b 1 = 1 →
        (a 2 = 2 ∧ a 3 = 3 ∧ a 4 = 5) ∧ (b 2 = 3 ∧ b 3 = 4 ∧ b 4 = 7) ∧ a + b ∈ Rec K ∧
        (a + b) 0 = 3 ∧ (a + b) 1 = 2 ∧ (a + b) 2 = 5 ∧ (a + b) 3 = 7 ∧ (a + b) 4 = 12) ∧
    (IsLinear K (fun a : ℕ → K => (a 0, a 1)) ∧
      Function.Bijective fun a : Rec K => ((a : ℕ → K) 0, (a : ℕ → K) 1)) ∧
    (∀ t : K, (fun n => t ^ n) ∈ Rec K ↔ t ^ 2 = t + 1) ∧
    ((fun n => (4 : ZMod 11) ^ n) ∈ Rec (ZMod 11) ∧ (fun n => (8 : ZMod 11) ^ n) ∈ Rec (ZMod 11) ∧
      (fun n => 3 * ((8 : ZMod 11) ^ n - 4 ^ n)) ∈ Rec (ZMod 11) ∧
      ∀ n, (Nat.fib n : ZMod 11) = 3 * (8 ^ n - 4 ^ n)) := by
  refine ⟨⟨rec_subspace, fun a ha b hb a0 a1 b0 b1 => ?_⟩, ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?_, ?_⟩,
    pow_mem_rec, (pow_mem_rec 4).mpr (by decide), (pow_mem_rec 8).mpr (by decide), formula_mem,
    congrFun (rec_ext fib_mem formula_mem (by simp) (by simp; decide))⟩
  · have a2 : a 2 = 2 := by rw [ha 0, a0, a1]; norm_num
    have a3 : a 3 = 3 := by rw [ha 1, a2, a1]; norm_num
    have a4 : a 4 = 5 := by rw [ha 2, a3, a2]; norm_num
    have b2 : b 2 = 3 := by rw [hb 0, b0, b1]; norm_num
    have b3 : b 3 = 4 := by rw [hb 1, b2, b1]; norm_num
    have b4 : b 4 = 7 := by rw [hb 2, b3, b2]; norm_num
    refine ⟨⟨a2, a3, a4⟩, ⟨b2, b3, b4⟩, rec_subspace.2.1 a ha b hb, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Pi.add_apply, a0, a1, a2, a3, a4, b0, b1, b2, b3, b4] <;> norm_num
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact Subtype.ext (rec_ext ha hb (congrArg Prod.fst h) (congrArg Prod.snd h))
  · intro p
    exact ⟨⟨fun n => (consecutive p n).1, fun _ => rfl⟩, rfl⟩

end Recurrence

/-! ## `x.lin.spaces.unit-law` -/

section UnitLaw

/-- The three laws of scaling that are kept in the problem: `1 v = v` is not among them. -/
def ThreeLaws {K : Type u} {V : Type v} [Field K] [AddCommGroup V] (s : K → V → V) : Prop :=
  (∀ a b v, s (a * b) v = s a (s b v)) ∧ (∀ a b v, s (a + b) v = s a v + s b v) ∧
    ∀ a v w, s a (v + w) = s a v + s a w

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] {s : K → V → V}

/-- Step 1: scaling everything to zero obeys the three laws, and `1 v = v` fails for `v ≠ 0`. -/
theorem zero_scaling (K : Type u) (V : Type v) [Field K] [AddCommGroup V] :
    ThreeLaws (fun (_ : K) (_ : V) => (0 : V)) ∧
      ∀ v : V, v ≠ 0 → (fun (_ : K) (_ : V) => (0 : V)) 1 v ≠ v :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ _ => (add_zero 0).symm, fun _ _ _ => (add_zero 0).symm⟩,
    fun _ hv h => hv h.symm⟩

/-- In Step 2: the third law gives `r (v - w) = r v - r w`. -/
theorem scaling_sub (hs : ThreeLaws s) (r : K) (v w : V) : s r (v - w) = s r v - s r w := by
  rw [eq_sub_iff_add_eq, ← hs.2.2, sub_add_cancel]

/-- Step 2: `1 v` lies in `V₁` and `v - 1 v` lies in `V₀`. -/
theorem two_parts (hs : ThreeLaws s) (v : V) :
    s 1 (s 1 v) = s 1 v ∧ ∀ r, s r (v - s 1 v) = 0 := by
  refine ⟨by rw [← hs.1, one_mul], fun r => ?_⟩
  rw [scaling_sub hs, ← hs.1, mul_one, sub_self]

/-- Step 3: there is only one way. -/
theorem parts_unique (hs : ThreeLaws s) {v a b : V} (hv : v = a + b) (ha : s 1 a = a)
    (hb : ∀ r, s r b = 0) : a = s 1 v ∧ b = v - s 1 v := by
  have h : s 1 v = a := by rw [hv, hs.2.2, ha, hb, add_zero]
  exact ⟨h.symm, by rw [h, hv, add_sub_cancel_left]⟩

/-- The set `V₁` as a subgroup: closed under addition and negatives. -/
def unitPart (hs : ThreeLaws s) : AddSubgroup V where
  carrier := {v | s 1 v = v}
  zero_mem' := by
    have h := scaling_sub hs 1 0 0
    rwa [sub_self, sub_self] at h
  add_mem' {v w} hv hw := by
    change s 1 (v + w) = v + w
    rw [hs.2.2, show s 1 v = v from hv, show s 1 w = w from hw]
  neg_mem' {v} hv := by
    have h0 : s 1 (0 : V) = 0 := by
      have h := scaling_sub hs 1 0 0
      rwa [sub_self, sub_self] at h
    have h := scaling_sub hs 1 0 v
    rwa [zero_sub, h0, zero_sub, show s 1 v = v from hv] at h

/-- On `V₁` all the laws of a vector space hold. -/
@[reducible] def unitPartSpace (hs : ThreeLaws s) : Module K (unitPart hs) where
  smul r v := ⟨s r v, by
    change s 1 (s r v) = s r v
    rw [← hs.1, one_mul]⟩
  one_smul v := Subtype.ext v.2
  mul_smul a b v := Subtype.ext (hs.1 a b v)
  add_smul a b v := Subtype.ext (hs.2.1 a b v)
  smul_add a v w := Subtype.ext (hs.2.2 a v w)
  smul_zero a := Subtype.ext (eq_zero_of_add_self (by
    change s a (0 : V) + s a (0 : V) = s a (0 : V)
    rw [← hs.2.2, add_zero]))
  zero_smul v := Subtype.ext (eq_zero_of_add_self (by
    change s 0 (v : V) + s 0 (v : V) = s 0 (v : V)
    rw [← hs.2.1, add_zero]))

/-- Certifies `x.lin.spaces.unit-law.solution`. (a) The zero scaling on a group that is not `{0}`.
(b) Every `v` is `a + b` with exactly one `a ∈ V₁` and one `b ∈ V₀`, namely `1 v` and `v - 1 v`.
(c) The law `1 v = v` holds for all `v` exactly if `V₀ = {0}`, and `V₁` is a vector space with the
operations of `V`. -/
theorem unit_law (K : Type u) (V : Type v) [Field K] [AddCommGroup V] :
    ((ThreeLaws fun (_ : K) (_ : V) => (0 : V)) ∧
      ((∃ v : V, v ≠ 0) → ¬ ∀ v : V, (fun (_ : K) (_ : V) => (0 : V)) 1 v = v)) ∧
    ∀ s : K → V → V, ThreeLaws s →
      (∀ v, (v = s 1 v + (v - s 1 v) ∧ s 1 (s 1 v) = s 1 v ∧ ∀ r, s r (v - s 1 v) = 0) ∧
        ∀ a b, v = a + b → s 1 a = a → (∀ r, s r b = 0) → a = s 1 v ∧ b = v - s 1 v) ∧
      ((∀ v, s 1 v = v) ↔ {b | ∀ r, s r b = 0} = {0}) ∧
      ∃ (V₁ : AddSubgroup V) (M : Module K V₁),
        (V₁ : Set V) = {v | s 1 v = v} ∧ ∀ (r : K) (v : V₁), (M.smul r v : V) = s r v := by
  refine ⟨⟨(zero_scaling K V).1, fun ⟨v, hv⟩ h => (zero_scaling K V).2 v hv (h v)⟩,
    fun s hs => ⟨fun v => ⟨⟨(add_sub_cancel _ _).symm, two_parts hs v⟩,
      fun a b => parts_unique hs⟩, ⟨fun h => ?_, fun h v => ?_⟩,
      unitPart hs, unitPartSpace hs, rfl, fun _ _ => rfl⟩⟩
  · -- `b = 0 + b` and `b = b + 0` are two decompositions
    have h0 : ∀ r, s r (0 : V) = 0 := fun r => by
      have h' := scaling_sub hs r 0 0
      rwa [sub_self, sub_self] at h'
    ext b
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · have p := parts_unique hs (zero_add b).symm (h0 1) hb
      have q := parts_unique hs (add_zero b).symm (h b) h0
      exact p.2.trans q.2.symm
    · rw [Set.mem_singleton_iff.mp hb]
      exact h0
  · have h1 : v - s 1 v ∈ ({0} : Set V) := h ▸ (two_parts hs v).2
    exact (sub_eq_zero.mp h1).symm

end UnitLaw

/-! ## `x.lin.spaces.positive-numbers` -/

section PositiveNumbers

/-- The positive real numbers. -/
def Pos : Type := {u : ℝ // 0 < u}

/-- `P` is a commutative group with the operation `u v`, the zero `1` and the negative `1 / u`. -/
@[reducible] noncomputable def posGroup : AddCommGroup Pos :=
  letI : Zero Pos := ⟨⟨1, one_pos⟩⟩
  letI : Add Pos := ⟨fun u v => ⟨u.1 * v.1, mul_pos u.2 v.2⟩⟩
  letI : Neg Pos := ⟨fun u => ⟨1 / u.1, one_div_pos.mpr u.2⟩⟩
  { add_assoc := fun u v w => Subtype.ext (mul_assoc u.1 v.1 w.1)
    zero_add := fun u => Subtype.ext (one_mul u.1)
    add_zero := fun u => Subtype.ext (mul_one u.1)
    add_comm := fun u v => Subtype.ext (mul_comm u.1 v.1)
    neg_add_cancel := fun u => Subtype.ext (one_div_mul_cancel u.2.ne')
    nsmul := nsmulRec
    zsmul := zsmulRec }

/-- The laws of scaling are the rules for powers. -/
@[reducible] noncomputable def posSpace : @Module ℝ Pos _ posGroup.toAddCommMonoid :=
  letI := posGroup
  { smul := fun r u => ⟨u.1 ^ r, Real.rpow_pos_of_pos u.2 r⟩
    one_smul := fun u => Subtype.ext (Real.rpow_one u.1)
    mul_smul := fun r s u => Subtype.ext (by
      change u.1 ^ (r * s) = (u.1 ^ s) ^ r
      rw [mul_comm, Real.rpow_mul u.2.le])
    add_smul := fun r s u => Subtype.ext (Real.rpow_add u.2 r s)
    smul_add := fun r u v => Subtype.ext (Real.mul_rpow u.2.le v.2.le)
    smul_zero := fun r => Subtype.ext (Real.one_rpow r)
    zero_smul := fun u => Subtype.ext (Real.rpow_zero u.1) }

/-- Step 3, the parity argument: `2 ^ (p / q) = 3` is impossible for integers `p` and `q ≥ 1`. -/
theorem two_pow_ne_three (p : ℤ) (q : ℕ) (hq : 1 ≤ q) : (2 : ℝ) ^ ((p : ℝ) / q) ≠ 3 := by
  intro h
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h1 : (2 : ℝ) ^ p = 3 ^ q := by
    rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hq0,
      Real.rpow_intCast]
  have hp : 1 ≤ p := by
    by_contra hp
    have h2 : (2 : ℝ) ^ p ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have h3 : (1 : ℝ) < 3 ^ q := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p)
  have h2 : 2 ^ m = 3 ^ q := by
    rw [zpow_natCast] at h1
    exact_mod_cast h1
  have heven : Even (2 ^ m) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  have hodd : Odd (3 ^ q) := Odd.pow (by decide)
  rw [h2] at heven
  exact Nat.not_even_iff_odd.mpr hodd heven

/-- Certifies `x.lin.spaces.positive-numbers.solution`. (a) The operations `u v` and `u ^ r` make
the positive numbers a vector space over `ℝ` with zero vector `1` and negatives `1 / u`.
(b) The logarithm is linear and bijective, with inverse `x ↦ eˣ`. (c) `2 ^ r = 3` for
`r = ln 3 / ln 2`, and for no rational `r`. -/
theorem positive_numbers :
    ∃ (A : AddCommGroup {u : ℝ // 0 < u}) (M : @Module ℝ {u : ℝ // 0 < u} _ A.toAddCommMonoid),
      ((∀ u v, (A.add u v).1 = u.1 * v.1) ∧ (∀ r u, (M.smul r u).1 = u.1 ^ r) ∧
        A.zero.1 = 1 ∧ ∀ u, (A.neg u).1 = 1 / u.1) ∧
      (@IsLinear ℝ {u : ℝ // 0 < u} ℝ _ A M _ _ (fun u => Real.log u.1) ∧
        (Function.Bijective fun u : {u : ℝ // 0 < u} => Real.log u.1) ∧
        ∀ x : ℝ, Real.log (Real.exp x) = x) ∧
      M.smul (Real.log 3 / Real.log 2) ⟨2, two_pos⟩ = ⟨3, three_pos⟩ ∧
      ∀ q : ℚ, M.smul (q : ℝ) ⟨2, two_pos⟩ ≠ ⟨3, three_pos⟩ := by
  refine ⟨posGroup, posSpace, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl⟩,
    ⟨⟨fun u v => Real.log_mul u.2.ne' v.2.ne', fun r u => Real.log_rpow u.2 r⟩, ⟨?_, ?_⟩,
      Real.log_exp⟩, ?_, ?_⟩
  · intro u v h
    apply Subtype.ext
    rw [← Real.exp_log u.2, ← Real.exp_log v.2]
    exact congrArg Real.exp h
  · exact fun x => ⟨⟨Real.exp x, Real.exp_pos x⟩, Real.log_exp x⟩
  · apply Subtype.ext
    change (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ h2, Real.exp_log three_pos]
  · intro q h
    have h1 : (2 : ℝ) ^ (q : ℝ) = 3 := congrArg Subtype.val h
    rw [Rat.cast_def] at h1
    exact two_pow_ne_three q.num q.den q.den_pos h1

end PositiveNumbers

end Arche.Lessons.First.L1Spaces.Examples
