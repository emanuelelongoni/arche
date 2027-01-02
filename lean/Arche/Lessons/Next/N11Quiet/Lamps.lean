import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# A circle of lamps

The group `W` of the pairs `(f, s)`, with `f : ℤ/n → ℤ/p` and `s ∈ ℤ/n`, is nilpotent exactly if `n`
is a power of `p`, and then its class is `n`. The commutator with the turn is the linear map `T - 1`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N11Quiet.Lamps

open Polynomial
open scoped commutatorElement

variable {n p : ℕ}

/-- The patterns: all functions from `ℤ/n` to `ℤ/p`. -/
abbrev B (n p : ℕ) := ZMod n → ZMod p

/-- The turn, `(Tf)(i) = f(i + 1)`. -/
def T (n p : ℕ) : Module.End (ZMod p) (B n p) where
  toFun f i := f (i + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem T_pow_apply (k : ℕ) (f : B n p) (i : ZMod n) : (T n p ^ k) f i = f (i + k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ((T n p ^ k) f) (i + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- `Tⁿ = 1`. -/
theorem T_pow_n : T n p ^ n = 1 := by
  refine LinearMap.ext fun f => funext fun i => ?_
  rw [T_pow_apply]
  simp

/-- The pairs `(f, s)`. -/
@[ext] structure W (n p : ℕ) where
  /-- the pattern -/
  f : B n p
  /-- the turn -/
  s : ZMod n

/-- `T^s` for `s` in `ℤ/n`. By `T_pow_n` the representative does not matter, see `shift_natCast`. -/
def shift (s : ZMod n) (g : B n p) : B n p := (T n p ^ s.val) g

variable [NeZero n]

theorem shift_apply (s : ZMod n) (g : B n p) (i : ZMod n) : shift s g i = g (i + s) := by
  rw [shift, T_pow_apply, ZMod.natCast_zmod_val]

theorem shift_natCast (k : ℕ) (g : B n p) : shift (k : ZMod n) g = (T n p ^ k) g := by
  funext i
  rw [shift_apply, T_pow_apply]

/-- The product `(f, s)(g, t) = (f + T^s g, s + t)`. -/
instance : Mul (W n p) := ⟨fun a b => ⟨a.f + shift a.s b.f, a.s + b.s⟩⟩
instance : One (W n p) := ⟨⟨0, 0⟩⟩
instance : Inv (W n p) := ⟨fun a => ⟨-shift (-a.s) a.f, -a.s⟩⟩

omit [NeZero n] in
theorem mul_def (a b : W n p) : a * b = ⟨a.f + shift a.s b.f, a.s + b.s⟩ := rfl
omit [NeZero n] in
theorem one_def : (1 : W n p) = ⟨0, 0⟩ := rfl
omit [NeZero n] in
theorem inv_def (a : W n p) : a⁻¹ = ⟨-shift (-a.s) a.f, -a.s⟩ := rfl

instance : Group (W n p) := Group.ofLeftAxioms
  (fun a b c => by
    ext i
    · simp only [mul_def, Pi.add_apply, shift_apply]
      rw [add_assoc, add_assoc i]
    · exact add_assoc _ _ _)
  (fun a => by
    ext i
    · simp [mul_def, one_def, shift_apply]
    · exact zero_add _)
  (fun a => by
    ext i
    · simp [mul_def, one_def, inv_def]
    · exact neg_add_cancel _)

/-- The pairs `(f, 0)` with `f` in the subgroup `M` of `B`. -/
def sub (M : Submodule (ZMod p) (B n p)) : Subgroup (W n p) where
  carrier := {w | w.f ∈ M ∧ w.s = 0}
  one_mem' := ⟨M.zero_mem, rfl⟩
  mul_mem' := by
    rintro ⟨f, s⟩ ⟨g, t⟩ ⟨hf, rfl⟩ ⟨hg, rfl⟩
    refine ⟨M.add_mem hf ?_, add_zero _⟩
    have : shift (0 : ZMod n) g = g := funext fun i => by rw [shift_apply, add_zero]
    rwa [this]
  inv_mem' := by
    rintro ⟨f, s⟩ ⟨hf, rfl⟩
    refine ⟨M.neg_mem ?_, neg_zero⟩
    have : shift (-0 : ZMod n) f = f := funext fun i => by rw [shift_apply, neg_zero, add_zero]
    rwa [this]

theorem mem_sub {M : Submodule (ZMod p) (B n p)} {w : W n p} :
    w ∈ sub M ↔ w.f ∈ M ∧ w.s = 0 := Iff.rfl

theorem sub_eq_bot {M : Submodule (ZMod p) (B n p)} : sub M = ⊥ ↔ M = ⊥ := by
  rw [eq_bot_iff, eq_bot_iff]
  constructor
  · exact fun h f hf => congrArg W.f (Subgroup.mem_bot.1 (h (show (⟨f, 0⟩ : W n p) ∈ sub M from
      ⟨hf, rfl⟩)))
  · exact fun h w hw => Subgroup.mem_bot.2 (W.ext ((Submodule.mem_bot _).1 (h hw.1)) hw.2)

/-- `t f t⁻¹ = T f` for the turn `t = (0, 1)`. -/
theorem conj_turn (f : B n p) :
    (⟨0, 1⟩ : W n p) * ⟨f, 0⟩ * (⟨0, 1⟩ : W n p)⁻¹ = ⟨T n p f, 0⟩ := by
  ext i
  · simp [mul_def, inv_def, shift_apply, T]
  · simp [mul_def, inv_def]

/-- The commutator of `m` in `B` and `w = f tˢ` is `m - T^s m`: here `B` is commutative. -/
theorem commutator_eq (m : B n p) (w : W n p) :
    ⁅(⟨m, 0⟩ : W n p), w⁆ = ⟨-((T n p ^ w.s.val - 1) m), 0⟩ := by
  ext i
  · simp only [commutatorElement_def, mul_def, inv_def, Pi.add_apply, Pi.neg_apply, shift_apply,
      LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply, T_pow_apply, ZMod.natCast_zmod_val]
    simp only [add_zero, zero_add, neg_zero, add_neg_cancel_right]
    ring_nf
  · simp [commutatorElement_def, mul_def, inv_def]

omit [NeZero n] in
/-- Step 1. If `M` is kept by `T`, it is kept by the sums of powers of `T`, so
`(T^j - 1) m` lies in `(T - 1) M`. -/
theorem pow_sub_one_mem {M : Submodule (ZMod p) (B n p)} (hM : M.map (T n p) = M) (j : ℕ)
    {m : B n p} (hm : m ∈ M) : (T n p ^ j - 1) m ∈ M.map (T n p - 1) := by
  have pow (l : ℕ) : (T n p ^ l) m ∈ M := by
    induction l with
    | zero => simpa
    | succ l ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hM.le (Submodule.mem_map_of_mem ih)
  -- `T^j - 1 = (T - 1)(T^(j-1) + ⋯ + 1)`
  rw [← mul_geom_sum, mul_apply_eq_comp]
  refine Submodule.mem_map_of_mem ?_
  rw [LinearMap.sum_apply]
  exact M.sum_mem fun l _ => pow l

/-- Step 1. If `TM = M`, then `[M, W] = (T - 1)M`. -/
theorem commutator_sub {M : Submodule (ZMod p) (B n p)} (hM : M.map (T n p) = M) :
    ⁅sub M, (⊤ : Subgroup (W n p))⁆ = sub (M.map (T n p - 1)) := by
  apply le_antisymm
  · refine Subgroup.commutator_le.2 ?_
    rintro ⟨m, _⟩ ⟨hm, rfl⟩ w -
    rw [commutator_eq]
    exact ⟨Submodule.neg_mem _ (pow_sub_one_mem hM _ hm), rfl⟩
  · rintro ⟨_, _⟩ ⟨⟨m, hm, rfl⟩, rfl⟩
    -- the commutator of `-m` with the turn `t`
    have key := Subgroup.commutator_mem_commutator (H₁ := sub M)
      (show (⟨-m, 0⟩ : W n p) ∈ sub M from ⟨M.neg_mem hm, rfl⟩)
      (Subgroup.mem_top (⟨0, ((1 : ℕ) : ZMod n)⟩ : W n p))
    have turn : T n p ^ (((1 : ℕ) : ZMod n)).val = T n p := by
      refine LinearMap.ext fun f => ?_
      have := shift_natCast (n := n) 1 f
      rwa [pow_one] at this
    rw [commutator_eq] at key
    simpa only [turn, map_neg, neg_neg] using key

omit [NeZero n] in
/-- Step 1. `(T - 1)M` is again kept by `T`. -/
theorem kept {M : Submodule (ZMod p) (B n p)} (hM : M.map (T n p) = M) :
    (M.map (T n p - 1)).map (T n p) = M.map (T n p - 1) := by
  have comm : T n p * (T n p - 1) = (T n p - 1) * T n p := by rw [mul_sub, sub_mul, mul_one, one_mul]
  rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, comm, Module.End.mul_eq_comp,
    Submodule.map_comp, hM]

theorem kept_top : (⊤ : Submodule (ZMod p) (B n p)).map (T n p) = ⊤ := by
  rw [Submodule.map_top, LinearMap.range_eq_top]
  intro f
  refine ⟨(T n p ^ (n - 1)) f, ?_⟩
  rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel (NeZero.pos n), T_pow_n]
  rfl

/-- Step 2. `γ₂(W) = (T - 1)B`, because all commutators lie in `(T - 1)B`. -/
theorem gamma_two :
    (⊤ : Subgroup (W n p)).lowerCentralSeries 1 = sub ((⊤ : Submodule _ _).map (T n p - 1)) := by
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
  apply le_antisymm
  · refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    -- the commutator lies in `(T - 1)B`, since `T^j` is `1` modulo `(T - 1)B`
    have key : ⁅a, b⁆ = ⟨(T n p ^ a.s.val - 1) b.f - (T n p ^ b.s.val - 1) a.f, 0⟩ := by
      rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
      ext i
      · simp only [mul_def, Pi.add_apply, shift_apply, LinearMap.sub_apply, one_apply_eq_self,
          Pi.sub_apply, T_pow_apply, ZMod.natCast_zmod_val]
        ring_nf
      · simp only [mul_def]
        ring
    rw [key]
    exact ⟨Submodule.sub_mem _ (pow_sub_one_mem kept_top _ trivial)
      (pow_sub_one_mem kept_top _ trivial), rfl⟩
  · rw [← commutator_sub kept_top]
    exact Subgroup.commutator_mono le_top le_rfl

/-- Step 2. `γ_{i+1}(W) = (T - 1)^i B` for `i ≥ 1`. Mathlib counts from `0`. -/
theorem gamma (i : ℕ) : (⊤ : Subgroup (W n p)).lowerCentralSeries (i + 1) =
    sub ((⊤ : Submodule _ _).map ((T n p - 1) ^ (i + 1))) := by
  have key : ∀ i : ℕ, (⊤ : Subgroup (W n p)).lowerCentralSeries (i + 1) =
      sub ((⊤ : Submodule _ _).map ((T n p - 1) ^ (i + 1))) ∧
      ((⊤ : Submodule _ _).map ((T n p - 1) ^ (i + 1))).map (T n p) =
        (⊤ : Submodule _ _).map ((T n p - 1) ^ (i + 1)) := by
    intro i
    induction i with
    | zero =>
      rw [zero_add, pow_one]
      exact ⟨gamma_two, kept kept_top⟩
    | succ i ih =>
      rw [Subgroup.lowerCentralSeries_succ, ih.1, commutator_sub ih.2, pow_succ' _ (i + 1),
        Module.End.mul_eq_comp, Submodule.map_comp]
      exact ⟨rfl, kept ih.2⟩
  exact (key i).1

/-- Step 2. `γ_{i+1}(W) = 1` exactly if `(T - 1)^i = 0`, for `i ≥ 1`. -/
theorem gamma_eq_bot {i : ℕ} (hi : 1 ≤ i) :
    (⊤ : Subgroup (W n p)).lowerCentralSeries i = ⊥ ↔ (T n p - 1) ^ i = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [gamma, sub_eq_bot, Submodule.map_top, LinearMap.range_eq_bot]

/-- One lamp is lit, at the place `a`. -/
def lamp (n p : ℕ) (a : ZMod n) : B n p := Pi.single a 1

omit [NeZero n] in
/-- Step 3. A polynomial of degree below `n` in `T`, applied to `δ`, shows its coefficients. -/
theorem coeff_of_lamp {r : (ZMod p)[X]} (hr : r.natDegree < n) {k : ℕ} (hk : k < n) :
    (aeval (T n p) r) (lamp n p 0) (-(k : ZMod n)) = r.coeff k := by
  rw [aeval_eq_sum_range' hr, LinearMap.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk)]
  · simp [T_pow_apply, lamp]
  · intro j hj hjk
    have : -(k : ZMod n) + j ≠ 0 := fun h => hjk <| by
      have e : (j : ZMod n) = k := (neg_add_eq_zero.1 h).symm
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
      rwa [Nat.mod_eq_of_lt (Finset.mem_range.1 hj), Nat.mod_eq_of_lt hk] at this
    simp [T_pow_apply, lamp, Pi.single_eq_of_ne this]

variable [Fact p.Prime]

/-- Step 3. If `h(T)δ = 0`, then `Xⁿ - 1` divides `h`. -/
theorem dvd_of_lamp {h : (ZMod p)[X]} (hh : (aeval (T n p) h) (lamp n p 0) = 0) :
    (X ^ n - 1 : (ZMod p)[X]) ∣ h := by
  have mon : (X ^ n - 1 : (ZMod p)[X]).Monic := monic_X_pow_sub_C 1 (NeZero.ne n)
  have deg : (h %ₘ (X ^ n - 1)).natDegree < n := by
    have := natDegree_modByMonic_lt h mon (fun e => by
      have := congrArg natDegree e
      rw [natDegree_one, ← C_1, natDegree_X_pow_sub_C] at this
      exact NeZero.ne n this)
    rwa [← C_1, natDegree_X_pow_sub_C] at this
  have rem : (aeval (T n p) (h %ₘ (X ^ n - 1))) (lamp n p 0) = 0 := by
    have e := congrArg (fun q => (aeval (T n p) q) (lamp n p 0)) (modByMonic_add_div h (X ^ n - 1))
    simpa [T_pow_n, hh] using e
  rw [← modByMonic_eq_zero_iff_dvd mon]
  ext k
  rw [coeff_zero]
  by_cases hk : k < n
  · rw [← coeff_of_lamp deg hk, rem]
    rfl
  · exact coeff_eq_zero_of_natDegree_lt (deg.trans_le (not_lt.1 hk))

/-- Step 3. `h(T) = 0` exactly if `Xⁿ - 1` divides `h`. -/
theorem aeval_eq_zero (h : (ZMod p)[X]) :
    aeval (T n p) h = 0 ↔ (X ^ n - 1 : (ZMod p)[X]) ∣ h := by
  constructor
  · exact fun hh => dvd_of_lamp (by rw [hh]; rfl)
  · rintro ⟨q, rfl⟩
    simp [T_pow_n]

omit [NeZero n] in
theorem aeval_tick (i : ℕ) : aeval (T n p) ((X - 1 : (ZMod p)[X]) ^ i) = (T n p - 1) ^ i := by
  simp

/-- Step 3. `(T - 1)^i = 0` exactly if `Xⁿ - 1` divides `(X - 1)^i`. -/
theorem tick_eq_zero (i : ℕ) :
    (T n p - 1) ^ i = 0 ↔ (X ^ n - 1 : (ZMod p)[X]) ∣ (X - 1) ^ i := by
  rw [← aeval_tick, aeval_eq_zero]

omit [NeZero n] in
/-- Step 3. For `n = p^k` the polynomial `Xⁿ - 1 = (X - 1)ⁿ` divides `(X - 1)^i` for `i ≥ n` only. -/
theorem dvd_of_power {k : ℕ} (hn : n = p ^ k) (i : ℕ) :
    (X ^ n - 1 : (ZMod p)[X]) ∣ (X - 1) ^ i ↔ n ≤ i := by
  have e : (X ^ n - 1 : (ZMod p)[X]) = (X - 1) ^ n := by
    rw [hn, sub_pow_expChar_pow, one_pow]
  have mon : (X - 1 : (ZMod p)[X]) = X - C 1 := by rw [C_1]
  rw [e, mon]
  exact pow_dvd_pow_iff (X_sub_C_ne_zero 1) (not_isUnit_X_sub_C 1)

/-- Step 3. If `n` is no power of `p`, then `Xⁿ - 1` divides no power of `X - 1`. -/
theorem not_dvd (hn : ¬∃ k, n = p ^ k) (i : ℕ) : ¬(X ^ n - 1 : (ZMod p)[X]) ∣ (X - 1) ^ i := by
  intro h
  obtain ⟨k, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne n) p (Fact.out : p.Prime).ne_one
  have m0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have m1 : m ≠ 1 := fun h => hn ⟨k, by rw [e, h, mul_one]⟩
  -- `Xⁿ - 1 = (X^m - 1)^(p^k)` and `X^m - 1 = (X^(m-1) + ⋯ + 1)(X - 1)`
  have split : (X ^ n - 1 : (ZMod p)[X]) = (X ^ m - 1) ^ p ^ k := by
    rw [sub_pow_expChar_pow, one_pow, ← pow_mul, mul_comm m, ← e]
  set S : (ZMod p)[X] := ∑ j ∈ Finset.range m, X ^ j with hS
  have fac : S * (X - 1) = X ^ m - 1 := geom_sum_mul X m
  have value : S.eval 1 ≠ 0 := by
    rw [hS, eval_finsetSum]
    simpa [ZMod.natCast_eq_zero_iff] using hm
  have unit : ¬IsUnit S := fun hu => by
    have d := congrArg natDegree fac
    have mon : (X - 1 : (ZMod p)[X]) = X - C 1 := by rw [C_1]
    rw [natDegree_mul hu.ne_zero (mon ▸ X_sub_C_ne_zero 1), natDegree_eq_zero_of_isUnit hu, mon,
      natDegree_X_sub_C, ← C_1, natDegree_X_pow_sub_C] at d
    omega
  -- an irreducible factor `q` of the second factor
  obtain ⟨q, hq, hqS⟩ := WfDvdMonoid.exists_irreducible_factor unit
    (fun h => value (by rw [h, eval_zero]))
  have hqn : q ∣ X ^ n - 1 := by
    rw [split]
    exact ((hqS.trans (Dvd.intro _ fac)).trans (dvd_pow_self _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)))
  have hq1 : q ∣ X - C 1 := by
    rw [C_1]
    exact hq.prime.dvd_of_dvd_pow (hqn.trans h)
  have : X - C 1 ∣ S := ((hq.dvd_symm (irreducible_X_sub_C 1) hq1)).trans hqS
  exact value (dvd_iff_isRoot.1 this)

/-- `(T - 1)^i = 0` for some `i ≥ 1` exactly if `n` is a power of `p`. -/
theorem exists_tick : (∃ i, 1 ≤ i ∧ (T n p - 1) ^ i = 0) ↔ ∃ k, n = p ^ k := by
  constructor
  · rintro ⟨i, -, hi⟩
    by_contra hn
    exact not_dvd hn i ((tick_eq_zero i).1 hi)
  · rintro ⟨k, hk⟩
    exact ⟨n, NeZero.pos n, (tick_eq_zero n).2 ((dvd_of_power hk n).2 le_rfl)⟩

/-- Part (a). -/
theorem nilpotent_iff : Group.IsNilpotent (W n p) ↔ ∃ k, n = p ^ k := by
  rw [← exists_tick, Subgroup.nilpotent_iff_lowerCentralSeries]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i + 1, by omega, (gamma_eq_bot (by omega)).1 ?_⟩
    exact eq_bot_iff.2 ((Subgroup.lowerCentralSeries_antitone _ i.le_succ).trans hi.le)
  · rintro ⟨i, h1, hi⟩
    exact ⟨i, (gamma_eq_bot h1).2 hi⟩

/-- Part (b). -/
theorem class_eq {k : ℕ} (hn : n = p ^ k) : Group.nilpotencyClass (W n p) = n := by
  have nil : Group.IsNilpotent (W n p) := nilpotent_iff.2 ⟨k, hn⟩
  have zero {i : ℕ} (hi : 1 ≤ i) :
      (⊤ : Subgroup (W n p)).lowerCentralSeries i = ⊥ ↔ n ≤ i := by
    rw [gamma_eq_bot hi, tick_eq_zero, dvd_of_power hn]
  apply le_antisymm
  · exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1
      ((zero (NeZero.pos n)).2 le_rfl)
  · by_contra! lt
    have bot := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2
      (le_refl (Group.nilpotencyClass (W n p)))
    rcases Nat.eq_zero_or_pos (Group.nilpotencyClass (W n p)) with c | c
    · -- `W` is not trivial
      rw [c, Subgroup.lowerCentralSeries_zero] at bot
      have : (⟨fun _ => 1, 0⟩ : W n p) = 1 := by
        rw [← Subgroup.mem_bot, ← bot]
        exact Subgroup.mem_top _
      exact one_ne_zero (congrFun (congrArg W.f this) 0)
    · exact absurd ((zero c).1 bot) (by omega)

/-- Step 4. One tick for the lamps: a lamp is then on exactly if it differed from the next one. -/
def tick {n : ℕ} (f : B n 2) : B n 2 := fun i => if f i = f (i + 1) then 0 else 1

omit [NeZero n] in
theorem tick_eq (f : B n 2) : tick f = (T n 2 - 1) f := by
  funext i
  change _ = f (i + 1) - f i
  rw [tick]
  generalize f i = a
  generalize f (i + 1) = b
  revert a b
  decide

omit [NeZero n] in
theorem ticks_eq (j : ℕ) (f : B n 2) : tick^[j] f = ((T n 2 - 1) ^ j) f := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, tick_eq, pow_succ', mul_apply_eq_comp]

/-- Step 4. If one lit lamp goes dark after `j` ticks, then `(T - 1)^j = 0`. -/
theorem lamp_dark {a : ZMod n} {j : ℕ} (h : ((T n p - 1) ^ j) (lamp n p a) = 0) :
    (T n p - 1) ^ j = 0 := by
  rw [tick_eq_zero]
  apply dvd_of_lamp
  -- turn the lamp at `a` to the place `0`
  have move : lamp n p 0 = (T n p ^ a.val) (lamp n p a) := by
    funext i
    rw [T_pow_apply, ZMod.natCast_zmod_val]
    simp [lamp, Pi.single_apply]
  have comm : Commute ((T n p - 1) ^ j) (T n p ^ a.val) :=
    (((Commute.refl (T n p)).sub_left (Commute.one_left _)).pow_left j).pow_right _
  rw [aeval_tick, move, ← mul_apply_eq_comp, comm.eq, mul_apply_eq_comp, h, map_zero]

/-- grp.quiet.lamps.proof. Parts (a) and (b), and the paragraph on the lamps for `p = 2`: the
commutators with the turn are `Tf - f` and `f - Tf`, both are the tick for `p = 2`; all patterns go
dark if and only if `n` is a power of `2`; then `n` ticks are enough for all patterns, and no smaller
number is enough for one lit lamp; and otherwise one lit lamp never goes dark. -/
theorem lamps (n : ℕ) [NeZero n] :
    (∀ (p : ℕ) [Fact p.Prime],
      (∀ (f g : B n p) (s t : ZMod n),
        (⟨f, s⟩ * ⟨g, t⟩ : W n p) = ⟨f + (T n p ^ s.val) g, s + t⟩) ∧
      (Group.IsNilpotent (W n p) ↔ ∃ k, n = p ^ k) ∧
      ((∃ k, n = p ^ k) → Group.nilpotencyClass (W n p) = n) ∧
      ∀ f : B n p, ⁅(⟨0, 1⟩ : W n p), (⟨f, 0⟩ : W n p)⁆ = ⟨T n p f - f, 0⟩ ∧
        ⁅(⟨f, 0⟩ : W n p), (⟨0, 1⟩ : W n p)⁆ = ⟨f - T n p f, 0⟩) ∧
    (∀ f : B n 2, tick f = T n 2 f - f ∧ tick f = f - T n 2 f) ∧
    ((∀ f : B n 2, ∃ j, tick^[j] f = 0) ↔ ∃ k, n = 2 ^ k) ∧
    ((∃ k, n = 2 ^ k) → (∀ f : B n 2, tick^[n] f = 0) ∧
      ∀ a j, j < n → tick^[j] (lamp n 2 a) ≠ 0) ∧
    ((¬∃ k, n = 2 ^ k) → ∀ a j, tick^[j] (lamp n 2 a) ≠ 0) := by
  have never (hn : ¬∃ k, n = 2 ^ k) (a : ZMod n) (j : ℕ) : tick^[j] (lamp n 2 a) ≠ 0 := by
    rw [ticks_eq]
    exact fun h => not_dvd hn j ((tick_eq_zero j).1 (lamp_dark h))
  have dark (hn : ∃ k, n = 2 ^ k) (f : B n 2) : tick^[n] f = 0 := by
    obtain ⟨k, hk⟩ := hn
    rw [ticks_eq, (tick_eq_zero n).2 ((dvd_of_power hk n).2 le_rfl)]
    rfl
  refine ⟨fun p _ => ⟨fun f g s t => rfl, nilpotent_iff, fun ⟨k, hk⟩ => class_eq hk, fun f => ?_⟩,
    fun f => ⟨tick_eq f, ?_⟩, ⟨fun h => ?_, fun hn f => ⟨n, dark hn f⟩⟩,
    fun hn => ⟨dark hn, fun a j hj h => ?_⟩, never⟩
  · have first : ⁅(⟨0, 1⟩ : W n p), (⟨f, 0⟩ : W n p)⁆ = ⟨T n p f - f, 0⟩ := by
      rw [commutatorElement_def, conj_turn]
      ext i
      · simp [mul_def, inv_def, shift_apply, sub_eq_add_neg]
      · simp [mul_def, inv_def]
    refine ⟨first, ?_⟩
    rw [← commutatorElement_inv, first]
    ext i
    · simp [inv_def, shift_apply]
    · simp [inv_def]
  · funext i
    rw [tick_eq]
    change T n 2 f i - f i = f i - T n 2 f i
    generalize f i = a
    generalize T n 2 f i = b
    revert a b
    decide
  · by_contra hn
    obtain ⟨j, hj⟩ := h (lamp n 2 0)
    exact never hn 0 j hj
  · obtain ⟨k, hk⟩ := hn
    rw [ticks_eq] at h
    exact absurd ((dvd_of_power hk j).1 ((tick_eq_zero j).1 (lamp_dark h))) (by omega)

end Arche.Lessons.Next.N11Quiet.Lamps
