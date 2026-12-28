import Arche.Lessons.Next.N6Glue.Rationals

/-!
Colimits of a row `ℤ → ℤ → ⋯` with the maps `x ↦ kₙ x` among abelian groups. The row, its colimits and
the argument for legs with known names are those of `Rationals.lean`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Glue.OtherFactors

open CategoryTheory Arche.Lessons.Category Universal Finset Rationals
open scoped Nat

universe v

/-- Two colimits of a row are isomorphic, by cat.limits.dual. -/
theorem sameColimit {k : ℕ → ℤ} {L L' : AddCommGrpCat.{0}} {l : ∀ n, (rowAb k).obj n ⟶ L}
    {l' : ∀ n, (rowAb k).obj n ⟶ L'} (h : Colimit (rowAb k) l) (h' : Colimit (rowAb k) l') :
    Nonempty (L ≃+ L') := by
  obtain ⟨v, -, iso, -⟩ := (LimitCones.dual (rowAb k)).2.2.1 h h'
  exact ⟨(asIso v).addCommGroupIsoToAddEquiv⟩

/-! ### Step 1: no factor is zero -/

section NonZero

variable (k : ℕ → ℤ)

/-- `Kₙ = k₁ k₂ ⋯ k_{n-1}`, so `K₁ = 1`. -/
def K (n : ℕ) : ℤ := between k 1 n

variable {k}

theorem K_later {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) : K k m = between k n m * K k n := by
  rw [K, K, mul_comm]
  exact (prod_Ico_consecutive k hn h).symm

theorem K_ne (hk : ∀ n, 1 ≤ n → k n ≠ 0) (n : ℕ) : (K k n : ℚ) ≠ 0 :=
  Int.cast_ne_zero.mpr (prod_ne_zero_iff.mpr fun i hi => hk i (mem_Ico.mp hi).1)

/-- The value `x / Kₙ` is that of the image of `x` in a later stage. -/
theorem fraction_later (hk : ∀ n, 1 ≤ n → k n ≠ 0) {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) (x : ℤ) :
    ((between k n m * x : ℤ) : ℚ) / K k m = x / K k n := by
  have hm := K_ne hk m
  rw [div_eq_div_iff hm (K_ne hk n), K_later hn h]
  push_cast
  ring

/-- The group of all fractions `x / Kₙ`. It is the union of the groups `Lₙ = (1 / Kₙ) ℤ`. -/
def fractions (hk : ∀ n, 1 ≤ n → k n ≠ 0) : AddSubgroup ℚ where
  carrier := {q | ∃ (n : ℕ) (x : ℤ), 1 ≤ n ∧ q = x / K k n}
  zero_mem' := ⟨1, 0, le_rfl, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n, x, hn, rfl⟩ ⟨m, y, hm, rfl⟩
    refine ⟨max n m, between k n (max n m) * x + between k m (max n m) * y, hn.trans (le_max_left _ _), ?_⟩
    rw [Int.cast_add, add_div, fraction_later hk hn (le_max_left _ _),
      fraction_later hk hm (le_max_right _ _)]
  neg_mem' := by
    rintro _ ⟨n, x, hn, rfl⟩
    exact ⟨n, -x, hn, by rw [Int.cast_neg, neg_div]⟩

/-- The leg `x ↦ x / Kₙ`. -/
def fractionLeg (hk : ∀ n, 1 ≤ n → k n ≠ 0) (n : Stage) : ℤ →+ fractions hk :=
  AddMonoidHom.mk' (fun x => ⟨(x : ℚ) / K k n.1, n.1, x, n.2, rfl⟩) fun x y =>
    Subtype.ext (by
      change ((x + y : ℤ) : ℚ) / _ = x / _ + y / _
      rw [Int.cast_add, add_div])

theorem fractionLeg_val (hk : ∀ n, 1 ≤ n → k n ≠ 0) (n : Stage) (x : ℤ) :
    (fractionLeg hk n x : ℚ) = x / K k n.1 := rfl

/-- The argument of cat.glue.rationals, with `Kₙ` for `n!`. -/
theorem fractionNames (hk : ∀ n, 1 ≤ n → k n ≠ 0) : Names k (fractionLeg hk) := by
  refine ⟨fun n x => Subtype.ext ?_, ?_, fun {n m} x y le e => ?_⟩
  · have := fraction_later hk n.2 (Nat.le_succ n.1) x
    rwa [between, Nat.succ_eq_add_one, Nat.Ico_succ_singleton, prod_singleton] at this
  · rintro ⟨_, n, x, hn, rfl⟩
    exact ⟨⟨n, hn⟩, x, rfl⟩
  · have e' := congrArg (Subtype.val : fractions hk → ℚ) e
    rw [fractionLeg_val, fractionLeg_val, ← fraction_later hk n.2 le,
      div_left_inj₀ (K_ne hk m.1)] at e'
    exact_mod_cast e'.symm

theorem fractionLeg_injective (hk : ∀ n, 1 ≤ n → k n ≠ 0) (n : Stage) :
    Function.Injective (fractionLeg hk n) := fun x y e => by
  have e' := congrArg (Subtype.val : fractions hk → ℚ) e
  rw [fractionLeg_val, fractionLeg_val, div_left_inj₀ (K_ne hk n.1)] at e'
  exact_mod_cast e'

end NonZero

/-- Step 1, for `kₙ = 2`. These are the fractions whose denominators are powers of `2`. -/
theorem dyadic (hk : ∀ n : ℕ, 1 ≤ n → (2 : ℤ) ≠ 0) (q : ℚ) :
    q ∈ fractions (k := fun _ => 2) hk ↔ ∃ j : ℕ, q.den = 2 ^ j := by
  have power (n : ℕ) : K (fun _ => 2) n = 2 ^ (n - 1) := by
    rw [K, between, prod_const, Nat.card_Ico]
  constructor
  · rintro ⟨n, x, -, rfl⟩
    rw [power]
    have : (((x : ℚ) / ((2 ^ (n - 1) : ℤ) : ℚ)).den : ℤ) ∣ 2 ^ (n - 1) := by
      rw [← Rat.divInt_eq_div]
      exact Rat.den_dvd x _
    have : ((x : ℚ) / ((2 ^ (n - 1) : ℤ) : ℚ)).den ∣ 2 ^ (n - 1) := by exact_mod_cast this
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp this
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨j + 1, q.num, Nat.le_add_left 1 j, ?_⟩
    rw [power, Nat.add_sub_cancel]
    conv_lhs => rw [← Rat.num_div_den q, hj]
    push_cast
    rfl

/-! ### Step 2: infinitely many factors are zero -/

theorem zeros {k : ℕ → ℤ} (hk : {n | 1 ≤ n ∧ k n = 0}.Infinite) :
    Colimit (rowAb k) (L := AddCommGrpCat.of PUnit.{1}) fun _ => AddCommGrpCat.ofHom 0 := by
  refine ⟨fun _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl), fun T a ha => ?_⟩
  have fit : Fits k fun n x => (a n).hom x := fun n x =>
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (ha (edge n))) x
  -- every cocone consists of zeros
  have zero (n : Stage) (x : ℤ) : (a n).hom x = 0 := by
    obtain ⟨m, ⟨hm, km⟩, le⟩ := hk.exists_gt n.1
    let s : Stage := ⟨m, hm⟩
    have up : (a s).hom (between k n.1 m * x) = (a n).hom x := later fit (m := s) le.le x
    have step : (a (next s)).hom (k m * (between k n.1 m * x)) = (a s).hom (between k n.1 m * x) :=
      fit s _
    rw [← up, ← step, km, zero_mul]
    exact map_zero (a (next s)).hom
  refine ⟨AddCommGrpCat.ofHom 0, fun n => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
    (zero n x).symm), fun w _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)⟩
  exact map_zero w.hom

/-! ### Step 3: when the colimit is infinite cyclic -/

section Cyclic

variable {k : ℕ → ℤ} (hk : ∀ n, 1 ≤ n → k n ≠ 0)
include hk

/-- If the factors are `1` or `-1` from `N` on, then `L = L_N`, a copy of `ℤ`. -/
theorem stops (N : Stage) (one : ∀ n, N.1 ≤ n → k n = 1 ∨ k n = -1) :
    Nonempty (fractions hk ≃+ ℤ) := by
  have names := fractionNames hk
  -- `L_m = L_N` for `m ≥ N`, since the product of the factors between is `1` or `-1`
  have down (m : Stage) (x : ℤ) (le : N.1 ≤ m.1) : ∃ y, fractionLeg hk N y = fractionLeg hk m x := by
    have unit : IsUnit (between k N.1 m.1) :=
      IsUnit.prod_iff.mpr fun i hi => Int.isUnit_iff.mpr (one i (mem_Ico.mp hi).1)
    obtain ⟨c, hc⟩ := unit.dvd (a := x)
    exact ⟨c, by rw [hc]; exact (later names.fit le c).symm⟩
  have onto : Function.Surjective (fractionLeg hk N) := fun q => by
    obtain ⟨m, x, rfl⟩ := names.onto q
    rcases le_total N.1 m.1 with le | le
    · exact down m x le
    · exact ⟨_, later names.fit le x⟩
  exact ⟨(AddEquiv.ofBijective _ ⟨fractionLeg_injective hk N, onto⟩).symm⟩

/-- If `L` is a copy of `ℤ`, then a generator lies in some `Lₙ`, and from there on `1 / k_m` is an
integer. -/
theorem generator (e : fractions hk ≃+ ℤ) : ∃ n : Stage, ∀ m, n.1 ≤ m → k m = 1 ∨ k m = -1 := by
  have names := fractionNames hk
  obtain ⟨n, x, hr⟩ := names.onto (e.symm 1)
  -- `L = Lₙ`
  have all (q : fractions hk) : ∃ y, fractionLeg hk n y = q := by
    refine ⟨e q * x, ?_⟩
    rw [← smul_eq_mul, map_zsmul, hr, ← map_zsmul, smul_eq_mul, mul_one, e.symm_apply_apply]
  refine ⟨n, fun m le => ?_⟩
  let s : Stage := ⟨m, n.2.trans le⟩
  -- `1 / K_{m+1}` lies in `Lₙ ⊆ L_m`, say as `z / K_m`
  obtain ⟨y, hy⟩ := all (fractionLeg hk (next s) 1)
  have up : fractionLeg hk s (between k n.1 m * y) = fractionLeg hk (next s) 1 :=
    (later names.fit (m := s) le y).trans hy
  -- so `1 = k_m z`
  have step : fractionLeg hk (next s) (k m * (between k n.1 m * y)) = fractionLeg hk (next s) 1 :=
    (names.fit s _).trans up
  exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ (fractionLeg_injective hk _ step))

theorem cyclic_iff : Nonempty (fractions hk ≃+ ℤ) ↔ {n | 1 ≤ n ∧ ¬(k n = 1 ∨ k n = -1)}.Finite := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨n, hn⟩ := generator hk e
    refine (Set.finite_lt_nat n.1).subset ?_
    rintro m ⟨-, hm⟩
    exact not_le.mp fun le => hm (hn m le)
  · intro fin
    obtain ⟨b, hb⟩ := fin.bddAbove
    refine stops hk ⟨b + 1, Nat.le_add_left 1 b⟩ fun n (le : b + 1 ≤ n) => ?_
    by_contra h
    have : n ≤ b := hb ⟨by omega, h⟩
    omega

end Cyclic

/-! ### Step 4: homomorphisms out of the rational numbers -/

/-- The sequences with `tₙ = (n + 1) t_{n+1}`. -/
def Sequences (T : Type v) [AddCommGroup T] : Type v :=
  {t : Stage → T // ∀ n, t n = (n.1 + 1) • t (next n)}

/-- The values of a homomorphism at `1 / n!`. -/
def values {T : Type v} [AddCommGroup T] (f : ℚ →+ T) : Sequences T :=
  ⟨fun n => f (1 / (n.1 ! : ℚ)), fun n => by
    rw [← map_nsmul]
    refine congrArg f ?_
    change 1 / (n.1 ! : ℚ) = (n.1 + 1) • (1 / ((n.1 + 1)! : ℚ))
    have : (n.1 ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.1.factorial_ne_zero
    have : (n.1 + 1 : ℚ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, nsmul_eq_mul]
    push_cast
    field_simp⟩

theorem leg_one (n : Stage) : leg n 1 = 1 / (n.1 ! : ℚ) := by rw [leg_apply, Int.cast_one]

theorem values_bijective (T : Type v) [AddCommGroup T] :
    Function.Bijective (values : (ℚ →+ T) → Sequences T) := by
  -- the family of homomorphisms `aₙ : ℤ → T` with `aₙ(1) = tₙ`
  have factor (t : Sequences T) : ∃! u : ℚ →+ T, ∀ n, u.comp (leg n) = zmultiplesHom T (t.1 n) := by
    refine names.groups fun n x => ?_
    change (((n.1 : ℤ) + 1) * x) • t.1 (next n) = x • t.1 n
    rw [t.2 n, mul_comm, mul_zsmul, ← natCast_zsmul (t.1 (next n)) (n.1 + 1), Nat.cast_add, Nat.cast_one]
  have known (f : ℚ →+ T) (n : Stage) : f.comp (leg n) = zmultiplesHom T ((values f).1 n) := by
    refine AddMonoidHom.ext_int ?_
    change f (leg n 1) = (1 : ℤ) • f (1 / (n.1 ! : ℚ))
    rw [leg_one, one_zsmul]
  constructor
  · intro f f' e
    exact (factor (values f)).unique (known f) fun n => (known f' n).trans (by rw [e])
  · intro t
    obtain ⟨u, hu, -⟩ := factor t
    refine ⟨u, Subtype.ext (funext fun n => ?_)⟩
    have : u (leg n 1) = (1 : ℤ) • t.1 n := DFunLike.congr_fun (hu n) 1
    rwa [leg_one, one_zsmul] at this

/-- For `T = ℤ` every `tₙ` is divisible by `(n+1)(n+2)⋯m` for each `m > n`, so it is `0`. -/
theorem sequence_zero (t : Sequences ℤ) (n : Stage) : t.1 n = 0 := by
  have product (m : ℕ) (le : n.1 ≤ m) :
      t.1 n = between factor n.1 m * t.1 ⟨m, n.2.trans le⟩ := by
    induction m, le using Nat.le_induction with
    | base =>
      rw [between, Ico_self, prod_empty, one_mul]
      rfl
    | succ m le ih =>
      have step : t.1 ⟨m, n.2.trans le⟩ = (m + 1) • t.1 ⟨m + 1, _⟩ := t.2 ⟨m, n.2.trans le⟩
      rw [ih, step, between_succ factor le, factor, nsmul_eq_mul, mul_assoc]
      push_cast
      rfl
  -- the last factor `m + 1` is larger than `|tₙ|` for a large `m`
  let m := n.1 + (t.1 n).natAbs
  have divides : ((m : ℤ) + 1) ∣ t.1 n := by
    have e := product (m + 1) (by omega)
    rw [between_succ factor (Nat.le_add_right _ _), factor] at e
    exact ⟨between factor n.1 m * t.1 ⟨m + 1, n.2.trans (by omega)⟩, by rw [e]; ring⟩
  refine Int.eq_zero_of_abs_lt_dvd divides ?_
  rw [Int.abs_eq_natAbs]
  omega

/-- There is only the zero homomorphism from `ℚ` to `ℤ`. -/
theorem to_integers (f : ℚ →+ ℤ) : f = 0 :=
  (values_bijective ℤ).1 (Subtype.ext (funext fun n =>
    (sequence_zero (values f) n).trans (sequence_zero (values 0) n).symm))

/-- x.cat.glue.other-factors.solution, step 1 and parts (a) to (d). -/
theorem otherFactors :
    -- Step 1
    (∀ (k : ℕ → ℤ) (hk : ∀ n, 1 ≤ n → k n ≠ 0),
      (∀ q, q ∈ fractions hk ↔ ∃ (n : ℕ) (x : ℤ), 1 ≤ n ∧ q = x / (∏ i ∈ Ico 1 n, k i : ℤ)) ∧
      (∀ n x, (fractionLeg hk n x : ℚ) = x / (∏ i ∈ Ico 1 n.1, k i : ℤ)) ∧
      Colimit (rowAb k) (L := AddCommGrpCat.of (fractions hk))
        fun n => AddCommGrpCat.ofHom (fractionLeg hk n)) ∧
    -- (a)
    (∃ D : AddSubgroup ℚ, (∀ q, q ∈ D ↔ ∃ j : ℕ, q.den = 2 ^ j) ∧
      ∀ {L : AddCommGrpCat.{0}} (l : ∀ n, (rowAb fun _ => 2).obj n ⟶ L),
        Colimit (rowAb fun _ => 2) l → Nonempty (L ≃+ D)) ∧
    -- (b)
    (∀ k : ℕ → ℤ, {n | 1 ≤ n ∧ k n = 0}.Infinite →
      ∀ {L : AddCommGrpCat.{0}} (l : ∀ n, (rowAb k).obj n ⟶ L), Colimit (rowAb k) l → Subsingleton L) ∧
    -- (c)
    (∀ k : ℕ → ℤ, (∀ n, 1 ≤ n → k n ≠ 0) →
      ∀ {L : AddCommGrpCat.{0}} (l : ∀ n, (rowAb k).obj n ⟶ L), Colimit (rowAb k) l →
        (Nonempty (L ≃+ ℤ) ↔ {n | 1 ≤ n ∧ ¬(k n = 1 ∨ k n = -1)}.Finite)) ∧
    -- (d)
    (∀ (T : Type v) [AddCommGroup T], Function.Bijective (values : (ℚ →+ T) → Sequences T)) ∧
    ∀ f : ℚ →+ ℤ, f = 0 := by
  have two : ∀ n : ℕ, 1 ≤ n → (2 : ℤ) ≠ 0 := fun _ _ => two_ne_zero
  refine ⟨fun k hk => ⟨fun _ => Iff.rfl, fun _ _ => rfl, (fractionNames hk).colimitAb⟩,
    ⟨fractions (k := fun _ => 2) two, dyadic two, fun l h =>
      sameColimit h (fractionNames (k := fun _ => 2) two).colimitAb⟩,
    fun k hk {L} l h => ?_, fun k hk {L} l h => ?_, fun T _ => values_bijective T, to_integers⟩
  · obtain ⟨e⟩ := sameColimit h (zeros hk)
    have : Subsingleton (AddCommGrpCat.of PUnit.{1}) := (inferInstance : Subsingleton PUnit)
    exact e.toEquiv.subsingleton
  · obtain ⟨e⟩ := sameColimit h (fractionNames hk).colimitAb
    exact Iff.trans ⟨fun ⟨a⟩ => ⟨e.symm.trans a⟩, fun ⟨a⟩ => ⟨e.trans a⟩⟩ (cyclic_iff hk)

end Arche.Lessons.Next.N6Glue.OtherFactors
