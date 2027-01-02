import Arche.Lessons.Next.N9Extensions.EgTower
import Mathlib.RingTheory.Polynomial.Quotient

/-! `x.mod.glue.three-layers.solution`: towers over `ℤ`, over `K[t]/(t²)` and over `K[t]`, and
`Ext^n(ℤ/2, ℤ/2)` over `ℤ/4`. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.ThreeLayers

open Function Towers EgTower Polynomial
open Arche.Lessons.Homological SharedA BaerSum
open Arche.Lessons.ExactSequences.LongExact (homology boundaries)

universe u w

/-! ### Step 1 -/

/-- `0 → 2ℤ → ℤ → ℤ/2 → 0`. -/
@[reducible] def evens : Extension ℤ (Submodule.span ℤ {(2 : ℤ)}) (ZMod 2) where
  E := ℤ
  i := Submodule.subtype _
  p := (Int.castAddHom (ZMod 2)).toIntLinearMap
  inj := Subtype.val_injective
  exact := fun z => (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).trans
    ⟨fun h => ⟨⟨z, Ideal.mem_span_singleton.mpr h⟩, rfl⟩,
      fun ⟨y, hy⟩ => hy ▸ Ideal.mem_span_singleton.mp y.2⟩
  surj := ZMod.intCast_surjective

/-- `0 → ℤ → ℤ → ℤ/2 → 0`, where the first map is the multiplication by `2`: the group `E = ℤ` with
`X = 2ℤ`. -/
@[reducible] def integers : Extension ℤ evens.E (ZMod 2) where
  E := ℤ
  i := LinearMap.lsmul ℤ ℤ 2
  p := (Int.castAddHom (ZMod 2)).toIntLinearMap
  inj := fun _ _ h => mul_left_cancel₀ (two_ne_zero (α := ℤ)) h
  exact := fun z => (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).trans
    (exists_congr fun _ => eq_comm)
  surj := ZMod.intCast_surjective

theorem integers_tower : IsTower evens four integers :=
  isTower_of_map evens four integers (Int.castAddHom (ZMod 4)).toIntLinearMap
    (fun x => by
      have : ∀ y : ZMod 4, 2 * y = 2 * ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) y).val : ZMod 4) := by
        decide
      change ((2 * x : ℤ) : ZMod 4) = 2 * (((x : ℤ) : ZMod 2).val : ZMod 4)
      rw [Int.cast_mul, ← map_intCast (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) x, ← this]
      rfl)
    fun x => map_intCast (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) x

/-! ### Step 2 -/

section Chains

variable (K : Type u) [Field K]

/-- `K` as a module over `K[t]`, on which `t` acts as `0`. -/
@[reducible] def line : Module K[X] K := Module.compHom K (evalRingHom (0 : K))

attribute [local instance] line

theorem smul_line (f : K[X]) (c : K) : f • c = f.eval 0 * c := rfl

/-- `K[t]/(t^n)`. -/
abbrev Chain (n : ℕ) := K[X] ⧸ Ideal.span {(X : K[X]) ^ n}

variable {K}

/-- The class of a polynomial. -/
abbrev cl (n : ℕ) (f : K[X]) : Chain K n := Ideal.Quotient.mk _ f

theorem cl_zero {n : ℕ} {f : K[X]} : cl n f = 0 ↔ X ^ n ∣ f :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem X_dvd_iff' {f : K[X]} : X ∣ f ↔ f.eval 0 = 0 := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]

/-- `K[t]/(t^(n+1)) → K`, `t ↦ 0`. -/
def top (n : ℕ) : Chain K (n + 1) →ₗ[K[X]] K :=
  Submodule.liftQ _ (LinearMap.toSpanSingleton K[X] K 1) (by
    refine (Ideal.span_singleton_le_iff_mem _).mpr ?_
    change eval 0 (X ^ (n + 1)) * (1 : K) = 0
    simp)

theorem top_cl (n : ℕ) (f : K[X]) : top n (cl (n + 1) f) = f.eval 0 := mul_one _

/-- `K[t]/(t^n) → K[t]/(t^(n+1))`, the multiplication by `t`. -/
def shift (n : ℕ) : Chain K n →ₗ[K[X]] Chain K (n + 1) :=
  Submodule.liftQ _ ((LinearMap.toSpanSingleton K[X] (Chain K (n + 1)) (cl (n + 1) X))) (by
    refine (Ideal.span_singleton_le_iff_mem _).mpr ?_
    change cl (n + 1) (X ^ n * X) = 0
    rw [cl_zero, pow_succ])

theorem shift_cl (n : ℕ) (f : K[X]) : shift n (cl n f) = cl (n + 1) (f * X) := rfl

theorem shift_injective (n : ℕ) : Injective (shift (K := K) n) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hz : X ^ (n + 1) ∣ f * X := cl_zero.mp hz
  rw [pow_succ] at hz
  exact cl_zero.mpr ((mul_dvd_mul_iff_right X_ne_zero).mp hz)

theorem shift_exact (n : ℕ) : Exact (shift (K := K) n) (top n) := by
  intro z
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := X_dvd_iff'.mpr ((top_cl n f).symm.trans h)
    exact ⟨cl n g, by rw [shift_cl, mul_comm]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← hy]
    refine (top_cl n (g * X)).trans ?_
    simp

theorem top_surjective (n : ℕ) : Surjective (top (K := K) n) := fun c =>
  ⟨cl (n + 1) (C c), (top_cl n _).trans eval_C⟩

/-- `K → K[t]/(t²)`, `c ↦ c t`. -/
def bottom : K →ₗ[K[X]] Chain K 2 where
  toFun c := cl 2 (C c * X)
  map_add' a b := by rw [C_add, add_mul]; exact map_add _ _ _
  map_smul' f c := by
    refine (Ideal.Quotient.eq.trans Ideal.mem_span_singleton).mpr ?_
    obtain ⟨g, hg⟩ : X ∣ C (f.eval 0) - f := X_dvd_iff'.mpr (by simp)
    exact ⟨g * C c, by
      change C (f.eval 0 * c) * X - f * (C c * X) = _
      rw [C_mul]
      linear_combination (C c * X) * hg⟩

theorem bottom_apply (c : K) : bottom c = cl 2 (C c * X) := rfl

/-- `0 → K → K[t]/(t²) → K → 0` over `K[t]`. -/
@[reducible] def two : Extension K[X] K K where
  E := Chain K 2
  i := bottom
  p := top 1
  inj := by
    refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
    have hc : X ^ 2 ∣ C c * X := cl_zero.mp hc
    rw [pow_two] at hc
    have := X_dvd_iff'.mp ((mul_dvd_mul_iff_right X_ne_zero).mp hc)
    rwa [eval_C] at this
  exact := by
    intro z
    refine (shift_exact 1 z).trans ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨f.eval 0, ?_⟩
      rw [shift_cl, bottom_apply]
      refine (Ideal.Quotient.eq.trans Ideal.mem_span_singleton).mpr ?_
      obtain ⟨g, hg⟩ : X ∣ C (f.eval 0) - f := X_dvd_iff'.mpr (by simp)
      exact ⟨g, by linear_combination X * hg⟩
    · rintro ⟨c, rfl⟩
      exact ⟨cl 1 (C c), rfl⟩
  surj := top_surjective 1

/-- `0 → K[t]/(t²) → K[t]/(t³) → K → 0` over `K[t]`. -/
@[reducible] def three : Extension K[X] (two (K := K)).E K where
  E := Chain K 3
  i := shift 2
  p := top 2
  inj := shift_injective 2
  exact := shift_exact 2
  surj := top_surjective 2

/-- The projection `K[t]/(t³) → K[t]/(t²)`. -/
def drop : Chain K 3 →ₗ[K[X]] Chain K 2 :=
  Submodule.liftQ _ (Submodule.mkQ (Ideal.span {(X : K[X]) ^ 2})) (by
    refine (Ideal.span_singleton_le_iff_mem _).mpr ?_
    exact cl_zero.mpr (pow_dvd_pow X (by decide : 2 ≤ 3)))

theorem drop_cl (f : K[X]) : drop (cl 3 f) = cl 2 f := rfl

theorem drop_shift (x : Chain K 2) : drop (shift 2 x) = bottom (top 1 x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [shift_cl, drop_cl, top_cl, bottom_apply]
  refine (Ideal.Quotient.eq.trans Ideal.mem_span_singleton).mpr ?_
  obtain ⟨g, hg⟩ : X ∣ C (f.eval 0) - f := X_dvd_iff'.mpr (by simp)
  exact ⟨-g, by linear_combination (-X) * hg⟩

theorem top_drop (x : Chain K 3) : top 1 (drop x) = top 2 x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [drop_cl, top_cl, top_cl]

theorem three_tower : IsTower (two (K := K)) two three :=
  isTower_of_map two two three drop drop_shift top_drop

/-- The image of `K[t]/(t²)` in `K[t]/(t³)` is `(t)`, and that of `K` is `(t²)`. -/
theorem three_layers_range (z : Chain K 3) :
    (z ∈ Set.range (shift (K := K) 2) ↔ z ∈ Ideal.span {cl 3 (X : K[X])}) ∧
    (z ∈ Set.range (shift 2 ∘ₗ bottom (K := K)) ↔ z ∈ Ideal.span {cl 3 ((X : K[X]) ^ 2)}) := by
  constructor
  · rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨cl 3 f, by rw [shift_cl, mul_comm]; exact map_mul _ _ _⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨cl 2 f, by rw [shift_cl, mul_comm]; exact map_mul _ _ _⟩
  · rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨cl 3 (C c), ?_⟩
      rw [LinearMap.comp_apply, bottom_apply, shift_cl, ← map_mul]
      exact congrArg (cl 3) (by ring)
    · rintro ⟨y, rfl⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨f.eval 0, ?_⟩
      rw [LinearMap.comp_apply, bottom_apply, shift_cl, ← map_mul]
      refine (Ideal.Quotient.eq.trans Ideal.mem_span_singleton).mpr ?_
      obtain ⟨g, hg⟩ : X ∣ C (f.eval 0) - f := X_dvd_iff'.mpr (by simp)
      exact ⟨g, by linear_combination X ^ 2 * hg⟩

/-! The same modules over the ring `K[t]/(t²)`. -/

/-- `K` as a module over `K[t]/(t²)`, on which `t` acts as `0`. -/
@[reducible] def line' : Module (Chain K 2) K :=
  Module.compHom K (Ideal.Quotient.lift (Ideal.span {(X : K[X]) ^ 2}) (evalRingHom (0 : K)) (by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
    simp))

attribute [local instance] line'

/-- Every map that is linear over `K[t]` is linear over the quotient `K[t]/(t²)`. -/
def up {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module K[X] M] [Module K[X] N]
    [Module (Chain K 2) M] [Module (Chain K 2) N]
    (hM : ∀ (f : K[X]) (x : M), cl 2 f • x = f • x) (hN : ∀ (f : K[X]) (x : N), cl 2 f • x = f • x)
    (φ : M →ₗ[K[X]] N) : M →ₗ[Chain K 2] N where
  toFun := φ
  map_add' := map_add φ
  map_smul' r x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (congrArg φ (hM f x)).trans ((map_smul φ f x).trans (hN f (φ x)).symm)

/-- `0 → K → K[t]/(t²) → K → 0` over `K[t]/(t²)`. -/
@[reducible] def two' : Extension (Chain K 2) K K where
  E := Chain K 2
  i := up (fun _ _ => rfl) (fun _ _ => rfl) bottom
  p := up (fun _ _ => rfl) (fun _ _ => rfl) (top 1)
  inj := (two (K := K)).inj
  exact := (two (K := K)).exact
  surj := (two (K := K)).surj

/-- Over `K[t]/(t²)` there is no tower: `t² e` would not be `0`. -/
theorem no_chain : ¬ ∃ T, IsTower (two' (K := K)) two' T := by
  rintro ⟨T, hT⟩
  obtain ⟨e, he⟩ := T.surj 1
  -- the elements of `K[t]/(t²)` outside of `(t)` are not killed by `t`
  have above (x : Chain K 2) (hx : top 1 x ≠ 0) : cl 2 X * x ≠ 0 := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    intro h
    have h : X ^ 2 ∣ X * f := cl_zero.mp ((map_mul _ _ _).trans h)
    rw [pow_two] at h
    exact hx ((top_cl 1 f).trans (X_dvd_iff'.mp ((mul_dvd_mul_iff_left X_ne_zero).mp h)))
  refine square_ne_zero hT (cl 2 X) (1 : K) ?_ (fun y hy => above y ?_) above he ?_
  · change eval 0 X * (1 : K) = 0
    simp
  · exact fun h0 => one_ne_zero (hy.symm.trans h0)
  · rw [smul_smul, show cl 2 X * cl 2 X = (0 : Chain K 2) from
      cl_zero.mpr (dvd_of_eq (pow_two X))]
    exact zero_smul (Chain K 2) e

end Chains

/-! ### Step 3 -/

/-- Multiplication by `2` on `ℤ/4`. -/
def times : ZMod 4 →ₗ[ZMod 4] ZMod 4 := LinearMap.lsmul (ZMod 4) (ZMod 4) 2

/-- The resolution `⋯ → ℤ/4 → ℤ/4 → ℤ/2 → 0`, in which all maps are the multiplication by `2`. -/
@[reducible] def periodic : Resolution.{0, 0, 0} (ZMod 4) (ZMod 2) where
  X _ := ZMod 4
  d _ := times
  ε := lin (red 4 (by decide : 2 ∣ 4))
  surj := red_surjective 4 (by decide)
  exact₀ := by
    change ∀ b : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b = 0 ↔ ∃ a : ZMod 4, 2 * a = b
    decide
  exact := fun _ => by
    change ∀ b : ZMod 4, 2 * b = 0 ↔ ∃ a : ZMod 4, 2 * a = b
    decide

/-- Composing with the multiplication by `2` gives `0`. -/
theorem after_times : LinearMap.lcomp (ZMod 4) (ZMod 2) times = 0 := by
  refine LinearMap.ext fun v => LinearMap.ext fun x => ?_
  change v ((2 : ZMod 4) • x) = 0
  rw [map_smul]
  exact (by decide : ∀ c : ZMod 2, (2 : ZMod 4) • c = 0) _

/-- There are two linear maps `ℤ/4 → ℤ/2`. -/
theorem card_hom : Nat.card (ZMod 4 →ₗ[ZMod 4] ZMod 2) = 2 := by
  rw [Nat.card_congr (LinearMap.ringLmapEquivSelf (ZMod 4) (ZMod 4) (ZMod 2)).toEquiv]
  simp

/-- If the two maps are `0`, the homology is the module itself. -/
theorem card_homology {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] {a : A →ₗ[R] B} {b : B →ₗ[R] C} (ha : a = 0)
    (hb : b = 0) : Nat.card (homology a b) = Nat.card B := by
  subst ha hb
  have bot : boundaries (0 : A →ₗ[R] B) (0 : B →ₗ[R] C) = ⊥ := by
    rw [boundaries, LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype]
  exact Nat.card_congr ((Submodule.quotEquivOfEqBot _ bot).trans
    (LinearEquiv.ofTop _ LinearMap.ker_zero)).toEquiv

/-- All maps in the complex are `0`. -/
theorem complex_zero (n : ℕ) : LinearMap.lcomp (ZMod 4) (ZMod 2) (periodic.low n) = 0 ∧
    LinearMap.lcomp (ZMod 4) (ZMod 2) (periodic.d n) = 0 := by
  refine ⟨?_, after_times⟩
  cases n with
  | zero => exact LinearMap.ext fun v => LinearMap.ext fun _ => map_zero v
  | succ n => exact after_times

theorem card_ext (n : ℕ) : Nat.card (Ext (ZMod 2) periodic n) = 2 :=
  (card_homology (complex_zero n).1 (complex_zero n).2).trans card_hom

/-! ### The problem -/

attribute [local instance] line line'

/-- `x.mod.glue.three-layers.solution`. Towers are those of `mod.glue.towers`.
(a) For `X = ℤ` with `A = 2ℤ` and `Y = ℤ/4` the group `ℤ` is a tower, with the multiplication by `2`
as the map `X → E`; the image of `X` is `2ℤ` and that of `A` is `4ℤ`.
(b) Let `K` be a field on which `t` acts as `0`, and let `X = Y = K[t]/(t²)`, with `K` embedded by
`c ↦ c t`. Over `K[t]/(t²)` there is no tower. Over `K[t]` the module `K[t]/(t³)` is one, with
`X = (t)` and `A = (t²)`.
(c) Over `ℤ/4` the group `Ext^n(ℤ/2, ℤ/2)` has two elements for every `n`. It is computed with the
resolution whose maps are all the multiplication by `2`; all maps of the complex are `0`. The number
is the same for every projective resolution. -/
theorem three_layers :
    -- (a)
    ((∀ x, evens.i x = (x : ℤ)) ∧ (∀ z : ℤ, evens.p z = (z : ZMod 2)) ∧
      (∀ z : ℤ, integers.i z = 2 * z) ∧ (∀ z : ℤ, integers.p z = (z : ZMod 2)) ∧
      IsTower evens four integers ∧
      (∀ z : ℤ, z ∈ Set.range integers.i ↔ 2 ∣ z) ∧
      ∀ z : ℤ, z ∈ Set.range (integers.i ∘ₗ evens.i) ↔ 4 ∣ z) ∧
    -- (b)
    (∀ (K : Type u) [Field K],
      ((∀ c : K, (X : K[X]) • c = 0) ∧ (∀ a c : K, (C a : K[X]) • c = a * c) ∧
        ∀ (f : K[X]) (c : K), cl 2 f • c = f • c) ∧
      ((∀ c : K, two'.i c = cl 2 (C c * X)) ∧
        (∀ f : K[X], two'.p (cl 2 f) = f.eval 0) ∧ ¬ ∃ T, IsTower (two' (K := K)) two' T) ∧
      ((∀ c : K, two.i c = cl 2 (C c * X)) ∧ (∀ f : K[X], two.p (cl 2 f) = f.eval 0) ∧
        (∀ f : K[X], three.i (cl 2 f) = cl 3 (f * X)) ∧
        (∀ f : K[X], three.p (cl 3 f) = f.eval 0) ∧ IsTower (two (K := K)) two three ∧
        ∀ z : Chain K 3, (z ∈ Set.range (three (K := K)).i ↔ z ∈ Ideal.span {cl 3 (X : K[X])}) ∧
          (z ∈ Set.range ((three (K := K)).i ∘ₗ two.i) ↔
            z ∈ Ideal.span {cl 3 ((X : K[X]) ^ 2)}))) ∧
    -- (c)
    ((∀ n (x : ZMod 4), periodic.d n x = (2 * x : ZMod 4)) ∧
      (∀ n, LinearMap.lcomp (ZMod 4) (ZMod 2) (periodic.d n) = 0) ∧
      (∀ n, Nat.card (Ext (ZMod 2) periodic n) = 2) ∧
      ∀ (Q : Resolution.{0, 0, 0} (ZMod 4) (ZMod 2)) (n : ℕ), Nat.card (Ext (ZMod 2) Q n) = 2) := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, integers_tower,
      fun z => exists_congr fun _ => eq_comm, fun z => ⟨?_, ?_⟩⟩,
    fun K _ => ⟨⟨fun c => ?_, fun a c => ?_, fun _ _ => rfl⟩, ⟨fun _ => rfl, top_cl 1, no_chain⟩,
      ⟨fun _ => rfl, top_cl 1, fun _ => rfl, top_cl 2, three_tower, three_layers_range⟩⟩,
    ⟨fun _ _ => rfl, fun n => (complex_zero n).2, card_ext, fun Q n => ?_⟩⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact ⟨c, by change 2 * (2 * c) = 4 * c; ring⟩
  · rintro ⟨c, rfl⟩
    exact ⟨⟨2 * c, Ideal.mem_span_singleton.mpr ⟨c, rfl⟩⟩, by change 2 * (2 * c) = 4 * c; ring⟩
  · rw [smul_line, eval_X, zero_mul]
  · rw [smul_line, eval_C]
  · rw [Nat.card_congr (Lifting.extEquiv (ZMod 2) Q periodic n).toEquiv, card_ext]

end Arche.Lessons.Next.N9Extensions.ThreeLayers
