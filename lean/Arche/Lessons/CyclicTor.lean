import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! M056. Derive in the FIRST variable of ⊗ over ℤ (Mathlib's Tor'). -/

noncomputable section
namespace Arche.CyclicTor

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open LinearMap (ker range)
open scoped TensorProduct ZeroObject

abbrev dial (n : ℕ) := TensorProduct.lid ℤ (ZMod n)
def times (m : ℕ) := LinearMap.mul ℤ ℤ (m : ℤ)
def pulse (m n : ℕ) := LinearMap.mul ℤ (ZMod n) (m : ZMod n)
def repeatMap (m n : ℕ) := (times m).rTensor (ZMod n)
def reduce (m : ℕ) := (Int.castAddHom (ZMod m)).toIntLinearMap

theorem calibrate (n : ℕ) (_hn : 0 < n) :
    (∀ a x, dial n (a ⊗ₜ[ℤ] x) = a • x) ∧
    (∀ x, (dial n).symm x = 1 ⊗ₜ[ℤ] x) ∧
    (∀ x, dial n (1 ⊗ₜ[ℤ] x) = x) ∧
    (∀ a x, (1 : ℤ) ⊗ₜ[ℤ] (a • (x : ZMod n)) = (a : ℤ) ⊗ₜ[ℤ] x) := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, fun x => one_smul ℤ x, ?_⟩
  intro a x
  rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]

theorem trace (m n : ℕ) (_hm : 0 < m) (hn : 0 < n) :
    (∀ x, repeatMap m n (1 ⊗ₜ[ℤ] x) = (m : ℤ) ⊗ₜ[ℤ] x) ∧
    ∀ z, dial n (repeatMap m n z) = pulse m n (dial n z) := by
  obtain ⟨read, back, _, _⟩ := calibrate n hn
  have move (x : ZMod n) : repeatMap m n (1 ⊗ₜ[ℤ] x) = (m : ℤ) ⊗ₜ[ℤ] x := by
    rw [repeatMap, LinearMap.rTensor_tmul]
    change ((m : ℤ) * 1) ⊗ₜ[ℤ] x = _
    rw [mul_one]
  refine ⟨move, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := (dial n).symm.surjective z
  rw [(dial n).apply_symm_apply, back, move]
  rw [read, zsmul_eq_mul, Int.cast_natCast]
  rfl

/-- Exactness including both endpoints of the augmented row. -/
theorem row (m : ℕ) (hm : 0 < m) :
    Function.Injective (times m) ∧ range (times m) = ker (reduce m) ∧
    Function.Surjective (reduce m) := by
  refine ⟨fun _ _ h => mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm.ne') h, ?_,
    fun x => ZMod.intCast_surjective x⟩
  ext x
  change (∃ y : ℤ, (m : ℤ) * y = x) ↔ (x : ZMod m) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact exists_congr fun _ => eq_comm

/-- The resolution lives in the category of small integer modules. -/
abbrev Mods := ModuleCat.{0} ℤ
abbrev C (m : ℕ) : Mods := ModuleCat.of ℤ (ZMod m)
abbrev F : ℕ → Mods
  | 0 | 1 => ModuleCat.of ℤ ℤ
  | _ + 2 => 0
def d (m : ℕ) : ∀ i, F (i + 1) ⟶ F i
  | 0 => ModuleCat.ofHom (times m)
  | _ + 1 => 0

def freePart (m : ℕ) : ChainComplex Mods ℕ :=
  ChainComplex.of F (d m) (by intro i; change (0 : F (i+2) ⟶ F (i+1)) ≫ d m i = 0; simp)

def augmentation (m : ℕ) : freePart m ⟶ (ChainComplex.single₀ Mods).obj (C m) :=
  ((freePart m).toSingle₀Equiv _).symm ⟨ModuleCat.ofHom (reduce m), by
    simp only [freePart, ChainComplex.of]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (((m : ℤ) * x : ℤ) : ZMod m) = 0
    simp⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem exactRow (m : ℕ) (hm : 0 < m) : QuasiIso (augmentation m) where
  quasiIsoAt i := by
    obtain ⟨inj, exact, onto⟩ := row m hm
    cases i with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      constructor
      · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        simpa [augmentation, ChainComplex.toSingle₀Equiv, freePart, ChainComplex.of, d] using! exact
      · rw [ModuleCat.epi_iff_surjective]
        simpa [augmentation, ChainComplex.toSingle₀Equiv] using! onto
    | succ i =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
          HomologicalComplex.exactAt_iff' _ (i + 2) (i + 1) i (by simp) (by simp)]
      rw [ShortComplex.exact_iff_mono _ (by simp [freePart,ChainComplex.of,ChainComplex.of.d,d])]
      cases i with
      | zero =>
        rw [ModuleCat.mono_iff_injective]
        simpa [freePart,ChainComplex.of,d] using! inj
      | succ i => exact ⟨fun _ _ _ => (isZero_zero Mods).eq_of_tgt _ _⟩

def resolution (m : ℕ) (hm : 0 < m) : ProjectiveResolution (C m) where
  complex := freePart m
  projective i := by
    match i with
    | 0 | 1 => exact IsProjective.iff_projective (R := ℤ) ℤ |>.mp inferInstance
    | _+2 => exact inferInstanceAs (Projective (0 : Mods))
  π := augmentation m
  quasiIso := exactRow m hm


abbrev T (m n : ℕ) := ((Tor' Mods 1).obj (C m)).obj (C n)
abbrev K (m n : ℕ) := ker (pulse m n)
abbrev tensored (m n : ℕ) : ChainComplex Mods ℕ :=
  (((tensoringRight Mods).obj (C n)).mapHomologicalComplex _).obj (freePart m)

theorem cycles (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (ker (repeatMap m n)).map (dial n).toLinearMap = K m n := by
  have move := (trace m n hm hn).2
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    change repeatMap m n z = 0 at hz
    change pulse m n (dial n z) = 0
    rw [← move, hz, map_zero]
  · intro hx
    refine ⟨(dial n).symm x, ?_, (dial n).apply_symm_apply x⟩
    change repeatMap m n ((dial n).symm x) = 0
    apply (dial n).injective
    rw [move, LinearEquiv.apply_symm_apply, map_zero]
    exact hx

theorem boundaries (m n : ℕ) : (tensored m n).d 2 1 = 0 := by
  change ((tensoringRight Mods).obj (C n)).map ((freePart m).d 2 1) = 0
  have h : (freePart m).d 2 1 = 0 := by simp [freePart,ChainComplex.of,ChainComplex.of.d,d]; rfl
  rw [h, Functor.map_zero]

/-- Derive by the displayed resolution. With no incoming boundaries the quotient
map on cycles is invertible. Read cycles as the actual linear kernel. -/
def toCycles (m n : ℕ) (hm : 0 < m) :
    T m n ≅ ModuleCat.of ℤ (ker (repeatMap m n)) :=
  (resolution m hm).isoLeftDerivedObj ((tensoringRight Mods).obj (C n)) 1 ≪≫
  ((tensored m n).isoHomologyπ 2 1 (by simp) (boundaries m n)).symm ≪≫
  (tensored m n).cyclesIsoSc' 2 1 0 (by simp) (by simp) ≪≫
  ((tensored m n).sc' 2 1 0).moduleCatCyclesIso

theorem recover (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∃ e : T m n ≃ₗ[ℤ] K m n,
      Function.Injective ((K m n).subtype.comp e.toLinearMap) ∧
      range ((K m n).subtype.comp e.toLinearMap) = K m n := by
  let e := (toCycles m n hm).toLinearEquiv.trans
    ((dial n).ofSubmodules _ _ (cycles m n hm hn))
  refine ⟨e, Subtype.val_injective.comp e.injective, ?_⟩
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
    Submodule.range_subtype]


abbrev step (m n : ℕ) := n / m.gcd n

/-- Divide out the common factor before applying coprime cancellation. -/
theorem divisible (m n : ℕ) (hm : 0 < m) (x : ℤ) :
    (x : ZMod n) ∈ K m n ↔ (step m n : ℤ) ∣ x := by
  have hd := Nat.gcd_pos_of_pos_left n hm
  have hcop := (Nat.coprime_div_gcd_div_gcd hd).symm.isCoprime
  have decomp (a b : ℕ) (hab : b ∣ a) : (a : ℤ) = (b : ℤ) * (↑(a / b) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hab).symm
  change (m : ZMod n) * ↑x = 0 ↔ _
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd,
    decomp n _ (Nat.gcd_dvd_right m n), decomp m _ (Nat.gcd_dvd_left m n),
    mul_assoc, mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hd.ne')]
  exact ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

abbrev numbering (m n : ℕ) :=
  ∃ e : ZMod (m.gcd n) ≃ₗ[ℤ] K m n, ∀ k : ℤ,
    (e (k : ZMod (m.gcd n))).val = ↑((step m n : ℤ) * k)

theorem spacing (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (∀ x : ℤ, (x : ZMod n) ∈ K m n ↔ (step m n : ℤ) ∣ x) ∧ numbering m n := by
  have hit := divisible m n hm
  have full : (step m n : ℤ) * (m.gcd n : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have pos : (step m n : ℤ) ≠ 0 :=
    left_ne_zero_of_mul (full ▸ Int.natCast_ne_zero.mpr hn.ne')
  let lift : ℤ →+ K m n :=
    { toFun := fun k => ⟨↑((step m n : ℤ) * k), (hit _).mpr (dvd_mul_right _ k)⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := by intros; apply Subtype.ext; simp [mul_add] }
  have wraps : lift (m.gcd n) = 0 := by
    apply Subtype.ext
    change (↑((step m n : ℤ) * (m.gcd n : ℤ)) : ZMod n) = 0
    rw [full, Int.cast_natCast, ZMod.natCast_self]
  let f := ZMod.lift (m.gcd n) ⟨lift,wraps⟩
  have onto : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨k,rfl⟩ := (hit a).mp hx
    exact ⟨↑k, ZMod.lift_coe _ _ _⟩
  have inj : Function.Injective f := by
    apply (ZMod.lift_injective _).mpr
    intro k hk
    have hz : (↑((step m n : ℤ) * k) : ZMod n) = 0 := congrArg Subtype.val hk
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← full, mul_dvd_mul_iff_left pos] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz
  exact ⟨hit, LinearEquiv.ofBijective f.toIntLinearMap ⟨inj,onto⟩,
    fun k => congrArg Subtype.val (ZMod.lift_coe _ ⟨lift,wraps⟩ k)⟩

theorem cyclic (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    Nonempty (T m n ≃ₗ[ℤ] ZMod (m.gcd n)) := by
  obtain ⟨labels,_⟩ := (spacing m n hm hn).2
  obtain ⟨cycles,_,_⟩ := recover m n hm hn
  exact ⟨cycles.trans labels.symm⟩


abbrev TapTest : Prop :=
  (List.range 8).map (fun i => pulse 6 8 (i : ZMod 8)) = [0,6,4,2,0,6,4,2] ∧
  (∀ x : ZMod 8, pulse 6 8 x = 0 ↔ x = 0 ∨ x = 4) ∧
  (6 : ℕ) * 4 = 24 ∧ 24 = (3 : ℕ) * 8 ∧
  pulse 6 8 1 = 6 ∧ (6 : ZMod 8) ≠ 0 ∧
  Function.Injective (times 6) ∧ ker (times 6) = ⊥ ∧ ¬ Function.Injective (repeatMap 6 8)

theorem collision : TapTest := by
  have move := (trace 6 8 (by decide) (by decide)).2
  have table : (List.range 8).map (fun i => pulse 6 8 (i : ZMod 8)) = [0,6,4,2,0,6,4,2] := by
    decide
  have lost : ∀ x : ZMod 8, pulse 6 8 x = 0 ↔ x = 0 ∨ x = 4 := by decide
  have cancel : Function.Injective (times 6) :=
    fun _ _ h => mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0) h
  refine ⟨table,lost,by decide,by decide,by decide,by decide,cancel,
    LinearMap.ker_eq_bot.mpr cancel,?_⟩
  intro injective
  have zeroFour : pulse 6 8 0 = pulse 6 8 4 :=
    ((lost 0).2 (.inl rfl)).trans ((lost 4).2 (.inr rfl)).symm
  have same : repeatMap 6 8 ((dial 8).symm 0) = repeatMap 6 8 ((dial 8).symm 4) := by
    apply (dial 8).injective
    rw [move, move, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, zeroFour]
  exact (by decide : (0 : ZMod 8) ≠ 4) ((dial 8).symm.injective (injective same))

/-- The first solution gets the two labels directly from the eight readings. -/
theorem echo : TapTest ∧
    ∃ (e : T 6 8 ≃ₗ[ℤ] K 6 8) (labels : ZMod 2 ≃ₗ[ℤ] K 6 8),
      (labels 1).val = (4 : ZMod 8) ∧
      range ((K 6 8).subtype.comp e.toLinearMap) = K 6 8 := by
  have test := collision
  obtain ⟨e,_,he⟩ := recover 6 8 (by decide) (by decide)
  let f : ZMod 2 →+ ZMod 8 :=
    { toFun := fun i => if i = 0 then 0 else 4
      map_zero' := by decide
      map_add' := by decide }
  have inside : ∀ x, f x ∈ K 6 8 := by
    intro x
    apply (test.2.1 _).mpr
    by_cases h : x = 0 <;> simp [f,h]
  let g := f.codRestrict (K 6 8).toAddSubgroup inside
  have inj : Function.Injective g := fun x y h =>
    (by decide : ∀ i j, f i = f j → i = j) x y (congrArg Subtype.val h)
  have onto : Function.Surjective g := by
    rintro ⟨x,hx⟩
    rcases (test.2.1 x).mp hx with rfl|rfl
    · exact ⟨0, Subtype.ext (by decide : f 0 = 0)⟩
    · exact ⟨1, Subtype.ext (by decide : f 1 = 4)⟩
  exact ⟨test,e,LinearEquiv.ofBijective g.toIntLinearMap ⟨inj,onto⟩,
    (by decide : f 1 = 4),he⟩

/-- In practice use the spacing test on the canonical nonnegative representatives. -/
theorem testReading (m n : ℕ) (hm : 0 < m) [NeZero n] (x : ZMod n) :
    pulse m n x = 0 ↔ step m n ∣ x.val := by
  have h := divisible m n hm (x.val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  exact h.trans Int.natCast_dvd_natCast

theorem swap : (∀ m n, 0 < m → 0 < n → numbering m n ∧
    Nonempty (T m n ≃ₗ[ℤ] ZMod (m.gcd n))) ∧
    Nat.gcd 6 5 = 1 ∧ step 6 5 = 5 ∧
    (∀ x : ZMod 5, pulse 6 5 x = 0 ↔ x = 0) ∧ Nonempty (T 6 5 ≃ₗ[ℤ] ZMod 1) ∧
    Nat.gcd 6 9 = 3 ∧ step 6 9 = 3 ∧
    (∀ x : ZMod 9, pulse 6 9 x = 0 ↔ x = 0 ∨ x = 3 ∨ x = 6) ∧
    Nonempty (T 6 9 ≃ₗ[ℤ] ZMod 3) := by
  refine ⟨fun m n hm hn => ⟨(spacing m n hm hn).2, cyclic m n hm hn⟩,
    by decide, by decide, ?_, cyclic 6 5 (by decide) (by decide),
    by decide, by decide, ?_, cyclic 6 9 (by decide) (by decide)⟩
  · intro x
    rw [testReading 6 5 (by decide)]
    exact (by decide : ∀ i : ZMod 5, step 6 5 ∣ i.val ↔ i = 0) x
  · intro x
    rw [testReading 6 9 (by decide)]
    exact (by decide : ∀ i : ZMod 9, step 6 9 ∣ i.val ↔ i = 0 ∨ i = 3 ∨ i = 6) x

end Arche.CyclicTor
