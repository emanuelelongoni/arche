import Arche.Lessons.LocalFields.LubinTateGroup
import Arche.Lessons.LocalFields.ExtensionClosure

/-!
# The module `𝔪` of Lubin and Tate in an algebraic closure

`nt.local-fields.lubin-tate-group` makes `𝔭_L` an `𝒪`-module for each finite extension `L` of `K`.
Homomorphisms over `K` are linear for these modules. So the set `𝔪` of all `x` in an algebraic
extension `Ω` with `w(x) > 0`, the union of the sets `𝔭_L`, is an `𝒪`-module: this is the type
`Pts`, and `incl L` is the inclusion of `𝔭_L`.
-/
namespace Arche.Lessons.LocalFields.LubinTateClosure

open Basic Extension ExtensionClosure LubinTateSeries LubinTateGroup

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-! ### Homomorphisms of finite extensions -/

section Hom

variable {L M : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [Field M] [Algebra K M]
  [FiniteDimensional K M]

theorem pos_algHom (hv : IsLocalField v) (φ : L →ₐ[K] M) {x : L} :
    0 < extVal M hv (φ x) ↔ 0 < extVal L hv x := by
  have h := scale_algHom hv φ x
  rw [← scale_lt_scale (ramIdx_pos (L := M) hv), ← scale_lt_scale (ramIdx_pos (L := L) hv), h,
    scale_zero, scale_zero]

theorem nonneg_algHom (hv : IsLocalField v) (φ : L →ₐ[K] M) {x : L} :
    0 ≤ extVal M hv (φ x) ↔ 0 ≤ extVal L hv x := by
  have h := scale_algHom hv φ x
  rw [← scale_le_scale (ramIdx_pos (L := M) hv), ← scale_le_scale (ramIdx_pos (L := L) hv), h,
    scale_zero, scale_zero]

/-- The map `𝒪_L → 𝒪_M`. -/
noncomputable def intHom (hv : IsLocalField v) (φ : L →ₐ[K] M) :
    𝒪 (extVal L hv) →ₐ[𝒪 v] 𝒪 (extVal M hv) where
  toRingHom := (φ.toRingHom.comp (𝒪 (extVal L hv)).subtype).codRestrict _
    fun x => (nonneg_algHom hv φ).2 x.2
  commutes' c := Subtype.ext (φ.commutes (c : K))

theorem coe_intHom (hv : IsLocalField v) (φ : L →ₐ[K] M) (x : 𝒪 (extVal L hv)) :
    (intHom hv φ x : M) = φ x := rfl

theorem intHom_mem (hv : IsLocalField v) (φ : L →ₐ[K] M) (x : 𝒪 (extVal L hv))
    (hx : x ∈ 𝔭 (extVal L hv)) : intHom hv φ x ∈ 𝔭 (extVal M hv) :=
  (mem_𝔭_iff_pos _).2 ((pos_algHom hv φ).2 ((mem_𝔭_iff_pos _).1 hx))

variable {π : 𝒪 v} {g : PowerSeries (𝒪 v)}

/-- A homomorphism over `K` respects the values of the series, so it is linear. -/
noncomputable def pointHom (hv : IsLocalField v) (T : Lift π (resCard v))
    (hg : IsLift π (resCard v) g) (φ : L →ₐ[K] M) :
    Points T hg (isLocalField_ext (L := L) hv) →ₗ[𝒪 v]
      Points T hg (isLocalField_ext (L := M) hv) where
  toFun x := pt ⟨intHom hv φ x.val, intHom_mem hv φ _ x.val.2⟩
  map_add' x y := Points.ext (by
    refine (ev_map (isLocalField_ext hv) (isLocalField_ext hv) (intHom hv φ) (intHom_mem hv φ)
      ![x.val, y.val] (law T hg)).symm.trans ?_
    refine congrArg (fun t => ev (isLocalField_ext hv) t (law T hg)) ?_
    funext i
    fin_cases i <;> rfl)
  map_smul' a x := Points.ext
    (ev_map (isLocalField_ext hv) (isLocalField_ext hv) (intHom hv φ) (intHom_mem hv φ)
      (fun _ : Unit => x.val) (act T hg a)).symm

theorem coe_pointHom (hv : IsLocalField v) (T : Lift π (resCard v)) (hg : IsLift π (resCard v) g)
    (φ : L →ₐ[K] M) (x : Points T hg (isLocalField_ext (L := L) hv)) :
    (((pointHom hv T hg φ x).val : 𝒪 (extVal M hv)) : M) = φ (x.val : 𝒪 (extVal L hv)) := rfl

end Hom

/-! ### The module -/

variable (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪 v} {g : PowerSeries (𝒪 v)}

/-- The set `𝔪 = {x ∈ Ω : w(x) > 0}`, which carries the sum `F(x, y)` and the products `[a](x)`. -/
@[nolint unusedArguments]
def Pts (hv : IsLocalField v) (_ : Lift π (resCard v)) (_ : IsLift π (resCard v) g) : Type _ :=
  {x : Ω // 0 < closureVal Ω hv x}

variable {Ω} {hv : IsLocalField v} {T : Lift π (resCard v)} {hg : IsLift π (resCard v) g}

/-- The element of `Ω`. -/
def Pts.coe (x : Pts Ω hv T hg) : Ω := x.1

theorem Pts.pos (x : Pts Ω hv T hg) : 0 < closureVal Ω hv x.coe := x.2

theorem Pts.ext {x y : Pts Ω hv T hg} (h : x.coe = y.coe) : x = y := Subtype.ext h

theorem pos_iff (hv : IsLocalField v) (L : IntermediateField K Ω) [FiniteDimensional K L] (x : L) :
    0 < closureVal Ω hv (x : Ω) ↔ 0 < extVal L hv x := by
  rw [closureVal_coe hv L, ← scale_zero (ramIdx L hv), scale_lt_scale (ramIdx_pos hv)]

/-- The inclusion of `𝔭_L`. -/
noncomputable def incl (L : IntermediateField K Ω) [FiniteDimensional K L]
    (x : Points T hg (isLocalField_ext (L := L) hv)) : Pts Ω hv T hg :=
  ⟨((x.val : 𝒪 (extVal L hv)) : L), (pos_iff hv L _).2 ((mem_𝔭_iff_pos _).1 x.val.2)⟩

theorem coe_incl (L : IntermediateField K Ω) [FiniteDimensional K L]
    (x : Points T hg (isLocalField_ext (L := L) hv)) :
    (incl L x).coe = ((x.val : 𝒪 (extVal L hv)) : L) := rfl

/-- An element of `𝔪 ∩ L` as an element of `𝔭_L`. -/
noncomputable def lift (L : IntermediateField K Ω) [FiniteDimensional K L] (x : Pts Ω hv T hg) (hx : x.coe ∈ L) :
    Points T hg (isLocalField_ext (L := L) hv) :=
  have h : 0 < extVal L hv ⟨x.coe, hx⟩ := (pos_iff hv L ⟨x.coe, hx⟩).1 x.2
  pt ⟨⟨⟨x.coe, hx⟩, h.le⟩, (mem_𝔭_iff_pos _).2 h⟩

@[simp] theorem incl_lift (L : IntermediateField K Ω) [FiniteDimensional K L] (x : Pts Ω hv T hg)
    (hx : x.coe ∈ L) : incl L (lift L x hx) = x := rfl

/-- The inclusions are compatible. -/
theorem incl_pointHom {L M : IntermediateField K Ω} [FiniteDimensional K L] [FiniteDimensional K M]
    (h : L ≤ M) (x : Points T hg (isLocalField_ext (L := L) hv)) :
    incl M (pointHom hv T hg (IntermediateField.inclusion h) x) = incl L x := rfl

/-- The field generated by finitely many elements. -/
abbrev gen (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (s : Finset Ω) :
    IntermediateField K Ω := IntermediateField.adjoin K (s : Set Ω)

instance finite_gen (s : Finset Ω) : FiniteDimensional K (gen K s) :=
  IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

omit [Algebra.IsAlgebraic K Ω] in
theorem mem_gen {s : Finset Ω} {x : Ω} (h : x ∈ s) : x ∈ gen K s :=
  IntermediateField.subset_adjoin K _ h

section Operations
open Classical

noncomputable instance : Add (Pts Ω hv T hg) :=
  ⟨fun x y => incl (gen K {x.coe, y.coe}) (lift _ x (mem_gen (by simp)) + lift _ y (mem_gen (by simp)))⟩

noncomputable instance : SMul (𝒪 v) (Pts Ω hv T hg) :=
  ⟨fun a x => incl (gen K {x.coe}) (a • lift _ x (mem_gen (by simp)))⟩

noncomputable instance : Zero (Pts Ω hv T hg) := ⟨⟨0, by simp⟩⟩

noncomputable instance : Neg (Pts Ω hv T hg) := ⟨fun x => (-1 : 𝒪 v) • x⟩

theorem incl_add (L : IntermediateField K Ω) [FiniteDimensional K L]
    (x y : Points T hg (isLocalField_ext (L := L) hv)) : incl L (x + y) = incl L x + incl L y := by
  have h : gen K {(incl L x).coe, (incl L y).coe} ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> exact SetLike.coe_mem _
  change _ = incl _ (lift _ (incl L x) _ + lift _ (incl L y) _)
  rw [← incl_pointHom h, map_add]
  rfl

theorem incl_smul (L : IntermediateField K Ω) [FiniteDimensional K L] (a : 𝒪 v)
    (x : Points T hg (isLocalField_ext (L := L) hv)) : incl L (a • x) = a • incl L x := by
  have h : gen K {(incl L x).coe} ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
    rw [hz]; exact SetLike.coe_mem _
  change _ = incl _ (a • lift _ (incl L x) _)
  rw [← incl_pointHom h, map_smul]
  rfl

theorem incl_zero (L : IntermediateField K Ω) [FiniteDimensional K L] :
    incl L (0 : Points T hg (isLocalField_ext (L := L) hv)) = 0 := Pts.ext rfl

/-- Three elements of `𝔪` are in one `𝔭_L`. -/
theorem exists_lift (x y z : Pts Ω hv T hg) : ∃ (L : IntermediateField K Ω)
    (_ : FiniteDimensional K L) (a b c : Points T hg (isLocalField_ext (L := L) hv)),
      incl L a = x ∧ incl L b = y ∧ incl L c = z :=
  ⟨gen K {x.coe, y.coe, z.coe}, inferInstance, lift _ x (mem_gen (by simp)),
    lift _ y (mem_gen (by simp)), lift _ z (mem_gen (by simp)), rfl, rfl, rfl⟩

/-- The sum `F(x, y)` makes `𝔪` a commutative group. -/
noncomputable instance : AddCommGroup (Pts Ω hv T hg) where
  add_assoc x y z := by
    obtain ⟨L, _, a, b, c, rfl, rfl, rfl⟩ := exists_lift x y z
    simp only [← incl_add, add_assoc]
  add_comm x y := by
    obtain ⟨L, _, a, b, -, rfl, rfl, -⟩ := exists_lift x y y
    simp only [← incl_add, add_comm]
  zero_add x := by
    obtain ⟨L, _, a, -, -, rfl, -, -⟩ := exists_lift x x x
    rw [← incl_zero L, ← incl_add, zero_add]
  add_zero x := by
    obtain ⟨L, _, a, -, -, rfl, -, -⟩ := exists_lift x x x
    rw [← incl_zero L, ← incl_add, add_zero]
  neg_add_cancel x := by
    obtain ⟨L, _, a, -, -, rfl, -, -⟩ := exists_lift x x x
    change (-1 : 𝒪 v) • incl L a + incl L a = 0
    rw [← incl_smul, ← incl_add, neg_one_smul, neg_add_cancel, incl_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The products `[a](x)` make `𝔪` an `𝒪`-module. -/
noncomputable instance : Module (𝒪 v) (Pts Ω hv T hg) where
  one_smul x := by
    obtain ⟨L, _, a, -, -, rfl, -, -⟩ := exists_lift x x x
    rw [← incl_smul, one_smul]
  mul_smul r s x := by
    obtain ⟨L, _, a, -, -, rfl, -, -⟩ := exists_lift x x x
    simp only [← incl_smul, mul_smul]
  smul_add r x y := by
    obtain ⟨L, _, a, b, -, rfl, rfl, -⟩ := exists_lift x y y
    simp only [← incl_smul, ← incl_add, smul_add]
  add_smul r s x := by
    obtain ⟨L, _, a, -, -, rfl, -, -⟩ := exists_lift x x x
    simp only [← incl_smul, ← incl_add, add_smul]
  smul_zero r := by
    rw [← incl_zero (⊥ : IntermediateField K Ω), ← incl_smul, smul_zero]
  zero_smul x := by
    obtain ⟨L, _, a, -, -, rfl, -, -⟩ := exists_lift x x x
    rw [← incl_smul, zero_smul, incl_zero]

end Operations

/-- `[a](x)` is in every finite extension that contains `x`. -/
theorem smul_mem (L : IntermediateField K Ω) [FiniteDimensional K L] (a : 𝒪 v)
    {x : Pts Ω hv T hg} (hx : x.coe ∈ L) : (a • x).coe ∈ L := by
  rw [← incl_lift L x hx, ← incl_smul]; exact SetLike.coe_mem _

/-- `[a](x)` is the limit, in a finite extension that contains `x`, of the values of the partial sums
of the series `[a]`. -/
theorem conv_smul (L : IntermediateField K Ω) [FiniteDimensional K L] (a : 𝒪 v)
    (x : Pts Ω hv T hg) (hx : x.coe ∈ L) : Conv (extVal L hv) (fun n =>
      ((MvPolynomial.aeval (fun _ : Unit => ((lift L x hx).val : 𝒪 (extVal L hv)))
        (MvPowerSeries.truncTotal n (act T hg a : MvPowerSeries Unit (𝒪 v))) :
          𝒪 (extVal L hv)) : L)) ⟨(a • x).coe, smul_mem L a hx⟩ := by
  have h := ev_conv (isLocalField_ext (L := L) hv) (fun _ : Unit => (lift L x hx).val)
    (act T hg a : MvPowerSeries Unit (𝒪 v))
  have e : (⟨(a • x).coe, smul_mem L a hx⟩ : L) =
      (((a • lift L x hx).val : 𝒪 (extVal L hv)) : L) := Subtype.ext (by
    change (a • x).coe = (incl L (a • lift L x hx)).coe
    rw [incl_smul, incl_lift])
  rw [e]; exact h

/-- Automorphisms over `K` of a finite extension commute with `[a]`. -/
theorem algEquiv_smul (L : IntermediateField K Ω) [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (a : 𝒪 v)
    {x y : Pts Ω hv T hg} (hx : x.coe ∈ L) (hy : (σ ⟨x.coe, hx⟩ : Ω) = y.coe) :
    (σ ⟨(a • x).coe, smul_mem L a hx⟩ : Ω) = (a • y).coe := by
  have h1 : incl L (pointHom hv T hg σ.toAlgHom (lift L x hx)) = y := Pts.ext hy
  have h2 : incl L (pointHom hv T hg σ.toAlgHom (a • lift L x hx)) = a • y := by
    rw [map_smul, incl_smul, h1]
  rw [← h2, coe_incl, coe_pointHom]
  have e : (⟨(a • x).coe, smul_mem L a hx⟩ : L) =
      (((a • lift L x hx).val : 𝒪 (extVal L hv)) : L) := Subtype.ext (by
    change (a • x).coe = (incl L (a • lift L x hx)).coe
    rw [incl_smul, incl_lift])
  rw [e]; rfl

end Arche.Lessons.LocalFields.LubinTateClosure
