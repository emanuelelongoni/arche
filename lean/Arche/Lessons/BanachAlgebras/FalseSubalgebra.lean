import Arche.Lessons.BanachAlgebras.Calculus
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
The spectrum depends on the algebra: absolutely summable families on the integers with convolution,
and the closed subalgebra of the families without negative indices. The Banach algebra is built here
from the shifts, since Mathlib has no product on it.
-/

open scoped ENNReal
open Topology

namespace Arche.Lessons.BanachAlgebras.FalseSubalgebra

/-- The absolutely summable families on the integers. -/
def L : Type := lp (fun _ : ℤ => ℂ) 1

noncomputable instance : NormedAddCommGroup L := inferInstanceAs (NormedAddCommGroup (lp _ 1))
noncomputable instance : NormedSpace ℂ L := inferInstanceAs (NormedSpace ℂ (lp _ 1))
instance : CompleteSpace L := inferInstanceAs (CompleteSpace (lp _ 1))

/-- The coefficients of a family. -/
noncomputable def co (a : L) (n : ℤ) : ℂ := (show lp (fun _ : ℤ => ℂ) 1 from a) n

lemma coExt {a b : L} (h : ∀ n, co a n = co b n) : a = b := lp.ext (funext h)

lemma hasNorm (a : L) : HasSum (fun n => ‖co a n‖) ‖a‖ := by
  have := lp.hasSum_norm (p := 1) (by simp) (show lp (fun _ : ℤ => ℂ) 1 from a)
  simp only [ENNReal.toReal_one, Real.rpow_one] at this
  exact this

/-- The family `δ n`. -/
noncomputable def δ (n : ℤ) : L := lp.single (E := fun _ : ℤ => ℂ) 1 n (1 : ℂ)

lemma coδ (n m : ℤ) : co (δ n) m = if m = n then 1 else 0 := by
  change lp.single (E := fun _ : ℤ => ℂ) 1 n (1 : ℂ) m = _
  rw [lp.coeFn_single, Pi.single_apply]

lemma normδ (n : ℤ) : ‖δ n‖ = 1 := by
  refine (hasNorm (δ n)).unique ?_
  convert hasSum_ite_eq n (1 : ℝ) using 2 with m
  rw [coδ]; split <;> simp

section Lift
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
lemma liftSummable (v : ℤ → V) (hv : ∀ n, ‖v n‖ ≤ 1) (a : L) :
    Summable fun n => ‖co a n • v n‖ :=
  (hasNorm a).summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
    rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (hv n)

/-- A bounded family of vectors gives the bounded linear map `a ↦ ∑ aₙ vₙ`. -/
noncomputable def lift (v : ℤ → V) (hv : ∀ n, ‖v n‖ ≤ 1) : L →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := fun a => ∑' n, co a n • v n
      map_add' := fun a b => by
        rw [← (liftSummable v hv a).of_norm.tsum_add (liftSummable v hv b).of_norm]
        exact tsum_congr fun n => add_smul _ _ _
      map_smul' := fun r a => by
        rw [RingHom.id_apply, ← (liftSummable v hv a).of_norm.tsum_const_smul]
        exact tsum_congr fun n => mul_smul _ _ _ } 1 fun a => by
    rw [one_mul]
    calc ‖∑' n, co a n • v n‖ ≤ ∑' n, ‖co a n • v n‖ := norm_tsum_le_tsum_norm (liftSummable v hv a)
      _ ≤ ∑' n, ‖co a n‖ := (liftSummable v hv a).tsum_le_tsum (fun n => by
          rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (hv n))
          (hasNorm a).summable
      _ = ‖a‖ := (hasNorm a).tsum_eq

lemma liftApply (v : ℤ → V) (hv : ∀ n, ‖v n‖ ≤ 1) (a : L) : lift v hv a = ∑' n, co a n • v n := rfl

lemma liftNorm (v : ℤ → V) (hv : ∀ n, ‖v n‖ ≤ 1) : ‖lift v hv‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma liftδ (v : ℤ → V) (hv : ∀ n, ‖v n‖ ≤ 1) (n : ℤ) : lift v hv (δ n) = v n := by
  rw [liftApply, tsum_eq_single n fun m hm => by rw [coδ, ite_eq_right hm, zero_smul], coδ, ite_eq_left rfl,
    one_smul]

omit [CompleteSpace V] in
/-- Bounded linear maps are determined by the values at the `δ n`. -/
lemma mapExt {S T : L →L[ℂ] V} (h : ∀ n, S (δ n) = T (δ n)) : S = T := by
  ext a
  have sum : HasSum (fun n => co a n • δ n) a := by
    have := lp.hasSum_single (E := fun _ : ℤ => ℂ) (p := 1) ENNReal.one_ne_top a
    refine this.congr_fun fun n => coExt fun m => ?_
    change co a n * co (δ n) m = lp.single (E := fun _ : ℤ => ℂ) 1 n (co a n) m
    rw [coδ, lp.coeFn_single, Pi.single_apply]; split <;> simp
  refine (sum.mapL S).unique ?_
  convert sum.mapL T using 2 with n
  rw [map_smul, map_smul, h]

end Lift

/-- The shift by `k`, which sends `δ m` to `δ (k + m)`. -/
noncomputable def shift (k : ℤ) : L →L[ℂ] L := lift (fun m => δ (k + m)) fun _ => (normδ _).le

lemma shiftNorm (k : ℤ) : ‖shift k‖ ≤ 1 := liftNorm _ _

/-- The product `a b = ∑ aₖ (shift by k of b)`. -/
noncomputable def mulMap : L →L[ℂ] L →L[ℂ] L := lift shift shiftNorm

lemma mulδ (m n : ℤ) : mulMap (δ m) (δ n) = δ (m + n) := by
  have h : mulMap (δ m) = shift m := liftδ shift shiftNorm m
  rw [h]
  exact liftδ (fun k => δ (m + k)) (fun _ => (normδ _).le) n

/-- A bounded linear map can be applied to the product term by term. -/
lemma mapMul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (T : L →L[ℂ] V) (x y : L) :
    T (mulMap x y) = ∑' m, co x m • T (shift m y) := by
  have s := (liftSummable shift shiftNorm x).of_norm.hasSum
  exact ((s.mapL (ContinuousLinearMap.apply ℂ L y)).mapL T).tsum_eq.symm.trans
    (tsum_congr fun m => map_smul T _ _)

lemma mulComm (a b : L) : mulMap a b = mulMap b a := by
  have : mulMap = mulMap.flip := mapExt fun m => mapExt fun n => by
    rw [ContinuousLinearMap.flip_apply, mulδ, mulδ, add_comm]
  exact congrArg (fun T : L →L[ℂ] L →L[ℂ] L => T a b) this

lemma mulAssoc (a b c : L) : mulMap (mulMap a b) c = mulMap a (mulMap b c) := by
  have h3 : ∀ m n, (mulMap (mulMap (δ m) (δ n))) = (mulMap (δ m)).comp (mulMap (δ n)) :=
    fun m n => mapExt fun k => by
      rw [ContinuousLinearMap.comp_apply, mulδ, mulδ, mulδ, mulδ, add_assoc]
  have h2 : ∀ m (c : L), (mulMap.flip c).comp (mulMap (δ m)) = (mulMap (δ m)).comp (mulMap.flip c) :=
    fun m c => mapExt fun n => congrArg (fun T : L →L[ℂ] L => T c) (h3 m n)
  have h1 : (mulMap.flip c).comp (mulMap.flip b) = mulMap.flip (mulMap b c) :=
    mapExt fun m => congrArg (fun T : L →L[ℂ] L => T b) (h2 m c)
  exact congrArg (fun T : L →L[ℂ] L => T a) h1

lemma oneMul (a : L) : mulMap (δ 0) a = a := by
  have : mulMap (δ 0) = ContinuousLinearMap.id ℂ L := mapExt fun n => by
    rw [mulδ, zero_add]; rfl
  rw [this]; rfl

noncomputable instance : CommRing L :=
  { (inferInstance : AddCommGroup L) with
    mul := fun a b => mulMap a b
    one := δ 0
    left_distrib := fun a b c => map_add (mulMap a) b c
    right_distrib := fun a b c => by
      change mulMap (a + b) c = mulMap a c + mulMap b c
      rw [map_add]; rfl
    zero_mul := fun a => by
      change mulMap 0 a = 0
      rw [map_zero]; rfl
    mul_zero := fun a => map_zero (mulMap a)
    mul_assoc := mulAssoc
    one_mul := oneMul
    mul_one := fun a => (mulComm a (δ 0)).trans (oneMul a)
    mul_comm := mulComm }

lemma mulDef (a b : L) : a * b = mulMap a b := rfl
lemma oneDef : (1 : L) = δ 0 := rfl

noncomputable instance : NormedRing L :=
  { (inferInstance : NormedAddCommGroup L), (inferInstance : CommRing L) with
    norm_mul_le := fun a b => by
      calc ‖mulMap a b‖ ≤ ‖mulMap a‖ * ‖b‖ := (mulMap a).le_opNorm b
        _ ≤ (1 * ‖a‖) * ‖b‖ := by
          gcongr; exact mulMap.le_of_opNorm_le (liftNorm _ _) a
        _ = ‖a‖ * ‖b‖ := by rw [one_mul] }

instance : NormOneClass L := ⟨normδ 0⟩

noncomputable instance : Algebra ℂ L :=
  Algebra.ofModule (fun r a b => by
      change mulMap (r • a) b = r • mulMap a b
      rw [map_smul]; rfl)
    fun r a b => map_smul (mulMap a) r b

noncomputable instance : NormedAlgebra ℂ L where
  norm_smul_le := norm_smul_le

/-- A coefficient, as a bounded linear map. -/
noncomputable def coMap (n : ℤ) : L →L[ℂ] ℂ := lift (fun m => co (δ m) n) fun m => by
  rw [coδ]; split <;> simp

lemma coMapApply (n : ℤ) (a : L) : coMap n a = co a n := by
  rw [coMap, liftApply, tsum_eq_single n fun m hm => by rw [coδ, ite_eq_right hm.symm, smul_zero], coδ,
    ite_eq_left rfl, smul_eq_mul, mul_one]

/-- The product is the convolution. -/
lemma convolution (a b : L) (n : ℤ) : co (a * b) n = ∑' k, co a k * co b (n - k) := by
  have s : ∀ k, coMap n (shift k b) = co b (n - k) := fun k => by
    have : (coMap n).comp (shift k) = coMap (n - k) := mapExt fun m => by
      rw [ContinuousLinearMap.comp_apply, shift, liftδ, coMapApply, coMapApply, coδ, coδ]
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩
    rw [← coMapApply, ← this]; rfl
  rw [← coMapApply]
  exact (mapMul (coMap n) a b).trans (tsum_congr fun k => by rw [s, smul_eq_mul])

/-- The families without negative indices. -/
noncomputable def B : Subalgebra ℂ L where
  carrier := {a | ∀ n < 0, co a n = 0}
  add_mem' := fun {a b} ha hb n hn => by
    change co a n + co b n = 0
    rw [ha n hn, hb n hn, add_zero]
  mul_mem' := fun {a b} ha hb n hn => by
    rw [convolution]
    refine (tsum_congr fun k => ?_).trans tsum_zero
    rcases lt_or_ge k 0 with h | h
    · rw [ha k h, zero_mul]
    · rw [hb (n - k) (by omega), mul_zero]
  algebraMap_mem' := fun r n hn => by
    rw [Algebra.algebraMap_eq_smul_one]
    change r * co (δ 0) n = 0
    rw [coδ, ite_eq_right hn.ne, mul_zero]

theorem closedB : IsClosed (B : Set L) := by
  have : (B : Set L) = ⋂ n : ℤ, ⋂ _ : n < 0, {a | coMap n a = 0} := by
    ext a
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, coMapApply]
    rfl
  rw [this]
  exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_eq (coMap n).continuous
    continuous_const

instance : CompleteSpace B := closedB.completeSpace_coe

/-- The element `δ 1` of `B`. -/
noncomputable def b : B := ⟨δ 1, fun n hn => by rw [coδ, ite_eq_right (by omega)]⟩

lemma right : δ 1 * δ (-1) = 1 := mulδ 1 (-1)

/-- `δ (-1)` is an inverse in the large algebra. -/
theorem notLarge : (0 : ℂ) ∉ spectrum ℂ (b : L) := by
  rw [spectrum.zero_mem_iff, not_not]
  exact IsUnit.of_mul_eq_one _ right

/-- An inverse in `B` would be the only inverse `δ (-1)`, which has a negative index. -/
theorem inSmall : (0 : ℂ) ∈ spectrum ℂ b := by
  rw [spectrum.zero_mem_iff]
  intro u
  obtain ⟨c, hc⟩ := u.exists_right_inv
  have hc' : δ 1 * (c : L) = 1 := congrArg Subtype.val hc
  have e : (c : L) = δ (-1) := by
    calc (c : L) = δ 1 * δ (-1) * c := by rw [right, one_mul]
      _ = δ (-1) * (δ 1 * c) := by ring
      _ = δ (-1) := by rw [hc', mul_one]
  have := c.2 (-1) (by norm_num)
  rw [e, coδ, ite_eq_left rfl] at this
  exact one_ne_zero this

/-- The character `a ↦ ∑ aₙ λⁿ` of the large algebra for `|λ| = 1`. -/
noncomputable def charA (z : ℂ) (hz : ‖z‖ = 1) : L →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap (lift (fun n => z ^ n) fun n => by rw [norm_zpow, hz, one_zpow]).toLinearMap
    (by
      change lift _ _ (δ 0) = 1
      rw [liftδ, zpow_zero])
    (by
      intro x y
      set T := lift (fun n => z ^ n) fun n => by rw [norm_zpow, hz, one_zpow] with hT
      change T (mulMap x y) = T x * T y
      have z0 : z ≠ 0 := by rintro rfl; simp at hz
      have h1 : ∀ m, T.comp (mulMap (δ m)) = z ^ m • T := fun m => mapExt fun n => by
        rw [ContinuousLinearMap.comp_apply, mulδ, hT, liftδ, zpow_add₀ z0, ← liftδ (fun n => z ^ n)
          (fun n => by rw [norm_zpow, hz, one_zpow]) n]; rfl
      have h2 : T.comp (mulMap.flip y) = T y • T := mapExt fun m => by
        change T.comp (mulMap (δ m)) y = T y * T (δ m)
        rw [h1, hT, liftδ, mul_comm]; rfl
      calc T (mulMap x y) = T.comp (mulMap.flip y) x := rfl
        _ = T x * T y := by rw [h2, mul_comm]; rfl)

/-- The spectrum in the large algebra is the circle. -/
theorem largeSpectrum : spectrum ℂ (b : L) = Metric.sphere 0 1 := by
  ext z
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro hz
    refine le_antisymm ((spectrum.norm_le_norm_of_mem hz).trans (normδ 1).le) ?_
    by_contra! small
    have u : IsUnit (1 - z • δ (-1)) := by
      apply isUnit_one_sub_of_norm_lt_one
      rwa [norm_smul, normδ, mul_one]
    have v : IsUnit (δ 1) := IsUnit.of_mul_eq_one _ right
    apply spectrum.mem_iff.1 hz
    have e : algebraMap ℂ L z - (b : L) = -(δ 1 * (1 - z • δ (-1))) := by
      rw [mul_sub, mul_one, mul_smul_comm, right, Algebra.algebraMap_eq_smul_one, neg_sub]; rfl
    rw [e]
    exact (v.mul u).neg
  · intro hz
    have := AlgHom.apply_mem_spectrum (charA z hz) (b : L)
    have e : charA z hz (b : L) = z := by
      change lift _ _ (δ 1) = z
      rw [liftδ, zpow_one]
    rwa [e] at this

/-- The powers used by the character of `B`; the values at negative indices do not matter. -/
noncomputable def pw (z : ℂ) (n : ℤ) : ℂ := if 0 ≤ n then z ^ n.toNat else 0

lemma pwNorm {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℤ) : ‖pw z n‖ ≤ 1 := by
  unfold pw; split
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  · simp

/-- The character `a ↦ ∑ aₙ λⁿ` of `B` for `|λ| ≤ 1`. -/
noncomputable def charB (z : ℂ) (hz : ‖z‖ ≤ 1) : B →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap ((lift (pw z) (pwNorm hz)).toLinearMap ∘ₗ B.val.toLinearMap)
    (by
      change lift (pw z) (pwNorm hz) (δ 0) = 1
      rw [liftδ]; simp [pw])
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      set T := lift (pw z) (pwNorm hz) with hT
      change T (mulMap x y) = T x * T y
      have h1 : ∀ m, 0 ≤ m → T (shift m y) = pw z m * T y := fun m hm => by
        have : T (shift m y) = ∑' n, co y n • pw z (m + n) := by
          have : T.comp (shift m) = lift (fun n => pw z (m + n)) fun n => pwNorm hz _ :=
            mapExt fun n => by
              rw [ContinuousLinearMap.comp_apply, shift, liftδ, hT, liftδ, liftδ]
          exact congrArg (fun S : L →L[ℂ] ℂ => S y) this
        rw [this, hT, liftApply, ← tsum_mul_left]
        refine tsum_congr fun n => ?_
        rcases lt_or_ge n 0 with h | h
        · rw [hy n h]; simp
        · simp only [pw, ite_eq_left hm, ite_eq_left h, ite_eq_left (add_nonneg hm h), Int.toNat_add hm h,
            pow_add, smul_eq_mul]
          ring
      rw [mapMul, hT, liftApply (pw z) (pwNorm hz) x, ← tsum_mul_right]
      refine tsum_congr fun m => ?_
      rcases lt_or_ge m 0 with h | h
      · rw [hx m h]; simp
      · rw [← hT, h1 m h, smul_eq_mul, smul_eq_mul, mul_assoc])

/-- The spectrum in the subalgebra is the disc. -/
theorem smallSpectrum : spectrum ℂ b = Metric.closedBall 0 1 := by
  ext z
  rw [mem_closedBall_zero_iff]
  constructor
  · intro hz; exact (spectrum.norm_le_norm_of_mem hz).trans (normδ 1).le
  · intro hz
    have := AlgHom.apply_mem_spectrum (charB z hz) b
    have e : charB z hz b = z := by
      change lift (pw z) (pwNorm hz) (δ 1) = z
      rw [liftδ]; simp [pw]
    rwa [e] at this

/-- ana.banach-algebras.false-subalgebra.witness. The claim is false, the two spectra are the
circle and the disc, one inclusion always holds, and equality holds in C*-algebras for closed
subalgebras with adjoints. -/
theorem falseSubalgebra :
    (¬ ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
      (S : Subalgebra ℂ A), IsClosed (S : Set A) → ∀ x : S, spectrum ℂ x = spectrum ℂ (x : A)) ∧
    ((0 : ℂ) ∈ spectrum ℂ b ∧ (0 : ℂ) ∉ spectrum ℂ (b : L)) ∧
    spectrum ℂ (b : L) = Metric.sphere 0 1 ∧ spectrum ℂ b = Metric.closedBall 0 1 ∧
    (∀ (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
      (S : Subalgebra ℂ A) (x : S), spectrum ℂ (x : A) ⊆ spectrum ℂ x) ∧
    (∀ (A : Type*) [CStarAlgebra A] [Nontrivial A] (S : StarSubalgebra ℂ A),
      IsClosed (S : Set A) → ∀ x : S, spectrum ℂ x = spectrum ℂ (x : A)) := by
  refine ⟨fun h => ?_, ⟨inSmall, notLarge⟩, largeSpectrum, smallSpectrum, ?_, ?_⟩
  · exact notLarge (h L B closedB b ▸ inSmall)
  · intro A _ _ _ _ S x
    exact AlgHom.spectrum_apply_subset S.val x
  · intro A _ _ S hS x
    exact Calculus.sameSpectrum S hS x

end Arche.Lessons.BanachAlgebras.FalseSubalgebra
