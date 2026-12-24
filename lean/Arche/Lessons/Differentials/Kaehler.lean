import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Tactic
import Arche.Lessons.Differentials.KaehlerSymbols
import Arche.Lessons.Differentials.SquareZero

/-!
# The module of differentials: fractions, and the certificate

Step 3 of `ring.differentials.kaehler.proof`: `S⁻¹W` has the universal property for `S⁻¹B` if `W`
has it for `B`. The certificate covers (a), (b) and (c) for the module `Omega A B` made of symbols;
`poly_equiv` and `fraction_equiv` are (b) and (c) for Mathlib's `Ω[B⁄A]`.
-/

namespace Arche.Lessons.Differentials.Kaehler

open Arche.Lessons.Differentials KaehlerSymbols

universe u v w m

section Fractions

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] (S : Submonoid B)

theorem mk_algebra_smul {W : Type w} [AddCommGroup W] [Module B W] (b : B) (y : W) (s : S) :
    algebraMap B (Localization S) b • LocalizedModule.mk y s = LocalizedModule.mk (b • y) s := by
  rw [algebraMap_smul, LocalizedModule.smul'_mk]

theorem mk_frac_smul {W : Type w} [AddCommGroup W] [Module B W] (b : B) (y : W) (s t : S) :
    Localization.mk b s • LocalizedModule.mk y t = LocalizedModule.mk (b • y) (s * t) :=
  LocalizedModule.mk_smul_mk b y s t

theorem mk_sub {W : Type w} [AddCommGroup W] [Module B W] (y z : W) (s : S) :
    LocalizedModule.mk (y - z) s = LocalizedModule.mk y s - LocalizedModule.mk z s := by
  have h (y : W) : LocalizedModule.mk y s =
      Localization.mk (1 : B) s • LocalizedModule.mkLinearMap S W y := by
    rw [LocalizedModule.mkLinearMap_apply, mk_frac_smul, one_smul, mul_one]
  rw [h, h, h, map_sub, smul_sub]

variable {W : Type v} [AddCommGroup W] [Module A W] [Module B W] [IsScalarTower A B W]

/-- The derivation of `S⁻¹B`: extend `b ↦ b/1 + ε (db/1)` from `B` to `S⁻¹B`. -/
theorem exists_fraction_derivation (δ : Derivation A B W) :
    ∃ D : Derivation A (Localization S) (LocalizedModule S W), ∀ (b : B) (s : S),
      D (Localization.mk b s) = LocalizedModule.mk ((s : B) • δ b - b • δ s) (s * s) := by
  let M := LocalizedModule S W
  let _ : Module (Localization S)ᵐᵒᵖ M :=
    Module.compHom _ ((RingHom.id (Localization S)).fromOpposite mul_comm)
  have : IsCentralScalar (Localization S) M := ⟨fun _ _ => rfl⟩
  let E := TrivSqZeroExt (Localization S) M
  let ψ₀ : B →ₐ[A] E := (TrivSqZeroExt.inlAlgHom A (Localization S) M).comp
    (IsScalarTower.toAlgHom A B (Localization S))
  let j : W →+ E := (TrivSqZeroExt.inrHom (Localization S) M).toAddMonoidHom.comp
    (LocalizedModule.mkLinearMap S W).toAddMonoidHom
  obtain ⟨ψ, hψ⟩ := SquareZero.exists_algHom_add ψ₀ j
    (fun b y => by
      change TrivSqZeroExt.inr (LocalizedModule.mk (b • y) 1) =
        TrivSqZeroExt.inl (algebraMap B (Localization S) b) *
          TrivSqZeroExt.inr (LocalizedModule.mk y 1)
      rw [TrivSqZeroExt.inl_mul_inr, mk_algebra_smul])
    (fun y y' => TrivSqZeroExt.inr_mul_inr _ _ _) δ
  have h1 (b : B) : (ψ b).fst = algebraMap B (Localization S) b := by
    rw [hψ]; exact add_zero _
  have h2 (b : B) : (ψ b).snd = LocalizedModule.mk (δ b) 1 := by
    rw [hψ]; exact zero_add _
  -- the image of `s` is invertible, with the inverse `1/s - ε ds/s²`
  have hu (s : S) : IsUnit (ψ s) := by
    have hinv : ψ s * (TrivSqZeroExt.inl (Localization.mk 1 s) +
        TrivSqZeroExt.inr (-LocalizedModule.mk (δ s) (s * s))) = 1 := by
      have hs : algebraMap B (Localization S) s * Localization.mk 1 s = 1 := by
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul,
          Localization.mk_self]
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [TrivSqZeroExt.fst_mul, h1, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, hs]; rfl
      · rw [TrivSqZeroExt.snd_mul, h1, h2, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, op_smul_eq_smul, smul_neg, mk_algebra_smul,
          mk_frac_smul, one_smul, mul_one,
          show LocalizedModule.mk ((s : B) • δ s) (s * s) = LocalizedModule.mk (δ s) s from
            LocalizedModule.mk_cancel_common_left s s _, neg_add_cancel]
        rfl
    exact IsUnit.of_mul_eq_one _ hinv
  let Ψ : Localization S →+* E := IsLocalization.lift (M := S) (g := (ψ : B →+* E)) hu
  have hΨ (b : B) : Ψ (algebraMap B (Localization S) b) = ψ b :=
    IsLocalization.lift_eq hu b
  have hfst (c : Localization S) : (Ψ c).fst = c := by
    have : (TrivSqZeroExt.fstHom A (Localization S) M).toRingHom.comp Ψ = RingHom.id _ :=
      IsLocalization.ringHom_ext S (RingHom.ext fun b => (congrArg _ (hΨ b)).trans (h1 b))
    exact RingHom.congr_fun this c
  have hbase (a : A) : (Ψ (algebraMap A (Localization S) a)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply A B (Localization S), hΨ, h2, δ.map_algebraMap,
      LocalizedModule.zero_mk]
  have hmul (x y : Localization S) : (Ψ (x * y)).snd = x • (Ψ y).snd + y • (Ψ x).snd := by
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, op_smul_eq_smul]
  let D : Derivation A (Localization S) M := Derivation.mk'
    { toFun := fun c => (Ψ c).snd
      map_add' := fun x y => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun a x => by
        rw [Algebra.smul_def, hmul, hbase, smul_zero, add_zero, algebraMap_smul]; rfl } hmul
  refine ⟨D, fun b s => ?_⟩
  -- the product of the image of `b` with the inverse
  have h3 : (algebraMap B (Localization S) s) • D (Localization.mk b s) =
      LocalizedModule.mk (δ b) 1 - Localization.mk b s • LocalizedModule.mk (δ s) 1 := by
    have h := D.leibniz (Localization.mk b s) (algebraMap B (Localization S) s)
    have hb : Localization.mk b s * algebraMap B (Localization S) s = algebraMap B _ b := by
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, mul_one, mul_comm b, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      exact ⟨1, by simp⟩
    have hD (b : B) : D (algebraMap B (Localization S) b) = LocalizedModule.mk (δ b) 1 :=
      (congrArg TrivSqZeroExt.snd (hΨ b)).trans (h2 b)
    rw [hb, hD, hD] at h
    rw [h, add_sub_cancel_left]
  have h4 : D (Localization.mk b s) = Localization.mk 1 s •
      (algebraMap B (Localization S) s • D (Localization.mk b s)) := by
    rw [← mul_smul, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one,
      Localization.mk_self, one_smul]
  rw [h4, h3, smul_sub, mk_frac_smul, mk_frac_smul, mk_frac_smul, one_smul, one_smul, mul_one,
    mk_sub, show LocalizedModule.mk ((s : B) • δ b) (s * s) = LocalizedModule.mk (δ b) s from
      LocalizedModule.mk_cancel_common_left s s _]

/-- **Step 3**: if `(W, δ)` has the universal property for `B`, then `S⁻¹W` has it for `S⁻¹B`. -/
theorem fraction_universal {δ : Derivation A B W} (hδ : IsUniversal.{u, v, v, m} δ)
    (D : Derivation A (Localization S) (LocalizedModule S W))
    (hD : ∀ (b : B) (s : S),
      D (Localization.mk b s) = LocalizedModule.mk ((s : B) • δ b - b • δ s) (s * s)) :
    IsUniversal.{u, v, v, m} D := by
  intro M' _ _ _ _ D'
  let _ : Module B M' := Module.compHom M' (algebraMap B (Localization S))
  have : IsScalarTower B (Localization S) M' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A B M' := IsScalarTower.of_algebraMap_smul fun a x => by
    rw [← algebraMap_smul (Localization S) (algebraMap A B a), ← IsScalarTower.algebraMap_apply,
      algebraMap_smul]
  -- `b ↦ D'(b/1)` is a derivation of `B`
  let D₁ : Derivation A B M' := Derivation.mk'
    (D'.toLinearMap ∘ₗ (IsScalarTower.toAlgHom A B (Localization S)).toLinearMap) fun x y => by
      change D' (algebraMap B _ (x * y)) = algebraMap B (Localization S) x • D' (algebraMap B _ y) +
        algebraMap B (Localization S) y • D' (algebraMap B _ x)
      rw [map_mul, D'.leibniz]
  obtain ⟨l₁, h₁, hu₁⟩ := hδ M' D₁
  have h₁' (b : B) : l₁ (δ b) = D' (algebraMap B _ b) := h₁ b
  have hS (s : S) : Localization.mk 1 s * algebraMap B (Localization S) s = 1 := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul,
      Localization.mk_self]
  -- the elements of `S` act on `M'` by invertible maps
  have hunit (s : S) : IsUnit (algebraMap B (Module.End B M') s) := by
    rw [Module.End.isUnit_iff]
    refine ⟨fun x y hxy => ?_, fun x => ⟨Localization.mk 1 s • x, ?_⟩⟩
    · have h : algebraMap B (Localization S) s • x = algebraMap B (Localization S) s • y := hxy
      have h' := congrArg (Localization.mk 1 s • ·) h
      simpa only [← mul_smul, hS, one_smul] using h'
    · change algebraMap B (Localization S) s • (Localization.mk 1 s • x) = x
      rw [← mul_smul, mul_comm, hS, one_smul]
  let l₂ : LocalizedModule S W →ₗ[B] M' := LocalizedModule.lift S l₁ hunit
  have h₂ (y : W) : l₂ (LocalizedModule.mk y 1) = l₁ y :=
    LinearMap.congr_fun (LocalizedModule.lift_comp S l₁ hunit) y
  let l : LocalizedModule S W →ₗ[Localization S] M' :=
    l₂.extendScalarsOfIsLocalization S (Localization S)
  have hl (y : W) : l (LocalizedModule.mk y 1) = l₁ y := h₂ y
  have hl' (y : W) (s : S) : l (LocalizedModule.mk y s) = Localization.mk 1 s • l₁ y := by
    rw [← hl, ← map_smul, mk_frac_smul, one_smul, mul_one]
  refine ⟨l, fun c => ?_, fun k hk => LinearMap.ext fun t => ?_⟩
  · induction c using Localization.induction_on with
    | H x =>
      obtain ⟨b, s⟩ := x
      -- `D'(b/1) = s D'(b/s) + (b/s) D'(s/1)`
      have hb : algebraMap B (Localization S) s * Localization.mk b s = algebraMap B _ b := by
        rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
          Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩
      have h := D'.leibniz (algebraMap B (Localization S) s) (Localization.mk b s)
      rw [hb] at h
      have e : Localization.mk 1 (s * s) = Localization.mk 1 s * Localization.mk (1 : B) s := by
        rw [Localization.mk_mul, one_mul]
      have e' : Localization.mk b s = Localization.mk 1 s * algebraMap B (Localization S) b := by
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
      rw [hD, hl', map_sub, map_smul, map_smul, h₁', h₁', h,
        ← algebraMap_smul (Localization S) (s : B), ← algebraMap_smul (Localization S) b, e]
      have hc : Localization.mk (1 : B) s * Localization.mk 1 s *
          (algebraMap B (Localization S) s * algebraMap B (Localization S) s) = 1 := by
        linear_combination (Localization.mk (1 : B) s * algebraMap B (Localization S) s + 1) * hS s
      have hc' : Localization.mk (1 : B) s * Localization.mk 1 s *
          (algebraMap B (Localization S) s * Localization.mk b s) =
          Localization.mk (1 : B) s * Localization.mk 1 s * algebraMap B (Localization S) b := by
        rw [hb]
      rw [smul_add, smul_sub, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul,
        ← mul_smul, mul_assoc _ _ (algebraMap B (Localization S) (s : B)),
        mul_assoc _ _ (Localization.mk b s), hc, hc', one_smul, add_sub_cancel_right]
  · have hk₁ : (k.restrictScalars B).comp (LocalizedModule.mkLinearMap S W) = l₁ := by
      refine hu₁ _ fun b => ?_
      have := hk (Localization.mk b 1)
      rw [hD] at this
      simp only [Submonoid.coe_one, one_smul, Derivation.map_one_eq_zero, smul_zero, sub_zero,
        mul_one] at this
      exact this.trans (by rw [Localization.mk_one_eq_algebraMap]; rfl)
    induction t using LocalizedModule.induction_on with
    | h y s =>
      have h5 : k (LocalizedModule.mk y 1) = l₁ y := LinearMap.congr_fun hk₁ y
      rw [hl', ← h5, ← map_smul, mk_frac_smul, one_smul, mul_one]

/-- Part (c) for Mathlib's `Ω[B⁄A]`. -/
theorem fraction_equiv : ∃ e : (Ω[Localization S⁄A]) ≃ₗ[Localization S] LocalizedModule S (Ω[B⁄A]),
    ∀ (b : B) (s : S), e (KaehlerDifferential.D A (Localization S) (Localization.mk b s)) =
      LocalizedModule.mk ((s : B) • KaehlerDifferential.D A B b -
        b • KaehlerDifferential.D A B s) (s * s) := by
  obtain ⟨D, hD⟩ := exists_fraction_derivation S (KaehlerDifferential.D A B)
  obtain ⟨e, he⟩ := (fraction_universal S isUniversal_D D hD).equiv
  exact ⟨e, fun b s => by rw [he, hD]⟩

end Fractions

/-- The certificate of `ring.differentials.kaehler.proof`: parts (a), (b) and (c). -/
theorem certificate :
    (∀ (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B],
      IsUniversal.{u, v, v, m} (d A B) ∧
      Submodule.span B (Set.range (d A B)) = ⊤ ∧
      ∀ (W : Type v) [AddCommGroup W] [Module A W] [Module B W] [IsScalarTower A B W]
        (δ : Derivation A B W), IsUniversal.{u, v, v, v} δ →
        ∃! e : Omega A B ≃ₗ[B] W, ∀ b, e (d A B b) = δ b) ∧
    (∀ (A : Type u) [CommRing A] (n : ℕ) (J : Type w) (f : J → MvPolynomial (Fin n) A),
      ∃! e : Omega A (PolyQuot f) ≃ₗ[PolyQuot f] PolyOmega f, ∀ g : MvPolynomial (Fin n) A,
        e (d A (PolyQuot f) (Ideal.Quotient.mk _ g)) =
          ∑ i, Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPolynomial.pderiv i g) • dx f i) ∧
    (∀ (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] (S : Submonoid B),
      ∃! e : Omega A (Localization S) ≃ₗ[Localization S] LocalizedModule S (Omega A B),
        ∀ (b : B) (s : S), e (d A (Localization S) (Localization.mk b s)) =
          LocalizedModule.mk ((s : B) • d A B b - b • d A B s) (s * s)) := by
  refine ⟨fun A B _ _ _ => ⟨universal A B, span_d A B, fun W _ _ _ _ δ hδ =>
    (universal A B).existsUnique_equiv hδ⟩, fun A _ n J f => ?_, fun A B _ _ _ S => ?_⟩
  · obtain ⟨dW, hdW, hu⟩ := poly_universal f
    obtain ⟨e, he, hue⟩ := (universal A (PolyQuot f)).existsUnique_equiv hu
    refine ⟨e, fun g => (he _).trans (hdW g), fun e' he' => hue e' fun b => ?_⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (he' g).trans (hdW g).symm
  · obtain ⟨D, hD⟩ := exists_fraction_derivation S (d A B)
    obtain ⟨e, he, hue⟩ := (universal A (Localization S)).existsUnique_equiv
      (fraction_universal S (universal A B) D hD)
    refine ⟨e, fun b s => (he _).trans (hD b s), fun e' he' => hue e' fun c => ?_⟩
    induction c using Localization.induction_on with
    | H x => exact (he' x.1 x.2).trans (hD x.1 x.2).symm

end Arche.Lessons.Differentials.Kaehler
