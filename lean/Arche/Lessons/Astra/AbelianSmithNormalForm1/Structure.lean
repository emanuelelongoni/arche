import Arche.Lessons.CertFour.AbFinite.InvariantFactors
import Arche.Lessons.Astra.AbelianSmithNormalForm1.Diagonal

set_option autoImplicit false

namespace Arche.Lessons.Astra.AbelianSmithNormalForm1.Structure

open Submodule LinearMap
open Arche.Lessons.CertFour.AbFinite.InvariantFactors

universe u
variable (G : Type u) [AddCommGroup G]


/-- The two conclusions, including the identification of both invariants. -/
def Conclusion : Prop :=
  Finite (torsion ℤ G) ∧
  (∀ H : Submodule ℤ G, IsCompl (torsion ℤ G) H →
    Nonempty (H ≃ₗ[ℤ] (G ⧸ torsion ℤ G))) ∧
  ∃ (F : Submodule ℤ G) (s r : ℕ) (d : Fin r → ℕ),
    IsCompl (torsion ℤ G) F ∧ Nonempty (F ≃ₗ[ℤ] (Fin s → ℤ)) ∧
    s = Module.finrank ℤ (G ⧸ torsion ℤ G) ∧
    (∀ i, 1 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
    Nonempty (torsion ℤ G ≃+ ((i : Fin r) → ZMod (d i))) ∧
    Nonempty (G ≃+ (Fin s → ℤ) × ((i : Fin r) → ZMod (d i)))

private theorem section_compl {V : Type*} [AddCommGroup V]
    (p : G →ₗ[ℤ] V) (σ : V →ₗ[ℤ] G) (h : p.comp σ = LinearMap.id) :
    IsCompl (ker p) (range σ) := by
  have sec : ∀ x, p (σ x) = x := fun x => DFunLike.congr_fun h x
  apply IsCompl.of_eq
  · refine eq_bot_iff.mpr ?_
    rintro _ ⟨hx, x, rfl⟩
    have he := (sec x).symm.trans (LinearMap.mem_ker.mp hx)
    simp [he]
  · apply eq_top_iff.mpr
    intro x _
    exact Submodule.mem_sup.mpr ⟨x - σ (p x), by simp [sec], σ (p x),
      ⟨p x, rfl⟩, sub_add_cancel _ _⟩

private theorem finish {F : Submodule ℤ G} {s r : ℕ} {d : Fin r → ℕ}
    (hfin : Finite (torsion ℤ G)) (hF : IsCompl (torsion ℤ G) F)
    (free : F ≃ₗ[ℤ] (Fin s → ℤ)) (hd : ∀ i, 1 < d i)
    (chain : ∀ i j, i ≤ j → d i ∣ d j)
    (e : torsion ℤ G ≃+ ((i : Fin r) → ZMod (d i))) : Conclusion G := by
  refine ⟨hfin, fun H h => ⟨(quotientEquivOfIsCompl _ H h).symm⟩,
    F, s, r, d, hF, ⟨free⟩, ?_, hd, chain, ⟨e⟩, ⟨?_⟩⟩
  · simpa using ((quotientEquivOfIsCompl _ F hF).trans free).finrank_eq.symm
  · exact (prodEquivOfIsCompl F _ hF.symm).symm.toAddEquiv.trans
      (free.toAddEquiv.prodCongr e)

/-- Split the torsion quotient map and use the finite invariant-factor theorem. -/
theorem split_off [Module.Finite ℤ G] : Conclusion G := by
  let T := torsion ℤ G
  have : Finite T := Module.finite_of_fg_torsion T torsion_isTorsion
  let b := (Module.finBasis ℤ (G ⧸ T)).equivFun
  obtain ⟨σ, hσ⟩ := T.mkQ.exists_rightInverse_of_surjective (range_eq_top.mpr T.mkQ_surjective)
  have hF : IsCompl T (range σ) := by
    simpa using section_compl G T.mkQ σ hσ
  obtain ⟨r, d, hd, hc, ⟨e⟩⟩ := exists_chain (Multiplicative T)
  exact finish G ‹Finite T› hF ((quotientEquivOfIsCompl T _ hF).symm.trans b) hd hc
    (AddEquiv.toMultiplicative.symm
      (e.trans (MulEquiv.piMultiplicative (fun i => ZMod (d i))).symm))

/-- Pull the coordinate copies back across a decomposition. Only the second has torsion. -/
private theorem transport {s r : ℕ} {d : Fin r → ℕ}
    (hd : ∀ i, 1 < d i) (chain : ∀ i j, i ≤ j → d i ∣ d j)
    (e : G ≃ₗ[ℤ] (Fin s → ℤ) × ((i : Fin r) → ZMod (d i))) : Conclusion G := by
  let V := Fin s → ℤ
  let B := (i : Fin r) → ZMod (d i)
  have : ∀ i, NeZero (d i) := fun i => ⟨(Nat.zero_lt_of_lt (hd i)).ne'⟩
  have : Finite B := inferInstanceAs (Finite ((i : Fin r) → ZMod (d i)))
  let p := (LinearMap.fst ℤ V B).comp e.toLinearMap
  let σ := e.symm.toLinearMap.comp (LinearMap.inl ℤ V B)
  let τ := e.symm.toLinearMap.comp (LinearMap.inr ℤ V B)
  have sec : p.comp σ = LinearMap.id := by ext; simp [p, σ]
  have hk : ker p = torsion ℤ G := by
    ext x
    rw [LinearMap.mem_ker]
    change (e x).1 = 0 ↔ x ∈ (torsion ℤ G).toAddSubgroup
    rw [torsion_int]
    change _ ↔ IsOfFinAddOrder x
    rw [isOfFinAddOrder_iff_zsmul_eq_zero]
    constructor
    · intro hx
      obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp
        (isOfFinAddOrder_of_finite (e x).2)
      exact ⟨n, hn, e.injective (by rw [map_zsmul, map_zero]; exact Prod.ext
        (by simp [hx]) he)⟩
    · rintro ⟨n, hn, he⟩
      have h := congrArg (fun y => (e y).1) he
      simp only [map_zsmul, Prod.smul_fst, map_zero, Prod.fst_zero] at h
      exact (smul_eq_zero.mp h).resolve_left hn
  have hτ : range τ = torsion ℤ G := by
    rw [← hk]
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨b, rfl⟩
      simp [p, τ]
    · intro h
      exact ⟨(e x).2, e.injective (by simpa [τ] using
        (Prod.ext (show (0 : V) = (e x).1 from h.symm) (rfl : (e x).2 = (e x).2)))⟩
  have ht : Function.Injective τ := by
    intro x y h
    exact congrArg Prod.snd (e.symm.injective h)
  have hs : Function.Injective σ :=
    Function.LeftInverse.injective (show Function.LeftInverse p σ from
      fun x => DFunLike.congr_fun sec x)
  let E := (LinearEquiv.ofInjective τ ht).trans (LinearEquiv.ofEq _ _ hτ)
  have hF := section_compl G p σ sec
  rw [hk] at hF
  exact finish G (Finite.of_equiv B E.toEquiv) hF (LinearEquiv.ofInjective σ hs).symm
    hd chain E.symm.toAddEquiv
