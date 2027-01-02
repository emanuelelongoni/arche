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
  have sec : p.comp σ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact congrArg Prod.fst (e.apply_symm_apply (x, 0))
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
      refine ⟨n, hn, e.injective ?_⟩
      rw [map_zsmul, map_zero]
      exact Prod.ext (by simp [hx]) he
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
      exact congrArg Prod.fst (e.apply_symm_apply (0, b))
    · intro h
      exact ⟨(e x).2, e.injective ((e.apply_symm_apply (0, (e x).2)).trans
        (Prod.ext h.symm rfl))⟩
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

private def separate {ι : Type} (p : ι → Prop) [DecidablePred p] (d : ι → ℕ) :
    ((i : ι) → ZMod (d i)) ≃+
    ((i : {i // p i}) → ZMod (d i)) × ((i : {i // ¬p i}) → ZMod (d i)) :=
  { Equiv.piEquivPiSubtypeProd p (fun i => ZMod (d i)) with map_add' := fun _ _ => rfl }

private noncomputable def reorder {ι κ : Type} (d : κ → ℕ) (e : ι ≃ κ) :
    ((i : κ) → ZMod (d i)) ≃+ ((i : ι) → ZMod (d (e i))) :=
  { (Equiv.piCongrLeft (fun i => ZMod (d i)) e).symm with map_add' := fun _ _ => rfl }

/-- Separate the zero entries and discard the unit entries, keeping order. -/
private theorem collect_diagonal {n : ℕ} (D : Fin n → ℕ)
    (chain : ∀ i j, i ≤ j → D i ∣ D j)
    (E : G ≃ₗ[ℤ] ((i : Fin n) → ZMod (D i))) : Conclusion G := by
  classical
  let J := {i : Fin n // ¬ D i = 0}
  let d : J → ℕ := fun i => D i
  let S := {i : J // 1 < d i}
  let R := {i : J // ¬ 1 < d i}
  let Z := {i : Fin n // D i = 0}
  let e := Fintype.orderIsoFinOfCardEq S rfl
  let f := Fintype.orderIsoFinOfCardEq Z rfl
  have unit : Subsingleton ((i : R) → ZMod (d i)) := by
    refine ⟨fun x y => funext fun i => ?_⟩
    have h : d i = 1 := Nat.le_antisymm (not_lt.mp i.2) (Nat.one_le_iff_ne_zero.mpr i.val.2)
    have : Subsingleton (ZMod (d i)) := by rw [h]; infer_instance
    exact Subsingleton.elim _ _
  let : Unique ((i : R) → ZMod (d i)) := uniqueOfSubsingleton 0
  let a : ((i : Z) → ZMod (D i)) ≃+ (Fin (Fintype.card Z) → ℤ) :=
    (reorder (fun i : Z => D i) f.toEquiv).trans (AddEquiv.piCongrRight fun i => by
      change ZMod (D (f i)) ≃+ ℤ
      rw [(f i).property]
      exact AddEquiv.refl ℤ)
  let b := ((separate (fun i => 1 < d i) d).trans AddEquiv.prodUnique).trans
    (reorder (fun i : S => d i) e.toEquiv)
  exact transport G (d := fun i => d (e i)) (fun i => (e i).2)
    (fun i j h => chain _ _ (e.monotone h))
    (E.toAddEquiv.trans ((separate (fun i => D i = 0) D).trans
      (a.prodCongr b))).toIntLinearEquiv

/-- Present the group by generators and relation rows, take Smith form, and
read off the quotient. Entries beyond the last possible pivot count as zeros. -/
theorem diagonalise [Module.Finite ℤ G] : Conclusion G := by
  obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin' ℤ G
  obtain ⟨m, ψ, hψ⟩ := (Submodule.fg_iff_exists_fin_linearMap ℤ _).mp
    (show (ker φ).FG from .of_finite)
  let A := (LinearMap.toMatrix' ψ).transpose
  have rel : range A.vecMulLinear = ker φ := by
    have hp : A.vecMulLinear = ψ := by
      apply LinearMap.toMatrix'.injective
      rw [Matrix.toMatrix'_vecMulLinear, Matrix.transpose_transpose]
    rw [hp, hψ]
  have quot : Nonempty (G ≃ₗ[ℤ] ((Fin n → ℤ) ⧸ range A.vecMulLinear)) := by
    rw [rel]
    exact ⟨(quotKerEquivOfSurjective φ hφ).symm⟩
  obtain ⟨P,Q,d,hP,hQ,hchain,diag⟩ := Arche.Lessons.ModulesPid.Smith.byPrimeFactors A
  let D : Fin n → ℤ := fun j => if j.val < m then d j else 0
  have tail : ∀ j : Fin n, m ≤ j.val → D j = 0 := fun j h => by simp [D, not_lt.mpr h]
  have hc : ∀ i j, i ≤ j → (D i).natAbs ∣ (D j).natAbs := by
    intro i j h
    rw [Int.natAbs_dvd_natAbs]
    by_cases hj : j.val < m
    · simpa [D, hj, lt_of_le_of_lt (Fin.le_def.mp h) hj] using hchain i j h
    · rw [tail j (not_lt.mp hj)]
      exact dvd_zero _
  have eq : ∀ i j, (P * A * Q) i j = if i.val = j.val then D j else 0 := by
    intro i j
    rw [diag]
    split
    · next h => simp [D, h ▸ i.isLt]
    · rfl
  obtain ⟨e⟩ := Diagonal.readOff A P Q D hP hQ tail eq
  exact collect_diagonal G (fun i => (D i).natAbs) hc (quot.some.trans e)

end Arche.Lessons.Astra.AbelianSmithNormalForm1.Structure
