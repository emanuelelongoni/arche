import Mathlib

namespace Arche.Lessons.Astra.LinearProjectiveLine1.Basis
open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization
noncomputable section

abbrev V (F : Type*) := Fin 2 → F
abbrev Triple (F : Type*) [Field F] := Fin 3 ↪ ℙ F (V F)
abbrev B (F : Type*) [Field F] := Module.Basis (Fin 2) F (V F)

variable {F : Type*} [Field F]

def Rep (x : V F) (l : ℙ F (V F)) := ∃ h, Projectivization.mk F x h = l
def Adapted (T : Triple F) (b : B F) :=
  Rep (b 0) (T 0) ∧ Rep (b 1) (T 1) ∧ Rep (b 0 + b 1) (T 2)

lemma rescale (p : ℙ F (V F)) (a : Fˣ) : Rep (a • p.rep) p := by
  refine ⟨(smul_ne_zero_iff_ne a).mpr p.rep_ne_zero, ?_⟩
  exact ((Projectivization.mk_eq_mk_iff F _ _ _ p.rep_ne_zero).mpr ⟨a,rfl⟩).trans p.mk_rep

lemma adapted (T : Triple F) : ∃ b, Adapted T b := by
  have hi : LinearIndependent F ![(T 0).rep, (T 1).rep] :=
    Projectivization.linearIndependent_pair_iff_ne.mpr (T.injective.ne (by decide))
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by simp [V])
  have hb : ⇑b = ![(T 0).rep, (T 1).rep] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let w := (T 2).rep
  let a := b.repr w
  have hw : a 0 • (T 0).rep + a 1 • (T 1).rep = w := by
    have h := b.sum_repr w
    rw [Fin.sum_univ_two, hb] at h
    exact h
  have hn (i : Fin 3) (h : 2 ≠ i) (c : F) (hc : c • (T i).rep = w) : False := by
    have e := (Projectivization.mk_eq_mk_iff' F w _ (T 2).rep_ne_zero (T i).rep_ne_zero).mpr ⟨c,hc⟩
    exact h (T.injective ((T 2).mk_rep.symm.trans (e.trans (T i).mk_rep)))
  have ha : ∀ i, a i ≠ 0 := by
    intro i he
    fin_cases i
    · change a 0 = 0 at he
      exact hn 1 (by decide) (a 1) (by simpa [he] using hw)
    · change a 1 = 0 at he
      exact hn 0 (by decide) (a 0) (by simpa [he] using hw)
  let u := fun i => Units.mk0 (a i) (ha i)
  refine ⟨b.unitsSMul u, ?_⟩
  unfold Adapted
  simp only [Module.Basis.unitsSMul_apply,hb]
  refine ⟨rescale _ (u 0), rescale _ (u 1), ?_⟩
  change Rep (a 0 • (T 0).rep + a 1 • (T 1).rep) (T 2)
  rw [hw]
  exact ⟨(T 2).rep_ne_zero, (T 2).mk_rep⟩

lemma proportional {x y : V F} {l : ℙ F (V F)} (hx : Rep x l) (hy : Rep y l) :
    ∃ u : Fˣ, u • x = y := by
  obtain ⟨h,rfl⟩ := hx
  obtain ⟨k,e⟩ := hy
  exact (Projectivization.mk_eq_mk_iff F _ _ k h).mp e

lemma common {T : Triple F} {b c : B F} (h : Adapted T b) (k : Adapted T c) :
    ∃ u : Fˣ, ∀ i, u • b i = c i := by
  obtain ⟨a,ha⟩ := proportional h.1 k.1
  obtain ⟨d,hd⟩ := proportional h.2.1 k.2.1
  obtain ⟨u,hu⟩ := proportional h.2.2 k.2.2
  rw [← ha, ← hd] at hu
  have h0 := congrArg (fun x => b.repr x 0) hu
  have h1 := congrArg (fun x => b.repr x 1) hu
  simp [Units.smul_def] at h0 h1
  have ea : u = a := Units.ext h0
  have ed : u = d := Units.ext h1
  subst a d
  exact ⟨u, fun i => by fin_cases i; exact ha; exact hd⟩

def act : GL (Fin 2) F ≃* (V F ≃ₗ[F] V F) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv F _)

open Matrix.ProjGenLinGroup (mk)

lemma push (g : GL (Fin 2) F) {v : V F} {x : ℙ F (V F)} (h : Rep v x) :
    Rep (act g v) (mk g • x) := by
  obtain ⟨hv,rfl⟩ := h
  exact ⟨(smul_ne_zero_iff_ne g).mpr hv,rfl⟩

lemma transport (g : GL (Fin 2) F) {T : Triple F} {b : B F} (h : Adapted T b) :
    Adapted (mk g • T) (b.map (act g)) := by
  unfold Adapted
  simp only [Module.Basis.map_apply, ← map_add]
  exact ⟨push g h.1, push g h.2.1, push g h.2.2⟩

lemma determined {T U : Triple F} {b : B F} (h : Adapted T b) (k : Adapted U b) :
    T = U := by
  have un {x : V F} {l m : ℙ F (V F)} (a : Rep x l) (d : Rep x m) : l = m :=
    a.choose_spec.symm.trans d.choose_spec
  ext i
  fin_cases i
  · exact un h.1 k.1
  · exact un h.2.1 k.2.1
  · exact un h.2.2 k.2.2

theorem certificate (T U : Triple F) : ∃! g : PGL(2, F), g • T = U := by
  obtain ⟨b,hb⟩ := adapted T
  obtain ⟨c,hc⟩ := adapted U
  let g := act.symm (b.equiv c (Equiv.refl _))
  have hg : b.map (act g) = c := by
    ext i
    simp [g]
  have ht : mk g • T = U := determined (transport g hb) (hg.symm ▸ hc)
  refine ⟨mk g, ht, ?_⟩
  intro p hp
  obtain ⟨a,rfl⟩ := ProjGenLinGroup.mk_surjective p
  have h := transport a hb
  rw [hp] at h
  obtain ⟨u,hu⟩ := common hc h
  symm
  refine ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨u, act.injective ?_⟩
  apply LinearEquiv.toLinearMap_injective
  apply b.ext
  intro i
  change act (g * GeneralLinearGroup.scalar _ u) (b i) = act a (b i)
  rw [map_mul, mul_apply_eq_comp]
  have hs : act (GeneralLinearGroup.scalar _ u) (b i) = (u : F) • b i := by
    change (GeneralLinearGroup.scalar (Fin 2) u).val *ᵥ b i = _
    simp
  rw [hs,map_smul, ← Module.Basis.map_apply, hg]
  exact hu i

end
end Arche.Lessons.Astra.LinearProjectiveLine1.Basis
