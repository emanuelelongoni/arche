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
    · exact hn 1 (by decide) (a 1) (by simpa [he] using hw)
    · exact hn 0 (by decide) (a 0) (by simpa [he] using hw)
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
  simp [Units.smul_def, Finsupp.single_apply] at h0 h1
  subst a d
  exact ⟨u, fun i => by fin_cases i; exact ha; exact hd⟩
