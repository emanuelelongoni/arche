import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Shared

namespace Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Global
noncomputable section

open Set Function Filter Metric Real
open scoped Topology
open Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1 Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Shared
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1
open Complex (I)

variable {C : ℝ → Mat} {x y : ℝ → ℂ}

def RightHalf (C : ℝ → Mat) (x : ℝ → ℂ) :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (C t (x t)) (Ici 0) t

theorem forward (h : Continuous C) (v : ℂ) :
    ∃ x : ℝ → ℂ, x 0 = v ∧ RightHalf C x ∧
      ∀ y, y 0 = v → RightHalf C y → EqOn y x (Ici 0) := by
  have sp : Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared.span 0 ⊤ = Ici 0 := by
    ext x; simp [Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared.span]
  obtain ⟨x,hx,e,u⟩ := Linear.global (WithTop.coe_lt_top 0) h.continuousOn
    (continuousOn_const (c := (0:ℂ))) v
  rw [sp] at hx u
  refine ⟨x,e,fun t ht => ?_,fun y hy a => u y ⟨mapsTo_univ _ _,?_⟩ hy⟩
  · simpa [Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared.affine] using hx.deriv t ht
  · intro t ht
    simpa [Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared.affine] using a t ht

def rev (C : ℝ → Mat) (t : ℝ) := -C (-t)
lemma reverse {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt x (C (-t) (x (-t))) S (-t)) :
    HasDerivWithinAt (fun s => x (-s)) (rev C t (x (-t))) ((fun s : ℝ => -s) ⁻¹' S) t := by
  have d := HasDerivWithinAt.scomp (g₁ := x) (h := fun s : ℝ => -s) t h
    (hasDerivAt_neg t).hasDerivWithinAt (show MapsTo (fun s : ℝ => -s)
      ((fun s : ℝ => -s) ⁻¹' S) S from fun _ hs => hs)
  rw [neg_smul,one_smul] at d
  exact d

theorem backward (h : Continuous C) (v : ℂ) :
    ∃ x : ℝ → ℂ, x 0 = v ∧ ∀ t : ℝ, t ≤ 0 → HasDerivWithinAt x (C t (x t)) (Iic 0) t := by
  have hc : Continuous (rev C) := by unfold rev; fun_prop
  obtain ⟨z,e,hz,_⟩ := forward hc v
  refine ⟨fun t => z (-t),by simp [e],fun t ht => ?_⟩
  have a := reverse (C := rev C) (t := t) (hz (-t) (neg_nonneg.mpr ht))
  have b : ((fun s : ℝ => -s) ⁻¹' Ici 0) = Iic 0 := by ext; simp
  simpa only [b,rev,neg_neg] using a

theorem full (h : Continuous C) (v : ℂ) :
    ∃ z, z 0 = v ∧ System C z := by
  obtain ⟨f,e,hf,_⟩ := forward h v
  obtain ⟨g,l,hg⟩ := backward h v
  let z := fun t => if 0 ≤ t then f t else g t
  have a : EqOn z f (Ici 0) := fun t ht => ite_eq_left ht
  have b : EqOn z g (Iic 0) := by
    intro t ht
    rcases (show t ≤ 0 from ht).eq_or_lt with rfl|u
    · simp [z,e,l]
    · exact ite_eq_right u.not_ge
  have right (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt z (C t (z t)) (Ici 0) t := by
    rw [a ht]
    exact (hf t ht).congr a (a ht)
  have left (t : ℝ) (ht : t ≤ 0) : HasDerivWithinAt z (C t (z t)) (Iic 0) t := by
    rw [b ht]
    exact (hg t ht).congr b (b ht)
  refine ⟨z,(a (mem_Ici.mpr le_rfl)).trans e,fun t => ?_⟩
  rcases lt_trichotomy t 0 with lt|rfl|gt
  · exact (left _ lt.le).hasDerivAt (Iic_mem_nhds lt)
  · have u := (left 0 le_rfl).union (right 0 le_rfl)
    rwa [Iic_union_Ici,hasDerivWithinAt_univ] at u
  · exact (right _ gt.le).hasDerivAt (Ici_mem_nhds gt)

lemma right_unique (h : Continuous C) (a : System C x) (b : System C y) (e : x 0 = y 0) :
    EqOn x y (Ici 0) := by
  obtain ⟨_,_,_,u⟩ := forward h (y 0)
  exact (u x e (fun t _ => (a t).hasDerivWithinAt)).trans
    (u y rfl (fun t _ => (b t).hasDerivWithinAt)).symm

lemma backwards {x : ℝ → ℂ} (a : System C x) : System (rev C) (fun s => x (-s)) := by
  intro t
  have d := (a (-t)).scomp (h := fun s : ℝ => -s) t (hasDerivAt_neg t)
  rw [neg_smul,one_smul] at d
  exact d

theorem unique (h : Continuous C) (a : System C x) (b : System C y) (e : x 0 = y 0) : x = y := by
  funext t
  rcases le_total 0 t with d|d
  · exact right_unique h a b e d
  have hc : Continuous (rev C) := by unfold rev; fun_prop
  have r := right_unique hc (backwards a) (backwards b) (by simpa using e)
  simpa using r (x := -t) (neg_nonneg.mpr d)

theorem exists_matrix (h : Continuous C) : ∃ X, MatrixSolution C X := by
  obtain ⟨f,e,hf⟩ := full h 1
  obtain ⟨g,l,hg⟩ := full h I
  let c := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ ℂ Complex.reCLM
  let d := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ ℂ Complex.imCLM
  refine ⟨fun t => cols (f t) (g t),?_,fun t => ?_⟩
  · change cols (f 0) (g 0) = 1
    rw [e,l]
    exact mat_ext (col_one _ _) (col_I _ _)
  · have u := c.hasFDerivAt.comp_hasDerivAt t (hf t)
    have v := d.hasFDerivAt.comp_hasDerivAt t (hg t)
    refine (u.add v).congr_deriv ?_
    change cols (C t (f t)) (C t (g t)) = _
    apply mat_ext <;> simp

open scoped Classical in
def X (q : ℝ → ℝ) : ℝ → Mat :=
  if h : Continuous q then (exists_matrix (law_cont h)).choose else fun _ => 1

variable {q : ℝ → ℝ}

theorem matrix (h : Continuous q) : MatrixSolution (law q) (X q) := by
  rw [X,dite_eq_left h]
  exact (exists_matrix (law_cont h)).choose_spec

theorem representation (h : Continuous q) {x' : ℝ → ℝ} (s : Solution q x') (t : ℝ) :
    state x' t = X q t (state x' 0) :=
  congrFun (unique (law_cont h) (to_system s) ((matrix h).apply _) (by simp [(matrix h).1])) t

theorem shift (h : Continuous q) {T : ℝ} (p : Periodic q T) (t : ℝ) :
    X q (t+T) = X q t * X q T := by
  apply ContinuousLinearMap.ext
  intro v
  have a : System (law q) (fun u => X q (u+T) v) := by
    intro u
    have d := (((matrix h).apply v) (u+T)).scomp u ((hasDerivAt_id' u).add_const T)
    simpa [law,p u,Function.comp_def] using d
  exact congrFun (unique (law_cont h) a ((matrix h).apply (X q T v))
    (by simp [(matrix h).1])) t

end
end Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Global
