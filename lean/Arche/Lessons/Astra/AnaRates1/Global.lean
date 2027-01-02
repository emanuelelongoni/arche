import Mathlib

namespace Arche.Lessons.Astra.AnaRates1.Global

open Set Metric Filter Topology
open scoped NNReal

variable {K : ℝ≥0}

private abbrev P := ℝ × ℝ
private def Sol (V : P → P) (y : ℝ → P) (S : Set ℝ) :=
  ∀ t ∈ S, HasDerivAt y (V (y t)) t

private lemma uniform {V : P → P} (hv : LipschitzWith K V) :
    ∃ r : ℝ, 0 < r ∧ ∀ (s : ℝ) (p : P), ∃ y, y s = p ∧ Sol V y (Ioo (s-r) (s+r)) := by
  let r : ℝ := 1 / (K+1 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, hr, fun s p => ?_⟩
  let a := ‖V p‖₊
  let t₀ : Icc (s-r) (s+r) := ⟨s, by constructor <;> linarith⟩
  have pl : IsPicardLindelof (fun _ => V) t₀ p a 0 ((K+1)*a) K := by
    refine ⟨fun _ _ => hv.lipschitzOnWith, fun _ _ => continuousOn_const, ?_, ?_⟩
    · intro _ _ x hx
      have h := (hv.dist_le_mul x p).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) K.coe_nonneg)
      rw [dist_eq_norm] at h
      push_cast
      change ‖V x‖ ≤ ((K:ℝ)+1)*‖V p‖
      change ‖V x-V p‖ ≤ (K:ℝ)*‖V p‖ at h
      linarith [norm_le_norm_sub_add (V x) (V p)]
    · simp [t₀, r]
      field_simp
      linarith
  obtain ⟨y,e,d⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨y,e,fun t ht => (d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

private lemma agree {V : P → P} (hv : LipschitzWith K V) {a b c d s : ℝ}
    {y z : ℝ → P} (hy : Sol V y (Ioo a b)) (hz : Sol V z (Ioo c d))
    (hs : s ∈ Ioo a b) (hs' : s ∈ Ioo c d) (e : y s = z s) :
    EqOn y z (Ioo a b ∩ Ioo c d) := by
  rw [Ioo_inter_Ioo]
  refine ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => univ)
    (fun _ _ => hv.lipschitzOnWith) ?_ (fun t ht => ⟨hy t ?_, mem_univ _⟩)
    (fun t ht => ⟨hz t ?_, mem_univ _⟩) e
  · rw [← Ioo_inter_Ioo]
    exact ⟨hs, hs'⟩
  · rw [← Ioo_inter_Ioo] at ht
    exact ht.1
  · rw [← Ioo_inter_Ioo] at ht
    exact ht.2

private lemma transfer {V : P → P} {y z : ℝ → P} {a b t : ℝ}
    (hy : Sol V y (Ioo a b)) (e : EqOn z y (Ioo a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt z (V (z t)) t := by
  rw [e ht]
  exact (hy t ht).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
    (fun _ hu => e hu))

private lemma globalSol {V : P → P} (hv : LipschitzWith K V) (p : P) :
    ∃ y : ℝ → P, y 0 = p ∧ ∀ t, HasDerivAt y (V (y t)) t := by
  classical
  obtain ⟨r,hr,start⟩ := uniform hv
  let S : Set ℝ := {t | ∃ (y : ℝ → P) (a b : ℝ), (0:ℝ) ∈ Ioo a b ∧ t ∈ Ioo a b ∧
    y 0 = p ∧ Sol V y (Ioo a b)}
  have zero : (0:ℝ) ∈ S := by
    obtain ⟨y,e,h⟩ := start 0 p
    have hz : (0:ℝ) ∈ Ioo (0-r) (0+r) := by constructor <;> linarith
    exact ⟨y,_,_,hz,hz,e,h⟩
  have grow (s : ℝ) (hs : s ∈ S) : ball s r ⊆ S := by
    obtain ⟨y,a,b,h0,h1,e,h⟩ := hs
    obtain ⟨z,f,g⟩ := start s (y s)
    have h2 : s ∈ Ioo (s-r) (s+r) := by constructor <;> linarith
    let u := (Ioo a b).piecewise y z
    have left : EqOn u y (Ioo a b) := piecewise_eqOn _ _ _
    have right : EqOn u z (Ioo (s-r) (s+r)) := by
      intro t ht
      by_cases m : t ∈ Ioo a b
      · exact (left m).trans (agree hv h g h1 h2 f.symm ⟨m,ht⟩)
      · exact piecewise_eq_of_notMem _ _ _ m
    intro t ht
    have ht' : t ∈ Ioo (s-r) (s+r) := by
      rw [mem_ball, Real.dist_eq, abs_lt] at ht
      constructor <;> linarith
    refine ⟨u,min a (s-r),max b (s+r),?_,?_,(left h0).trans e,?_⟩
    all_goals rw [← Ioo_union_Ioo' (h2.1.trans h1.2) (h1.1.trans h2.2)]
    · exact Or.inl h0
    · exact Or.inr ht'
    · intro i hi
      exact hi.elim (transfer h left) (transfer g right)
  have op : IsOpen S := Metric.isOpen_iff.mpr fun s hs => ⟨r,hr,grow s hs⟩
  have cl : IsClosed S := isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun s hs =>
    ⟨r,hr, fun t ht h => hs (grow t h (mem_ball_comm.mp ht))⟩)
  have all : ∀ t, t ∈ S := fun t => (IsClopen.eq_univ ⟨cl,op⟩ ⟨0,zero⟩).symm ▸ mem_univ t
  unfold S at all
  simp only [mem_ofPred_eq] at all
  choose y a b h0 h1 e h using all
  refine ⟨fun t => y t t, e 0, fun t => transfer (h t) ?_ (h1 t)⟩
  exact fun s hs => agree hv (h s) (h t) (h0 s) (h0 t) ((e s).trans (e t).symm) ⟨h1 s,hs⟩

private lemma lip {F : ℝ → ℝ} (hf : LipschitzWith K F) :
    LipschitzWith (max 1 (K*1)) (fun p : P => (p.2,-F p.1)) :=
  LipschitzWith.prod_snd.prodMk (hf.neg.comp LipschitzWith.prod_fst)

lemma motion {F : ℝ → ℝ} (hf : LipschitzWith K F) (h : ℝ) :
    ∃ x v : ℝ → ℝ, x 0 = h ∧ v 0 = 0 ∧ (∀ t, HasDerivAt x (v t) t) ∧
      (∀ t, HasDerivAt v (-F (x t)) t) := by
  obtain ⟨y,e,d⟩ := globalSol (lip hf) (h,0)
  exact ⟨fun t => (y t).1, fun t => (y t).2, congrArg Prod.fst e, congrArg Prod.snd e,
    fun t => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (d t),
    fun t => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (d t)⟩

lemma unique {F : ℝ → ℝ} (hf : LipschitzWith K F) {x v y w : ℝ → ℝ}
    (dx : ∀ t, HasDerivAt x (v t) t) (dv : ∀ t, HasDerivAt v (-F (x t)) t)
    (dy : ∀ t, HasDerivAt y (w t) t) (dw : ∀ t, HasDerivAt w (-F (y t)) t)
    (s : ℝ) (p : x s = y s) (q : v s = w s) : x = y := by
  have e := ODE_solution_unique_univ (v := fun _ (u : P) => (u.2, -F u.1))
    (s := fun _ => univ) (t₀ := s) (f := fun t => (x t,v t)) (g := fun t => (y t,w t))
    (fun _ => (lip hf).lipschitzOnWith)
    (fun t => ⟨(dx t).prodMk (dv t), mem_univ _⟩)
    (fun t => ⟨(dy t).prodMk (dw t), mem_univ _⟩) (Prod.ext p q)
  exact funext fun t => congrArg Prod.fst (congrFun e t)

end Arche.Lessons.Astra.AnaRates1.Global
