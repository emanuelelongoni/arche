import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Shared

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Subdivision

open Complex Set Arche.Lessons.VectorFields.SelfIntersection Arche.Lessons.VectorFields.Surfaces
open Shared

private lemma halves (A B D E : ℂ) (g : ℂ → ℂ)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, g (A + t*(B-A)) = D + t*(E-D)) :
    MapsTo g (segment ℝ A ((A+B)/2)) (segment ℝ D ((D+E)/2)) ∧
    MapsTo g (segment ℝ ((A+B)/2) B) (segment ℝ ((D+E)/2) E) := by
  simp only [segment_eq_image', real_smul]
  constructor
  · rintro _ ⟨t,ht,rfl⟩
    refine ⟨t,ht,?_⟩
    dsimp only
    rw [show A + t*((A+B)/2-A) = A + ((t/2 : ℝ) : ℂ)*(B-A) by push_cast; ring,
      hg (t/2) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    push_cast
    ring
  · rintro _ ⟨t,ht,rfl⟩
    refine ⟨t,ht,?_⟩
    dsimp only
    rw [show (A+B)/2 + t*(B-(A+B)/2) = A + (((1+t)/2 : ℝ) : ℂ)*(B-A) by push_cast; ring,
      hg ((1+t)/2) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    push_cast
    ring

variable {ι : Type*} (M : Surface ι)

lemma sixth (i : Face ι) :
    cross (pts M i 1 - pts M i 0) (pts M i 2 - pts M i 0) = M.area i.1.1 / 6 := by
  rcases i with ⟨⟨j,k⟩,b⟩
  have hc : center M j = (M.corner j k + M.corner j (k+1) + M.corner j (k+2))/3 := by
    fin_cases k <;> simp [Shared.center] <;> ring
  change _ = M.area j / 6
  rw [← M.area_at j k]
  cases b <;>
    simp [pts, mid, hc, Surface.fst, Surface.lst, cross] <;> ring

lemma paired (a : Face ι × Fin 3) : pair M (pair M a) = a := by
  rcases a with ⟨⟨s,b⟩,k⟩
  fin_cases k
  · by_cases hf : M.Flip s <;> simp [pair, M.pair_pair, M.flip_pair, hf]
  · rcases s with ⟨i,j⟩
    cases b <;> fin_cases j <;> simp [pair]
  · rcases s with ⟨i,j⟩
    cases b <;> fin_cases j <;> simp [pair]

lemma distinct (a : Face ι × Fin 3) : pair M a ≠ a := by
  rcases a with ⟨⟨s,b⟩,k⟩
  fin_cases k
  · intro h
    exact M.pair_ne s (congrArg (fun a : Face ι × Fin 3 => a.1.1) h)
  · cases b <;> simp [pair]
  · cases b <;> simp [pair]

def piece (a : Face ι × Fin 3) :=
  segment ℝ (pts M a.1 a.2) (pts M a.1 (a.2+1))

lemma outer (s : ι × Fin 3) (b : Bool) : piece M ((s,b),0) ⊆ M.side s := by
  have midmem : mid M s ∈ M.side s := by
    apply M.mem_side.mpr
    refine ⟨1/2, by norm_num, ?_⟩
    unfold mid
    push_cast
    ring
  cases b
  · exact (convex_segment (M.fst s) (M.lst s)).segment_subset (left_mem_segment ℝ _ _) midmem
  · exact (convex_segment (M.fst s) (M.lst s)).segment_subset midmem (right_mem_segment ℝ _ _)

lemma outer_map (s : ι × Fin 3) (b : Bool) :
    MapsTo (M.glue s) (piece M ((s,b),0)) (piece M (pair M ((s,b),0))) := by
  by_cases hf : M.Flip s
  · have H := halves _ _ _ _ _ hf
    rw [add_comm (M.lst (M.pair s)) (M.fst (M.pair s))] at H
    cases b
    · simp [pair,hf,piece,pts,mid]
      rw [segment_symm ℝ ((M.fst (M.pair s) + M.lst (M.pair s))/2)]
      exact H.1
    · simp [pair,hf,piece,pts,mid]
      rw [segment_symm ℝ (M.fst (M.pair s))]
      exact H.2
  · have H := halves _ _ _ _ _ (M.no_flip hf)
    cases b
    · simpa [piece,pair,hf,pts,mid] using H.1
    · simpa [piece,pair,hf,pts,mid] using H.2

lemma inner (a : Face ι × Fin 3) (ha : a.2 ≠ 0) :
    (pair M a).2 ≠ 0 ∧
    pts M a.1 a.2 = pts M (pair M a).1 ((pair M a).2+1) ∧
    pts M a.1 (a.2+1) = pts M (pair M a).1 (pair M a).2 := by
  rcases a with ⟨⟨⟨i,j⟩,b⟩,k⟩
  fin_cases k
  · exact (ha rfl).elim
  · cases b <;> simp [pts, pair, Surface.fst, Surface.lst]
  · cases b <;> fin_cases j <;> simp [pts, pair, Surface.fst, Surface.lst]

def subdiv : Surface (Face ι) where
  corner := pts M
  ccw := by
    intro i
    rw [sixth]
    exact div_pos (M.ccw _) (by norm_num)
  pair := pair M
  pair_pair := paired M
  pair_ne := distinct M
  glue := glue M
  glue_mem := by
    intro a x hx
    by_cases h : a.2 = 0
    · rcases a with ⟨⟨s,b⟩,k⟩
      change k = 0 at h
      subst k
      exact outer_map M s b hx
    · obtain ⟨_,u,v⟩ := inner M a h
      rw [u,v,segment_symm] at hx
      simpa only [glue,h,ite_false,id_eq] using hx
  glue_dist := by
    intro a x hx y hy
    by_cases h : a.2 = 0
    · rcases a with ⟨⟨s,b⟩,k⟩
      change k = 0 at h
      subst k
      exact M.glue_dist s x (outer M s b hx) y (outer M s b hy)
    · simp [glue,h]
  glue_glue := by
    intro a x hx
    by_cases h : a.2 = 0
    · rcases a with ⟨⟨s,b⟩,k⟩
      change k = 0 at h
      subst k
      exact M.glue_glue s x (outer M s b hx)
    · simp [glue,h,(inner M a h).1]

open Classical
lemma endpoint {κ : Type*} (N : Surface κ) (a : κ × Fin 3) :
    N.glue a (N.fst a) = if N.Flip a then N.lst (N.pair a) else N.fst (N.pair a) := by
  split_ifs with h
  · simpa using h 0 (by simp)
  · simpa using N.no_flip h 0 (by simp)

lemma glue_mid (s : ι × Fin 3) : M.glue s (mid M s) = mid M (M.pair s) := by
  have e : mid M s = M.fst s + ((1/2 : ℝ) : ℂ)*(M.lst s - M.fst s) := by
    unfold mid; push_cast; ring
  rw [e]
  rcases (M.glue_form s).2 with h|h <;> rw [h _ (by norm_num)] <;>
    unfold mid <;> push_cast <;> ring

lemma flip (a : Face ι × Fin 3) : (subdiv M).Flip a ↔ (a.2 ≠ 0 ∨ M.Flip a.1.1) := by
  classical
  have ends : (subdiv M).glue a ((subdiv M).fst a) =
      if a.2 ≠ 0 ∨ M.Flip a.1.1 then (subdiv M).lst ((subdiv M).pair a)
      else (subdiv M).fst ((subdiv M).pair a) := by
    by_cases h : a.2 = 0
    · rcases a with ⟨⟨s,b⟩,k⟩
      change k = 0 at h
      subst k
      cases b <;> by_cases hf : M.Flip s <;>
        simp [Surface.fst,Surface.lst,subdiv,glue,pair,pts,hf,glue_mid] <;>
        simpa [Surface.fst, Surface.lst, hf] using endpoint M s
    · rw [ite_eq_left (Or.inl h)]
      change glue M a (pts M a.1 a.2) = _
      rw [glue,ite_eq_right h]
      exact (inner M a h).2.1
  rw [endpoint] at ends
  have ne := sub_ne_zero.mp ((subdiv M).side_ne ((subdiv M).pair a))
  split_ifs at ends <;> grind

end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Subdivision
