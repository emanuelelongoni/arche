import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Tags
import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Bary
import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Arc
import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Subdivision

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Global
open Arche.Lessons.VectorFields.Surfaces
open Complex Set
noncomputable section

open Classical Shared Tags Medians
open Arche.Lessons.VectorFields.SelfIntersection
variable {ι : Type*} (S : Surface (Face ι))

def pk (b : Bool) : Fin 3 := if b then 1 else 0

def Fits (v : Face ι → ℂ → ℂ) (i : Face ι) : Prop :=
  ∀ p m c : ℝ, p+m+c=1 →
    v i (p • S.corner i (pk i.2) + m • S.corner i (midK i.2) + c • S.corner i 2) =
    wind (S.corner i (pk i.2)) (S.corner i (midK i.2)) (S.corner i 2) p m c

lemma data (i : Face ι) : ∃ v : ℂ → ℂ, Continuous v ∧ Fits S (fun _ => v) i ∧
    (∀ x ∈ range (S.corner i), v x = 0) ∧
    ∀ x ∈ S.tri i \ range (S.corner i), v x ≠ 0 := by
  have h : cross (S.corner i (midK i.2) - S.corner i (pk i.2))
      (S.corner i 2 - S.corner i (pk i.2)) ≠ 0 := by
    have e := S.ccw i
    cases i.2
    · exact e.ne'
    · change cross (S.corner i 0 - S.corner i 1) (S.corner i 2 - S.corner i 1) ≠ 0
      simp only [cross,sub_re,sub_im] at e ⊢
      linarith
  have rang : range (S.corner i) =
      {S.corner i (pk i.2), S.corner i (midK i.2), S.corner i 2} := by
    rw [S.range_at i 0]
    cases i.2 <;> simp [midK,pk,Set.insert_comm]
  obtain ⟨v,hv,w,z₁,z₂,z₃,nz⟩ := Bary.certificate h
  refine ⟨v,hv,w,?_,?_⟩
  · rw [rang]
    simp [z₁,z₂,z₃]
  · rw [Surface.tri,rang]
    exact fun x hx => nz x hx.1 hx.2

lemma sides (v : Face ι → ℂ → ℂ) (h : ∀ i, Fits S v i)
    (a : Face ι × Fin 3) (t : ℝ) :
    v a.1 (S.fst a + t*(S.lst a - S.fst a)) =
      if Tags.up a then edge (S.fst a) (S.lst a) t else -edge (S.fst a) (S.lst a) t := by
  obtain ⟨⟨s,b⟩,k⟩ := a
  specialize h (s,b)
  cases b <;> fin_cases k <;>
    norm_num [Fits,pk,midK,Surface.fst,Surface.lst,Tags.up,Fin.reduceAdd] at h ⊢
  · refine Eq.trans ?_ ((h (1-t) t 0 (by ring)).trans ?_)
    · congr 1
      push_cast; ring
    · simp only [edge,wind,real_smul]; push_cast; ring
  · refine Eq.trans ?_ ((h 0 (1-t) t (by ring)).trans ?_)
    · congr 1
      push_cast; ring
    · simp only [edge,wind,real_smul]; push_cast; ring
  · refine Eq.trans ?_ ((h t 0 (1-t) (by ring)).trans ?_)
    · congr 1
      push_cast; ring
    · simp only [edge,wind,real_smul]; push_cast; ring
  · refine Eq.trans ?_ ((h t (1-t) 0 (by ring)).trans ?_)
    · congr 1
      push_cast; ring
    · simp only [edge,wind,real_smul]; push_cast; ring
  · refine Eq.trans ?_ ((h (1-t) 0 t (by ring)).trans ?_)
    · congr 1
      push_cast; ring
    · simp only [edge,wind,real_smul]; push_cast; ring
  · refine Eq.trans ?_ ((h 0 t (1-t) (by ring)).trans ?_)
    · congr 1
      push_cast; ring
    · simp only [edge,wind,real_smul]; push_cast; ring

variable {S} {M : Surface ι}
lemma compatible (l : Layout M S) (v : Face ι → ℂ → ℂ) (h : ∀ i, Fits S v i)
    (a : Face ι × Fin 3) (φ : ℂ ≃ᵃⁱ[ℝ] ℂ) (p : S.Places a φ)
    (x : ℂ) (hx : x ∈ S.side a) :
    v (S.pair a).1 (φ x) = φ.linearIsometryEquiv (v a.1 x) := by
  rw [p.1 x hx]
  obtain ⟨t,ht,rfl⟩ := S.mem_side.mp hx
  have left := p.1 _ (left_mem_segment ℝ _ _)
  have right := p.1 _ (right_mem_segment ℝ _ _)
  rw [sides S v h]
  by_cases fl : S.Flip a
  · have first := fl 0 (by simp)
    have last := fl 1 (by simp)
    simp only [ofReal_zero,zero_mul,add_zero,ofReal_one,one_mul,add_sub_cancel] at first last
    have e : φ.linearIsometryEquiv (S.lst a - S.fst a) =
        S.fst (S.pair a) - S.lst (S.pair a) := by
      rw [show φ.linearIsometryEquiv (S.lst a - S.fst a) = φ (S.lst a) - φ (S.fst a)
        from φ.map_vsub _ _,left,right,first,last]
    rw [fl t ht,show S.lst (S.pair a) + t*(S.fst (S.pair a) - S.lst (S.pair a)) =
      S.fst (S.pair a) + ((1-t:ℝ):ℂ)*(S.lst (S.pair a) - S.fst (S.pair a)) by push_cast;ring,
      sides S v h,orientation l,ite_eq_left fl]
    cases Tags.up a <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
      edge,map_neg,map_smul,e] <;> module
  · have first := S.no_flip fl 0 (by simp)
    have last := S.no_flip fl 1 (by simp)
    simp only [ofReal_zero,zero_mul,add_zero,ofReal_one,one_mul,add_sub_cancel] at first last
    have e : φ.linearIsometryEquiv (S.lst a - S.fst a) =
        S.lst (S.pair a) - S.fst (S.pair a) := by
      rw [show φ.linearIsometryEquiv (S.lst a - S.fst a) = φ (S.lst a) - φ (S.fst a)
        from φ.map_vsub _ _,left,right,first,last]
    rw [S.no_flip fl t ht,sides S v h,orientation l,ite_eq_right fl]
    split <;> simp only [edge,map_neg,map_smul,e]

open Subdivision

/-- Both label orders occur in the six faces. At each old side the false
face starts at its initial vertex and the true face ends its first edge
at the terminal vertex. In both cases the third vertex is the centroid. -/
theorem certificate [Fintype ι] (M : Surface ι) :
    (∀ P Q C : ℂ, cross (Q-P) (C-P) ≠ 0 →
      (∀ p m c : ℝ, 0 ≤ p → 0 ≤ m → 0 ≤ c → p+m+c = 1 →
        (wind P Q C p m c = 0 ↔
          (p=1 ∧ m=0 ∧ c=0) ∨ (p=0 ∧ m=1 ∧ c=0) ∨ (p=0 ∧ m=0 ∧ c=1))) ∧
      (∀ t, wind P Q C (1-t) t 0 = edge P Q t ∧
        wind P Q C (1-t) 0 t = edge P C t ∧ wind P Q C 0 (1-t) t = edge Q C t)) ∧
    (∀ i, (subdiv M).area i = M.area i.1.1 / 6) ∧
    ∃ f : (subdiv M).Field, (∀ i, Fits (subdiv M) f.v i) ∧
      (∀ i, Continuous (f.v i)) ∧
      (∀ i k, f.v i ((subdiv M).corner i k) = 0) ∧
      ∀ r, (subdiv M).Small r → ∀ (i : Face ι) (k : Fin 3),
        (subdiv M).ind f r ((subdiv M).cls (i,k)) =
          if k = midK i.2 then -1 else 1 := by
  refine ⟨fun _ _ _ h => ⟨(Medians.certificate h).2.1,(Medians.certificate h).2.2.1⟩,
    sixth M,?_⟩
  have l : Layout M (subdiv M) := ⟨rfl,Subdivision.flip M⟩
  choose v cv h z nz using data (subdiv M)
  have fit : ∀ i, Fits (subdiv M) v i := h
  let f : (subdiv M).Field := ⟨v,fun i => (cv i).continuousOn,nz,
    fun a φ p x hx _ => compatible l v fit a φ p x hx⟩
  refine ⟨f,fit,cv,fun i k => z i _ ⟨k,rfl⟩,?_⟩
  intro r hr i k
  exact Tags.index l f r (fun a => Arc.turn f hr a.1 a.1.2 (fit a.1) a.2) (i,k)

end
end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Global
