import Arche.Lessons.ComplexAnalysis.Goursat

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Six

open Arche.Lessons.ComplexAnalysis.Goursat
noncomputable section

/-- A point in a face, an open edge, or at a vertex has respectively six,
three, or one incidence slots. A point outside gets none. -/
def weight (a b c : ℝ) : ℕ :=
  if a < 0 ∨ b < 0 ∨ c < 0 then 0 else
  if a = 1 ∨ b = 1 ∨ c = 1 then 1 else
  if a = 0 ∨ b = 0 ∨ c = 0 then 3 else 6

set_option maxHeartbeats 800000 in
lemma conserve (a b c : ℝ) (s : a+b+c = 1) :
    weight (2*a-1) (2*b) (2*c) + weight (2*a) (2*b-1) (2*c) +
    weight (2*a) (2*b) (2*c-1) + weight (1-2*a) (1-2*b) (1-2*c) =
    weight a b c := by
  unfold weight
  grind

def repr (T : Tri) (a b c : ℝ) := a • T.x + b • T.y + c • T.z

lemma coords (T : Tri) (p : ℂ) (h : p ∈ T.K) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧ repr T a b c = p := by
  let S : Set ℂ := {z | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧ repr T a b c = z}
  have init : ({T.x,T.y,T.z} : Set ℂ) ⊆ S := by
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨⟨1,0,0,by simp [repr]⟩,⟨0,1,0,by simp [repr]⟩,⟨0,0,1,by simp [repr]⟩⟩
  have cv : Convex ℝ S := by
    rintro _ ⟨a,b,c,ha,hb,hc,hs,rfl⟩ _ ⟨d,e,f,hd,he,hf,ht,rfl⟩ r s hr hk hrs
    refine ⟨r*a+s*d,r*b+s*e,r*c+s*f,by positivity,by positivity,by positivity,?_,?_⟩
    · linarith [congrArg (r * ·) hs,congrArg (s * ·) ht]
    · unfold repr
      module
  exact convexHull_min init cv h

/-- The coordinates of any affine representation of p must be a,b,c. -/
def Valid (T : Tri) (p : ℂ) (a b c : ℝ) : Prop :=
  ∀ x y z : ℝ, x+y+z = 1 → repr T x y z = p → x=a ∧ y=b ∧ z=c

lemma start (T : Tri) (p : ℂ) (h : AffineIndependent ℝ ![T.x,T.y,T.z]) :
    ∃ a b c : ℝ, a+b+c = 1 ∧ Valid T p a b c := by
  by_cases e : ∃ a b c : ℝ, a+b+c = 1 ∧ repr T a b c = p
  · obtain ⟨a,b,c,s,r⟩ := e
    refine ⟨a,b,c,s,?_⟩
    intro x y z t u
    have aux (i j k : ℝ) (e : i+j+k = 1) :
        (∑ l, (![i,j,k] : Fin 3 → ℝ) l) = 1 ∧
        Finset.univ.affineCombination ℝ ![T.x,T.y,T.z] ![i,j,k] = repr T i j k := by
      have sm : (∑ l, (![i,j,k] : Fin 3 → ℝ) l) = 1 := by
        simpa [Fin.sum_univ_succ,add_assoc] using e
      refine ⟨sm,?_⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ sm]
      simp [Fin.sum_univ_succ,repr,add_assoc]
    have hh := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ _).mp h
      _ _ (aux x y z t).1 (aux a b c s).1
      (by rw [(aux x y z t).2,(aux a b c s).2,r,u])
    exact ⟨congrFun hh 0,congrFun hh 1,congrFun hh 2⟩
  · exact ⟨1,0,0,by norm_num,fun x y z s r => (e ⟨x,y,z,s,r⟩).elim⟩

lemma transfer (T : Tri) (p : ℂ) (a b c : ℝ) (v : Valid T p a b c) :
    Valid T.A p (2*a-1) (2*b) (2*c) ∧ Valid T.B p (2*a) (2*b-1) (2*c) ∧
    Valid T.C p (2*a) (2*b) (2*c-1) ∧ Valid T.D p (1-2*a) (1-2*b) (1-2*c) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro x y z s r
  · have h := v (x+y/2+z/2) (y/2) (z/2) (by linarith) (by
      rw [← r]; simp [repr,Tri.A,mid,Complex.real_smul]; ring)
    grind
  · have h := v (x/2) (x/2+y+z/2) (z/2) (by linarith) (by
      rw [← r]; simp [repr,Tri.B,mid,Complex.real_smul]; ring)
    grind
  · have h := v (x/2) (y/2) (x/2+y/2+z) (by linarith) (by
      rw [← r]; simp [repr,Tri.C,mid,Complex.real_smul]; ring)
    grind
  · have h := v (y/2+z/2) (x/2+z/2) (x/2+y/2) (by linarith) (by
      rw [← r]; simp [repr,Tri.D,mid,Complex.real_smul]; ring)
    grind

def tiles : ℕ → Tri → List Tri
  | 0,T => [T]
  | n+1,T => tiles n T.A ++ tiles n T.B ++ tiles n T.C ++ tiles n T.D

lemma total (n : ℕ) (T : Tri) : (tiles n T).length = 4^n := by
  induction n generalizing T with
  | zero => simp [tiles]
  | succ n ih => simp only [tiles,List.length_append,ih,pow_succ]; omega

open scoped Classical in
def incidences (p : ℂ) (L : List Tri) :=
  (L.filter (fun S => decide (p ∈ S.K))).length

lemma count (n : ℕ) (T : Tri) (p : ℂ) (a b c : ℝ) (s : a+b+c = 1) (v : Valid T p a b c) :
    incidences p (tiles n T) ≤ weight a b c := by
  classical
  induction n generalizing T a b c with
  | zero =>
    by_cases h : p ∈ T.K
    · obtain ⟨x,y,z,hx,hy,hz,sm,e⟩ := coords T p h
      obtain ⟨rfl,rfl,rfl⟩ := v x y z sm e
      simp [tiles,incidences,h,weight,not_lt.mpr hx,not_lt.mpr hy,not_lt.mpr hz]
      split_ifs <;> decide
    · simp [tiles,incidences,h]
  | succ n ih =>
    obtain ⟨va,vb,vc,vd⟩ := transfer T p a b c v
    rw [← conserve a b c s]
    simp only [tiles,incidences,List.filter_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (ih _ _ _ _ (by linarith) va) (ih _ _ _ _ (by linarith) vb))
      (ih _ _ _ _ (by linarith) vc)) (ih _ _ _ _ (by linarith) vd)

theorem certificate (T : Tri) (h : AffineIndependent ℝ ![T.x,T.y,T.z]) (n : ℕ) (p : ℂ) :
    (tiles n T).length = 4^n ∧ incidences p (tiles n T) ≤ 6 := by
  obtain ⟨a,b,c,s,v⟩ := start T p h
  exact ⟨total n T, (count n T p a b c s v).trans (by unfold weight; split_ifs <;> decide)⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Six
