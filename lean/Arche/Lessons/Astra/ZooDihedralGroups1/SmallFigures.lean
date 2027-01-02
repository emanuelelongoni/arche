import Mathlib.Tactic


namespace Arche.Lessons.Astra.ZooDihedralGroups1.SmallFigures

open Set
abbrev Point := ℝ × ℝ
def rect : Set Point := {p | |p.1| = 2 ∧ |p.2| = 1}
def tri : Set Point := {(-1,0),(1,0),(0,2)}
def d2 (p q : Point) := (p.1-q.1)^2 + (p.2-q.2)^2

lemma image_inv (s : Set Point) (f : Point → Point) (hi : ∀ p, f (f p) = p)
    (h : ∀ p, f p ∈ s ↔ p ∈ s) : f '' s = s := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (h q).mpr hq
  · exact fun hp => ⟨f p,(h p).mpr hp,hi p⟩

theorem examples :
    (fun p : Point => (-p.1,-p.2)) '' rect = rect ∧
    (fun p : Point => (p.1,-p.2)) '' rect = rect ∧
    d2 (-2,-1) (2,-1) = 16 ∧ d2 (2,-1) (2,1) = 4 ∧
    (fun p : Point => (-p.1,p.2)) '' tri = tri ∧
    d2 (-1,0) (0,2) = 5 ∧ d2 (1,0) (0,2) = 5 ∧ d2 (-1,0) (1,0) = 4 := by
  refine ⟨image_inv _ _ (by simp) (by simp [rect]), image_inv _ _ (by simp) (by simp [rect]),
    ?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [d2,tri,Set.image_insert_eq]
  ext p
  simp [or_comm, or_left_comm, or_assoc]

end Arche.Lessons.Astra.ZooDihedralGroups1.SmallFigures
