import Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Shared
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Display
open Shared
open scoped unitInterval

abbrev Plane := ℝ × ℝ
abbrev Stroke := Fin 7

/-- Clockwise from the upper left. The crossbar goes from left to right. -/
def ends : Stroke → ℕ × ℕ
  | 0 => (0,1)
  | 1 => (1,2)
  | 2 => (2,3)
  | 3 => (3,4)
  | 4 => (4,5)
  | 5 => (5,0)
  | 6 => (5,2)

def draw : Stroke → I → Plane
  | 0, t => (t,2)
  | 1, t => (1,2-t.val)
  | 2, t => (1,1-t.val)
  | 3, t => (1-t.val,0)
  | 4, t => (0,t)
  | 5, t => (0,t.val+1)
  | 6, t => (t,1)

lemma cont (i : Stroke) : Continuous (draw i) := by
  change Continuous (fun t => draw i t)
  fin_cases i <;> simp [draw] <;> constructor <;> fun_prop

set_option maxHeartbeats 4000000 in
lemma incidence (i j : Stroke) (t u : I) :
    draw i t = draw j u ↔ (i = j ∧ t = u) ∨
      ∃ b c : Bool, t = tip b ∧ u = tip c ∧
        (if b then (ends i).2 else (ends i).1) = (if c then (ends j).2 else (ends j).1) := by
  have ht := t.property
  have hu := u.property
  have z (x : I) : x = 0 ↔ x.val = 0 := Subtype.ext_iff
  have o (x : I) : x = 1 ↔ x.val = 1 := Subtype.ext_iff
  have tu : t = u ↔ t.val = u.val := Subtype.ext_iff
  fin_cases i <;> fin_cases j <;>
    norm_num [draw, ends, Bool.exists_bool, tip] <;>
    (try simp only [z, o, tu]) <;> grind


abbrev Mask := Fin 128
def strokes (m : Mask) := (List.finRange 7).filter fun i => m.val.testBit i.val
def edges (m : Mask) : Graph := (strokes m).map ends
def ink (m : Mask) : Set Plane := {x | ∃ i ∈ strokes m, ∃ t, draw i t = x}
abbrev Figure (m : Mask) := ↥(ink m)

def idx (m : Mask) (i : Edge (edges m)) : Fin (strokes m).length :=
  ⟨i.val,by simpa [edges] using i.isLt⟩
def seg (m : Mask) (i : Edge (edges m)) := (strokes m).get (idx m i)
lemma seg_inj (m : Mask) : Function.Injective (seg m) := by
  intro i j h
  exact Fin.ext (congrArg (@Fin.val (strokes m).length) ((List.nodup_iff_injective_get.mp
    ((List.nodup_finRange 7).filter _)) h))
lemma get (m : Mask) (i : Edge (edges m)) :
    (edges m).get i = ends (seg m i) := by
  have aux (l : List Stroke) (j : Fin (l.map ends).length) :
      (l.map ends).get j = ends (l.get ⟨j.val, by simpa using j.isLt⟩) := by
    simp [List.get_eq_getElem]
  exact aux (strokes m) i

def display (m : Mask) : Atlas (Figure m) (edges m) where
  arc i t := ⟨draw (seg m i) t,seg m i,List.get_mem _ _,t,rfl⟩
  cont i := (cont (seg m i)).subtype_mk _
  onto := by
    rintro ⟨x,s,h,t,rfl⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨⟨i.val,by simp [edges]⟩,t,rfl⟩
  eq i t j u := by
    rw [Subtype.ext_iff]
    change draw (seg m i) t = draw (seg m j) u ↔ _
    simp only [incidence,(seg_inj m).eq_iff,tag,get]

end Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Display
end

