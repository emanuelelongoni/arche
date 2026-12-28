import Arche.Lessons.Astra.ClaimsHomology1.Mesh
import Arche.Lessons.Astra.ClaimsHomology1.Skin

namespace Arche.Lessons.Astra.ClaimsHomology1.Cells

open Mesh Ball Skin Set

def level (a : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then -1 else if i = 1 then -a else if i = 2 then a else 1

def band (a : ℝ) (j : Fin 3) : Set ℝ := Icc (level a j.castSucc) (level a j.succ)

def cell (a : ℝ) (i j k : Fin 3) : Set X :=
  {x | x 0 ∈ band a i ∧ x 1 ∈ band a j ∧ x 2 ∈ band a k}

def tile (a : ℝ) (f : Face) : Set X :=
  let (r,i,j,k) := f
  {x | x r = level a i ∧ x (r+1) ∈ band a j ∧ x (r+2) ∈ band a k}

variable {a : ℝ} (ha : 0 < a) (hu : a < 1)
include ha hu

lemma bounds {x : ℝ} {j : Fin 3} (hx : x ∈ band a j) :
    |x| ≤ 1 ∧ (j.val ≠ 1 → a ≤ |x|) ∧ (j.val = 1 → |x| ≤ a) := by
  fin_cases j <;> simp [band,level,abs_le,le_abs] at hx ⊢ <;> grind

omit ha hu in
lemma chooseBand (x : ℝ) (hx : |x| ≤ 1) :
    ∃ j, x ∈ band a j ∧ (a ≤ |x| → j.val ≠ 1) := by
  rw [abs_le] at hx
  rcases le_or_gt a |x| with h|h
  · rcases le_abs.mp h with h|h
    · exact ⟨2,⟨h,hx.2⟩,fun _ => by decide⟩
    · exact ⟨0,⟨hx.1,by change x ≤ -a; linarith⟩,fun _ => by decide⟩
  · exact ⟨1,abs_le.mp h.le,fun h' => (h.not_ge h').elim⟩

theorem solidCells : wood a = ⋃ i, ⋃ j, ⋃ k : Fin 3,
    ⋃ (_ : keep i.val j.val k.val = true), cell a i j k := by
  ext x
  simp only [mem_iUnion,cell,mem_ofPred_eq,keep,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨i,hi,hi'⟩ := chooseBand (a := a) _ (h 0)
    obtain ⟨j,hj,hj'⟩ := chooseBand (a := a) _ (h 1)
    obtain ⟨k,hk,hk'⟩ := chooseBand (a := a) _ (h 2)
    refine ⟨i,j,k,?_,hi,hj,hk⟩
    unfold enough at h'
    tauto
  · rintro ⟨i,j,k,h,hi,hj,hk⟩
    obtain ⟨h₁,h₁',_⟩ := bounds ha hu hi
    obtain ⟨h₂,h₂',_⟩ := bounds ha hu hj
    obtain ⟨h₃,h₃',_⟩ := bounds ha hu hk
    refine ⟨fun r => by fin_cases r; exact h₁; exact h₂; exact h₃,?_⟩
    unfold enough
    tauto

omit ha hu in
lemma exposed : ∀ (r : Fin 3) (i : Fin 4) (j k : Fin 3),
    shell (r,i,j,k) = true ↔
      ((i = 0 ∨ i = 3) ∧ (j.val ≠ 1 ∨ k.val ≠ 1)) ∨
      ((i = 1 ∨ i = 2) ∧ ((j.val ≠ 1 ∧ k.val = 1) ∨ (j.val = 1 ∧ k.val ≠ 1))) := by
  decide +kernel

def panel (a x y z : ℝ) :=
  |y| ≤ 1 ∧ |z| ≤ 1 ∧
  ((|x| = 1 ∧ (a ≤ |y| ∨ a ≤ |z|)) ∨
   (|x| = a ∧ ((a ≤ |y| ∧ |z| ≤ a) ∨ (|y| ≤ a ∧ a ≤ |z|))))

lemma onPanel (x : X) (r : Fin 3) :
    panel a (x r) (x (r+1)) (x (r+2)) ↔
      ∃ i j k, shell (r,i,j,k) = true ∧ x ∈ tile a (r,i,j,k) := by
  simp only [exposed,tile,mem_ofPred_eq]
  constructor
  · rintro ⟨hy,hz,h⟩
    obtain ⟨j,hj,hj'⟩ := chooseBand (a := a) _ hy
    obtain ⟨k,hk,hk'⟩ := chooseBand (a := a) _ hz
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h₁ with e|e
      · exact ⟨3,j,k,Or.inl ⟨Or.inr rfl,h₂.imp hj' hk'⟩,e,hj,hk⟩
      · exact ⟨0,j,k,Or.inl ⟨Or.inl rfl,h₂.imp hj' hk'⟩,e,hj,hk⟩
    · obtain ⟨i,hi,he⟩ : ∃ i, (i = 1 ∨ i = 2) ∧ x r = level a i := by
        rcases (abs_eq ha.le).mp h₁ with e|e
        · exact ⟨2,Or.inr rfl,e⟩
        · exact ⟨1,Or.inl rfl,e⟩
      rcases h₂ with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
      · exact ⟨i,j,1,Or.inr ⟨hi,Or.inl ⟨hj' h₃,rfl⟩⟩,he,hj,abs_le.mp h₄⟩
      · exact ⟨i,1,k,Or.inr ⟨hi,Or.inr ⟨rfl,hk' h₄⟩⟩,he,abs_le.mp h₃,hk⟩
  · rintro ⟨i,j,k,h,he,hj,hk⟩
    obtain ⟨hy,h₁,h₂⟩ := bounds ha hu hj
    obtain ⟨hz,h₃,h₄⟩ := bounds ha hu hk
    refine ⟨hy,hz,?_⟩
    rw [he]
    rcases h with ⟨hi,h₅⟩|⟨hi,h₅⟩
    · refine Or.inl ⟨?_,h₅.imp h₁ h₃⟩
      rcases hi with rfl|rfl <;> simp [level]
    · refine Or.inr ⟨?_,by tauto⟩
      rcases hi with rfl|rfl <;> simp [level,abs_of_pos ha]

lemma skinPanels (x : X) :
    x ∈ frontier (wood a) ↔ ∃ r : Fin 3, panel a (x r) (x (r+1)) (x (r+2)) := by
  rw [frontier,(closed a).closure_eq,mem_sdiff,strict ha]
  have rot : (∃ r : Fin 3, panel a (x r) (x (r+1)) (x (r+2))) ↔
      panel a (x 0) (x 1) (x 2) ∨ panel a (x 1) (x 2) (x 0) ∨ panel a (x 2) (x 0) (x 1) := by
    constructor
    · rintro ⟨i,h⟩
      fin_cases i
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h|h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
  have all (p : Fin 3 → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 := by
    exact ⟨fun h => ⟨h _,h _,h _⟩,fun h i => by fin_cases i; exact h.1; exact h.2.1; exact h.2.2⟩
  rw [rot]
  simp only [wood,mem_ofPred_eq,all,enough,deep,panel]
  grind only

theorem surfaceTiles : frontier (wood a) = ⋃ f : Face, ⋃ (_ : shell f = true), tile a f := by
  ext x
  simp only [skinPanels ha hu,onPanel ha hu,mem_iUnion,Prod.exists,exists_prop]

end Arche.Lessons.Astra.ClaimsHomology1.Cells
