import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Seven cards modelled by seven positions, with the lines given cyclically.
Names of cards are 0 through 6. The announcement is an unordered collection. -/
namespace Arche.Lessons.Astra.ClaimsShareSecret1.CardsPlane
open Finset
abbrev Card := Fin 7
abbrev Hand := Finset Card
abbrev Layout := Equiv.Perm Card
abbrev Plane := Finset Hand

def line (i : Card) : Hand := {i,i+1,i+3}
def onLine (p : Layout) (i : Card) := (line i).map p.toEmbedding
def announcement (p : Layout) : Plane := univ.image (onLine p)

lemma line_size : ∀ i, (line i).card = 3 := by decide
lemma line_pair : ∀ i j, i ≠ j → ((line i) ∩ (line j)).card = 1 := by decide
lemma avoid_count : ∀ c : Card, (univ.filter fun i => c ∉ line i).card = 4 := by decide
lemma other_count : ∀ c x : Card, c ≠ x →
    (univ.filter fun i => c ∉ line i ∧ x ∈ line i).card = 2 := by decide

lemma mem_onLine (p : Layout) (i x : Card) : x ∈ onLine p i ↔ p.symm x ∈ line i := by
  simp [onLine]

lemma size (p : Layout) (i : Card) : (onLine p i).card = 3 := by
  rw [onLine, card_map,line_size]

lemma meet {i j : Card} (h : i ≠ j) (p : Layout) :
    (onLine p i ∩ onLine p j).card = 1 := by
  rw [onLine,onLine,← map_inter,card_map,line_pair i j h]

lemma inj (p : Layout) : Function.Injective (onLine p) := by
  intro i j h
  by_contra ne
  have t := meet ne p
  rw [h,inter_self,size] at t
  contradiction

lemma count (p : Layout) : (announcement p).card = 7 := by
  rw [announcement,card_image_of_injective _ (inj p),card_univ]
  rfl

lemma announced (p : Layout) (s : Hand) :
    s ∈ announcement p ↔ ∃ i, onLine p i = s := by simp [announcement]

def options (L : Plane) (c : Card) := L.filter fun s => c ∉ s

theorem four (p : Layout) (c : Card) : (options (announcement p) c).card = 4 := by
  have eq : options (announcement p) c =
      (univ.filter fun i => p.symm c ∉ line i).image (onLine p) := by
    ext s
    simp [options,announcement]
    constructor
    · rintro ⟨⟨i,rfl⟩,h⟩
      exact ⟨i,(mem_onLine _ _ _).not.mp h,rfl⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨⟨i,rfl⟩,(mem_onLine _ _ _).not.mpr h⟩
  rw [eq,card_image_of_injective _ (inj p),avoid_count]

theorem two (p : Layout) (c x : Card) (h : c ≠ x) :
    ((options (announcement p) c).filter fun s => x ∈ s).card = 2 := by
  have eq : ((options (announcement p) c).filter fun s => x ∈ s) =
      (univ.filter fun i => p.symm c ∉ line i ∧ p.symm x ∈ line i).image (onLine p) := by
    ext s
    simp [options,announcement]
    constructor
    · rintro ⟨⟨⟨i,rfl⟩,hc⟩,hx⟩
      exact ⟨i,⟨(mem_onLine _ _ _).not.mp hc,(mem_onLine _ _ _).mp hx⟩,rfl⟩
    · rintro ⟨i,⟨hc,hx⟩,rfl⟩
      exact ⟨⟨⟨i,rfl⟩,(mem_onLine _ _ _).not.mpr hc⟩,(mem_onLine _ _ _).mpr hx⟩
  rw [eq,card_image_of_injective _ (inj p),other_count _ _ (p.symm.injective.ne h)]

lemma trans_line (p r : Layout) (i : Card) :
    onLine (p.trans r) i = (onLine p i).map r.toEmbedding := by
  rw [onLine,onLine,map_map]
  rfl

/-- Relabellings of the seven positions preserving the list of lines. -/
def Sym (p : Layout) : Prop := ∀ i, ∃ j, onLine p i = line j

lemma Sym.trans {p r : Layout} (hp : Sym p) (hr : Sym r) : Sym (p.trans r) := by
  intro i
  obtain ⟨j,hj⟩ := hp i
  rw [trans_line,hj]
  exact hr j

lemma Sym.announce {p : Layout} (h : Sym p) (r : Layout) :
    announcement (p.trans r) = announcement r := by
  apply eq_of_subset_of_card_le _ (by rw [count,count])
  intro s hs
  obtain ⟨i,rfl⟩ := (announced _ _).mp hs
  obtain ⟨j,hj⟩ := h i
  exact (announced _ _).mpr ⟨j,by rw [trans_line,hj]; rfl⟩

def shift (a : Card) : Layout where
  toFun x := a + x
  invFun x := x - a
  left_inv := by revert a; decide
  right_inv := by revert a; decide

lemma shift_line : ∀ a i, onLine (shift a) i = line (a+i) := by decide

lemma shift_sym (a) : Sym (shift a) := fun i => ⟨_,shift_line a i⟩
lemma unshift_sym : ∀ a i : Card, ∃ j, onLine (shift a).symm i = line j := by
  intro a i
  refine ⟨i-a,?_⟩
  have eq : a+(i-a) = i := by revert a i; decide
  have h := shift_line a (i-a)
  rw [eq] at h
  rw [onLine, ← h,onLine,map_map]
  ext x
  simp

private def flip₁ : Layout := (Equiv.swap 1 3).trans (Equiv.swap 4 5)
private def flip₂ : Layout := (Equiv.swap 0 1).trans (Equiv.swap 4 6)
private lemma aut₁ : Sym flip₁ := by unfold Sym; decide
private lemma aut₂ : Sym flip₂ := by unfold Sym; decide

/-- These six reorderings let Anna put her own cards down in any order. -/
private lemma reorder (p : Layout) (h : onLine p 0 = line 0) :
    ∃ a : Layout, Sym a ∧ ∀ x ∈ line 0, a x = p x := by
  let D : List Layout := [Equiv.refl _,flip₁,flip₂,flip₁.trans flip₂,
    flip₂.trans flip₁,(flip₁.trans flip₂).trans flip₁]
  have perms : ∀ a ∈ D, Sym a := by
    intro a ha
    simp only [D,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun i => ⟨i,by simp [onLine]⟩
    · exact aut₁
    · exact aut₂
    · exact aut₁.trans aut₂
    · exact aut₂.trans aut₁
    · exact (aut₁.trans aut₂).trans aut₁
  have cases₆ : ∀ x y z : Card, x ∈ line 0 → y ∈ line 0 → z ∈ line 0 →
      x ≠ y → x ≠ z → y ≠ z →
      ∃ a ∈ D, a 0 = x ∧ a 1 = y ∧ a 3 = z := by
    unfold D
    decide
  have m (i) (hi : i ∈ line 0) : p i ∈ line 0 := by
    rw [← h]
    exact mem_map.mpr ⟨i,hi,rfl⟩
  obtain ⟨a,ha,h₀,h₁,h₃⟩ := cases₆ (p 0) (p 1) (p 3) (m _ (by decide))
    (m _ (by decide)) (m _ (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide))
  refine ⟨a,perms _ ha,fun x hx => ?_⟩
  have : x = 0 ∨ x = 1 ∨ x = 3 := by simpa [line] using hx
  rcases this with rfl|rfl|rfl <;> assumption

lemma shift_zero (p : Layout) (i : Card) :
    onLine ((shift i).trans p) 0 = onLine p i := by
  rw [trans_line,shift_line,show i+0=i by revert i; decide]; rfl

lemma move_mem (i x : Card) : shift i x ∈ line i ↔ x ∈ line 0 := by
  have h := mem_onLine (shift i) 0 (shift i x)
  rw [shift_line,show i+0=i by exact (by decide : ∀ z : Card, z+0=z) i,Equiv.symm_apply_apply] at h
  exact h

/-- Any of the announced lines is compatible with any placement of its three
cards on any initial line. Only the other four positions need to be random. -/
theorem compatible (p r : Layout) (i : Card) (h : onLine p i ∈ announcement r) :
    ∃ z : Layout, (∀ x ∈ line i, z x = p x) ∧ announcement z = announcement r := by
  obtain ⟨j,hj⟩ := (announced _ _).mp h
  let t := (shift j).trans r
  let u := (shift i).trans p
  have hh : onLine (u.trans t.symm) 0 = line 0 := by
    have ht : onLine t 0 = onLine u 0 := by rw [shift_zero,shift_zero,hj]
    rw [trans_line, ← ht,onLine,map_map]
    ext x
    simp
  obtain ⟨a,ha,he⟩ := reorder _ hh
  refine ⟨((shift i).symm.trans a).trans t,?_,?_⟩
  · intro x hx
    have hm := (move_mem i ((shift i).symm x)).mp (by simpa)
    change t (a ((shift i).symm x)) = p x
    rw [he _ hm,Equiv.trans_apply u t.symm,Equiv.apply_symm_apply]
    simp [u]
  · rw [Sym.announce (Sym.trans (unshift_sym i) ha)]
    exact (shift_sym j).announce r

/-- Equality of announcements is invariant under any renaming of the cards. -/
lemma rename (p r f : Layout) (h : announcement p = announcement r) :
    announcement (p.trans f) = announcement (r.trans f) := by
  have eq (z : Layout) : announcement (z.trans f) =
      (announcement z).image (fun s => s.map f.toEmbedding) := by
    rw [announcement,announcement,image_image]
    exact image_congr fun i _ => trans_line z f i
  rw [eq,eq,h]

end Arche.Lessons.Astra.ClaimsShareSecret1.CardsPlane
