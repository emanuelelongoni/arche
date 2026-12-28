import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Shared

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Tags
open Arche.Lessons.VectorFields.Surfaces
open Complex Set
noncomputable section

open Shared Arche.Lessons.VectorFields.PoincareHopf
open Arche.Lessons.VectorFields.SelfIntersection
open Classical
variable {ι : Type*} (M : Surface ι) (S : Surface (Face ι))

def midK (b : Bool) : Fin 3 := if b then 0 else 1
def atMid (s : ι × Fin 3) (b : Bool) : Face ι × Fin 3 := ((s,b),midK b)

def tag (a : Face ι × Fin 3) : Set (ι × Fin 3) :=
  if a.2 = midK a.1.2 then {a.1.1,M.pair a.1.1} else ∅

def up (a : Face ι × Fin 3) : Bool :=
  if a.2 = 0 then !a.1.2 else decide (a.2 = 1)

structure Layout : Prop where
  sides : S.pair = Shared.pair M
  rev : ∀ a, S.Flip a ↔ (a.2 ≠ 0 ∨ M.Flip a.1.1)

variable {M S} (h : Layout M S)
include h

lemma orientation (a : Face ι × Fin 3) :
    up (S.pair a) = if S.Flip a then !up a else up a := by
  rw [h.sides,h.rev]
  obtain ⟨⟨s,b⟩,k⟩ := a
  by_cases fl : M.Flip s <;> cases b <;> fin_cases k <;> simp [up,Shared.pair,fl]

lemma tagTurn (a : Face ι × Fin 3) (b : Bool) :
    tag M (centre (turn (M := S) (a,b))) = tag M (centre (a,b)) := by
  unfold turn
  simp only [h.sides,h.rev]
  obtain ⟨⟨s,d⟩,k⟩ := a
  by_cases fl : M.Flip s <;> cases d <;> cases b <;> fin_cases k <;>
    simp [Shared.pair,centre,next,tag,midK,fl,M.pair_pair, Set.pair_comm]

omit h in
lemma endpoint {α : Type*} (T : Surface α) (a : α × Fin 3) (k : Fin 3)
    (hx : T.corner a.1 k ∈ T.side a) : ∃ b, (a.1,k) = centre (a,b) := by
  have q := T.area_pos a.1 a.2
  have ne : k ≠ a.2 + 2 := by
    rintro rfl
    obtain ⟨t,_,e⟩ := T.mem_side.mp hx
    unfold Surface.fst Surface.lst at e
    rw [e] at q
    simp [cross] at q
    linarith
  have aux : ∀ i j : Fin 3, j ≠ i + 2 → j = i ∨ j = i + 1 := by decide
  rcases aux _ _ ne with e|e
  · exact ⟨false,Prod.ext rfl e⟩
  · exact ⟨true,Prod.ext rfl e⟩

omit h in
lemma inject {α : Type*} (T : Surface α) (i : α) : Function.Injective (T.corner i) := by
  intro k l e
  have t := T.area_pos i k
  have aux : ∀ a b : Fin 3, b = a ∨ b = a+1 ∨ b = a+2 := by decide
  rcases aux k l with rfl|rfl|rfl
  · rfl
  · simp [← e,cross] at t
  · simp [← e,cross] at t

omit h in
lemma gluedTurn {α : Type*} (T : Surface α) (s : α × Fin 3) (b : Bool) :
    T.glue s (T.fst (centre (s,b))) = T.fst (centre (turn (M := T) (s,b))) := by
  by_cases fl : T.Flip s
  · have l := fl 0 (by simp)
    have r := fl 1 (by simp)
    simp only [ofReal_zero,zero_mul,add_zero,ofReal_one,one_mul,add_sub_cancel] at l r
    cases b <;> simp only [turn,fl,ite_true,Bool.not_false,Bool.not_true,centre]
    · exact l
    · exact r
  · have l := T.no_flip fl 0 (by simp)
    have r := T.no_flip fl 1 (by simp)
    simp only [ofReal_zero,zero_mul,add_zero,ofReal_one,one_mul,add_sub_cancel] at l r
    cases b <;> simp only [turn,fl,ite_false,centre]
    · exact l
    · exact r

lemma tagGlue {a b : Face ι × Fin 3} (g : S.Glued a b) : tag M a = tag M b := by
  obtain ⟨i,k⟩ := a
  obtain ⟨j,l⟩ := b
  obtain ⟨s,hi,hj,hm,he⟩ := g
  dsimp only at hi hj
  subst i j
  obtain ⟨d,hd⟩ := endpoint S s k hm
  rw [hd,gluedTurn] at he
  have q : centre (turn (M := S) (s,d)) = ((S.pair s).1,l) := by
    generalize eq : centre (turn (M := S) (s,d)) = t at he ⊢
    have i : t.1 = (S.pair s).1 := by
      rw [← eq,turn]
      split <;> cases d <;> rfl
    obtain ⟨u,v⟩ := t
    dsimp only at i
    subst u
    exact Prod.ext rfl (inject S _ he)
  rw [hd, ← q,tagTurn h]

lemma invariant {a b : Face ι × Fin 3} (e : S.cls a = S.cls b) : tag M a = tag M b := by
  have g : Relation.EqvGen S.Glued a b := Quotient.exact e
  clear e
  induction g with
  | rel _ _ g => exact tagGlue h g
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

lemma withinSide (s : ι × Fin 3) :
    S.cls (atMid s true) = S.cls (atMid s false) := by
  have e := centre_turn (M := S) (((s,false),1),false)
  simp [turn,h.sides,h.rev,Shared.pair] at e
  exact e

lemma across (s : ι × Fin 3) :
    S.cls (atMid (M.pair s) false) = S.cls (atMid s false) := by
  have e := centre_turn (M := S) (((s,false),0),true)
  by_cases fl : M.Flip s
  · simp [turn,h.sides,h.rev,Shared.pair,fl] at e
    exact (withinSide h _).symm.trans e
  · simp [turn,h.sides,h.rev,Shared.pair,fl] at e
    exact e

lemma four [Fintype ι] (s : ι × Fin 3) :
    (Finset.univ.filter fun a => S.cls a = S.cls (atMid s false)) =
      {atMid s false, atMid s true, atMid (M.pair s) false, atMid (M.pair s) true} := by
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro e
    have g := invariant h e
    obtain ⟨⟨t,b⟩,k⟩ := a
    by_cases hk : k = midK b
    · subst k
      have p : t ∈ tag M (atMid s false) := by rw [← g]; simp [tag]
      simp [tag,atMid] at p
      rcases p with rfl|rfl <;> cases b <;> simp [atMid]
    · have n : s ∈ tag M ((t,b),k) := by rw [g]; simp [tag,atMid]
      simp [tag,hk] at n
  · rintro (rfl|rfl|rfl|rfl)
    · rfl
    · exact withinSide h _
    · exact across h _
    · exact (withinSide h _).trans (across h _)

theorem index [Fintype ι] (f : S.Field) (r : ℝ)
    (rho : ∀ a : Face ι × Fin 3, S.rho f r a = if a.2 = midK a.1.2 then -1/2 else 0)
    (a : Face ι × Fin 3) :
    S.ind f r (S.cls a) = if a.2 = midK a.1.2 then -1 else 1 := by
  by_cases e : a.2 = midK a.1.2
  · rw [ite_eq_left e]
    obtain ⟨⟨s,b⟩,k⟩ := a
    change k = midK b at e
    subst k
    have he : S.cls (atMid s b) = S.cls (atMid s false) := by
      cases b
      · rfl
      · exact withinSide h s
    change S.ind f r (S.cls (atMid s b)) = _
    rw [he, Surface.ind, four h]
    simp [atMid, (M.pair_ne s).symm, rho]
    norm_num
  · rw [ite_eq_right e,Surface.ind,Finset.sum_eq_zero]
    · simp
    intro b hb
    have g := invariant h (Finset.mem_filter.mp hb).2
    rw [rho, ite_eq_right]
    intro k
    have p : b.1.1 ∈ tag M b := by simp [tag,k]
    rw [g] at p
    simp [tag,e] at p

end
end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Tags
