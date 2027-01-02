import Arche.Lessons.Colourings.GallaiRoy

namespace Arche.Lessons.Astra.ClaimsColouring1.Drive
open Arche.Lessons.Colourings.GallaiRoy SimpleGraph

theorem drive {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (col : G.Colorable k) (least : ∀ n : ℕ, G.Colorable n → k ≤ n) :
    (∀ F, Orients G F → ∃ l : List V, chain F l ∧ l.Nodup ∧ k ≤ l.length) ∧
    ∃ F, Orients G F ∧ ∀ l : List V, chain F l → l.Nodup → l.length ≤ k := by
  cases isEmpty_or_nonempty V with
  | inr h => exact gallaiRoy G k col least
  | inl h =>
    have hk := least 0 (colorable_zero_iff.mpr h)
    refine ⟨fun F _ => ⟨[],by simp [chain],by simp, hk⟩, fun _ _ => False,
      ⟨fun x => isEmptyElim x,fun x => isEmptyElim x⟩,?_⟩
    intro l _ _
    cases l with
    | nil => simp
    | cons x _ => exact isEmptyElim x

abbrev Player := Fin 28
abbrev Court := Fin 3

theorem courts (D : Court → Player → Player → Prop)
    (orient : ∀ i x y, D i x y → ¬ D i y x)
    (played : ∀ x y, x ≠ y → ∃ i, D i x y ∨ D i y x) :
    ∃ i a b c d, [a,b,c,d].Nodup ∧ D i a b ∧ D i b c ∧ D i c d := by
  classical
  let G (i : Court) : SimpleGraph Player :=
    { Adj := fun x y => D i x y ∨ D i y x
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by
        have e := h.elim id id
        exact orient i x x e e⟩ }
  by_contra none
  have color (i : Court) : (G i).Colorable 3 := by
    have ex : ∃ k, (G i).Colorable k := ⟨_,(G i).colorable_of_fintype⟩
    have hc := Nat.find_spec ex
    obtain ⟨l,h,nd,lb⟩ := (drive (G i) _ hc (fun _ => Nat.find_min' ex)).1 (D i)
      ⟨fun _ _ => Iff.rfl, orient i⟩
    refine hc.mono (lb.trans ?_)
    match l with
    | [] | [_] | [_,_] | [_,_,_] => simp
    | d::c::b::a::t =>
      simp only [chain,List.isChain_cons_cons] at h
      simp only [List.nodup_cons,List.mem_cons,not_or] at nd
      exact (none ⟨i,a,b,c,d,by simp; grind,h.2.2.1,h.2.1,h.1⟩).elim
  let triple (x : Player) := fun i => (color i).some x
  have inj : Function.Injective triple := by
    intro x y eq
    by_contra ne
    obtain ⟨i,e⟩ := played x y ne
    exact (color i).some.valid e (congrFun eq i)
  have h := Fintype.card_le_of_injective triple inj
  norm_num [Player,Court,Fintype.card_fun] at h
end Arche.Lessons.Astra.ClaimsColouring1.Drive
