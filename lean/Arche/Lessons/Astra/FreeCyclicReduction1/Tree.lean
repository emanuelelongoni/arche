import Arche.Lessons.GroupProofs.FreeWords1.Axis

namespace Arche.Lessons.Astra.FreeCyclicReduction1.Tree
open FreeGroup SimpleGraph
open Arche.Lessons.GroupProofs.FreeWords1 Shared Axis

variable {X : Type*} {r s v : FreeGroup X}

noncomputable def label (e : (tree X).Adj r s) : X × Bool :=
  Classical.choose (show ∃ y : X × Bool, s = r * FreeGroup.mk [y] from e)

lemma step (e : (tree X).Adj r s) : s = r * FreeGroup.mk [label e] :=
  Classical.choose_spec (show ∃ y : X × Bool, s = r * FreeGroup.mk [y] from e)

lemma label_eq (e : (tree X).Adj r s) (y : X × Bool) (hy : s = r * FreeGroup.mk [y]) :
    label e = y := by
  have eq := eq_of_mk IsReduced.singleton IsReduced.singleton
    (mul_left_cancel ((step e).symm.trans hy))
  exact List.cons.inj eq |>.1

def translate (h : FreeGroup X) : (tree X).Iso (tree X) where
  toEquiv := ⟨(h * ·),(h⁻¹ * ·),inv_mul_cancel_left h,mul_inv_cancel_left h⟩
  map_rel_iff' := by
    intro x y
    change (∃ z, h*y = h*x * FreeGroup.mk [z]) ↔ ∃ z, y = x * FreeGroup.mk [z]
    simp only [mul_assoc,mul_right_inj]

lemma preserved (h : FreeGroup X) (e : (tree X).Adj r s) :
    label ((translate h).map_rel_iff.mpr e) = label e := by
  apply label_eq
  change h * s = h * r * _
  rw [mul_assoc,← step e]

noncomputable def word : {r s : FreeGroup X} → (tree X).Walk r s → List (X × Bool)
  | _,_,.nil => []
  | _,_,.cons e p => label e :: word p

-- The next edge must not return to the first vertex. For a terminal edge
-- the empty suffix has second vertex equal to its initial vertex.
def Straight : {r s : FreeGroup X} → (tree X).Walk r s → Prop
  | _,_,.nil => True
  | r,_,.cons _ p => p.snd ≠ r ∧ Straight p

lemma endpoint (p : (tree X).Walk r s) : s = r * FreeGroup.mk (word p) ∧
    (word p).length = p.length := by
  induction p with
  | nil => simp [word,← one_eq_mk]
  | @cons u v w e p ih =>
    rw [word,List.length_cons,ih.2,Walk.length_cons]
    refine ⟨ih.1.trans ?_,rfl⟩
    exact (congrArg (· * FreeGroup.mk (word p)) (step e)).trans
      (by rw [mul_assoc,mul_mk,List.singleton_append])

lemma turn (e : (tree X).Adj r v) (f : (tree X).Adj v s) :
    s = r ↔ label f = bar (label e) := by
  constructor
  · intro h
    apply label_eq
    rw [mk_bar, h]
    exact (mul_inv_eq_iff_eq_mul.mpr (step e)).symm
  · intro h
    calc
      s = v * FreeGroup.mk [label f] := step f
      _ = r := by rw [h,mk_bar,mul_inv_eq_iff_eq_mul]; exact step e

lemma straight_iff (p : (tree X).Walk r s) : Straight p ↔ IsReduced (word p) := by
  induction p with
  | nil => exact iff_of_true trivial IsReduced.nil
  | @cons r v s e p ih =>
    rw [Straight,ih,word]
    cases p with
    | nil =>
      exact iff_of_true ⟨by simpa [Walk.snd] using e.ne.symm,IsReduced.nil⟩ IsReduced.singleton
    | cons f p =>
      rw [Walk.snd_cons,word]
      conv_rhs => rw [FreeGroup.IsReduced,List.isChain_cons_cons,compatible_iff]
      exact and_congr (not_congr (turn e f)) Iff.rfl

lemma determined (p q : (tree X).Walk r s) (e : word p = word q) : p = q := by
  induction p with
  | nil => cases q with
    | nil => rfl
    | cons f q => simp [word] at e
  | @cons r v s u p ih =>
    cases q with
    | nil => simp [word] at e
    | @cons _ w _ f q =>
      rw [word,word,List.cons.injEq] at e
      have hw : w = v := (step f).trans (by rw [← e.1]; exact (step u).symm)
      subst w
      exact congrArg (Walk.cons u) (ih q e.2)

lemma spelling (r : FreeGroup X) (w : List (X × Bool)) :
    ∃ p : (tree X).Walk r (r * FreeGroup.mk w), word p = w := by
  induction w generalizing r with
  | nil => rw [← one_eq_mk,mul_one]; exact ⟨.nil,rfl⟩
  | cons y w ih =>
    obtain ⟨p,hp⟩ := ih (r * FreeGroup.mk [y])
    rw [← List.singleton_append,← mul_mk,← mul_assoc]
    exact ⟨.cons (adj r y) p,by rw [word,label_eq _ y rfl,hp,List.singleton_append]⟩

variable [DecidableEq X]

lemma reads (p : (tree X).Walk r s) (h : Straight p) : word p = (r⁻¹*s).toWord := by
  have e : r⁻¹*s = FreeGroup.mk (word p) := inv_mul_eq_iff_eq_mul.mpr (endpoint p).1
  rw [e,toWord_mk,((straight_iff p).mp h).reduce_eq]

lemma unique (r s : FreeGroup X) : ∃! p : (tree X).Walk r s, Straight p := by
  have ex := spelling r (r⁻¹*s).toWord
  rw [mk_toWord,mul_inv_cancel_left] at ex
  obtain ⟨p,hp⟩ := ex
  exact ⟨p,(straight_iff p).mpr (hp.symm ▸ isReduced_toWord),
    fun q hq => determined q p ((reads q hq).trans hp.symm)⟩

omit [DecidableEq X] in
lemma product (w : List (X × Bool)) :
    (w.map (fun y => FreeGroup.mk [y])).prod = FreeGroup.mk w := by
  induction w with
  | nil => exact one_eq_mk
  | cons y w ih => rw [List.map_cons,List.prod_cons,ih,mul_mk,List.singleton_append]

theorem certificate :
    (∀ h r : FreeGroup X, translate h r = h*r) ∧
    (∀ h r s : FreeGroup X, ∀ e : (tree X).Adj r s,
      label ((translate h).map_rel_iff.mpr e) = label e) ∧
    (∀ r : FreeGroup X, translate 1 r = r) ∧
    (∀ h k r : FreeGroup X, translate (h*k) r = translate h (translate k r)) ∧
    (∀ r : FreeGroup X, ∀ w : List (X × Bool),
      ∃ p : (tree X).Walk r (r * FreeGroup.mk w), word p = w) ∧
    (∀ r s : FreeGroup X, ∀ p : (tree X).Walk r s,
      s = r * ((word p).map (fun y => FreeGroup.mk [y])).prod ∧
      (word p).length = p.length ∧ (Straight p ↔ IsReduced (word p))) ∧
    (∀ r s : FreeGroup X, ∃! p : (tree X).Walk r s, Straight p) ∧
    (∀ r s : FreeGroup X, ∀ p : (tree X).Walk r s, Straight p →
      word p = (r⁻¹*s).toWord ∧ p.length = (tree X).dist r s) ∧
    (∀ r s : FreeGroup X, (tree X).dist r s = (r⁻¹*s).toWord.length) ∧
    (∀ h r s : FreeGroup X, (tree X).dist (h*r) (h*s) = (tree X).dist r s) := by
  refine ⟨fun _ _ => rfl,fun h _ _ => preserved h,one_mul,mul_assoc,spelling,
    fun _ _ p => ⟨by rw [product]; exact (endpoint p).1,(endpoint p).2,straight_iff p⟩,
    unique,fun r s p h => ⟨reads p h,?_⟩,Axis.dist_eq,Axis.dist_mul⟩
  rw [← (endpoint p).2,reads p h,Axis.dist_eq]
  rfl

end Arche.Lessons.Astra.FreeCyclicReduction1.Tree
