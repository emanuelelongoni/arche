import Mathlib

namespace Arche.Lessons.Astra.FreeNielsenSchreier1.Cosets
open Monoid Monoid.CoprodI SimpleGraph
open scoped QuotientGroup

variable (M : Bool → Type*) [∀ i, Group (M i)]
abbrev P := CoprodI M
def F (i : Bool) : Subgroup (P M) := (of : M i →* P M).range
abbrev V := Σ i, P M ⧸ F M i

variable {M}
def v (i : Bool) (p : P M) : V M := ⟨i,QuotientGroup.mk p⟩

lemma same (i : Bool) (p q : P M) : v i p = v i q ↔ p⁻¹*q ∈ F M i := by
  simp only [v,Sigma.mk.inj_iff,heq_eq_eq,true_and]
  exact QuotientGroup.eq

lemma expand (i : Bool) (p : P M) (g : M i) : v i p = v i (p * of g) := by
  rw [same,inv_mul_cancel_left]
  exact ⟨g,rfl⟩

lemma swap_ne (i : Bool) (p q : P M) : v i p ≠ v (!i) q := by
  intro h
  have e : i = !i := congrArg Sigma.fst h
  cases i <;> contradiction

def tree (M : Bool → Type*) [∀ i, Group (M i)] : SimpleGraph (V M) where
  Adj x y := ∃ i p, x = v i p ∧ y = v (!i) p
  symm := ⟨by
    rintro _ _ ⟨i,p,rfl,rfl⟩
    exact ⟨!i,p,rfl,by rw [Bool.not_not]⟩⟩
  loopless := ⟨by
    rintro _ ⟨i,p,rfl,e⟩
    exact swap_ne _ _ _ e⟩

lemma edge (i : Bool) (p : P M) : (tree M).Adj (v i p) (v (!i) p) := ⟨i,p,rfl,rfl⟩

lemma neighbours (i : Bool) (p : P M) (x : V M) :
    (tree M).Adj (v i p) x ↔ ∃ g : M i, x = v (!i) (p * of g) := by
  constructor
  · rintro ⟨k,q,e,rfl⟩
    have h : i = k := congrArg Sigma.fst e
    subst k
    obtain ⟨g,hg⟩ := (same i p q).mp e
    exact ⟨g,by rw [hg,mul_inv_cancel_left]⟩
  · rintro ⟨g,rfl⟩
    exact ⟨i,p * of g,expand i p g,rfl⟩

lemma single {i : Bool} (g : M i) (hne : g ≠ 1) :
    ∃ t : Word M, t.fstIdx = some i ∧ t.prod = of g := by
  have hx : (Word.empty (M:=M)).fstIdx ≠ some i := by simp [Word.empty, Word.fstIdx]
  exact ⟨Word.cons g Word.empty hx hne,Word.fstIdx_cons _ _ _ _,
    (Word.prod_cons i g _ hne hx).trans (by rw [Word.prod_empty,mul_one])⟩

lemma normal_form {w : Word M} {i : Bool} (h : w.fstIdx = some i) :
    w.prod ∉ F M (!i) := by
  classical
  have inj : Function.Injective (Word.prod (M:=M)) := Word.equiv.symm.injective
  rintro ⟨g,hg⟩
  by_cases e : g = 1
  · rw [e,map_one] at hg
    have he := inj (hg.symm.trans Word.prod_empty.symm)
    rw [he] at h
    contradiction
  · obtain ⟨t,ht,he⟩ := single g e
    have eq : t = w := inj (he.trans hg)
    rw [← eq,ht] at h
    cases i <;> contradiction

lemma meet (i : Bool) (p : P M) (h : p ∈ F M i) (k : p ∈ F M (!i)) : p = 1 := by
  obtain ⟨g,rfl⟩ := h
  by_cases h : g = 1
  · rw [h,map_one]
  obtain ⟨w,hw,he⟩ := single g h
  exact (normal_form hw (by rw [he]; exact k)).elim

lemma distinct (i : Bool) (p : P M) :
    Function.Injective (fun g : M i => v (!i) (p * of g)) := by
  intro g h e
  have hg := (same (!i) _ _).mp e
  have hk := (same i _ _).mp ((expand i p g).symm.trans (expand i p h))
  exact of_injective i (mul_left_cancel (inv_mul_eq_one.mp (meet i _ hk hg)))

-- Induct on the reduced word for the inverse, so cons adds a final
-- syllable to the original element.
lemma connected : (tree M).Connected := by
  classical
  let root : V M := v false 1
  have both (w : Word M) : ∀ i, (tree M).Reachable root (v i w.prod⁻¹) := by
    induction w using Word.consRecOn with
    | empty =>
      rw [Word.prod_empty,inv_one]
      intro i
      cases i
      · exact Reachable.refl _
      · exact (edge false 1).reachable
    | cons i g w h k ih =>
      rw [Word.prod_cons,mul_inv_rev,← map_inv]
      have r : (tree M).Reachable root (v i (w.prod⁻¹ * of g⁻¹)) :=
        (expand i _ g⁻¹) ▸ ih i
      intro j
      rcases (by decide : ∀ i j : Bool, j = i ∨ j = !i) i j with rfl|rfl
      · exact r
      · exact r.trans (edge _ _).reachable
  have all (x : V M) : (tree M).Reachable root x := by
    obtain ⟨i,c⟩ := x
    obtain ⟨p,rfl⟩ := QuotientGroup.mk_surjective c
    have e : (Word.equiv p⁻¹).prod = p⁻¹ := Word.equiv.symm_apply_apply _
    have h := both (Word.equiv p⁻¹) i
    rw [e,inv_inv] at h
    exact h
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨root,all⟩

-- A trail from one end of the edge p, avoiding p, follows alternating
-- nonidentity syllables. Its first syllable belongs to the starting factor.
lemma follow {u z : V M} (q : (tree M).Walk u z) (ht : q.IsTrail)
    (i : Bool) (p : P M) (hu : u = v i p) (avoid : s(v i p, v (!i) p) ∉ q.edges) :
    ∃ w : Word M, w.fstIdx ≠ some (!i) ∧ (q.length ≠ 0 → w.fstIdx = some i) ∧
      z = v z.fst (p*w.prod) := by
  induction q generalizing i p with
  | @nil u =>
    subst u
    exact ⟨Word.empty,by simp [Word.fstIdx,Word.empty],by simp,by rw [Word.prod_empty,mul_one]; rfl⟩
  | @cons u y z e q ih =>
    subst u
    obtain ⟨g,ey⟩ := (neighbours i p y).mp e
    have ne : g ≠ 1 := by
      intro hg
      rw [hg,map_one,mul_one] at ey
      exact avoid (by rw [Walk.edges_cons,← ey]; exact List.mem_cons_self)
    obtain ⟨htr,hmiss⟩ := (Walk.isTrail_cons _ _).mp ht
    have av : s(v (!i) (p*of g),v (!(!i)) (p*of g)) ∉ q.edges := by
      rw [Bool.not_not,← expand,← ey,Sym2.eq_swap]
      exact hmiss
    obtain ⟨w,hfst,_,last⟩ := ih htr (!i) (p*of g) ey av
    rw [Bool.not_not] at hfst
    refine ⟨Word.cons g w hfst ne,?_,fun _ => Word.fstIdx_cons _ _ _ _,?_⟩
    · rw [Word.fstIdx_cons]; cases i <;> decide
    · rw [Word.prod_cons,← mul_assoc]; exact last

lemma acyclic : (tree M).IsAcyclic := by
  intro u q hc
  cases q with
  | nil => exact Walk.not_isCycle_nil hc
  | @cons _ y _ e q =>
    have len := hc.isCircuit.three_le_length
    rw [Walk.length_cons] at len
    obtain ⟨ht,avoid⟩ := (Walk.isTrail_cons _ _).mp hc.isCircuit.isTrail
    obtain ⟨i,p,hu,hy⟩ := e
    have av : s(v (!i) p,v (!(!i)) p) ∉ q.edges := by
      rw [Bool.not_not,← hu,← hy,Sym2.eq_swap]
      exact avoid
    obtain ⟨w,_,first,last⟩ := follow q ht (!i) p hy av
    rw [hu] at last
    have h := (same i p (p*w.prod)).mp last
    rw [inv_mul_cancel_left] at h
    apply normal_form (first (by omega))
    rw [Bool.not_not]; exact h

lemma translate (a : P M) (i : Bool) (p : P M) : a • v i p = v i (a*p) := rfl

lemma stab (i : Bool) (p : P M) :
    MulAction.stabilizer (P M) (v i p) = (F M i).map (MulAut.conj p).toMonoidHom := by
  ext a
  rw [MulAction.mem_stabilizer_iff,translate,eq_comm,same,Subgroup.mem_map_equiv]
  change p⁻¹ * (a*p) ∈ F M i ↔ p⁻¹*a*p ∈ F M i
  rw [mul_assoc]

lemma acts (a : P M) (x y : V M) : (tree M).Adj (a • x) (a • y) ↔ (tree M).Adj x y := by
  have move (b : P M) (x y : V M) (h : (tree M).Adj x y) :
      (tree M).Adj (b • x) (b • y) := by
    obtain ⟨i,p,rfl,rfl⟩ := h
    exact edge i (b*p)
  exact ⟨fun h => by simpa using move a⁻¹ _ _ h,move a x y⟩

lemma unique_edge (i : Bool) (p q : P M) (h : v i p = v i q)
    (k : v (!i) p = v (!i) q) : p = q :=
  inv_mul_eq_one.mp (meet i _ ((same _ _ _).mp h) ((same _ _ _).mp k))

theorem certificate (M : Bool → Type*) [∀ i, Group (M i)] :
    (tree M).IsTree ∧
    (∀ i (p : P M), Function.Injective (fun g : M i => v (!i) (p * of g))) ∧
    (∀ i (p : P M) x, (tree M).Adj (v i p) x ↔ ∃ g : M i, x = v (!i) (p * of g)) ∧
    (∀ i (p q : P M), v i p = v i q → v (!i) p = v (!i) q → p = q) ∧
    (∀ (a : P M) x y, (tree M).Adj (a • x) (a • y) ↔ (tree M).Adj x y) ∧
    (∀ (a : P M) i (p : P M), a • v i p = v i (a*p) ∧ a • v i p ≠ v (!i) p) ∧
    (∀ i (p : P M), MulAction.stabilizer (P M) (v i p) =
      (F M i).map (MulAut.conj p).toMonoidHom) :=
  ⟨⟨connected,acyclic⟩,distinct,neighbours,unique_edge,acts,
    fun a i p => ⟨translate a i p,swap_ne i (a*p) p⟩,stab⟩

end Arche.Lessons.Astra.FreeNielsenSchreier1.Cosets
