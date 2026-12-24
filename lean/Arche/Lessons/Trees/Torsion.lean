import Mathlib

namespace Arche.Lessons.Trees.Torsion

open Monoid PushoutI
variable {G : Bool → Type*} [∀ i, Group (G i)] {A : Type*} [Group A]
  {φ : ∀ i, A →* G i}

abbrev Letter (G : Bool → Type*) := Σ i, G i
def val (φ : ∀ i, A →* G i) (x : Letter G) : PushoutI φ := of x.1 x.2
def eval (φ : ∀ i, A →* G i) (l : List (Letter G)) := (l.map (val φ)).prod

lemma spelling (p : PushoutI φ) : ∃ l, eval φ l = p := by
  induction p using PushoutI.induction_on with
  | of i x => exact ⟨[⟨i,x⟩], by simp [eval,val]⟩
  | base a => exact ⟨[⟨true,φ true a⟩], by simp [eval,val,of_apply_eq_base]⟩
  | mul x y hx hy =>
    obtain ⟨l,rfl⟩ := hx
    obtain ⟨r,rfl⟩ := hy
    exact ⟨l ++ r, by simp [eval]⟩

def apart (a b : Letter G) := a.1 ≠ b.1

lemma fuse (a b : Letter G)
    (h : a.1 = b.1 ∨ a.2 ∈ (φ a.1).range ∨ b.2 ∈ (φ b.1).range) :
    ∃ c, val φ c = val φ a * val φ b := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  simp only [val] at *
  rcases h with rfl | ⟨z,hz⟩ | ⟨z,hz⟩
  · exact ⟨⟨i,x*y⟩, map_mul _ _ _⟩
  · exact ⟨⟨j,φ j z*y⟩, by rw [← hz]; simp [of_apply_eq_base]⟩
  · exact ⟨⟨i,x*φ i z⟩, by rw [← hz]; simp [of_apply_eq_base]⟩

omit [∀ i, Group (G i)] in
lemma evenSize (a b : Letter G) (l : List (Letter G))
    (chain : (a :: (l ++ [b])).IsChain apart) :
    Even (a :: (l ++ [b])).length ↔ apart b a := by
  induction l generalizing a with
  | nil =>
    simp [apart] at *
    exact Ne.symm chain
  | cons c l ih =>
    rw [List.cons_append, List.isChain_cons_cons] at chain
    rw [List.cons_append, List.length_cons, Nat.even_add_one, ih c chain.2]
    have h := chain.1
    unfold apart at *
    revert h
    cases a.1 <;> cases b.1 <;> cases c.1 <;> decide

lemma repeatWord (l : List (Letter G)) (chain : l.IsChain apart)
    (join : ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, apart x y) (k : ℕ) :
    ∃ r, r.IsChain apart ∧ (∀ x ∈ r, x ∈ l) ∧ r.length = k*l.length ∧
      eval φ r = eval φ l ^ k ∧ (k ≠ 0 → r.head? = l.head?) := by
  induction k with
  | zero => exact ⟨[], by simp [eval]⟩
  | succ k ih =>
    obtain ⟨r,hr,sub,len,pr,head⟩ := ih
    refine ⟨l ++ r, chain.append hr ?_, ?_, by simp [len, Nat.succ_mul, add_comm], ?_, ?_⟩
    · by_cases hk : k = 0
      · have : r = [] := List.length_eq_zero_iff.mp (by simp [len,hk])
        simp [this]
      rw [head hk]
      exact join
    · simp only [List.mem_append]; grind
    · rw [pow_succ', ← pr]; simp [eval]
    · intro _
      cases l <;> simp_all

/-- grp.trees.torsion.proof-by-words. Minimise over all spellings,
then show a minimum is reduced and remains reduced across the join. -/
theorem byWords (inj : ∀ i, Function.Injective (φ i)) (p : PushoutI φ)
    (finite : IsOfFinOrder p) :
    ∃ t i, t * p * t⁻¹ ∈ (of i).range := by
  classical
  by_contra outside
  push Not at outside
  let D (n : ℕ) := ∃ t : PushoutI φ, ∃ l, eval φ l = t*p*t⁻¹ ∧ l.length = n
  obtain ⟨s,hs⟩ := spelling p
  have ex : ∃ n, D n := ⟨_,1,s,by simpa using hs,rfl⟩
  obtain ⟨t,l,e,len⟩ := Nat.find_spec ex
  have minimal (u : PushoutI φ) (r) (hr : eval φ r = u*p*u⁻¹) : l.length ≤ r.length :=
    len.le.trans (Nat.find_min' ex ⟨u,r,hr,rfl⟩)
  have long : 2 ≤ l.length := by
    match l with
    | [] => exact (outside t false (by rw [← e]; simp [eval])).elim
    | [a] => exact (outside t a.1 ⟨a.2, by simpa [eval,val] using e⟩).elim
    | _::_::_ => simp
  have split (a b : Letter G) (u v) (eq : l = u ++ a :: b :: v) :
      apart a b ∧ a.2 ∉ (φ a.1).range ∧ b.2 ∉ (φ b.1).range := by
    by_contra h
    obtain ⟨c,hc⟩ := fuse (φ := φ) a b (by unfold apart at h; tauto)
    have := minimal t (u ++ c :: v) (by rw [← e,eq]; simp [eval,hc,mul_assoc])
    simp [eq] at this
  have chain : l.IsChain apart := List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    (fun a b u v he => (split a b u v he).1)
  have red (x) (hx : x ∈ l) : x.2 ∉ (φ x.1).range := by
    obtain ⟨u,v,eq⟩ := List.append_of_mem hx
    cases v with
    | cons b v => exact (split x b u v eq).2.1
    | nil =>
      rcases List.eq_nil_or_concat u with rfl | ⟨r,a,rfl⟩
      · simp [eq] at long
      · exact (split a x r [] (by simp [eq])).2.2
  obtain ⟨a,m,ha⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro h; simp [h] at long)
  rcases List.eq_nil_or_concat m with rfl | ⟨u,b,rfl⟩
  · simp [ha] at long
  rw [List.concat_eq_append] at ha
  have ends : apart b a := by
    intro he
    obtain ⟨c,hc⟩ := fuse (φ := φ) b a (.inl he)
    have := minimal (val φ b * t) (c :: u) (by
      rw [mul_inv_rev, mul_assoc (val φ b) t, mul_assoc, ← mul_assoc (t*p), ← e, ha]
      simp [eval,hc,mul_assoc])
    simp [ha] at this
  have even : Even l.length := by rw [ha] at chain ⊢; exact (evenSize a b u chain).mpr ends
  have join : ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, apart x y := by
    rw [ha, ← List.cons_append, List.getLast?_append]
    simpa using ends
  obtain ⟨k,hk,pow⟩ := finite.exists_pow_eq_one
  obtain ⟨r,hr,sub,size,pr,_⟩ := repeatWord (φ := φ) l chain join k
  let w : CoprodI.Word G := ⟨r, fun x hx he => red x (sub x hx) (he ▸ one_mem _), hr⟩
  have reduced : Reduced φ w := fun x hx => red x (sub x hx)
  have one : ofCoprodI (φ := φ) w.prod = 1 := by
    have eq : ofCoprodI (φ := φ) w.prod = eval φ r := by
      simp [w,CoprodI.Word.prod,eval,map_list_prod,List.map_map,Function.comp_def,
        ofCoprodI_of]
      rfl
    rw [eq, pr, e, conj_pow, pow]; group
  have nil := reduced.eq_empty_of_mem_range inj (one ▸ one_mem _)
  have : r.length = 0 := congrArg (fun z : CoprodI.Word G => z.toList.length) nil
  exact (Nat.mul_pos hk (by omega : 0 < l.length)).ne' (size.symm.trans this)

section Tree
variable {P V : Type*} [Group P] [MulAction P V] (K : Bool → Subgroup P)
  (X : SimpleGraph V) (vertex : (i : Bool) → P → V)

include X in
/-- grp.trees.torsion.proof-by-the-tree. The two cited tree results
are supplied as the tree data and the fixed-vertex principle. -/
theorem byTree (tree : X.IsTree)
    (adj : ∀ g : P, ∀ x y, X.Adj x y → X.Adj (g • x) (g • y))
    (rev : ∀ g : P, ∀ x y, X.Adj x y → g • x = y → g • y ≠ x)
    (cover : ∀ v, ∃ i x, vertex i x = v)
    (stab : ∀ i x y, y • vertex i x = vertex i x ↔ x⁻¹*y*x ∈ K i)
    (fixes : ∀ F : Subgroup P, Finite F → X.IsTree →
      (∀ g : F, ∀ x y, X.Adj x y → X.Adj (g • x) (g • y)) →
      (∀ g : F, ∀ x y, X.Adj x y → g • x = y → g • y ≠ x) →
      ∃ v : V, ∀ g : F, g • v = v) :
    (∀ F : Subgroup P, Finite F → ∃ i x, ∀ y ∈ F, x⁻¹*y*x ∈ K i) ∧
    (∀ p : P, IsOfFinOrder p → ∃ i x, x⁻¹*p*x ∈ K i) := by
  have sub (F : Subgroup P) (fin : Finite F) : ∃ i x, ∀ y ∈ F, x⁻¹*y*x ∈ K i := by
    obtain ⟨v,hv⟩ := fixes F fin tree (fun g => adj g) (fun g => rev g)
    obtain ⟨i,x,rfl⟩ := cover v
    exact ⟨i,x,fun y hy => (stab i x y).mp (hv ⟨y,hy⟩)⟩
  refine ⟨sub, fun p hp => ?_⟩
  obtain ⟨i,x,h⟩ := sub (Subgroup.zpowers p) hp.finite_zpowers
  exact ⟨i,x,h p (Subgroup.mem_zpowers p)⟩
end Tree

end Arche.Lessons.Trees.Torsion
