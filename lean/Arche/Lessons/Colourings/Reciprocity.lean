import Mathlib

namespace Arche.Lessons.Colourings.Reciprocity

open Relation Finset
open scoped Classical
variable {V : Type} {D : V → V → Prop}

def DAG (F : V → V → Prop) := ∀ x, ¬TransGen F x x

lemma addArc (hd : DAG D) {u v : V} (ne : u ≠ v) (back : ¬TransGen D v u) :
    DAG (fun x y => D x y ∨ x = u ∧ y = v) := by
  intro x loop
  have split : ∀ {y}, TransGen (fun a b => D a b ∨ a = u ∧ b = v) x y →
      TransGen D x y ∨ ReflTransGen D x u ∧ ReflTransGen D v y := by
    intro y p
    induction p with
    | single e =>
      rcases e with e | ⟨rfl,rfl⟩
      · exact .inl (.single e)
      · exact .inr ⟨.refl,.refl⟩
    | tail _ e ih =>
      rcases e with e | ⟨rfl,rfl⟩
      · exact ih.elim (fun h => .inl (.tail h e)) fun h => .inr ⟨h.1,.tail h.2 e⟩
      · exact .inr ⟨ih.elim (fun h => h.to_reflTransGen) And.left,.refl⟩
  rcases split loop with h | ⟨a,b⟩
  · exact hd x h
  exact (reflTransGen_iff_eq_or_transGen.mp (b.trans a)).elim ne back

noncomputable section
variable {W : Type} {u v : V} {q n : ℕ}

def imageRel (c : V → W) (R : V → V → Prop) (i j : W) :=
  ∃ x y, c x = i ∧ c y = j ∧ R x y

structure Collapse (c : V → W) (u v : V) : Prop where
  onto : Function.Surjective c
  eq : c u = c v
  fiber : ∀ x y, c x = c y → x = y ∨ (x = u ∨ x = v) ∧ (y = u ∨ y = v)

lemma contraction {c : V → W} (h : Collapse c u v) :
    DAG (imageRel c D) ↔ DAG D ∧ ¬TransGen D u v ∧ ¬TransGen D v u := by
  constructor
  · intro ac
    have lift {x y} (p : TransGen D x y) : TransGen (imageRel c D) (c x) (c y) :=
      TransGen.lift (p := imageRel c D) c (fun a b e => ⟨a,b,rfl,rfl,e⟩) x y p
    exact ⟨fun x p => ac _ (lift p), fun p => ac (c v) (by have z := lift p; rw [h.eq] at z; exact z),
      fun p => ac (c v) (by have z := lift p; rw [h.eq] at z; exact z)⟩
  rintro ⟨ac,f,g⟩
  let B (x : V) := x = u ∨ x = v
  have no {x y} (hx : B x) (hy : B y) : ¬TransGen D x y := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ac _
    · exact f
    · exact g
    · exact ac _
  have split {i j} (p : TransGen (imageRel c D) i j) :
      ∃ x y, c x = i ∧ c y = j ∧ (TransGen D x y ∨
        ∃ a b, B a ∧ B b ∧ TransGen D x a ∧ TransGen D b y) := by
    induction p with
    | single e =>
      obtain ⟨x,y,hx,hy,e⟩ := e
      exact ⟨x,y,hx,hy,.inl (.single e)⟩
    | tail _ e ih =>
      obtain ⟨x,y,hx,hy,p⟩ := ih
      obtain ⟨z,w,hz,hw,e⟩ := e
      refine ⟨x,w,hx,hw,?_⟩
      rcases h.fiber y z (hy.trans hz.symm) with rfl | ⟨by',bz⟩
      · rcases p with p | ⟨a,b,ha,hb,r,s⟩
        · exact .inl (.tail p e)
        exact .inr ⟨a,b,ha,hb,r,.tail s e⟩
      rcases p with p | ⟨a,b,ha,hb,r,s⟩
      · exact .inr ⟨y,z,by',bz,p,.single e⟩
      exact (no hb by' s).elim
  intro i p
  obtain ⟨x,y,hx,hy,p⟩ := split p
  rcases h.fiber x y (hx.trans hy.symm) with rfl | ⟨bx,by'⟩
  · rcases p with p | ⟨a,b,ha,hb,r,s⟩
    · exact ac _ p
    exact no hb ha (s.trans r)
  rcases p with p | ⟨a,b,ha,hb,r,s⟩
  · exact no bx by' p
  exact no bx ha r

def pair (f : V → Fin q) (R : V → V → Prop) :=
  DAG R ∧ ∀ x y, R x y → f y ≤ f x

def put (R : V → V → Prop) (x y : V) := fun i j => R i j ∨ i = x ∧ j = y
def wt (p : Prop) : ℤ := if p then 1 else 0

lemma allowed (f : V → Fin q) (ne : u ≠ v) :
    pair f (put D u v) ↔ pair f D ∧ f v ≤ f u ∧ ¬TransGen D v u := by
  constructor
  · rintro ⟨ac,m⟩
    have sub : D ≤ put D u v := fun _ _ e => .inl e
    have e : put D u v u v := .inr ⟨rfl,rfl⟩
    exact ⟨⟨fun x p => ac x (TransGen.mono sub x x p),fun x y a => m x y (.inl a)⟩,
      m _ _ e,fun p => ac v (.tail (TransGen.mono sub _ _ p) e)⟩
  · rintro ⟨⟨ac,m⟩,le,p⟩
    refine ⟨addArc ac ne p,?_⟩
    rintro x y (e | ⟨rfl,rfl⟩)
    · exact m _ _ e
    exact le

lemma ways (f : V → Fin q) (ne : u ≠ v) (D : V → V → Prop) :
    wt (pair f (put D u v)) + wt (pair f (put D v u)) =
    wt (pair f D) + wt (f u = f v ∧ pair f D ∧ ¬TransGen D u v ∧ ¬TransGen D v u) := by
  rw [allowed f ne,allowed f ne.symm]
  by_cases h : pair f D
  · have mono {x y} (p : TransGen D x y) : f y ≤ f x := by
      induction p with
      | single e => exact h.2 _ _ e
      | tail _ e ih => exact (h.2 _ _ e).trans ih
    rcases lt_trichotomy (f u) (f v) with lt | eq | gt
    · have a : ¬TransGen D u v := fun p => lt.not_ge (mono p)
      simp [wt,h,a,lt.le,lt.not_ge,lt.ne]
    · by_cases a : TransGen D u v
      · have b : ¬TransGen D v u := fun p => h.1 _ (a.trans p)
        simp [wt,h,a,b,eq]
      by_cases b : TransGen D v u <;> simp [wt,h,a,b,eq]
    · have b : ¬TransGen D v u := fun p => gt.not_ge (mono p)
      simp [wt,h,b,gt.le,gt.not_ge,gt.ne']
  simp [wt,h]

-- Parallel edges retain their indices. Opposite directions would form
-- a two-cycle, so each surviving orientation assigns them a single direction.
abbrev Edges (V : Type) (n : ℕ) := Fin n → V × V
def arc (A : Edges V n) (d : Fin n → Bool) (x y : V) :=
  ∃ i, (if d i then A i else (A i).swap) = (x,y)
def push (c : V → W) (A : Edges V n) : Edges W n :=
  fun i => (c (A i).1,c (A i).2)
def proper (A : Edges V n) (f : V → Fin q) := ∀ i, f (A i).1 ≠ f (A i).2
def more (u v : V) (A : Edges V n) : Edges V (n+1) := Fin.cons (u,v) A

lemma pushed (c : V → W) (A : Edges V n) (d : Fin n → Bool) :
    arc (push c A) d = imageRel c (arc A d) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨(if d i then A i else (A i).swap).1,(if d i then A i else (A i).swap).2,
      ?_,?_,i,by simp⟩ <;> cases h : d i <;> simp [push,h] at hi ⊢ <;> tauto
  · rintro ⟨a,b,rfl,rfl,i,hi⟩
    refine ⟨i,?_⟩
    cases h : d i <;> simp [push,h] at hi ⊢ <;> exact ⟨congrArg (fun t => c t.1) hi,congrArg (fun t => c t.2) hi⟩

lemma extra (A : Edges V n) (d : Fin n → Bool) (b : Bool) (u v : V) :
    arc (more u v A) (Fin.cons b d) =
      if b then put (arc A d) u v else put (arc A d) v u := by
  funext x y
  cases b <;> simp [arc,more,Fin.exists_fin_succ,put,or_comm] <;> grind

variable [Fintype V] [Fintype W]

lemma restrictSum {c : V → W} (h : Collapse c u v) (F : (V → Fin q) → Prop) :
    ∑ f : V → Fin q, wt (f u = f v ∧ F f) = ∑ g : W → Fin q, wt (F (g ∘ c)) := by
  let j : (W → Fin q) → (V → Fin q) := fun g => g ∘ c
  have inj : Function.Injective j := by
    intro g k eq
    funext w
    obtain ⟨x,rfl⟩ := h.onto w
    exact congrFun eq x
  have im : univ.image j = univ.filter (fun f : V → Fin q => f u = f v) := by
    ext f
    simp only [mem_image,mem_univ,true_and,mem_filter]
    constructor
    · rintro ⟨g,rfl⟩
      exact congrArg g h.eq
    · intro eq
      choose r hr using h.onto
      refine ⟨f ∘ r,?_⟩
      funext x
      change f (r (c x)) = f x
      rcases h.fiber _ _ (hr (c x)) with e | ⟨a,b⟩
      · rw [e]
      rcases a with a | a <;> rcases b with b | b <;> rw [a,b] <;> first | exact eq | exact eq.symm
  calc
    _ = ∑ f ∈ univ.image j, wt (F f) := by
      rw [im,sum_filter]
      apply sum_congr rfl
      intro f _
      by_cases e : f u = f v <;> simp [wt,e]
    _ = _ := sum_image inj.injOn

def C (A : Edges V n) (q : ℕ) := ∑ f : V → Fin q, wt (proper A f)
def O (A : Edges V n) (q : ℕ) :=
  ∑ d : Fin n → Bool, ∑ f : V → Fin q, wt (pair f (arc A d))

lemma colourRec {c : V → W} (h : Collapse c u v) (A : Edges V n) (q : ℕ) :
    C (more u v A) q = C A q - C (push c A) q := by
  unfold C
  have eq := restrictSum h (fun f : V → Fin q => proper A f)
  change _ = _ - ∑ g : W → Fin q, wt (proper A (g ∘ c))
  rw [← eq,← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  have full : proper (more u v A) f ↔ f u ≠ f v ∧ proper A f := by
    simp [proper,more,Fin.forall_fin_succ]
  rw [full]
  by_cases e : f u = f v <;> by_cases p : proper A f <;> simp [wt,e,p]

lemma pairRec {c : V → W} (h : Collapse c u v) (ne : u ≠ v) (A : Edges V n) (q : ℕ) :
    O (more u v A) q = O A q + O (push c A) q := by
  unfold O
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,Fintype.sum_prod_type,
    Fintype.sum_bool,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  change (∑ f : V → Fin q, wt (pair f (arc (more u v A) (Fin.cons true d)))) +
    (∑ f : V → Fin q, wt (pair f (arc (more u v A) (Fin.cons false d)))) = _
  rw [extra,extra,← sum_add_distrib,pushed]
  simp only [Bool.false_eq_true,↓reduceIte,ways _ ne,sum_add_distrib]
  congr 1
  rw [restrictSum h (fun f : V → Fin q => pair f (arc A d) ∧
    ¬TransGen (arc A d) u v ∧ ¬TransGen (arc A d) v u)]
  apply sum_congr rfl
  intro g _
  congr 1
  apply propext
  unfold pair
  rw [contraction h]
  simp only [imageRel,Function.comp_apply]
  constructor
  · rintro ⟨⟨ac,m⟩,a,b⟩
    refine ⟨⟨ac,a,b⟩,?_⟩
    rintro _ _ ⟨x,y,rfl,rfl,e⟩
    exact m x y e
  · rintro ⟨⟨ac,a,b⟩,m⟩
    exact ⟨⟨ac,fun x y e => m _ _ ⟨x,y,rfl,rfl,e⟩⟩,a,b⟩
open Polynomial

lemma compareCounts (A : Edges V n) :
    ∃ P : ℤ[X], (∀ q : ℕ, P.eval (q : ℤ) = C A q) ∧
      ∀ q : ℕ, O A q = (-1 : ℤ)^Fintype.card V * P.eval (-(q : ℤ)) := by
  induction n generalizing V with
  | zero =>
    refine ⟨X^Fintype.card V,?_,?_⟩
    · intro q
      simp [C,proper,wt]
    · intro q
      have empty (d : Fin 0 → Bool) (f : V → Fin q) : pair f (arc A d) := by
        constructor
        · intro x p
          cases p with
          | single e | tail _ e => obtain ⟨i,_⟩ := e; exact Fin.elim0 i
        · rintro _ _ ⟨i,_⟩; exact Fin.elim0 i
      simp [O,empty,wt,← mul_pow]
  | succ n ih =>
    let u := (A 0).1
    let v := (A 0).2
    let B : Edges V n := fun i => A i.succ
    have eq : A = more u v B := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [eq]
    by_cases ne : u = v
    · rw [ne]
      refine ⟨0,?_,?_⟩
      · intro q
        have bad (f : V → Fin q) : ¬proper (more v v B) f := fun good => good 0 rfl
        simp [C,wt,bad]
      · intro q
        have bad (d : Fin (n+1) → Bool) (f : V → Fin q) :
            ¬pair f (arc (more v v B) d) := by
          intro good
          apply good.1 v
          exact .single ⟨0,by simp [more]⟩
        simp [O,wt,bad]
    let T := {x : V // x ≠ v}
    let c : V → T := fun x => if h : x = v then ⟨u,ne⟩ else ⟨x,h⟩
    have hc : Collapse c u v := by
      constructor
      · exact fun x => ⟨x.val,by simp [c,x.property]⟩
      · simp [c,ne]
      · intro x y he
        by_cases hx : x = v <;> by_cases hy : y = v <;>
          simp [c,hx,hy] at he ⊢ <;> grind
    have size : Fintype.card V = Fintype.card T + 1 := by
      unfold T
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
      have := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨v⟩)
      omega
    obtain ⟨P,hP,p⟩ := ih B
    obtain ⟨Q,hQ,r⟩ := ih (push c B)
    refine ⟨P-Q,fun q => ?_,fun q => ?_⟩
    · rw [eval_sub,hP,hQ,colourRec hc]
    · rw [pairRec hc ne,p,r,eval_sub,size,pow_succ]
      ring

/-- comb.chromatic.reciprocity.proof -/
theorem reciprocity (A : Edges V n) (P : ℤ[X]) (counts : ∀ q : ℕ, P.eval (q : ℤ) = C A q) :
    (∀ q : ℕ, 1 ≤ q → O A q = (-1 : ℤ)^Fintype.card V * P.eval (-(q : ℤ))) ∧
    (∑ d : Fin n → Bool, wt (DAG (arc A d))) = (-1 : ℤ)^Fintype.card V * P.eval (-1) := by
  obtain ⟨Q,hQ,h⟩ := compareCounts A
  have eq : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono
    rintro _ ⟨q,rfl⟩
    exact (counts q).trans (hQ q).symm
  rw [eq]
  refine ⟨fun q _ => h q,?_⟩
  have one := h 1
  rw [Nat.cast_one] at one
  rw [← one]
  unfold O
  apply sum_congr rfl
  intro d _
  rw [Fintype.sum_unique]
  have trivial (f : V → Fin 1) : pair f (arc A d) ↔ DAG (arc A d) :=
    ⟨And.left,fun ac => ⟨ac,fun x y _ => le_of_eq (Subsingleton.elim _ _)⟩⟩
  rw [trivial]
end

end Arche.Lessons.Colourings.Reciprocity
