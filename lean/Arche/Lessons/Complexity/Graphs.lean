import Mathlib

namespace Arche.Lessons.Complexity.Graphs

variable {m n : ℕ}
abbrev L (n : ℕ) := Fin n × Bool
abbrev C := Fin 3
abbrev Pos (m : ℕ) := Fin m × C
variable (f : Fin m → C → L n)
def sat := ∃ v : Fin n → Bool, ∀ i, ∃ j, v (f i j).1 = (f i j).2
def adj (a b : Pos m) := a.1 ≠ b.1 ∧
  ((f a.1 a.2).1 = (f b.1 b.2).1 → (f a.1 a.2).2 = (f b.1 b.2).2)

/-- logic.complexity.graphs.proof (a). Index the clique by its m vertices. -/
theorem clique : sat f ↔ ∃ g : Fin m → Pos m, ∀ i j, i ≠ j → adj f (g i) (g j) := by
  classical
  constructor
  · rintro ⟨v,h⟩
    choose p hp using h
    refine ⟨fun i => (i,p i), fun i j ne => ⟨ne, ?_⟩⟩
    intro e
    exact (hp i).symm.trans ((congrArg v e).trans (hp j))
  · rintro ⟨g,h⟩
    have inj : Function.Injective (fun i => (g i).1) :=
      fun i j he => by_contra fun ne => (h i j ne).1 he
    have sur := (Finite.injective_iff_surjective).mp inj
    let l := fun i => f (g i).1 (g i).2
    let v := fun x => decide (∃ i, (l i).1 = x ∧ (l i).2 = true)
    refine ⟨v, fun i => ?_⟩
    obtain ⟨k,rfl⟩ := sur i
    refine ⟨(g k).2, ?_⟩
    change v (l k).1 = (l k).2
    cases e : (l k).2
    · simp only [v, decide_eq_false_iff_not]
      rintro ⟨j,hj,t⟩
      have eq : (l j).2 = (l k).2 := by
        by_cases a : j = k
        · rw [a]
        exact (h j k a).2 hj
      simp [t,e] at eq
    · exact decide_eq_true ⟨k,rfl,e⟩

def gadget (a b o : C) := ∃ p q : C, p ≠ q ∧ p ≠ o ∧ q ≠ o ∧ a ≠ p ∧ b ≠ q
lemma forced {a o : C} (h : gadget a a o) : o = a := by
  obtain ⟨p,q,h1,h2,h3,h4,h5⟩ := h
  unfold C at *; omega

def bit (b : Bool) : C := if b then 1 else 0
lemma build (a b : Bool) : gadget (bit a) (bit b) (bit (a || b)) := by
  cases a <;> cases b
  · exact ⟨1,2,by decide⟩
  · exact ⟨2,0,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,2,by decide⟩

-- Each existential colour belongs to a fresh vertex. Disequalities are edges.
def colourable := ∃ B T F : C, B ≠ T ∧ B ≠ F ∧ T ≠ F ∧
  ∃ c : L n → C, (∀ x, c (x,true) ≠ c (x,false) ∧ c (x,true) ≠ B ∧ c (x,false) ≠ B) ∧
    ∀ i, ∃ o u, gadget (c (f i 0)) (c (f i 1)) o ∧ gadget o (c (f i 2)) u ∧
      o ≠ B ∧ u ≠ B ∧ u ≠ F

/-- logic.complexity.graphs.proof (b). Two triangles per clause. -/
theorem colours : sat f ↔ colourable f := by
  constructor
  · rintro ⟨v,h⟩
    let t := fun a : L n => decide (v a.1 = a.2)
    refine ⟨2,1,0,by decide,by decide,by decide,fun a => bit (t a),?_,?_⟩
    · intro x
      simp [t,bit]
      cases v x <;> decide
    intro i
    have good : (t (f i 0) || t (f i 1) || t (f i 2)) = true := by
      obtain ⟨j,hj⟩ := h i
      fin_cases j <;> simp_all [t]
    refine ⟨_,_,build (t (f i 0)) (t (f i 1)),build _ (t (f i 2)),?_,?_,?_⟩
    · unfold bit; split <;> decide
    · rw [good]; decide
    · rw [good]; decide
  · rintro ⟨B,T,F,bt,bf,tf,c,h,g⟩
    let v := fun x => decide (c (x,true) = T)
    have bad : ∀ a : L n, v a.1 ≠ a.2 → c a = F := by
      rintro ⟨x,b⟩
      obtain ⟨p,q,r⟩ := h x
      cases b <;> simp [v] <;> intro e <;> unfold C at * <;> omega
    refine ⟨v, fun i => ?_⟩
    by_contra! no
    obtain ⟨o,u,h1,h2,_,_,uf⟩ := g i
    rw [bad _ (no 0),bad _ (no 1)] at h1
    rw [forced h1,bad _ (no 2)] at h2
    exact uf (forced h2)

abbrev Vert (n m : ℕ) := C ⊕ L n ⊕ (Fin m × Fin 6)
/-- logic.complexity.graphs.proof. Vertex counts, hence quadratic adjacency matrices. -/
theorem sizes (n m : ℕ) : Fintype.card (Pos m) = m*3 ∧
    Fintype.card (Vert n m) = 3 + (n*2 + m*6) := by simp [Pos,Vert,L,C]


-- The head is retained, and supplies missing positions in a short clause.
def pad (a : L n) (xs : List (L n)) : C → L n :=
  ![a, xs[0]?.getD a, xs[1]?.getD a]

lemma places (a : L n) (xs : List (L n)) (h : xs.length ≤ 2) (l : L n) :
    l ∈ a::xs ↔ ∃ j, pad a xs j = l := by
  have split : (∃ j, pad a xs j = l) ↔
      pad a xs 0 = l ∨ pad a xs 1 = l ∨ pad a xs 2 = l := by
    constructor
    · rintro ⟨j,hj⟩
      fin_cases j
      · exact .inl hj
      · exact .inr (.inl hj)
      · exact .inr (.inr hj)
    · rintro (e|e|e)
      · exact ⟨0,e⟩
      · exact ⟨1,e⟩
      · exact ⟨2,e⟩
  rw [split]
  match xs with
  | [] | [_,_] => simp [pad,eq_comm]
  | [_] => simp [pad,eq_comm]; tauto
  | _::_::_::_ => simp at h

/-- logic.complexity.graphs.proof. Padding nonempty clauses preserves both tests. -/
theorem padding (a : Fin m → L n) (xs : Fin m → List (L n))
    (h : ∀ i, (xs i).length ≤ 2) :
    (∃ v : Fin n → Bool, ∀ i, ∃ l ∈ a i :: xs i, v l.1 = l.2) ↔
      sat (fun i => pad (a i) (xs i)) := by
  unfold sat
  apply exists_congr
  intro v
  apply forall_congr'
  intro i
  simp_rw [places _ _ (h i)]
  constructor
  · rintro ⟨l,⟨j,rfl⟩,t⟩
    exact ⟨j,t⟩
  · rintro ⟨j,t⟩
    exact ⟨_,⟨j,rfl⟩,t⟩

end Arche.Lessons.Complexity.Graphs
