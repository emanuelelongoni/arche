import Mathlib

namespace Arche.Lessons.Astra.ClaimsChoice1.Routes
universe u

def AC := ∀ X : Type u, ∃ R : Set X → X → Prop,
  ∀ S : Set X, S.Nonempty → ∃! x, x ∈ S ∧ R S x

def Connected {X : Type u} (E : X → X → Prop) :=
  ∀ S : Set X, S.Nonempty → (∀ x ∈ S, ∀ y, E x y → y ∈ S) → ∀ y, y ∈ S

def Tree {X : Type u} (G T : X → X → Prop) :=
  (∀ x y, T x y → G x y) ∧ (∀ x y, T x y → T y x) ∧ Connected T ∧
  ∀ l : List X, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, T x y → T x z → y = z

def Span := ∀ (X : Type u) (G : X → X → Prop), (∀ x y, G x y → G y x) →
  (∀ x, ¬G x x) → Connected G → ∃ T, Tree G T

variable {X : Type u} {G : X → X → Prop}

private def First (P : ℕ → Prop) (n : ℕ) := P n ∧ ∀ m, P m → n ≤ m

private lemma least (em : ∀ p : Prop, p ∨ ¬p) {P : ℕ → Prop} (h : ∃ n, P n) :
    ∃ n, First P n := by
  obtain ⟨n,hn⟩ := h
  suffices h : (∃ i ≤ n, P i) → ∃ j, First P j from h ⟨n,Nat.le_refl n,hn⟩
  clear hn
  induction n with
  | zero =>
    rintro ⟨i,le,h⟩
    exact ⟨i,h,fun m _ => Nat.le_trans le (Nat.zero_le m)⟩
  | succ n ih =>
    rintro ⟨i,le,h⟩
    rcases em (∃ j ≤ n, P j) with e|none
    · exact ih e
    exact ⟨i,h,fun m hm => Nat.le_trans le (Nat.lt_of_not_ge (fun lm => none ⟨m,lm,hm⟩))⟩

/-- Keep the distance as a predicate, so taking shortest paths never
requires choosing witnesses simultaneously. -/
private def route (G : X → X → Prop) (o : X) : ℕ → X → Prop
  | 0, x => x = o
  | n+1, x => ∃ y, route G o n y ∧ G y x

private def rank (G : X → X → Prop) (o x : X) := First (fun n => route G o n x)

private lemma unique {o x : X} {n m : ℕ} (h : rank G o x n) (k : rank G o x m) :
    n = m := Nat.le_antisymm (h.2 _ k.1) (k.2 _ h.1)

private lemma ranked (em : ∀ p : Prop, p ∨ ¬p) (con : Connected G) (o x : X) :
    ∃ n, rank G o x n :=
  least em (con {z | ∃ n, route G o n z} ⟨o,0,rfl⟩
    (fun y ⟨n,h⟩ _ e => ⟨n+1,y,h,e⟩) x)

private def nearer (G : X → X → Prop) (o x : X) : Set X :=
  {y | G y x ∧ ∃ n, rank G o x (n+1) ∧ rank G o y n}

private lemma down {o x : X} {n : ℕ} (r : rank G o x (n+1)) : (nearer G o x).Nonempty := by
  obtain ⟨y,h,e⟩ := r.1
  exact ⟨y,e,n,r,h,fun m hm => Nat.le_of_succ_le_succ (r.2 (m+1) ⟨y,hm,e⟩)⟩

private lemma farthest (em : ∀ p : Prop, p ∨ ¬p) (con : Connected G) (o : X)
    (l : List X) (ne : l ≠ []) :
    ∃ x ∈ l, ∃ n, rank G o x n ∧ ∀ y ∈ l, ∀ m, rank G o y m → m ≤ n := by
  induction l with
  | nil => exact (ne rfl).elim
  | cons x l ih =>
    obtain ⟨n,r⟩ := ranked em con o x
    rcases em (l = []) with rfl|h
    · refine ⟨x,List.mem_cons_self,n,r,?_⟩
      intro y hy m k
      obtain rfl := List.mem_singleton.mp hy
      exact k.2 _ r.1
    obtain ⟨y,hy,m,s,maxi⟩ := ih h
    rcases Nat.le_total n m with le|le
    · refine ⟨y,List.mem_cons_of_mem _ hy,m,s,?_⟩
      intro z hz i k
      rcases List.mem_cons.mp hz with rfl|mem
      · exact (k.2 _ r.1).trans le
      exact maxi _ mem _ k
    refine ⟨x,List.mem_cons_self,n,r,?_⟩
    intro z hz i k
    rcases List.mem_cons.mp hz with rfl|mem
    · exact k.2 _ r.1
    exact (maxi _ mem _ k).trans le

private lemma build (em : ∀ p : Prop, p ∨ ¬p)
    (sym : ∀ x y, G x y → G y x) (con : Connected G)
    (R : Set X → X → Prop) (pick : ∀ S : Set X, S.Nonempty → ∃! x, x ∈ S ∧ R S x) :
    ∃ T, Tree G T := by
  rcases em (Nonempty X) with ⟨o⟩|empty
  swap
  · exact ⟨G,fun _ _ h => h,sym,con,fun l h => by
      cases l with
      | nil => exact (h rfl).elim
      | cons x _ => exact (empty ⟨x⟩).elim⟩
  obtain ⟨o⟩ := o
  let D (x y : X) := y ∈ nearer G o x ∧ R (nearer G o x) y
  let T (x y : X) := D x y ∨ D y x
  refine ⟨T,fun x y e => e.elim (fun h => sym _ _ h.1.1) (fun h => h.1.1),
    fun _ _ h => h.symm,?_,?_⟩
  · intro S ne closed
    have same (n : ℕ) (x : X) (r : rank G o x n) : x ∈ S ↔ o ∈ S := by
      induction n generalizing x with
      | zero => exact (show x = o from r.1) ▸ Iff.rfl
      | succ n ih =>
        obtain ⟨y,hy,_⟩ := pick _ (down r)
        obtain ⟨m,s,k⟩ := hy.1.2
        have eq := Nat.succ.inj (unique r s)
        subst m
        exact Iff.trans ⟨fun h => closed _ h y (Or.inl hy),
          fun h => closed _ h x (Or.inr hy)⟩ (ih y k)
    obtain ⟨x,hx⟩ := ne
    obtain ⟨n,r⟩ := ranked em con o x
    intro y
    obtain ⟨m,s⟩ := ranked em con o y
    exact (same m y s).mpr ((same n x r).mp hx)
  intro l ne
  obtain ⟨x,hx,n,r,maxi⟩ := farthest em con o l ne
  have only (y : X) (hy : y ∈ l) (e : T x y) : D x y := by
    rcases e with d|d
    · exact d
    obtain ⟨m,s,k⟩ := d.1.2
    exact (Nat.not_succ_le_self m ((maxi y hy _ s).trans (r.2 _ k.1))).elim
  refine ⟨x,hx,?_⟩
  intro y hy z hz e d
  obtain ⟨w,_,uniq⟩ := pick (nearer G o x) ⟨y,(only y hy e).1⟩
  exact (uniq y (only y hy e)).trans (uniq z (only z hz d)).symm

theorem forward (em : ∀ p : Prop, p ∨ ¬p) : AC.{u} → Span.{u} := by
  intro ac X G sym _ con
  obtain ⟨R,pick⟩ := ac X
  exact build em sym con R pick

theorem listed (em : ∀ p : Prop, p ∨ ¬p) (index : X → ℕ)
    (inj : Function.Injective index) (sym : ∀ x y, G x y → G y x)
    (con : Connected G) : ∃ T, Tree G T := by
  apply build em sym con (fun S x => ∀ y ∈ S, index x ≤ index y)
  rintro S ⟨x,hx⟩
  obtain ⟨n,⟨y,hy,eq⟩,low⟩ := least em (P := fun n => ∃ y ∈ S, index y = n)
    ⟨index x,x,hx,rfl⟩
  subst n
  have first (z) (hz : z ∈ S) := low (index z) ⟨z,hz,rfl⟩
  exact ⟨y,⟨hy,first⟩,fun z hz => inj (Nat.le_antisymm (hz.2 y hy) (first z hz.1))⟩

/-- info: 'Arche.Lessons.Astra.ClaimsChoice1.Routes.forward' depends on axioms: [propext] -/
#guard_msgs in #print axioms forward
/-- info: 'Arche.Lessons.Astra.ClaimsChoice1.Routes.listed' depends on axioms: [propext] -/
#guard_msgs in #print axioms listed
end Arche.Lessons.Astra.ClaimsChoice1.Routes
