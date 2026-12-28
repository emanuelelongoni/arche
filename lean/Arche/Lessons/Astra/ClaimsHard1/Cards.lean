import Mathlib

namespace Arche.Lessons.Astra.ClaimsHard1.Cards

abbrev Wish (α : Type) := α × Bool
abbrev Card (α : Type) := List (Wish α)

variable {α : Type}

def happy (f : α → Bool) : Card α → Prop
| [] => False
| x :: L => f x.1 = x.2 ∨ happy f L
def all (f : α → Bool) (C : List (Card α)) := ∀ L ∈ C, happy f L
def short (C : List (Card α)) := ∀ L ∈ C, L.length ≤ 3
def possible (C : List (Card α)) := ∃ f, all f C

def lift (x : Wish α) : Wish (α ⊕ ℕ) := (.inl x.1,x.2)
def aux (k : ℕ) (b : Bool) : Wish (α ⊕ ℕ) := (.inr k,b)

def emit (k : ℕ) (x : Wish (α ⊕ ℕ)) : Card α → List (Card (α ⊕ ℕ))
| [] => [[x]]
| [y] => [[x,lift y]]
| [y,z] => [[x,lift y,lift z]]
| y :: z :: u :: l => [x,lift y,aux k true] :: emit (k+1) (aux k false) (z::u::l)

/-- Original guests occupy the first summand. Auxiliary names are
allocated consecutively, one per cut. -/
def cut (k : ℕ) : List (Card α) → List (Card (α ⊕ ℕ))
| [] => []
| [] :: l => [] :: cut k l
| (x::xs) :: l => emit k (lift x) xs ++ cut (k + (xs.length - 2)) l

def size (C : List (Card α)) := (C.map fun L => L.length + 1).sum

@[simp] lemma all_append (f : α → Bool) (u v : List (Card α)) :
    all f (u ++ v) ↔ all f u ∧ all f v := by simp only [all,List.forall_mem_append]

@[simp] lemma all_cons (f : α → Bool) (u : Card α) (v : List (Card α)) :
    all f (u :: v) ↔ happy f u ∧ all f v := by simp [all]

lemma emit_shape (k : ℕ) (x : Wish (α ⊕ ℕ)) (l : Card α) :
    short (emit k x l) ∧ (emit k x l).length = 1 + (l.length - 2) := by
  induction k, x, l using emit.induct with
  | case1 | case2 | case3 => simp [emit,short]
  | case4 k x y z u l ih =>
    rw [emit,List.length_cons,ih.2]
    refine ⟨?_,by simp only [List.length_cons]; omega⟩
    simp [short] at ih ⊢
    exact ih.1

lemma shape (k : ℕ) (C : List (Card α)) :
    short (cut k C) ∧ (cut k C).length ≤ size C := by
  induction C generalizing k with
  | nil => simp [cut,short,size]
  | cons L C ih =>
    cases L with
    | nil =>
      specialize ih k
      rw [cut]
      refine ⟨?_,?_⟩
      · simp only [short,List.forall_mem_cons]
        exact ⟨by simp,ih.1⟩
      · simp only [size,List.map_cons,List.sum_cons,List.length_cons,List.length_nil] at ih ⊢
        omega
    | cons x xs =>
      specialize ih (k + (xs.length - 2))
      have a := emit_shape k (lift x) xs
      rw [cut,List.length_append,a.2]
      refine ⟨?_,?_⟩
      · simp only [short,List.forall_mem_append]
        exact ⟨a.1,ih.1⟩
      · simp only [size,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
        omega

lemma emit_sound (f : α ⊕ ℕ → Bool) (k : ℕ) (x : Wish (α ⊕ ℕ)) (l : Card α)
    (h : all f (emit k x l)) :
    f x.1 = x.2 ∨ happy (f ∘ Sum.inl) l := by
  induction k, x, l using emit.induct with
  | case1 | case2 | case3 => simpa [emit,all,happy,lift,or_assoc] using h
  | case4 k x y z u l ih =>
    rw [emit,all_cons] at h
    have d := ih h.2
    have a := h.1
    simp only [happy,or_false,lift,aux,Function.comp_apply] at a d ⊢
    grind

lemma sound (f : α ⊕ ℕ → Bool) (k : ℕ) (C : List (Card α)) (h : all f (cut k C)) :
    all (f ∘ Sum.inl) C := by
  induction C generalizing k with
  | nil => simp [all]
  | cons L C ih =>
    cases L with
    | nil => simp [cut,happy] at h
    | cons x xs =>
      rw [cut,all_append] at h
      rw [all_cons]
      refine ⟨?_,ih _ h.2⟩
      simpa [lift,happy] using emit_sound f k (lift x) xs h.1

def ext (f : α → Bool) (u : ℕ → Bool) : α ⊕ ℕ → Bool := Sum.elim f u

def agree (u v : ℕ → Bool) (k : ℕ) := ∀ i < k, u i = v i

lemma stable (f : α → Bool) (u v : ℕ → Bool) (k : ℕ) (x : Wish (α ⊕ ℕ))
    (fresh : ∀ i, x.1 = .inr i → i < k) (e : agree u v k) :
    ext f u x.1 = ext f v x.1 := by
  cases h : x.1 with
  | inl => rfl
  | inr i => exact e i (fresh i h)

lemma emit_complete (f : α → Bool) (k : ℕ) (x : Wish (α ⊕ ℕ)) (l : Card α)
    (fresh : ∀ i, x.1 = .inr i → i < k) (u : ℕ → Bool)
    (h : ext f u x.1 = x.2 ∨ happy f l) :
    ∃ v, agree u v k ∧ ∀ w, agree v w (k + (l.length - 2)) → all (ext f w) (emit k x l) := by
  induction k, x, l using emit.induct generalizing u with
  | case1 | case2 | case3 =>
    refine ⟨u,fun _ _ => rfl,fun w e => ?_⟩
    rw [stable f u w _ _ (by simpa using fresh) e] at h
    simpa [emit,all,happy,lift,ext] using h
  | case4 k x y z a l ih =>
    let val := if ext f u x.1 = x.2 ∨ f y.1 = y.2 then false else true
    let v := Function.update u k val
    have hk : v k = val := Function.update_self _ _ _
    have hp : agree u v k := by
      intro i hi
      simp [v,Function.update_of_ne hi.ne]
    have hh : ext f v (aux k false : Wish (α ⊕ ℕ)).1 = false ∨ happy f (z::a::l) := by
      change v k = false ∨ _
      rw [hk]
      rw [happy] at h
      unfold val
      split <;> tauto
    obtain ⟨v',hv',hw⟩ := ih (by simp [aux]) v hh
    refine ⟨v',fun i hi => (hp i hi).trans (hv' i (by omega)),fun w e => ?_⟩
    simp only [List.length_cons] at e
    rw [emit, all_cons]
    refine ⟨?_,hw w (by simp only [List.length_cons]; convert e using 1; omega)⟩
    have e' : agree v w (k+1) := fun i hi => (hv' i hi).trans (e i (by omega))
    have ex := (stable f u v k x fresh hp).trans
      (stable f v w (k+1) x (fun i he => Nat.lt_succ_of_lt (fresh i he)) e')
    change ext f w x.1 = x.2 ∨ f y.1 = y.2 ∨ w k = true ∨ False
    rw [← ex,← e' k (by omega),hk]
    unfold val
    split <;> tauto

lemma complete (f : α → Bool) (k : ℕ) (C : List (Card α)) (h : all f C) (u : ℕ → Bool) :
    ∃ v, agree u v k ∧ all (ext f v) (cut k C) := by
  induction C generalizing k u with
  | nil => exact ⟨u,fun _ _ => rfl,by simp [cut,all]⟩
  | cons L C ih =>
    rw [all_cons] at h
    cases L with
    | nil => exact False.elim h.1
    | cons x xs =>
      obtain ⟨v,e,good⟩ := emit_complete f k (lift x) xs (by simp [lift]) u h.1
      obtain ⟨w,d,hw⟩ := ih (k + (xs.length - 2)) h.2 v
      exact ⟨w,fun i hi => (e i hi).trans (d i (by omega)), by
        rw [cut,all_append]; exact ⟨good w d,hw⟩⟩

lemma cut_correct (C : List (Card α)) :
    short (cut 0 C) ∧ (cut 0 C).length ≤ size C ∧ (possible (cut 0 C) ↔ possible C) := by
  refine ⟨(shape 0 C).1,(shape 0 C).2,?_,?_⟩
  · rintro ⟨f,h⟩
    exact ⟨_,sound f 0 C h⟩
  · rintro ⟨f,h⟩
    obtain ⟨_,_,hv⟩ := complete f 0 C h (fun _ => false)
    exact ⟨_,hv⟩

/-- Rectangular boards have two forward directions, right and down.
Allowed kinds encode the rim. For an absent neighbour no check is made. -/
structure Frame (P K : Type) where
  next : P → Bool → Option P
  fits : P → Bool → K → K → Bool
  allowed : P → K → Bool

namespace Frame
variable {P K : Type}

def valid (J : Frame P K) (u : P → K) :=
  (∀ p, J.allowed p (u p) = true) ∧
  ∀ p d q, J.next p d = some q → J.fits p d (u p) (u q) = true

variable [Fintype P] [Fintype K] [DecidableEq K]
noncomputable section

def enum (A : Type) [Fintype A] := (Finset.univ : Finset A).toList

@[simp] lemma mem_enum {A : Type} [Fintype A] (x : A) : x ∈ enum A := by simp [enum]
@[simp] lemma len_enum (A : Type) [Fintype A] : (enum A).length = Fintype.card A := by simp [enum]

def cards (J : Frame P K) : List (Card (P × K)) :=
  (enum P).map (fun p => (enum K).map fun k => ((p,k),true)) ++
  ((enum (P × K × K)).filter (fun x => x.2.1 != x.2.2)).map
    (fun x => [((x.1,x.2.1),false),((x.1,x.2.2),false)]) ++
  ((enum (P × Bool × K × K)).filter (fun x =>
    (J.next x.1 x.2.1).isSome && !J.fits x.1 x.2.1 x.2.2.1 x.2.2.2)).map
    (fun x => [((x.1,x.2.2.1),false),(((J.next x.1 x.2.1).getD x.1,x.2.2.2),false)]) ++
  ((enum (P × K)).filter (fun x => !J.allowed x.1 x.2)).map (fun x => [(x,false)])

omit [Fintype P] [Fintype K] [DecidableEq K] in
lemma map_happy (f : P × K → Bool) (p : P) (L : List K) :
    happy f (L.map fun k => ((p,k),true)) ↔ ∃ k ∈ L, f (p,k) = true := by
  induction L with
  | nil => simp [happy]
  | cons k L ih => simp [happy,ih]

lemma semantics (J : Frame P K) (f : P × K → Bool) :
    all f J.cards ↔
      (((∀ p, ∃ k, f (p,k) = true) ∧
      (∀ p k l, k ≠ l → f (p,k) = false ∨ f (p,l) = false)) ∧
      (∀ p d k l, (J.next p d).isSome = true → J.fits p d k l = false →
        f (p,k) = false ∨ f ((J.next p d).getD p,l) = false)) ∧
      (∀ p k, J.allowed p k = false → f (p,k) = false) := by
  simp only [cards,all_append]
  simp only [all,List.forall_mem_map]
  simp [map_happy,happy,and_imp]

lemma correct (J : Frame P K) : possible J.cards ↔ ∃ u, J.valid u := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := (semantics J f).mp h
    choose u hu using a
    refine ⟨u,?_,?_⟩
    · intro p
      cases he : J.allowed p (u p) with
      | true => rfl
      | false =>
        have := d p (u p) he
        simp [hu] at this
    · intro p dir q hq
      cases he : J.fits p dir (u p) (u q) with
      | true => rfl
      | false =>
        have := c p dir (u p) (u q) (by simp [hq]) he
        simp [hu,hq] at this
  · rintro ⟨u,a,b⟩
    refine ⟨fun x => decide (x.2 = u x.1),(semantics _ _).mpr ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩⟩
    · exact fun p => ⟨u p,by simp⟩
    · intro p k l ne
      simp only [decide_eq_false_iff_not]
      grind
    · intro p d k l hn he
      cases hq : J.next p d with
      | none => simp [hq] at hn
      | some q =>
        have := b p d q hq
        simp only [Option.getD_some,decide_eq_false_iff_not]
        grind
    · intro p k no
      have := a p
      simp only [decide_eq_false_iff_not]
      grind

lemma size_append (A B : List (Card α)) : size (A ++ B) = size A + size B := by
  simp [size]

lemma size_of_map {β : Type} (L : List β) (g : β → Card α) {n : ℕ}
    (h : ∀ x, (g x).length = n) : size (L.map g) = L.length * (n+1) := by
  induction L with
  | nil => simp [size]
  | cons b L ih =>
    change ((g b).length + 1) + size (L.map g) = _
    rw [h,ih,List.length_cons]
    ring

lemma cost (J : Frame P K) :
    size J.cards ≤ Fintype.card P * (1 + 3*Fintype.card K + 9*Fintype.card K^2) := by
  simp only [cards,size_append]
  rw [size_of_map _ _ (n := Fintype.card K) (by simp),
    size_of_map _ _ (n := 2) (by simp),size_of_map _ _ (n := 2) (by simp),
    size_of_map _ _ (n := 1) (by simp)]
  have h {A : Type} [Fintype A] (g : A → Bool) : ((enum A).filter g).length ≤ Fintype.card A :=
    (List.length_filter_le _ _).trans_eq (len_enum A)
  apply le_trans (add_le_add (add_le_add
    (add_le_add le_rfl (Nat.mul_le_mul_right _ (h _))) (Nat.mul_le_mul_right _ (h _)))
      (Nat.mul_le_mul_right _ (h _)))
  simp only [len_enum,Fintype.card_prod,Fintype.card_bool]
  exact le_of_eq (by ring)

end
end Frame

theorem certificate :
    (∀ (α : Type) (C : List (Card α)),
      short (cut 0 C) ∧ (cut 0 C).length ≤ size C ∧ (possible (cut 0 C) ↔ possible C)) ∧
    (∀ (P K : Type) [Fintype P] [Fintype K] [DecidableEq K] (J : Frame P K),
      short (cut 0 J.cards) ∧
      (cut 0 J.cards).length ≤ Fintype.card P * (1 + 3*Fintype.card K + 9*Fintype.card K^2) ∧
      (possible (cut 0 J.cards) ↔ ∃ u, J.valid u)) := by
  refine ⟨fun _ => cut_correct,?_⟩
  intro P K _ _ _ J
  obtain ⟨h,l,e⟩ := cut_correct J.cards
  exact ⟨h,l.trans J.cost,e.trans J.correct⟩

end Arche.Lessons.Astra.ClaimsHard1.Cards
