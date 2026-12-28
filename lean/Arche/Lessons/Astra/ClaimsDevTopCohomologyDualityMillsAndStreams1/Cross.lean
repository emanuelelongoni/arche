import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Cross

abbrev Town := Fin 7
abbrev Road := Town × Fin 3
abbrev Mill := Town × Bool
abbrev Trip := List (Road × Bool)

-- Three positive edge directions, horizontal, vertical and diagonal.
def src (e : Road) := e.1
def dst (e : Road) := e.1 + ![1,2,3] e.2
def X (e : Road) : ℤ := ![1,0,1] e.2
def Y (e : Road) : ℤ := ![0,1,1] e.2

-- A mill is indexed by the lower left corner of the lifted square,
-- and false (lower triangle) or true (upper triangle).
def corners (f : Mill) : Finset Town :=
  {f.1, f.1 + (if f.2 then 2 else 1), f.1 + 3}

def left (e : Road) : Mill :=
  ![(e.1,false), (e.1-1,false), (e.1,true)] e.2

def right (e : Road) : Mill :=
  ![(e.1-2,true), (e.1,true), (e.1,false)] e.2

-- Right to left across a horizontal road raises the square by one,
-- across a vertical road moves it left, and across a diagonal keeps it.
def C (e : Road) : ℤ := ![0,-1,0] e.2
def D (e : Road) : ℤ := ![1,0,0] e.2

/-- Every transition is indexed by the crossed road and a direction.
The same format encodes a road trip with endpoints src,dst. -/
def Path {α : Type} (s t : Road → α) : Trip → α → α → Prop
  | [], x, y => x = y
  | (e,b)::l, x, y => x = (if b then s e else t e) ∧
      Path s t l (if b then t e else s e) y

def Loop {α : Type} (s t : Road → α) (l : Trip) := ∃ x, Path s t l x x

def total (l : Trip) (f : Road → ℤ) :=
  (l.map (fun eb => if eb.2 then f eb.1 else -f eb.1)).sum

def delta {α : Type} [DecidableEq α] (i j : α) : ℤ := if i = j then 1 else 0

/-- Positive crossings minus negative crossings for each road. -/
def toll (l : Trip) (e : Road) : ℤ := total l (delta e)

lemma telescope {α : Type} {s t : Road → α} {l : Trip} {x y : α}
    (h : Path s t l x y) (f : α → ℤ) :
    total l (fun e => f (t e) - f (s e)) = f y - f x := by
  induction l generalizing x with
  | nil => simp [total,show x = y from h]
  | cons p l ih =>
    obtain ⟨e,b⟩ := p
    rw [Path] at h
    rcases h with ⟨rfl,h⟩
    have he := ih h
    unfold total at *
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,List.sum_cons] at * <;>
      linarith

lemma cycle {α : Type} {s t : Road → α} {l : Trip} (h : Loop s t l) (f : α → ℤ) :
    total l (fun e => f (t e) - f (s e)) = 0 := by
  obtain ⟨_,hp⟩ := h
  rw [telescope hp,sub_self]

lemma add (l : Trip) (f g : Road → ℤ) :
    total l (fun e => f e + g e) = total l f + total l g := by
  induction l with
  | nil => simp [total]
  | cons p l ih =>
    obtain ⟨e,b⟩ := p
    unfold total at *
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,List.sum_cons] <;> linarith

lemma sub (l : Trip) (f g : Road → ℤ) :
    total l (fun e => f e - g e) = total l f - total l g := by
  induction l with
  | nil => simp [total]
  | cons p l ih =>
    obtain ⟨e,b⟩ := p
    unfold total at *
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,List.sum_cons] <;> linarith

lemma mul (l : Trip) (k : ℤ) (f : Road → ℤ) :
    total l (fun e => k * f e) = k * total l f := by
  induction l with
  | nil => simp [total]
  | cons p l ih =>
    obtain ⟨e,b⟩ := p
    unfold total at *
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,List.sum_cons,mul_add,
      mul_neg,ih]

lemma lower : ∀ (i : Town) (e : Road),
    delta (i,false) (left e) - delta (i,false) (right e) =
    delta (i,0) e + delta (i+1,1) e - delta (i,2) e := by decide +kernel

lemma upper : ∀ (i : Town) (e : Road),
    delta (i,true) (right e) - delta (i,true) (left e) =
    delta (i,1) e + delta (i+2,0) e - delta (i,2) e := by decide +kernel

lemma balance {l : Trip} (h : Loop right left l) (i : Town) :
    toll l (i,0) + toll l (i+1,1) = toll l (i,2) ∧
    toll l (i,1) + toll l (i+2,0) = toll l (i,2) := by
  have a := cycle h (delta (i,false))
  have b := cycle h (delta (i,true))
  have u : total l (fun e => delta (i,true) (right e) - delta (i,true) (left e)) = 0 := by
    rw [sub] at b ⊢
    linarith
  simp_rw [lower] at a
  simp_rw [upper] at u
  rw [sub,add] at a u
  exact ⟨sub_eq_zero.mp a,sub_eq_zero.mp u⟩

lemma sum_total (l : Trip) (f : Town → Road → ℤ) :
    total l (fun e => ∑ i, f i e) = ∑ i, total l (f i) := by
  induction l with
  | nil => simp [total]
  | cons p l ih =>
    obtain ⟨e,b⟩ := p
    unfold total at *
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,List.sum_cons,
      Finset.sum_add_distrib,Finset.sum_neg_distrib,ih]

lemma drift (l : Trip) :
    total l D = ∑ i : Town, toll l (i,0) ∧ -total l C = ∑ i : Town, toll l (i,1) := by
  have hd : D = fun e => ∑ i : Town, delta (i,0) e := by
    funext e
    exact (show ∀ a, D a = ∑ i : Town, delta (i,0) a by decide +kernel) e
  have hc : C = fun e => (-1) * ∑ i : Town, delta (i,1) e := by
    funext e
    exact (show ∀ a, C a = (-1) * ∑ i : Town, delta (i,1) a by decide +kernel) e
  rw [hd,hc,mul,sum_total l (fun i => delta (i,0)),sum_total l (fun i => delta (i,1))]
  simp [toll]

def potential (l : Trip) (i : Town) : ℤ := ∑ j : Town, ((j-i).val:ℤ) * toll l (j,0)

lemma jump (l : Trip) (i : Town) :
    potential l (i+1) - potential l i = 7 * toll l (i,0) - total l D := by
  have eq : ∀ i j : Town, ((j-(i+1)).val:ℤ) - (j-i).val = (if j = i then 7 else 0) - 1 := by
    decide +kernel
  rw [potential,potential,← Finset.sum_sub_distrib]
  simp_rw [← sub_mul,eq,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,one_mul]
  simp [(drift l).1]

lemma vertical {l : Trip} (h : Loop right left l) (i : Town) :
    potential l (i+2) - potential l i = 7 * toll l (i,1) + total l C := by
  let f (j : Town) := potential l (j+2) - potential l j - 7 * toll l (j,1)
  have next (j : Town) : f (j+1) = f j := by
    have he : ∀ j : Town, j+1+2 = j+2+1 := by decide
    unfold f
    rw [he]
    obtain ⟨a,b⟩ := balance h j
    linarith [jump l j,jump l (j+2)]
  have same (j : Town) : f j = f i := by
    have H (k : Town) : f k = f 0 := by
      have H₁ : f 1 = f 0 := next 0
      have H₂ : f 2 = f 0 := (next 1).trans H₁
      have H₃ : f 3 = f 0 := (next 2).trans H₂
      have H₄ : f 4 = f 0 := (next 3).trans H₃
      have H₅ : f 5 = f 0 := (next 4).trans H₄
      have H₆ : f 6 = f 0 := (next 5).trans H₅
      fin_cases k <;> first | rfl | assumption
    exact (H j).trans (H i).symm
  have hs : (∑ j : Town, f j) = 7 * f i := by
    rw [Finset.sum_congr rfl (fun j _ => same j)]
    simp [Town]
  have shift : (∑ j : Town, potential l (j+2)) = ∑ j, potential l j :=
    Equiv.sum_comp (Equiv.addRight (2:Town)) (potential l)
  unfold f at hs
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,shift,← Finset.mul_sum,← (drift l).2] at hs
  linarith

lemma corrected {l : Trip} (h : Loop right left l) (e : Road) :
    7 * toll l e = total l D * X e - total l C * Y e +
      (potential l (dst e) - potential l (src e)) := by
  obtain ⟨i,k⟩ := e
  fin_cases k <;> simp [src,dst,X,Y]
  · linarith [jump l i]
  · linarith [vertical h i]
  · have hv := vertical h (i+1)
    rw [show i+1+2 = i+3 from (show ∀ u : Town, u+1+2 = u+3 by decide) i] at hv
    linarith [jump l i,(balance h i).1]

theorem intersection {river walk : Trip} (hr : Loop right left river)
    (hw : Loop src dst walk) :
    7 * total walk (toll river) =
    total walk X * total river D - total walk Y * total river C := by
  rw [← mul,funext (corrected hr),add,cycle hw,sub,mul,mul]
  ring

set_option maxHeartbeats 1000000 in
/-- The chosen left and right mills are precisely the triangles sharing
this road in the given triangulation. -/
theorem incidence : ∀ e : Road, left e ≠ right e ∧ ∀ f : Mill,
    (src e ∈ corners f ∧ dst e ∈ corners f) ↔ f = left e ∨ f = right e := by
  decide +kernel

theorem certificate (river walk : Trip) (hr : Loop right left river)
    (hw : Loop src dst walk) (a b c d : ℤ)
    (ha : total walk X = a) (hb : total walk Y = b)
    (hc : total river C = c) (hd : total river D = d) :
    7 * total walk (toll river) = a*d-b*c ∧
    (total walk (toll river) : ℚ) = ((a:ℚ)*d-b*c)/7 := by
  subst a b c d
  refine ⟨intersection hr hw,?_⟩
  rw [eq_div_iff (by norm_num : (7:ℚ) ≠ 0),mul_comm]
  exact_mod_cast intersection hr hw

end Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Cross
