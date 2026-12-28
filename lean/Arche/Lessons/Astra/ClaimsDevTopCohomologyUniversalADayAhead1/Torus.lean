import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Torus

abbrev V := ZMod 7
/-- The three forward roads out of each town. Reverse traversal negates the entry. -/
abbrev Table := V → Fin 3 → ℚ

def offset : Fin 3 → V := ![1,2,3]
def f : Table := fun _ => ![1,0,1]
def g : Table := fun _ => ![0,1,1]

def Cocycle (h : Table) : Prop := ∀ i,
  h i 0 + h (i + 1) 1 = h i 2 ∧ h i 1 + h (i + 2) 0 = h i 2

def combine (x y : ℚ) (c : V → ℚ) : Table := fun i k =>
  x * f i k + y * g i k + (c (i + offset k) - c i)

private theorem combined (x y : ℚ) (c : V → ℚ) : Cocycle (combine x y c) := by
  intro i
  simp [combine, f, g, offset, show i+1+2 = i+3 by ring, show i+2+1 = i+3 by ring]
  constructor <;> ring

abbrev Step := Fin 3 × Bool
def next (i : V) (s : Step) := if s.2 then i + offset s.1 else i - offset s.1

def finish (i : V) : List Step → V
  | [] => i
  | s :: l => finish (next i s) l

def total (h : Table) (i : V) : List Step → ℚ
  | [] => 0
  | s :: l => (if s.2 then h i s.1 else -h (next i s) s.1) + total h (next i s) l

def Class (i : V) (l : List Step) (a b : ℚ) : Prop :=
  finish i l = i ∧ total f i l = a ∧ total g i l = b

def first : List Step := [(0,true), (0,true), (1,false)]
def second : List Step := [(0,true), (1,true), (1,true), (1,true)]

private theorem walk (x y : ℚ) (c : V → ℚ) (i : V) (l : List Step) :
    total (combine x y c) i l =
    x * total f i l + y * total g i l + (c (finish i l) - c i) := by
  induction l generalizing i with
  | nil => simp [finish,total]
  | cons s l ih =>
    simp only [total, finish, ih]
    cases h : s.2 <;> simp [combine, next, h] <;> ring

private theorem closed (x y : ℚ) (c : V → ℚ) {i : V} {l : List Step} {a b : ℚ}
    (h : Class i l a b) : total (combine x y c) i l = x*a + y*b := by
  rw [walk, h.1, h.2.1, h.2.2, sub_self, add_zero]

private theorem decompose (h : Table) (hh : Cocycle h) :
    ∃ x y c, h = combine x y c := by
  let x := (h 0 0 + h 1 0 + h 2 0 + h 3 0 + h 4 0 + h 5 0 + h 6 0) / 7
  let c (i : V) := ∑ j ∈ Finset.range i.val, (h j 0 - x)
  have hc (i : V) : h i 0 = x + (c (i + 1) - c i) := by
    by_cases hi : i.val + 1 < 7
    · have he : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add, show (1 : V).val = 1 by decide, Nat.mod_eq_of_lt hi]
      simp only [c, he, Finset.sum_range_succ, ZMod.natCast_zmod_val]
      ring
    · have hv : i.val = 6 := by have := i.val_lt; omega
      have he : i + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val i, hv]; decide
      have he' : i = 6 := by rw [← ZMod.natCast_zmod_val i, hv]; decide
      simp only [c, he, hv, ZMod.val_zero, x]
      norm_num [Finset.sum_range_succ, -Finset.sum_sub_distrib]
      rw [he']
      ring
  let q (i : V) := h i 1 - (c (i + 2) - c i)
  have hq (i : V) : q (i + 1) = q i := by
    have eq := (hh i).1.trans (hh i).2.symm
    rw [hc i, hc (i+2), show i+2+1 = i+1+2 by ring] at eq
    unfold q
    linarith
  have const (i : V) : q i = q 0 := by
    rw [← ZMod.natCast_zmod_val i]
    generalize i.val = n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hq, ih]
  refine ⟨x, q 0, c, ?_⟩
  funext i k
  rw [← const i]
  fin_cases k <;> simp [combine, f, g, offset, q]
  · exact hc i
  · rw [← (hh i).2, hc (i+2), show i+2+1 = i+3 by ring]
    ring

private theorem loop1 : Class 1 first 2 (-1) := by unfold Class; decide +kernel
private theorem loop2 : Class 1 second 1 3 := by unfold Class; decide +kernel

private theorem unique (x y a b : ℚ) (c d : V → ℚ)
    (h : combine x y c = combine a b d) : x = a ∧ y = b := by
  have e := closed x y c loop1
  have e' := closed x y c loop2
  rw [h, closed a b d loop1] at e
  rw [h, closed a b d loop2] at e'
  constructor <;> linarith

theorem m3 :
    Cocycle f ∧ Cocycle g ∧ next 1 (0,true) = 2 ∧ next 2 (0,true) = 3 ∧
    Class 1 first 2 (-1) ∧ Class 1 second 1 3 ∧
    (∀ x y c, Cocycle (combine x y c)) ∧
    (∀ x y c i l a b, Class i l a b → total (combine x y c) i l = x*a + y*b) ∧
    ∀ h, Cocycle h → ∃! p : ℚ × ℚ, ∃ c, h = combine p.1 p.2 c := by
  refine ⟨by intro i; simp [f], by intro i; simp [g], by decide, by decide, loop1,
    loop2, combined, fun x y c _ _ _ _ => closed x y c, ?_⟩
  intro h hh
  obtain ⟨x,y,c,he⟩ := decompose h hh
  refine ⟨(x,y), ⟨c,he⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨d,hd⟩
  exact Prod.ext (unique a b x y d c (hd.symm.trans he)).1
    (unique a b x y d c (hd.symm.trans he)).2

def clock (i : V) : ℚ := 4 * (i.val : ℚ) / 7
def integralTable := combine (3/7) (-1/7) clock
def integerEntry (i : V) (k : Fin 3) : ℤ :=
  ![1,1,2] k - if i.val + (k.val+1) < 7 then 0 else 4

set_option maxHeartbeats 1000000 in
private theorem whole : ∀ i k, integralTable i k = (integerEntry i k : ℚ) := by
  decide +kernel

theorem m6 :
    Cocycle integralTable ∧ (∀ i k, integralTable i k = (integerEntry i k : ℚ)) ∧
    (∀ c i l, Class i l 2 (-1) → total (combine (3/7) (-1/7) c) i l = 1) ∧
    (∀ c i l, Class i l 1 3 → total (combine (3/7) (-1/7) c) i l = 0) ∧
    (∀ (x y : ℤ) c i l j w, Class i l 2 (-1) → Class j w 1 3 →
      3 * total (combine x y c) i l + total (combine x y c) j w = 7 * (x : ℚ)) ∧
    ∀ (x y : ℤ) (c : V → ℚ), integralTable ≠ combine x y c := by
  refine ⟨combined _ _ _, whole, ?_, ?_, ?_, ?_⟩
  · intro c i l h
    rw [closed _ _ _ h]
    norm_num
  · intro c i l h
    rw [closed _ _ _ h]
    norm_num
  · intro x y c i l j w h k
    rw [closed _ _ _ h, closed _ _ _ k]
    ring
  · intro x y c he
    have eq := (unique _ _ _ _ clock c he).1
    have hz : 3 = 7 * (x : ℚ) := by linarith
    have heq : 3 = 7 * x := by exact_mod_cast hz
    omega

end Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Torus
