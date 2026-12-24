import Mathlib
import Arche.Lessons.Knots.Bracket

namespace Arche.Lessons.Knots.Alternating
open Arche.Lessons.Knots.Bracket Bracket.Resolution

def Span (f : ℤ → ℤ) (n : ℤ) : Prop :=
  ∃ l u, f l ≠ 0 ∧ f u ≠ 0 ∧ (∀ i, f i ≠ 0 → l ≤ i ∧ i ≤ u) ∧ u-l = n

/-- top.knots.alternating.proof s1. Translating every exponent by the
same integer and changing the common sign preserves span. -/
theorem translate (f : ℤ → ℤ) (s k n : ℤ) (hs : s ≠ 0) :
    Span (fun i => s * f (i-k)) n ↔ Span f n := by
  simp only [Span,mul_ne_zero_iff,hs,ne_eq,not_false_eq_true,true_and]
  constructor
  · rintro ⟨l,u,a,b,c,d⟩
    refine ⟨l-k,u-k,a,b,?_,by omega⟩
    intro i h
    have := c (i+k) (by simpa using h)
    omega
  · rintro ⟨l,u,a,b,c,d⟩
    refine ⟨l+k,u+k,by simpa,by simpa,?_,by omega⟩
    intro i h
    have := c (i-k) h
    omega

/- A record of successive smoothings, read from the final circle back
to the original projection. Counts omit the first circle on either side. -/
inductive Record : ℕ → ℕ → ℕ → Prop
  | base : Record 0 0 0
  | left {c a b d} : Record c a b → (d+1 = b ∨ b+1 = d) → Record (c+1) a d
  | right {c a b d} : Record c a b → (d+1 = a ∨ a+1 = d) → Record (c+1) d b

/-- top.knots.alternating.proof s2. Induction on the smoothing record. -/
theorem count {c a b : ℕ} (r : Record c a b) : a+b ≤ c := by
  induction r <;> omega

/- Nonvanishing, including diagrams with no crossings. At A = 1 in
characteristic three the loop value is one, so every state gives one. -/
inductive Depth : Resolution → ℕ → Prop
  | leaf (n) : Depth (.leaf n) 0
  | fork {a b n} : Depth a n → Depth b n → Depth (.fork a b) (n+1)

theorem atOne {t c} (h : Depth t c) : eval (1 : ZMod 3) t = 2^c := by
  induction h with
  | leaf =>
    have e : δ (1 : ZMod 3) = 1 := by simp [δ]; decide
    simp [eval,e]
  | fork _ _ i j => simp [eval,i,j,pow_succ,mul_two]

/-- top.knots.alternating.proof. A full state tree has nonzero bracket
after reduction modulo three at one. -/
theorem nonzero {t c} (h : Depth t c) : eval (1 : ZMod 3) t ≠ 0 := by
  rw [atOne h]
  exact pow_ne_zero _ (by decide)

/-- Coefficient at offset i of the n-th power of the loop value. -/
def coeff : ℕ → ℤ → ℤ
  | 0,i => if i = 0 then 1 else 0
  | n+1,i => -coeff n (i-2) - coeff n (i+2)

/-- top.knots.alternating.proof s3. No term exceeds the two bounds. -/
theorem limits (n : ℕ) (i : ℤ) (h : i < -2*(n:ℤ) ∨ 2*(n:ℤ) < i) :
    coeff n i = 0 := by
  induction n generalizing i with
  | zero => simp [coeff,show i ≠ 0 by omega]
  | succ n ih =>
    rw [coeff,ih (i-2) (by omega),ih (i+2) (by omega)]
    simp

/-- top.knots.alternating.proof s3. Along a sequence of A to B changes
the upper endpoint never increases. Reversing the exponent gives the
same calculation starting from B. -/
theorem changes (n : ℕ) (d : ℤ) (steps : List Bool) :
    let endCount := steps.foldl (fun z b => if b then z+1 else z-1) n
    d - 2*steps.length + 2*(endCount : ℤ) ≤ d + 2*(n : ℤ) := by
  induction steps generalizing n with
  | nil => simp
  | cons s l ih =>
    cases s <;> simp only [List.foldl_cons,List.length_cons,ite_true,Bool.false_eq_true,ite_false]
    · have := ih (n-1)
      omega
    · have := ih (n+1)
      omega

/-- top.knots.alternating.proof s3. Difference of the two bounds. -/
theorem difference {c a b : ℕ} (r : Record c a b) :
    (c:ℤ)+2*a - (-(c:ℤ)-2*b) ≤ 4*c := by
  have := count r
  omega

/-- top.knots.alternating.proof s4. The extreme coefficients are units. -/
theorem ends (n : ℕ) :
    coeff n (2*n) = (-1)^n ∧ coeff n (-2*n) = (-1)^n := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    constructor
    · rw [coeff,limits n _ (by right; omega : 2*((n+1:ℕ):ℤ)+2 < -2*(n:ℤ) ∨
        2*(n:ℤ) < 2*((n+1:ℕ):ℤ)+2)]
      rw [show 2*((n+1:ℕ):ℤ)-2 = 2*n by omega,ih.1,pow_succ]
      ring
    · rw [coeff,limits n _ (by left; omega : -2*((n+1:ℕ):ℤ)-2 < -2*(n:ℤ) ∨
        2*(n:ℤ) < -2*((n+1:ℕ):ℤ)-2)]
      rw [show -2*((n+1:ℕ):ℤ)+2 = -2*n by omega,ih.2,pow_succ]
      ring

/-- top.knots.alternating.proof s4. An initial join loses four degrees
even when every subsequent change splits a circle. -/
theorem firstJoin (n : ℕ) (d : ℤ) (steps : List Bool) :
    let finalCount := steps.foldl (fun z b => if b then z+1 else z-1) n
    d - 2 - 2*steps.length + 2*(finalCount : ℤ) ≤ d + 2*((n+1:ℕ):ℤ) - 4 := by
  have := changes n (d-2) steps
  omega

def sumAt (L : List (ℤ × ℕ)) (i : ℤ) :=
  (L.map (fun p => coeff p.2 (i-p.1))).sum

/-- top.knots.alternating.proof s3. Every nonzero coefficient comes
from a state whose interval contains the exponent. -/
theorem contributes (L : List (ℤ × ℕ)) (i : ℤ) (h : sumAt L i ≠ 0) :
    ∃ p ∈ L, p.1 - 2*p.2 ≤ i ∧ i ≤ p.1 + 2*p.2 := by
  induction L with
  | nil => simp [sumAt] at h
  | cons p L ih =>
    by_cases e : p.1 - 2*p.2 ≤ i ∧ i ≤ p.1 + 2*p.2
    · exact ⟨p,by simp,e⟩
    have z := limits p.2 (i-p.1) (by omega)
    have h' : sumAt L i ≠ 0 := by simpa [sumAt,z] using h
    obtain ⟨q,hq,b⟩ := ih h'
    exact ⟨q,List.mem_cons_of_mem _ hq,b⟩

/-- top.knots.alternating.proof s4. If the remaining state intervals
miss an endpoint, summing cannot cancel its unit coefficient. -/
theorem survives (L : List (ℤ × ℕ)) (d : ℤ) (n : ℕ) (i : ℤ)
    (edge : i = d + 2*n ∨ i = d - 2*n)
    (outside : ∀ p ∈ L, i < p.1 - 2*p.2 ∨ p.1 + 2*p.2 < i) :
    sumAt ((d,n)::L) i = (-1)^n := by
  have z : sumAt L i = 0 := by
    by_contra h
    obtain ⟨p,hp,b⟩ := contributes L i h
    have := outside p hp
    omega
  change coeff n (i-d) + sumAt L i = _
  rw [z,add_zero]
  rcases edge with e | e
  · rw [show i-d = 2*n by omega]
    exact (ends n).1
  · rw [show i-d = -2*n by omega]
    exact (ends n).2

end Arche.Lessons.Knots.Alternating
