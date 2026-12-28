import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Projective

/-- c → i, i → i+1, i → i+2. Reversing an edge negates its entry. -/
structure OneCochain where
  spoke : Fin 5 → ℤ
  rim : Fin 5 → ℤ
  diagonal : Fin 5 → ℤ

/-- false selects [c,i,i+1], true selects [i,i+1,i+3]. -/
abbrev Face := Bool × Fin 5

def delta (f : OneCochain) : Face → ℤ
  | (false, i) => f.spoke i + f.rim i - f.spoke (i+1)
  | (true, i) => f.rim i + f.diagonal (i+1) + f.diagonal (i+3)

/-- The vertex function has value a at c and values b on the other vertices. -/
def gradient (a : ℤ) (b : Fin 5 → ℤ) : OneCochain where
  spoke i := b i - a
  rim i := b (i+1) - b i
  diagonal i := b (i+2) - b i

def oriented (rev : Face → Bool) (u : Face → ℤ) (t : Face) :=
  if rev t then -u t else u t

def unit (t s : Face) : ℤ := if s = t then 1 else 0

lemma total (f : OneCochain) :
    ∑ t, delta f t = 2 * ((∑ i, f.rim i) + ∑ i, f.diagonal i) := by
  have shift (u : Fin 5 → ℤ) (k : Fin 5) : ∑ i, u (i+k) = ∑ i, u i :=
    Equiv.sum_comp (Equiv.addRight k) u
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [delta, Finset.sum_add_distrib, Finset.sum_sub_distrib, shift]
  ring

lemma parity (rev : Face → Bool) (f : OneCochain) :
    Even (∑ t, oriented rev (delta f) t) := by
  let a := fun t => if rev t then delta f t else 0
  have e : ∀ t, oriented rev (delta f) t = delta f t - 2 * a t := by
    intro t
    unfold oriented a
    split <;> ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, total]
  exact ⟨(∑ i, f.rim i) + (∑ i, f.diagonal i) - ∑ t, a t, by ring⟩

def L (d : Fin 5 → ℤ) (i : Fin 5) := d (i+1) + d (i+3)

def alt (d : Fin 5 → ℤ) (i : Fin 5) :=
  d (i+4) - d (i+1) + d (i+3) - d i + d (i+2)

lemma solve (d : Fin 5 → ℤ) (i : Fin 5) : L (alt d) i = 2 * d i := by
  fin_cases i <;> simp [L, alt, Fin.reduceFinMk] <;> ring

lemma unique (d : Fin 5 → ℤ) (i : Fin 5) : alt (L d) i = 2 * d i := by
  fin_cases i <;> simp [L, alt, Fin.reduceFinMk] <;> ring

lemma twice (rev : Face → Bool) (v : Face → ℤ) :
    ∃ f, oriented rev (delta f) = fun t => 2 * v t := by
  let u := oriented rev v
  let d := fun i => u (true,i) - u (false,i)
  let f : OneCochain := ⟨0, fun i => 2 * u (false,i), alt d⟩
  have he : ∀ t, delta f t = 2 * u t := by
    rintro ⟨b,i⟩
    cases b
    · simp [delta, f]
    · change 2 * u (false,i) + alt d (i+1) + alt d (i+3) = _
      rw [add_assoc, ← L, solve]
      unfold d
      ring
  refine ⟨f, funext fun t => ?_⟩
  unfold oriented
  rw [he]
  unfold u oriented
  split <;> ring

lemma exact_one (f : OneCochain) (hf : delta f = 0) :
    ∃ a b, f = gradient a b := by
  have rim (i : Fin 5) : f.rim i = f.spoke (i+1) - f.spoke i := by
    have h := congrFun hf (false,i)
    simp only [delta, Pi.zero_apply] at h
    omega
  let d := fun i => f.diagonal i - (f.spoke (i+2) - f.spoke i)
  have hz : L d = 0 := by
    funext i
    have h := congrFun hf (true,i)
    simp only [delta, Pi.zero_apply, rim] at h
    have h1 : ∀ j : Fin 5, j + 1 + 2 = j + 3 := by decide
    have h2 : ∀ j : Fin 5, j + 3 + 2 = j := by decide
    simp only [L, d, h1, h2, Pi.zero_apply]
    omega
  have diag (i : Fin 5) : f.diagonal i = f.spoke (i+2) - f.spoke i := by
    have h := unique d i
    rw [hz] at h
    simp only [alt, Pi.zero_apply, d] at h
    omega
  refine ⟨0, f.spoke, ?_⟩
  unfold gradient
  simp only [sub_zero, ← funext rim, ← funext diag]

theorem certificate :
    (∀ rev f, Even (∑ t, oriented rev (delta f) t)) ∧
    (∀ rev t, (¬ ∃ f, oriented rev (delta f) = unit t) ∧
      ∃ f, oriented rev (delta f) = fun s => 2 * unit t s) ∧
    (∀ f, delta f = 0 → ∃ a b, f = gradient a b) := by
  refine ⟨parity, fun rev t => ⟨?_, twice rev (unit t)⟩, exact_one⟩
  rintro ⟨f,h⟩
  have he := parity rev f
  rw [h] at he
  simp [unit] at he

end Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Projective
