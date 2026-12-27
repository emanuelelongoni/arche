import Mathlib

namespace Arche.Lessons.Astra.ChemShapes2.Prism

abbrev V := Fin 6
-- Coordinates (x,y,z) stand for the Euclidean point (x,√3 y,z).
abbrev Point := ℤ × ℤ × ℤ
abbrev Shape := V → Point

-- Two equilateral bases of circumradius 2, at heights ±1.
def prism : Shape := ![(2,0,1),(-1,-1,-1),(-1,1,1),(2,0,-1),(-1,-1,1),(-1,1,-1)]
-- A hexagon of radius 2 with alternating heights ±1 (2t² ≠ r²).
def raised : Shape := ![(2,0,1),(1,1,-1),(-1,1,1),(-2,0,-1),(-1,-1,1),(1,-1,-1)]

def sq (p : Shape) (i j : V) : ℤ :=
  let d := p i - p j
  d.1^2 + 3*d.2.1^2 + d.2.2^2

-- Euclidean determinant divided by the common positive factor √3.
def vol (p : Shape) (i j k l : V) : ℤ :=
  let a := p j - p i
  let b := p k - p i
  let c := p l - p i
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1) - a.2.1*(b.1*c.2.2-b.2.2*c.1) +
    a.2.2*(b.1*c.2.1-b.2.1*c.1)

def symmetry (p : Shape) (f : Equiv.Perm V) :=
  ∀ i j, sq p (f i) (f j) = sq p i j

-- The four corners 0,2,4,1 form an affine frame in both shapes.
def allowed (p : Shape) (proper : Bool) (f : Equiv.Perm V) :=
  symmetry p f ∧ (proper = true → vol p (f 0) (f 2) (f 4) (f 1) = vol p 0 2 4 1)

theorem frames : vol prism 0 2 4 1 ≠ 0 ∧ vol raised 0 2 4 1 ≠ 0 := by decide

theorem sameActions (proper : Bool) (f : Equiv.Perm V) :
    allowed prism proper f ↔ allowed raised proper f := by
  have table : ∀ i j k l, sq prism i j = sq prism k l ↔ sq raised i j = sq raised k l := by
    decide +kernel
  have sy : symmetry prism f ↔ symmetry raised f := by
    unfold symmetry
    simp only [table]
  have test : ∀ i j k l, sq prism i j = sq prism 0 2 → sq prism i k = sq prism 0 4 →
      sq prism i l = sq prism 0 1 →
      (vol prism i j k l = vol prism 0 2 4 1 ↔ vol raised i j k l = vol raised 0 2 4 1) := by
    decide +kernel
  unfold allowed
  rw [← sy]
  exact and_congr_right fun h => imp_congr_right fun _ =>
    test _ _ _ _ (h 0 2) (h 0 4) (h 0 1)


-- Numbering the six vertices cyclically, a symmetry is fixed by
-- the images of sites 0 and 1.
def action (k : V) (b : Bool) (i : V) := if b then k - i else k + i

theorem allMoves (f : Equiv.Perm V) (proper : Bool) :
    allowed prism proper f ↔
      ∃ k b, (∀ i, f i = action k b i) ∧
        (proper = true → k.val % 2 = if b then 1 else 0) := by
  have distTable : ∀ k b i j,
      sq prism (action k b i) (action k b j) = sq prism i j := by decide +kernel
  have signs : ∀ k b, vol prism (action k b 0) (action k b 2)
      (action k b 4) (action k b 1) = vol prism 0 2 4 1 ↔
      k.val % 2 = if b then 1 else 0 := by decide
  constructor
  · rintro ⟨h,ha⟩
    have start : ∀ x y, sq prism x y = sq prism 0 1 → ∃ b, y = action x b 1 := by decide
    obtain ⟨b,hb⟩ := start _ _ (h 0 1)
    have h0 : f 0 = action (f 0) b 0 := by simp [action]
    have det : ∀ x y i j, sq prism x y = sq prism 0 1 →
        sq prism x i = sq prism x j → sq prism y i = sq prism y j → i = j := by decide +kernel
    have hf (i : V) : f i = action (f 0) b i := by
      apply det (f 0) (f 1) _ _ (h 0 1)
      · rw [h]
        have z := distTable (f 0) b 0 i
        rw [← h0] at z
        exact z.symm
      · rw [h, hb, distTable]
    refine ⟨f 0,b,hf,fun hp => (signs _ _).mp ?_⟩
    have eq := ha hp
    rw [hf 2, hf 4, hf 1] at eq
    rw [← h0]
    exact eq
  · rintro ⟨k,b,hf,hp⟩
    exact ⟨fun i j => by rw [hf,hf,distTable], fun p => by
      simp only [hf]; exact (signs _ _).mpr (hp p)⟩

def forms {L : Type*} (p : Shape) (proper : Bool) (choices : Set (V → L)) :
    Set (Set (V → L)) :=
  (fun lab => {g | ∃ f, allowed p proper f ∧ g = lab ∘ f}) '' choices

def similar (p q : Shape) : Prop :=
  ∃ (f : Equiv.Perm V) (a : ℝ), 0 < a ∧ ∀ i j, (sq q (f i) (f j) : ℝ) = a * sq p i j

theorem farthest :
    (∀ i j, (∀ k, sq prism i k ≤ sq prism i j) ↔ j = i+1 ∨ j = i-1) ∧
    (∀ i j, (∀ k, sq raised i k ≤ sq raised i j) ↔ j = i+3) := by decide +kernel

theorem different : ¬ similar prism raised := by
  have two : ∀ i : V, (∀ j, sq prism i j ≤ sq prism i (i+1)) ∧
      sq prism i (i+1) = sq prism i (i-1) ∧ i+1 ≠ i-1 := by decide
  have one : ∀ i j : V, j ≠ i+3 → sq raised i j < sq raised i (i+3) := by decide
  rintro ⟨f,a,ha,h⟩
  have top (i j : V) (hm : ∀ k, sq prism i k ≤ sq prism i j) : f j = f i + 3 := by
    by_contra hn
    have lt := one _ _ hn
    obtain ⟨k,hk⟩ := f.surjective (f i + 3)
    rw [← hk] at lt
    have le := mul_le_mul_of_nonneg_left (show (sq prism i k : ℝ) ≤ sq prism i j by
      exact_mod_cast hm k) ha.le
    rw [← h, ← h] at le
    exact lt.not_ge (by exact_mod_cast le)
  obtain ⟨hm,he,hn⟩ := two 0
  exact hn (f.injective ((top _ _ hm).trans (top 0 (0-1) (fun k => (hm k).trans_eq he)).symm))

theorem witness :
    Function.Injective prism ∧ Function.Injective raised ∧
    vol prism 0 2 4 1 ≠ 0 ∧ vol raised 0 2 4 1 ≠ 0 ∧
    (∀ (L : Type*) (choices : Set (V → L)) (proper : Bool),
      forms prism proper choices = forms raised proper choices ∧
      Cardinal.mk (forms prism proper choices) = Cardinal.mk (forms raised proper choices)) ∧
    ¬ similar prism raised := by
  refine ⟨by unfold Function.Injective; decide, by unfold Function.Injective; decide,
    frames.1, frames.2, ?_, different⟩
  intro L choices proper
  simp [forms, sameActions]

end Arche.Lessons.Astra.ChemShapes2.Prism
