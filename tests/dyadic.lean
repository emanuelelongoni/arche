import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Set Arche.Separation Arche.Dial
universe u
variable {X : Type u} [TopologicalSpace X] {A B : Set X}

example (N : ∀ F : Set X, IsClosed F → Protect F)
    (a : IsClosed A) (b : IsClosed B) (d : Disjoint A B) :
    ∃ U : ℕ → ℕ → Set X, A ⊆ U 0 0 ∧ U 0 1 = Bᶜ ∧
      (∀ n k, IsOpen (U n k)) ∧
      (∀ n k m j, mark n k = mark m j → U n k = U m j) ∧
      (∀ n k m j, mark n k < mark m j → closure (U n k) ⊆ U m j) :=
  build N a b d

#print axioms Arche.Dial.build

example {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ n k, a < mark n k ∧ mark n k < b := Arche.Dial.between ha h

example (N : ∀ F : Set X, IsClosed F → Protect F)
    (a : IsClosed A) (b : IsClosed B) (d : Disjoint A B) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ A, f x = 0) ∧ (∀ x ∈ B, f x = 1) := separate N a b d

#print axioms Arche.Dial.between
#print axioms Arche.Dial.separate

variable {U : ℕ → ℕ → Set X}

example (t : ℝ) (ht : t ≤ 1) :
    reading U ⁻¹' Iio t = ⋃ n, ⋃ k, ⋃ (_ : mark n k < t), U n k := low U t ht
example (nest : Nested U) (t : ℝ) (ht : 0 ≤ t) :
    reading U ⁻¹' Ioi t =
      ⋃ n, ⋃ k, ⋃ (_ : t < mark n k ∧ mark n k < 1), (closure (U n k))ᶜ :=
  high U nest t ht
example (op : ∀ n k, IsOpen (U n k)) (nest : Nested U) (t : ℝ) :
    IsOpen (reading U ⁻¹' Ioi t) ∧ IsOpen (reading U ⁻¹' Iio t) :=
  rays U op nest t

#print axioms Arche.Dial.low
#print axioms Arche.Dial.high
#print axioms Arche.Dial.rays

example (nest : Nested U) (t : ℝ) :
    (reading U ⁻¹' Iio t = if t ≤ 1 then ⋃ n, ⋃ k, ⋃ (_ : mark n k < t), U n k else univ) ∧
    (reading U ⁻¹' Ioi t = if 0 ≤ t then
      ⋃ n, ⋃ k, ⋃ (_ : t < mark n k ∧ mark n k < 1), (closure (U n k))ᶜ else univ) :=
  ⟨lowTest U t, highTest U nest t⟩

example (av : A ⊆ U 0 0) (avoid : U 0 1 = Bᶜ) (nest : Nested U) :
    (∀ x ∈ A, reading U x = 0) ∧ (∀ x ∈ B, reading U x = 1) := ends U av avoid nest

example :
    IsClosed (Iic (-1:ℝ)) ∧ IsClosed (Ici (1:ℝ)) ∧ Disjoint (Iic (-1:ℝ)) (Ici 1) ∧
    Iic (-1:ℝ) ⊆ ramp 0 0 ∧ ramp 0 1 = (Ici 1)ᶜ ∧
    (∀ n k, IsOpen (ramp n k)) ∧ Agrees ramp ∧ Nested ramp ∧
    (∀ x ≤ 0, reading ramp x = 0) ∧ (∀ x, 0 < x → x < 1 → reading ramp x = x) ∧
    (∀ x ≥ 1, reading ramp x = 1) ∧
    (¬ ∃ n k, 0 ∈ ramp n k ∧ mark n k = reading ramp 0) ∧
    Continuous (reading ramp) ∧ (∀ x ≤ -1, reading ramp x = 0) := lineAnswer

#print axioms Arche.Dial.lineAnswer

example :
    IsClosed (Iic (-1:ℝ)) ∧ IsClosed (Ici (1:ℝ)) ∧ Disjoint (Iic (-1:ℝ)) (Ici 1) ∧
    Iic (-1:ℝ) ⊆ backwards 0 0 ∧ backwards 0 1 = (Ici 1)ᶜ ∧
    (∀ n k, IsOpen (backwards n k)) ∧ Agrees backwards ∧
    (∀ n k m j, mark n k < mark m j → closure (backwards m j) ⊆ backwards n k) ∧
    1 ∈ Ici (1:ℝ) ∧ 1 ∈ backwards 0 0 ∧ reading backwards 1 = 0 ∧
    reading backwards 1 ≠ 1 ∧ ¬ backwards 0 0 ⊆ backwards 0 1 := reverseAnswer

#print axioms Arche.Dial.reverseAnswer
#print axioms Arche.Dial.lowTest
#print axioms Arche.Dial.highTest
#print axioms Arche.Dial.dialAnswer
#print axioms Arche.Dial.ends
#print axioms Arche.Dial.continuousReading
#print axioms Arche.Dial.bounds

-- The fraction diagram displays the first two refinements.
example : mark 0 0 = 0 ∧ mark 0 1 = 1 ∧ mark 1 1 = 1/2 ∧
    mark 2 1 = 1/4 ∧ mark 2 3 = 3/4 := by norm_num [mark]

example (n k : ℕ) :
    ramp n k = {x : ℝ | x < (k:ℝ) / 2^n} ∧
    backwards n k = {x : ℝ | x < 2 - (k:ℝ) / 2^n} := ⟨rfl,rfl⟩

example (x : X) :
    reading U x = sInf {r : ℝ | r = 1 ∨ ∃ n k : ℕ, r = (k:ℝ) / 2^n ∧ x ∈ U n k} := rfl

example (x : X) (n k : ℕ) (hx : x ∈ U n k) :
    reading U x ∈ Icc (0:ℝ) 1 ∧ reading U x ≤ mark n k :=
  ⟨bounds U x, admitted U hx⟩

example (N : ∀ F : Set X, IsClosed F → Protect F)
    (a : IsClosed A) (b : IsClosed B) (d : Disjoint A B) :
    ∃ V : ℕ → ℕ → Set X, A ⊆ V 0 0 ∧ V 0 1 = Bᶜ ∧
      (∀ n k, IsOpen (V n k)) ∧ Agrees V ∧ Nested V ∧
      (∀ x, reading V x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ A, reading V x = 0) ∧
      (∀ x ∈ B, reading V x = 1) ∧
      (∀ t, IsOpen (reading V ⁻¹' Ioi t) ∧ IsOpen (reading V ⁻¹' Iio t)) ∧
      Continuous (reading V) := dialAnswer N a b d

-- Even at the thresholds themselves these two unions have no indices.
example (t : ℝ) (ht : t ≤ 0) : reading U ⁻¹' Iio t = ∅ := by
  rw [low U t (ht.trans zero_le_one)]
  apply eq_empty_of_forall_notMem
  intro x h
  simp only [mem_iUnion] at h
  obtain ⟨n,k,hk,_⟩ := h
  exact (hk.trans_le ht).not_ge (by unfold mark; positivity)

example (nest : Nested U) (t : ℝ) (ht : 1 ≤ t) : reading U ⁻¹' Ioi t = ∅ := by
  rw [high U nest t (zero_le_one.trans ht)]
  apply eq_empty_of_forall_notMem
  intro x h
  simp only [mem_iUnion] at h
  obtain ⟨n,k,⟨lo,hi⟩,_⟩ := h
  exact (lo.trans hi).not_ge ht
