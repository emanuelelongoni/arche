import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-!
Ideals of the ring `K^X` of all functions from a set `X` to a field `K`:
`ring.points.finite-functions` for finite `X`, and `ring.points.false-only-points` for infinite `X`.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W6Points.Functions

variable {K X : Type*} [Field K]

/-- `I(Y)`, the functions that are `0` at all points of `Y`. -/
def I (Y : Set X) : Ideal (X → K) where
  carrier := {f | ∀ y ∈ Y, f y = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {f g} hf hg y hy => by simp [hf y hy, hg y hy]
  smul_mem' := fun c f hf y hy => by simp [hf y hy]

theorem mem_I {Y : Set X} {f : X → K} : f ∈ I Y ↔ ∀ y ∈ Y, f y = 0 := Iff.rfl

/-- The points at which every function in `J` is `0`. -/
def zeros (J : Ideal (X → K)) : Set X := {x | ∀ f ∈ J, f x = 0}

open Classical in
/-- The function `e_x` that is `1` at `x` and `0` at all other points. -/
noncomputable def e (x : X) : X → K := fun y => if y = x then 1 else 0

@[simp] theorem e_self (x : X) : (e x : X → K) x = 1 := by simp [e]

theorem e_other {x y : X} (h : y ≠ x) : (e x : X → K) y = 0 := by simp [e, h]

/-- If some function of `J` is not `0` at `x`, then `e_x = f(x)⁻¹ e_x f` lies in `J`. -/
theorem e_mem (J : Ideal (X → K)) {x : X} (hx : x ∉ zeros J) : e x ∈ J := by
  have ⟨f, hf, ne⟩ : ∃ f ∈ J, f x ≠ 0 := by simpa [zeros] using hx
  have eq : (e x : X → K) = ((fun _ => (f x)⁻¹) * e x) * f := by
    funext y
    by_cases h : y = x
    · subst h; simp [ne]
    · simp [e_other h]
  rw [eq]
  exact J.mul_mem_left _ hf

/-- On a finite set, `g = ∑ g(x) e_x`, where the points with `g(x) = 0` may be left out. -/
theorem expand [Fintype X] (g : X → K) (s : Finset X) (hs : ∀ x ∉ s, g x = 0) :
    g = ∑ x ∈ s, (fun _ => g x) * e x := by
  funext y
  rw [Finset.sum_apply]
  by_cases hy : y ∈ s
  · rw [Finset.sum_eq_single_of_mem y hy fun x _ ne => by simp [e_other ne.symm]]
    simp
  · rw [hs y hy, Finset.sum_eq_zero]
    intro x hx
    have ne : y ≠ x := fun h => hy (h ▸ hx)
    simp [e_other ne]

/-- Step 1. Every ideal is `I(Y)` for the set `Y` of its common zeros. -/
theorem step1 [Finite X] (J : Ideal (X → K)) : J = I (zeros J) := by
  classical
  have := Fintype.ofFinite X
  apply le_antisymm
  · exact fun f hf y hy => hy f hf
  · intro g hg
    rw [expand g (Finset.univ.filter fun x => x ∉ zeros J) (by
      intro x hx
      exact hg x (by simpa using hx))]
    exact J.sum_mem fun x hx => J.mul_mem_left _ (e_mem J (by simpa using hx))

/-- Step 2, first claim: `Y` is the set of common zeros of `I(Y)`. No finiteness is needed. -/
theorem step2_zeros (Y : Set X) : zeros (I Y : Ideal (X → K)) = Y := by
  ext x
  constructor
  · intro hx
    by_contra hY
    have mem : (e x : X → K) ∈ I Y := fun y hy => e_other fun h => hY (h ▸ hy)
    simpa using hx _ mem
  · exact fun hx f hf => hf x hx

/-- Step 2, second claim: `Y ⊆ Z` exactly if `I(Z) ⊆ I(Y)`. -/
theorem step2_order (Y Z : Set X) : Y ⊆ Z ↔ (I Z : Ideal (X → K)) ≤ I Y := by
  constructor
  · exact fun h f hf y hy => hf y (h hy)
  · intro h
    have : zeros (I Y : Ideal (X → K)) ⊆ zeros (I Z : Ideal (X → K)) :=
      fun x hx f hf => hx f (h hf)
    rwa [step2_zeros, step2_zeros] at this

/-- `I({x})` is the kernel of the surjective map `f ↦ f(x)`, so it is maximal. This holds for
every set `X`. -/
theorem point_maximal (x : X) : (I {x} : Ideal (X → K)).IsMaximal := by
  have ker : (I {x} : Ideal (X → K)) = RingHom.ker (Pi.evalRingHom (fun _ : X => K) x) := by
    ext f
    simp [mem_I, RingHom.mem_ker]
  rw [ker]
  exact RingHom.ker_isMaximal_of_surjective _ fun c => ⟨fun _ => c, rfl⟩

/-- Step 3, the last part: a prime ideal `I(Y)` belongs to exactly one point. -/
theorem step3 (Y : Set X) (prime : (I Y : Ideal (X → K)).IsPrime) : ∃ x, Y = {x} := by
  have ne : Y.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    rintro rfl
    exact prime.ne_top ((Ideal.eq_top_iff_one _).2 fun y hy => hy.elim)
  obtain ⟨x, hx⟩ := ne
  refine ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩⟩
  by_contra yx
  have prod : (e x * e y : X → K) = 0 := by
    funext z
    by_cases h : z = x
    · subst h; simp [e_other (Ne.symm yx)]
    · simp [e_other h]
  rcases prime.mem_or_mem (show (e x * e y : X → K) ∈ I Y from prod ▸ (I Y).zero_mem) with h | h
  · simpa using h x hx
  · simpa using h y hy

/-- `ring.points.finite-functions.proof`. Parts (a) and (b), for every finite set `X`. -/
theorem finite_functions (K X : Type*) [Field K] [Finite X] :
    (Function.Bijective (I : Set X → Ideal (X → K)) ∧
      ∀ Y Z : Set X, Y ⊆ Z ↔ (I Z : Ideal (X → K)) ≤ I Y) ∧
    (∀ J : Ideal (X → K),
      (J.IsPrime ↔ J.IsMaximal) ∧ (J.IsMaximal ↔ ∃ x : X, J = I {x})) ∧
    ∀ x y : X, x ≠ y → (I {x} : Ideal (X → K)) ≠ I {y} := by
  have inj : Function.Injective (I : Set X → Ideal (X → K)) := fun Y Z h => by
    rw [← step2_zeros (K := K) Y, h, step2_zeros]
  have point (J : Ideal (X → K)) (hJ : J.IsPrime) : ∃ x : X, J = I {x} := by
    have eq := step1 J
    obtain ⟨x, hx⟩ := step3 (zeros J) (eq ▸ hJ)
    exact ⟨x, by rw [← hx]; exact eq⟩
  have maxi (J : Ideal (X → K)) : (∃ x : X, J = I {x}) → J.IsMaximal := by
    rintro ⟨x, rfl⟩
    exact point_maximal x
  refine ⟨⟨⟨inj, fun J => ⟨zeros J, (step1 J).symm⟩⟩, step2_order⟩, fun J => ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact fun h => maxi J (point J h)
  · exact fun h => h.isPrime
  · exact fun h => point J h.isPrime
  · exact maxi J
  · exact fun x y ne h => ne (Set.singleton_injective (inj h))

/-! ### Infinitely many points -/

/-- `J`, the functions that are not `0` at only finitely many points. -/
def finiteSupport (K X : Type*) [Field K] : Ideal (X → K) where
  carrier := {f | {x | f x ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' := fun {f g} hf hg => (hf.union hg).subset fun x hx => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hx (by simp [h.1, h.2])
  smul_mem' := fun c f hf => hf.subset fun x hx h => hx (by simp [h])

theorem mem_finiteSupport {f : X → K} : f ∈ finiteSupport K X ↔ {x | f x ≠ 0}.Finite := Iff.rfl

theorem e_finite (x : X) : (e x : X → K) ∈ finiteSupport K X :=
  (Set.finite_singleton x).subset fun y hy => by
    by_contra h
    exact hy (e_other h)

theorem one_not_mem [Infinite X] : (1 : X → K) ∉ finiteSupport K X := by
  intro h
  exact Set.infinite_univ (h.subset fun x _ => by simp)

/-- The argument of the witness, for every infinite set: a maximal ideal above `J` is contained
in no `{f : f(x) = 0}`. -/
theorem other [Infinite X] : ∃ M : Ideal (X → K), M.IsMaximal ∧ finiteSupport K X ≤ M ∧
    ∀ x : X, ¬ M ≤ I {x} := by
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal (finiteSupport K X)
    ((Ideal.ne_top_iff_one _).2 one_not_mem)
  refine ⟨M, hM, le, fun x h => ?_⟩
  simpa using h (le (e_finite x)) x rfl

/-- An ideal need only contain the finite sums of its elements: the ideal generated by the functions `e_x` is `J`. -/
theorem span_e : Ideal.span (Set.range (e : X → X → K)) = finiteSupport K X := by
  classical
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    exact e_finite x
  · intro g hg
    have fin : {x | g x ≠ 0}.Finite := hg
    have eq : g = ∑ x ∈ fin.toFinset, (fun _ => g x) * e x := by
      funext y
      rw [Finset.sum_apply]
      by_cases hy : g y = 0
      · rw [hy, Finset.sum_eq_zero]
        intro x hx
        have ne : y ≠ x := by
          rintro rfl
          simp [hy] at hx
        simp [e_other ne]
      · rw [Finset.sum_eq_single_of_mem y (by simpa using hy)
          fun x _ ne => by simp [e_other ne.symm]]
        simp
    rw [eq]
    exact Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨x, rfl⟩)

/-- The claim `ring.points.false-only-points` is false, over every field. -/
theorem refuted (K : Type*) [Field K] :
    ¬ ∀ (X : Type) [Nonempty X] (M : Ideal (X → K)), M.IsMaximal → ∃ x : X, M = I {x} := by
  intro claim
  obtain ⟨M, hM, -, no⟩ := other (K := K) (X := ℕ)
  obtain ⟨n, hn⟩ := claim ℕ M hM
  exact no n hn.le

/-- `ring.points.false-only-points.witness`. In this order: the ideal `J` on `ℕ`, proper, and a
maximal ideal above it, which is contained in no `{f : f(n) = 0}`; where the argument breaks: the
finite sum for a finite set, and for an infinite set the ideal generated by all `e_x`, which is `J`
and does not contain `1`; what is true: points give maximal ideals for every set, all of them for
a finite set and never all of them for an infinite set. -/
theorem witness (K : Type*) [Field K] :
    ((1 : ℕ → K) ∉ finiteSupport K ℕ ∧ (∀ n : ℕ, (e n : ℕ → K) ∈ finiteSupport K ℕ) ∧
      ∃ M : Ideal (ℕ → K), M.IsMaximal ∧ finiteSupport K ℕ ≤ M ∧ ∀ n : ℕ, ¬ M ≤ I {n}) ∧
    ((∀ (X : Type*) [Fintype X] (g : X → K), g = ∑ x, (fun _ => g x) * e x) ∧
      ∀ (X : Type*) [Infinite X], Ideal.span (Set.range (e : X → X → K)) = finiteSupport K X ∧
        (1 : X → K) ∉ Ideal.span (Set.range (e : X → X → K))) ∧
    (∀ (X : Type*) (x : X), (I {x} : Ideal (X → K)).IsMaximal) ∧
    (∀ (X : Type*) [Finite X] (M : Ideal (X → K)), M.IsMaximal → ∃ x : X, M = I {x}) ∧
    ∀ (X : Type*) [Infinite X], ∃ M : Ideal (X → K), M.IsMaximal ∧ ∀ x : X, M ≠ I {x} := by
  refine ⟨⟨one_not_mem, e_finite, other⟩, ⟨fun X _ g => ?_, fun X _ => ⟨span_e, ?_⟩⟩,
    fun X x => point_maximal x, fun X _ M hM => ?_, fun X _ => ?_⟩
  · exact expand g Finset.univ fun x hx => absurd (Finset.mem_univ x) hx
  · rw [span_e]
    exact one_not_mem
  · exact ((finite_functions K X).2.1 M).2.1 hM
  · obtain ⟨M, hM, -, no⟩ := other (K := K) (X := X)
    exact ⟨M, hM, fun x h => no x h.le⟩

end Arche.Lessons.First.W6Points.Functions
