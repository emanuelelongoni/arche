import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Channels Module

section
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
  {N : End K V} {s : ι → ℕ} (e : V ≃ₗ[K] ((i : ι) → Fin (s i) → K))
  (h : ∀ x i (j : Fin (s i)), e (N x) i j =
      if hj : j.val + 1 < s i then e x i ⟨j.val + 1, hj⟩ else 0)

example (k : ℕ) : finrank K (LinearMap.ker (N ^ k)) = ∑ i, min k (s i) :=
  count e h k

example (k : ℕ) : (Finset.univ.filter (fun i => s i = k + 1)).card =
    (nullity N (k + 1) - nullity N k) - (nullity N (k + 2) - nullity N (k + 1)) :=
  drops e h k

example (h0 : N ^ 4 = 0)
    (h1 : nullity N 1 = 3) (h2 : nullity N 2 = 5)
    (h3 : nullity N 3 = 6) (h4 : nullity N 4 = 7) (k : ℕ) :
    (Finset.univ.filter (fun i => s i = k + 1)).card =
      if k = 0 ∨ k = 1 ∨ k = 3 then 1 else 0 :=
  recover e h h0 h1 h2 h3 h4 k

#print axioms Arche.Channels.count
#print axioms Arche.Channels.drops
#print axioms Arche.Channels.recover
end

example :
    recorder ^ 4 = 0 ∧ nullity recorder 1 = 3 ∧ nullity recorder 2 = 5 ∧
    nullity recorder 3 = 6 ∧ nullity recorder 4 = 7 := runningTotals

example :
    first ^ 3 = 0 ∧ second ^ 2 = 0 ∧
    first.charpoly = Polynomial.X ^ 4 ∧ second.charpoly = Polynomial.X ^ 4 ∧
    first.charpoly = second.charpoly ∧
    nullity first 1 = 2 ∧ nullity second 1 = 2 ∧
    nullity first 2 = 3 ∧ nullity second 2 = 4 ∧ nullity first 2 ≠ nullity second 2 :=
  twins

example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (N : End K V)
    (k : ℕ) (h : N ^ k = 0) :
    minpoly K N ∣ Polynomial.X ^ k ∧ (minpoly K N).Splits := splitPower N k h

#print axioms Arche.Channels.runningTotals
#print axioms Arche.Channels.twins
#print axioms Arche.Channels.splitPower

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

example (T : End ℂ E) (hn : T.adjoint * T = T * T.adjoint) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E,
      ∀ i, ∃ z : ℂ, T (b i) = z • b i := orthonormal T hn

example (T : End ℂ E) (hn : T.adjoint * T = T * T.adjoint) (ht : T ^ 4 = 0)
    (hd : finrank ℂ E = 7) :
    T = 0 ∧ nullity T 1 = 7 ∧ nullity T 1 ≠ 3 := returnToReport T hn ht hd

#print axioms Arche.Channels.orthonormal
#print axioms Arche.Channels.returnToReport
end

#print axioms Arche.Channels.iterate
#print axioms Arche.Channels.silent
#print axioms Arche.Channels.freeSlots
#print axioms Arche.Channels.rises
#print axioms Arche.Channels.tick
#print axioms Arche.Channels.stop
#print axioms Arche.Channels.totals
#print axioms Arche.Channels.polynomial
#print axioms Arche.Channels.onEigen
#print axioms Arche.Channels.separate
#print axioms Arche.Channels.fill

example :
    (Finset.univ.filter (fun i => (![4, 2, 1] : Fin 3 → ℕ) i < 1)).card = 0 ∧
    (Finset.univ.filter (fun i => (![4, 2, 1] : Fin 3 → ℕ) i = 1)).card = 1 ∧
    (nullity recorder 1 - nullity recorder 0) - (nullity recorder 2 - nullity recorder 1) = 1 ∧
    (Finset.univ.filter (fun i => (![4, 2, 1] : Fin 3 → ℕ) i < 1)).card ≠
      (nullity recorder 1 - nullity recorder 0) - (nullity recorder 2 - nullity recorder 1) :=
  firstDrop

#print axioms Arche.Channels.firstDrop

section
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
  {N : End K V} {s : ι → ℕ} (e : V ≃ₗ[K] ((i : ι) → Fin (s i) → K))
  (h : ∀ x i (j : Fin (s i)), e (N x) i j =
      if hj : j.val + 1 < s i then e x i ⟨j.val + 1, hj⟩ else 0)

example (k : ℕ) : LinearMap.ker ((-N) ^ k) = LinearMap.ker (N ^ k) := signKernel N k

example (k : ℕ) : (Finset.univ.filter (fun i => s i = k + 1)).card +
    nullity (-N) k + nullity (-N) (k + 2) = 2 * nullity (-N) (k + 1) :=
  twiceMiddle e h k

#print axioms Arche.Channels.signKernel
#print axioms Arche.Channels.twiceMiddle
end
