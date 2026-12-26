import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# Roots of polynomials over `k(t)` that are linear in `t`

The lemmas are used by `fld.layers.false-below.witness` and `x.fld.layers.sixth-root.solution`.
-/

namespace Arche.Lessons.Next.N3Layers.SharedRoots

open Polynomial IntermediateField Module

/-- Gauss: a polynomial in `X` over `k[t]` with leading coefficient `1` that is irreducible as a
polynomial in `t` over `k[X]` is irreducible over `k(t)`. -/
theorem irreducible_of_swap {k : Type*} [Field k] {F : k[X][X]} (hF : F.Monic)
    (h : Irreducible (Bivariate.swap F)) :
    Irreducible (F.map (algebraMap k[X] (RatFunc k))) :=
  (hF.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).mp
    ((MulEquiv.irreducible_iff (Bivariate.swap (R := k))).mp h)

/-- An irreducible polynomial has a root in an extension that the root generates. -/
theorem exists_root {K : Type} [Field K] {f : K[X]} (hf : Irreducible f) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (a : L), aeval a f = 0 ∧ K⟮a⟯ = ⊤ := by
  have : Fact (Irreducible f) := ⟨hf⟩
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, AdjoinRoot.root f,
    (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self, adjoin_root_eq_top f⟩

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- If `a` generates `L` over `K`, it generates `L` over each middle field. -/
theorem adjoin_middle {a : L} (gen : K⟮a⟯ = ⊤) (M : IntermediateField K L) : M⟮a⟯ = ⊤ := by
  have h : K⟮a⟯ ≤ M⟮a⟯.restrictScalars K :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self M a)
  rw [gen] at h
  exact eq_top_iff.mpr fun x _ => h (mem_top (x := x))

/-- The minimal polynomial and the degree of `L = K(a)` for a root `a` of an irreducible `f`. -/
theorem finrank_eq_of_root {f : K[X]} (hf : Irreducible f) (hm : f.Monic) {a : L}
    (ha : aeval a f = 0) (gen : K⟮a⟯ = ⊤) :
    minpoly K a = f ∧ finrank K L = f.natDegree ∧ FiniteDimensional K L := by
  have e : minpoly K a = f := (minpoly.eq_of_irreducible_of_monic hf ha hm).symm
  have int : IsIntegral K a := ⟨f, hm, ha⟩
  have d : finrank K L = f.natDegree := by
    rw [← e, ← adjoin.finrank int, gen, IntermediateField.finrank_top']
  exact ⟨e, d, .of_finrank_pos (d ▸ hf.natDegree_pos)⟩

/-- The degree of `L = K(a)` is at most that of a polynomial with the root `a`. -/
theorem finrank_le {a : L} (gen : K⟮a⟯ = ⊤) {g : K[X]} (hg : g.Monic) (ha : aeval a g = 0) :
    finrank K L ≤ g.natDegree := by
  rw [← IntermediateField.finrank_top' (F := K) (E := L), ← gen, adjoin.finrank ⟨g, hg, ha⟩]
  exact natDegree_le_of_dvd (minpoly.dvd K _ ha) hg.ne_zero

/-- If `L = K(a)` has degree `mn` and `a^m` is a root of a polynomial of degree `n`, then
`K(a^m)` has degree `n`, and `L` has degree `m` over it. -/
theorem degrees [FiniteDimensional K L] {a : L} (gen : K⟮a⟯ = ⊤) {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hL : finrank K L = m * n) {g : K[X]} (hg : g.Monic) (gn : g.natDegree = n)
    (ha : aeval (a ^ m) g = 0) :
    finrank K K⟮a ^ m⟯ = n ∧ finrank K⟮a ^ m⟯ L = m := by
  have h1 : finrank K K⟮a ^ m⟯ ≤ n := by
    rw [adjoin.finrank (.of_finite K _), ← gn]
    exact natDegree_le_of_dvd (minpoly.dvd K _ ha) hg.ne_zero
  have h2 : finrank K⟮a ^ m⟯ L ≤ m := by
    let c : K⟮a ^ m⟯ := AdjoinSimple.gen K (a ^ m)
    have root : aeval a (X ^ m - C c) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C]
      exact sub_self (a ^ m)
    have := finrank_le (adjoin_middle gen K⟮a ^ m⟯) (monic_X_pow_sub_C c hm.ne') root
    rwa [natDegree_X_pow_sub_C] at this
  have mul := finrank_mul_finrank K K⟮a ^ m⟯ L
  rw [hL] at mul
  constructor <;> nlinarith

end Arche.Lessons.Next.N3Layers.SharedRoots
