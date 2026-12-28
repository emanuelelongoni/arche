import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic

/-!
# Small fields that are made by one polynomial

Tools for the calculations with `9`, `25` and `8` elements: the size of `𝔽_p[X]/(f)`, the unique
expression `a + b x` for degree `2`, and the isomorphism that sends the class of `X` to a given root.
-/

namespace Arche.Lessons.Next.N3Finite.SharedA

open Polynomial

/-- A polynomial of degree `2` or `3` without a root is irreducible. -/
lemma irreducible_of_no_root {F : Type*} [Field F] {f : F[X]} (h2 : 2 ≤ f.natDegree)
    (h3 : f.natDegree ≤ 3) (h : ∀ x, f.eval x ≠ 0) : Irreducible f := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three h2 h3]
  exact Multiset.eq_zero_of_forall_notMem fun x hx => h x (isRoot_of_mem_roots hx)

variable {p : ℕ} [Fact p.Prime]

/-- `𝔽_p[X]/(f)` has `p ^ deg f` elements. -/
lemma card {f : (ZMod p)[X]} (hf : Irreducible f) : Nat.card (AdjoinRoot f) = p ^ f.natDegree := by
  have : Fact (Irreducible f) := ⟨hf⟩
  let B := AdjoinRoot.powerBasis hf.ne_zero
  have := B.finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, B.finrank,
    AdjoinRoot.powerBasis_dim]

/-- For degree `2` every class is `a + b x` with exactly one pair `(a, b)`. -/
lemma coordinates {F : Type*} [Field F] {f : F[X]} (hf : f.natDegree = 2) (x : AdjoinRoot f) :
    ∃! c : F × F, x = AdjoinRoot.of f c.1 + AdjoinRoot.of f c.2 * AdjoinRoot.root f := by
  have nz : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have form : ∀ a b : F, AdjoinRoot.of f a + AdjoinRoot.of f b * AdjoinRoot.root f =
      AdjoinRoot.mk f (C b * X + C a) := fun a b => by
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, add_comm]
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  have small : (g % f).natDegree ≤ 1 := by
    have := natDegree_mod_lt g (q := f) (by omega)
    omega
  obtain ⟨b, a, h⟩ := exists_eq_X_add_C_of_natDegree_le_one small
  have hg : AdjoinRoot.mk f g = AdjoinRoot.mk f (C b * X + C a) := by
    rw [← h, AdjoinRoot.mk_eq_mk]
    exact ⟨g / f, by linear_combination -EuclideanDomain.div_add_mod g f⟩
  refine ⟨(a, b), hg.trans (form a b).symm, ?_⟩
  rintro ⟨a', b'⟩ h'
  dsimp only at h'
  rw [form, hg, AdjoinRoot.mk_eq_mk] at h'
  have zero : (C b * X + C a) - (C b' * X + C a') = (0 : F[X]) := by
    refine eq_zero_of_dvd_of_natDegree_lt h' ?_
    rw [hf]
    exact lt_of_le_of_lt (natDegree_sub_le_of_le natDegree_linear_le natDegree_linear_le) (by simp)
  have e1 := congrArg (fun q : F[X] => q.coeff 1) zero
  have e0 := congrArg (fun q : F[X] => q.coeff 0) zero
  simp [sub_eq_zero] at e1 e0
  rw [e1, e0]

/-- A homomorphism fixes the residues. -/
lemma fixes {f g : (ZMod p)[X]} (e : AdjoinRoot f ≃+* AdjoinRoot g) (c : ZMod p) :
    e (AdjoinRoot.of f c) = AdjoinRoot.of g c :=
  congrArg (fun φ : ZMod p →+* AdjoinRoot g => φ c)
    (Subsingleton.elim (e.toRingHom.comp (AdjoinRoot.of f)) (AdjoinRoot.of g))

/-- Each root `b` of `f` in `𝔽_p[X]/(g)` belongs to exactly one isomorphism that sends the class of
`X` to `b`, if `f` and `g` are irreducible of the same degree: a homomorphism between fields is
injective, and both sides have equally many elements. -/
lemma iso {f g : (ZMod p)[X]} (hf : Irreducible f) (hg : Irreducible g)
    (hd : f.natDegree = g.natDegree) (b : AdjoinRoot g) (hb : f.eval₂ (AdjoinRoot.of g) b = 0) :
    ∃! e : AdjoinRoot f ≃+* AdjoinRoot g, e (AdjoinRoot.root f) = b := by
  have : Fact (Irreducible f) := ⟨hf⟩
  have : Fact (Irreducible g) := ⟨hg⟩
  have : Finite (AdjoinRoot g) :=
    Nat.finite_of_card_ne_zero (by rw [card hg]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let φ := AdjoinRoot.lift (AdjoinRoot.of g) b hb
  have bij : Function.Bijective φ :=
    φ.injective.bijective_of_nat_card_le (by rw [card hf, card hg, hd])
  refine ⟨RingEquiv.ofBijective φ bij, AdjoinRoot.lift_root hb, fun e he => ?_⟩
  ext x
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  have same : (e.toRingHom.comp (AdjoinRoot.mk f)) = φ.comp (AdjoinRoot.mk f) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · change e (AdjoinRoot.of f c) = φ (AdjoinRoot.of f c)
      rw [fixes, AdjoinRoot.lift_of hb]
    · change e (AdjoinRoot.root f) = φ (AdjoinRoot.root f)
      rw [he, AdjoinRoot.lift_root hb]
  exact congrArg (fun ψ : (ZMod p)[X] →+* AdjoinRoot g => ψ q) same

end Arche.Lessons.Next.N3Finite.SharedA
