import Arche.Lessons.Rings.DerivativeTest

/-!
# Separable elements, and the extensions of an embedding

The definitions of `fld.embeddings.separable`, and the set of the embeddings that extend a given
embedding, with the cited statement `fld.embeddings.one-root` in the form of a number of roots.
-/

namespace Arche.Lessons.First.W7Embeddings.SharedCount

open Polynomial IntermediateField Module

universe u v

/-- `a` is separable over `K`: it is algebraic, and its minimal polynomial has only simple roots
in every extension of `K`. -/
def SepElt (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L] (a : L) : Prop :=
  IsAlgebraic K a ∧ Arche.Multiple.AllSimple (minpoly K a)

/-- `L/K` is separable: every element is. -/
def SepExt (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ a : L, SepElt K a

/-- `K` is perfect: every algebraic extension of `K` is separable. -/
def Perfect (K : Type u) [Field K] : Prop :=
  ∀ (E : Type u) [Field E] [Algebra K E], (∀ x : E, IsAlgebraic K x) → SepExt K E

section
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- The definition by simple roots agrees with the one by the derivative. -/
theorem sepElt_iff {a : L} : SepElt K a ↔ IsAlgebraic K a ∧ (minpoly K a).Separable :=
  and_congr_right fun ha => (Arche.Multiple.allSimple (minpoly.ne_zero ha.isIntegral)).symm

end

section
variable {K L M Ω : Type*} [Field K] [Field L] [Field M] [Field Ω] [Algebra K L] [Algebra K M]

/-- The embeddings `L → Ω` that extend `σ : K → Ω`. A ring map between fields is injective. -/
def Ext (σ : K →+* Ω) (L : Type*) [Field L] [Algebra K L] : Type _ :=
  {τ : L →+* Ω // τ.comp (algebraMap K L) = σ}

theorem Ext.apply {σ : K →+* Ω} (τ : Ext σ L) (c : K) : τ.1 (algebraMap K L c) = σ c :=
  RingHom.congr_fun τ.2 c

/-- Isomorphic extensions have the same embeddings. -/
def Ext.congr (σ : K →+* Ω) (e : L ≃ₐ[K] M) : Ext σ L ≃ Ext σ M where
  toFun τ := ⟨τ.1.comp e.symm.toAlgHom.toRingHom, RingHom.ext fun c => by
    simpa using τ.apply c⟩
  invFun τ := ⟨τ.1.comp e.toAlgHom.toRingHom, RingHom.ext fun c => by
    simpa using τ.apply c⟩
  left_inv τ := Subtype.ext (RingHom.ext fun x => by simp)
  right_inv τ := Subtype.ext (RingHom.ext fun x => by simp)

/-- If `Ω` contains `K`, the extensions of the inclusion are the embeddings that fix `K`. -/
def Ext.algHom [Algebra K Ω] : Ext (algebraMap K Ω) L ≃ (L →ₐ[K] Ω) where
  toFun τ := { τ.1 with commutes' := τ.apply }
  invFun τ := ⟨τ.toRingHom, RingHom.ext τ.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `fld.embeddings.one-root`: the extensions of `σ` to `K(a)` are the roots of `m^σ`. -/
noncomputable def oneRoot (σ : K →+* Ω) {a : L} (ha : IsIntegral K a) :
    Ext σ K⟮a⟯ ≃ {b // b ∈ ((minpoly K a).map σ).roots} :=
  letI := σ.toAlgebra
  (Ext.algHom (K := K) (L := K⟮a⟯) (Ω := Ω)).trans (algHomAdjoinIntegralEquiv K ha)

/-- The number of extensions to `K(a)` is the number of different roots of `m^σ`. -/
theorem card_oneRoot [DecidableEq Ω] (σ : K →+* Ω) {a : L} (ha : IsIntegral K a) :
    Finite (Ext σ K⟮a⟯) ∧
      Nat.card (Ext σ K⟮a⟯) = ((minpoly K a).map σ).roots.toFinset.card := by
  have e : Ext σ K⟮a⟯ ≃ ((minpoly K a).map σ).roots.toFinset :=
    (oneRoot σ ha).trans (Equiv.subtypeEquivRight fun b => Multiset.mem_toFinset.symm)
  exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_coe]⟩

end

/-- The generators of `K(S)`, regarded as elements of `K(S)`, generate it. -/
theorem adjoin_top {K L : Type*} [Field K] [Field L] [Algebra K L] {S : Set L}
    (T : Set (adjoin K S)) (h : Subtype.val '' T = S) : adjoin K T = ⊤ :=
  lift_injective _ (by rw [lift_adjoin, h, lift_top])

/-- `t` is not a `p`th power in `𝔽_p(t)`, by the degrees. -/
theorem no_root (p : ℕ) [hp : Fact p.Prime] (x : RatFunc (ZMod p)) : x ^ p ≠ RatFunc.X := by
  intro h
  have := congrArg RatFunc.intDegree h
  have pow (n : ℕ) : (x ^ n).intDegree = n * x.intDegree := by
    have hx : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hp.out.ne_zero] at h
      exact RatFunc.X_ne_zero h.symm
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hx) hx, ih]
      push_cast
      ring
  rw [pow, RatFunc.intDegree_X] at this
  exact hp.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) this)

instance charP_ratFunc (p : ℕ) [Fact p.Prime] : CharP (RatFunc (ZMod p)) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p

end Arche.Lessons.First.W7Embeddings.SharedCount
