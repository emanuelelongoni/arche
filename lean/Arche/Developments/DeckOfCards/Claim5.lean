import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Block

set_option autoImplicit false

namespace Arche.Developments.DeckOfCards.Claim5

open Matrix Module

/-!
Certificate for the claim `m5` of `dev.lin.invariant.blocks.deck-of-cards`, the problem "A partner
is a fixed point". The columns with `n + 1` entries are the functions on `Fin n ⊕ Unit`; the entry
at `Sum.inr ()` is the last one, the height.
-/

variable {K : Type*} [Field K] {n : ℕ}

/-- The matrix `M = (A b; 0 1)`. -/
def big (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) K :=
  fromBlocks A (replicateCol Unit b) 0 1

/-- The column `(x, c)`: the entries of `x`, and below them `c`. -/
def col (x : Fin n → K) (c : K) : Fin n ⊕ Unit → K := Sum.elim x fun _ => c

/-- The subspace `U` of the columns with last entry `0`. -/
def floor (K : Type*) [Field K] (n : ℕ) : Submodule K (Fin n ⊕ Unit → K) :=
  LinearMap.ker (LinearMap.proj (Sum.inr ()))

theorem mem_floor (v : Fin n ⊕ Unit → K) : v ∈ floor K n ↔ v (Sum.inr ()) = 0 := Iff.rfl

omit [Field K] in
theorem eq_col (v : Fin n ⊕ Unit → K) : v = col (fun i => v (Sum.inl i)) (v (Sum.inr ())) := by
  ext i
  rcases i with i | i <;> rfl

theorem big_mulVec (A : Matrix (Fin n) (Fin n) K) (b x : Fin n → K) (c : K) :
    big A b *ᵥ col x c = col (A *ᵥ x + c • b) c := by
  ext i
  rcases i with i | i
  · simp [big, col, mulVec, dotProduct, mul_comm]
  · simp [big, col, fromBlocks_mulVec]

/-- The height does not change. -/
theorem big_mulVec_last (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (v : Fin n ⊕ Unit → K) :
    (big A b *ᵥ v) (Sum.inr ()) = v (Sum.inr ()) := by
  rw [eq_col v, big_mulVec]
  rfl

/-- The span of `(p, 1)` is a partner of `U`. -/
theorem isCompl_span (p : Fin n → K) : IsCompl (floor K n) (Submodule.span K {col p 1}) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hv hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have ha : a = 0 := by simpa [mem_floor, col] using hv
    rw [ha, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    refine Submodule.mem_sup.2 ⟨v - v (Sum.inr ()) • col p 1, ?_, v (Sum.inr ()) • col p 1,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by simp⟩
    simp [mem_floor, col]

/-- The claim `m5`. -/
theorem certificate (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    -- `M` sends `(x, 1)` to `(Ax + b, 1)` and keeps `U`
    (∀ x, big A b *ᵥ col x 1 = col (A *ᵥ x + b) 1) ∧
    (∀ u ∈ floor K n, big A b *ᵥ u ∈ floor K n) ∧
    -- the invariant partners of `U` are the lines through the points `(p, 1)` with `Ap + b = p`
    (∀ W : Submodule K (Fin n ⊕ Unit → K),
      ((∀ w ∈ W, big A b *ᵥ w ∈ W) ∧ IsCompl (floor K n) W) ↔
        ∃ p, A *ᵥ p + b = p ∧ W = Submodule.span K {col p 1}) ∧
    -- different points give different lines
    (∀ p q : Fin n → K,
      Submodule.span K {col p 1} = Submodule.span K {col q 1} → p = q) ∧
    -- if `1` is not an eigenvalue of `A`, there is exactly one fixed point
    (¬ End.HasEigenvalue (mulVecLin A) 1 → ∃! p, A *ᵥ p + b = p) := by
  refine ⟨fun x => ?_, fun u hu => ?_, fun W => ⟨?_, ?_⟩, fun p q h => ?_, fun h => ?_⟩
  · rw [big_mulVec, one_smul]
  · rw [mem_floor, big_mulVec_last]
    exact hu
  · rintro ⟨hW, hc⟩
    have key : ∀ v ∈ W, v (Sum.inr ()) = 0 → v = 0 := fun v hv h0 =>
      Submodule.disjoint_def.1 hc.disjoint v h0 hv
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1
      (hc.sup_eq_top ▸ Submodule.mem_top : col (0 : Fin n → K) 1 ∈ floor K n ⊔ W)
    have hw1 : w (Sum.inr ()) = 1 := by
      have := congrFun huw (Sum.inr ())
      rw [Pi.add_apply, (mem_floor u).1 hu, zero_add] at this
      exact this
    obtain ⟨p, rfl⟩ : ∃ p, w = col p 1 := ⟨_, hw1 ▸ eq_col w⟩
    refine ⟨p, ?_, le_antisymm (fun v hv => ?_) ?_⟩
    · have h0 := key _ (W.sub_mem (hW _ hw) hw) (by simp [big_mulVec_last])
      rw [big_mulVec, one_smul] at h0
      funext i
      exact congrFun (sub_eq_zero.1 h0) (Sum.inl i)
    · have h0 := key _ (W.sub_mem hv (W.smul_mem (v (Sum.inr ())) hw)) (by simp [col])
      exact Submodule.mem_span_singleton.2 ⟨_, (sub_eq_zero.1 h0).symm⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 hw
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun w hw => ?_, isCompl_span p⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [mulVec_smul, big_mulVec, one_smul, hp]
    exact hw
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      (h ▸ Submodule.mem_span_singleton_self _ : col p 1 ∈ Submodule.span K {col q 1})
    have h1 : a = 1 := by simpa [col] using congrFun ha (Sum.inr ())
    rw [h1, one_smul] at ha
    funext i
    exact (congrFun ha (Sum.inl i)).symm
  · have hinj : Function.Injective ((LinearMap.id : End K (Fin n → K)) - mulVecLin A) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra h0
      refine h (End.hasEigenvalue_of_hasEigenvector (x := v) ⟨End.mem_eigenspace_iff.2 ?_, h0⟩)
      rw [one_smul]
      exact (sub_eq_zero.1 hv).symm
    have hiff : ∀ p, A *ᵥ p + b = p ↔ ((LinearMap.id : End K (Fin n → K)) - mulVecLin A) p = b :=
      fun p => by
        rw [LinearMap.sub_apply, LinearMap.id_apply, mulVecLin_apply, sub_eq_iff_eq_add, eq_comm,
          add_comm]
    obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective.1 hinj) b
    exact ⟨p, (hiff p).2 hp, fun q hq => hinj (((hiff q).1 hq).trans hp.symm)⟩

end Arche.Developments.DeckOfCards.Claim5
