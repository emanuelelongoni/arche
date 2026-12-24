import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Commuting operators whose characteristic polynomials split have a common triangular form. -/

namespace Arche.Lessons.LinearSecond.Flag
open Module Polynomial
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The characteristic polynomials on an invariant subspace and on the quotient divide the
original one: a basis of `W` continued by a basis of the quotient gives a block matrix. -/
lemma charpoly_blocks (W : Submodule K V) (T : End K V) (h : W ≤ W.comap T) :
    T.charpoly = LinearMap.charpoly (LinearMap.restrict (p := W) (q := W) T h) *
      (W.mapQ W T h).charpoly := by
  let bW := Module.finBasis K W
  let bQ := Module.finBasis K (V ⧸ W)
  let b := Basis.sumQuot bW bQ
  let A := LinearMap.toMatrix bW bW (LinearMap.restrict (p := W) (q := W) T h)
  let D := LinearMap.toMatrix bQ bQ (W.mapQ W T h)
  let C := LinearMap.toMatrix b b T
  have blocks : C = Matrix.fromBlocks A C.toBlocks₁₂ 0 D := by
    ext u v
    rcases u with i | j <;> rcases v with k | l
    · simp only [C, b, LinearMap.toMatrix_apply, Basis.sumQuot_inl, Matrix.fromBlocks_apply₁₁, A]
      exact Basis.sumQuot_repr_inl_of_mem _ _ _ _ _
    · rfl
    · have z : W.mkQ (T (bW k)) = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact h (bW k).property
      simp [C, b, LinearMap.toMatrix_apply, Basis.sumQuot_repr_inr, Basis.sumQuot_inl, z]
    · simp only [C, b, LinearMap.toMatrix_apply, Basis.sumQuot_repr_inr,
        Matrix.fromBlocks_apply₂₂, D]
      rw [← Basis.sumQuot_inr bW bQ l, W.mapQ_apply]
      rfl
  have e : C.charpoly = A.charpoly * D.charpoly := by
    rw [blocks, Matrix.charpoly_fromBlocks_zero₂₁]
  rwa [LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix] at e

variable {ι : Type*}

/-- A subspace that every operator of the family maps to itself. -/
def Stable (T : ι → End K V) (W : Submodule K V) : Prop := ∀ i, ∀ w ∈ W, T i w ∈ W

/-- Step 1. A nonzero stable subspace of least dimension consists of common eigenvectors. -/
theorem common [Nontrivial V] (T : ι → End K V) (comm : ∀ i j v, T i (T j v) = T j (T i v))
    (split : ∀ i, (T i).charpoly.Splits) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, ∃ c : K, T i v = c • v := by
  have some : ∃ d, ∃ W : Submodule K V, W ≠ ⊥ ∧ Stable T W ∧ finrank K W = d :=
    ⟨_, ⊤, top_ne_bot, fun _ _ _ => trivial, rfl⟩
  classical
  obtain ⟨W, ne, st, hd⟩ := Nat.find_spec some
  have least (U : Submodule K V) (hU : U ≠ ⊥) (sU : Stable T U) : finrank K W ≤ finrank K U := by
    rw [hd]; exact Nat.find_min' some ⟨U, hU, sU, rfl⟩
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨v, hv, v0⟩ := W.exists_mem_ne_zero_of_ne_bot ne
  refine ⟨v, v0, fun i => ?_⟩
  -- the characteristic polynomial on `W` has a root in `K`
  let R : End K W := LinearMap.restrict (p := W) (q := W) (T i) (st i)
  have dvd : R.charpoly ∣ (T i).charpoly := ⟨_, charpoly_blocks W (T i) (st i)⟩
  have deg : R.charpoly.degree ≠ 0 := by
    rw [degree_eq_natDegree R.charpoly_monic.ne_zero, LinearMap.charpoly_natDegree]
    exact_mod_cast (finrank_pos (R := K) (M := W)).ne'
  obtain ⟨c, hc⟩ := ((split i).of_dvd (T i).charpoly_monic.ne_zero dvd).exists_eval_eq_zero deg
  obtain ⟨w, hw⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly R c).mpr hc).exists_hasEigenvector
  -- the eigenspace in `W` is stable, so it is `W`
  let U : Submodule K V := W ⊓ (T i - c • LinearMap.id).ker
  have memU (x : V) : x ∈ U ↔ x ∈ W ∧ T i x = c • x := and_congr_right fun _ => sub_eq_zero
  have hU : U ≠ ⊥ := by
    intro z
    have m : w.val ∈ U := (memU _).mpr ⟨w.property, congrArg Subtype.val hw.apply_eq_smul⟩
    rw [z] at m
    exact hw.2 (Subtype.ext ((Submodule.mem_bot K).mp m))
  have sU : Stable T U := by
    intro j x hx
    obtain ⟨xW, e⟩ := (memU x).mp hx
    exact (memU _).mpr ⟨st j x xW, by rw [comm, e, map_smul]⟩
  have eq : U = W := Submodule.eq_of_le_of_finrank_le inf_le_left (least U hU sU)
  exact ⟨c, ((memU v).mp (eq ▸ hv)).2⟩

/-- Step 2. Induction with the quotient by the line of a common eigenvector. -/
theorem family (n : ℕ) (hn : finrank K V = n) (T : ι → End K V)
    (comm : ∀ i j v, T i (T j v) = T j (T i v)) (split : ∀ i, (T i).charpoly.Splits) :
    ∃ b : Basis (Fin n) K V, ∀ i, (LinearMap.toMatrix b b (T i)).IsUpperTriangular := by
  induction n generalizing V with
  | zero => exact ⟨finBasisOfFinrankEq K V hn, fun _ x => x.elim0⟩
  | succ n ih =>
    have : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
    obtain ⟨v, v0, ev⟩ := common T comm split
    let L := K ∙ v
    have st (i) : L ≤ L.comap (T i) := by
      intro x hx
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨c, hc⟩ := ev i
      change T i (t • v) ∈ L
      rw [map_smul, hc]
      exact L.smul_mem _ (L.smul_mem _ (Submodule.mem_span_singleton_self v))
    have one : finrank K L = 1 := finrank_span_singleton v0
    have dim : finrank K (V ⧸ L) = n := by
      have := L.finrank_quotient_add_finrank
      omega
    obtain ⟨a, ha⟩ := ih dim (fun i => L.mapQ L (T i) (st i))
      (by
        intro i j x
        obtain ⟨x, rfl⟩ := L.mkQ_surjective x
        exact congrArg L.mkQ (comm i j x))
      (fun i => (split i).of_dvd (T i).charpoly_monic.ne_zero
        ⟨_, (charpoly_blocks L (T i) (st i)).trans (mul_comm _ _)⟩)
    -- `v₁` followed by representatives of the basis of the quotient
    let l := finBasisOfFinrankEq K L one
    let b := Basis.sumQuot l a
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    have e0 (x : Fin 1) : (e (Sum.inl x)).val = 0 := by
      have : (e (Sum.inl x)).val = x.val := rfl
      omega
    have e1 (x : Fin n) : (e (Sum.inr x)).val = 1 + x.val := rfl
    refine ⟨b.reindex e, fun i x y lt => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    have lt' : (e y).val < (e x).val := lt
    rw [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
      e.symm_apply_apply, e.symm_apply_apply]
    rcases x with x | x
    · rw [e0] at lt'; omega
    rw [Basis.sumQuot_repr_inr]
    rcases y with y | y
    · have z : L.mkQ (T i (b (Sum.inl y))) = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ, Basis.sumQuot_inl]
        exact st i (l y).property
      rw [z, map_zero]; rfl
    · rw [e1, e1] at lt'
      have up := ha i (show y < x by omega)
      rw [LinearMap.toMatrix_apply, ← Basis.sumQuot_inr l a y] at up
      exact up

/-- The rotation of the plane by a right angle. -/
def rotation : End ℝ (Fin 2 → ℝ) := Matrix.toLin' !![0, -1; 1, 0]

lemma rotation_no_eigenvector (v : Fin 2 → ℝ) (c : ℝ) (h : rotation v = c • v) : v = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [rotation, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have p : v 0 ^ 2 + v 1 ^ 2 = 0 := by
    linear_combination v 0 * h1 - v 1 * h0
  ext i
  fin_cases i
  · change v 0 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · change v 1 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- lin.second.flag.proof. A set of commuting operators on a space of dimension `n`, each with
a characteristic polynomial that is a product of factors of degree one, has a common upper
triangular form. A rotation by a right angle has no eigenvector and no triangular matrix. -/
theorem flag :
    (∀ (n : ℕ), finrank K V = n → ∀ F : Set (End K V), (∀ S ∈ F, ∀ T ∈ F, S * T = T * S) →
      (∀ T ∈ F, T.charpoly.Splits) →
      ∃ b : Basis (Fin n) K V, ∀ T ∈ F, (LinearMap.toMatrix b b T).IsUpperTriangular) ∧
    (∀ (v : Fin 2 → ℝ) (c : ℝ), rotation v = c • v → v = 0) ∧
    ¬ ∃ b : Basis (Fin 2) ℝ (Fin 2 → ℝ), (LinearMap.toMatrix b b rotation).IsUpperTriangular := by
  refine ⟨?_, rotation_no_eigenvector, ?_⟩
  · intro n hn F comm split
    obtain ⟨b, hb⟩ := family n hn (fun T : F => T.val)
      (fun S T v => LinearMap.congr_fun (comm S S.property T T.property) v)
      (fun T => split T T.property)
    exact ⟨b, fun T hT => hb ⟨T, hT⟩⟩
  · rintro ⟨b, hb⟩
    have z : b.repr (rotation (b 0)) 1 = 0 := by
      simpa [LinearMap.toMatrix_apply] using hb (show (0 : Fin 2) < 1 by decide)
    apply b.ne_zero 0
    apply rotation_no_eigenvector (b 0) (b.repr (rotation (b 0)) 0)
    conv_lhs => rw [← b.sum_repr (rotation (b 0)), Fin.sum_univ_two, z, zero_smul, add_zero]

end
end Arche.Lessons.LinearSecond.Flag
