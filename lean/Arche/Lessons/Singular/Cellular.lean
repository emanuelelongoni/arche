import Mathlib
import Arche.Lessons.Singular.CellProjective

/-! Homology from cells: top.cells.homology.proof. -/
noncomputable section
namespace Arche.Lessons.Singular.Cellular
open Pairs Chains CellPairs CellChains CellDegree CellProjective Function Set Topology
open Arche.Lessons.Cells.Complex (CW D)
open Arche.Lessons.Singular.Excision (Sph)
open Module (finrank)

/-- top.cells.homology.proof. The set `C.sk n` is the skeleton `X^(n-1)`, so `C.sk 0` is empty, and
`Cel R C n` is `H_n(X^n,X^(n-1))`, computed with the singular chains of `X` that lie in the
skeletons; the first line says that this is the homology of the pair of spaces. `HAbs` is the
ordinary homology and `mapRed` in the index `m+1` is the map on the reduced homology of degree `m`.

(a) The homology of neighbouring skeletons, with a basis vector `Φ_*(g)` for each cell.
(b) The complex `dc` and its homology. (c) Degrees, with one sign for all complexes; `pin ∘ att` is
the attaching map followed by the quotient map to the sphere. (d) Dimensions. (e) `CP^n`. -/
theorem certificate :
    (∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (C : CW.{0,0} X),
      (∀ n k, Bijective (map (push R (val (C.sk (n+1)))) (val_into (C.sk (n+1)))
        (push_into (A := low C n) (B := C.sk n) _ fun _ h => h) k)) ∧
      (∀ n k, k ≠ n → Subsingleton (H (sk R C (n+1)) (sk R C n) (k+1))) ∧
      (∀ n, Nonempty (R ≃ₗ[R] HRel R (D n) (bor n) n)) ∧
      (∀ n (γ : R ≃ₗ[R] HRel R (D n) (bor n) n),
        ∃ b : Module.Basis (C.Cell n) R (Cel R C n), ∀ e, b e = char C e n (γ 1)) ∧
      (∀ n x, dc R C n (dc R C (n+1) x) = 0) ∧
      ∀ n, Nonempty ((Zc R C n ⧸ (LinearMap.range (dc R C n)).comap (Zc R C n).subtype)
        ≃ₗ[R] HAbs R X n)) ∧
    (∀ m, 1 ≤ m → Nonempty (HRed ℤ (Sph (m+1)) (m+1) ≃ₗ[ℤ] ℤ) ∧ Nonempty (Shrink m) ∧
      ∀ (s : Shrink m) (γ : ℤ ≃ₗ[ℤ] HRel ℤ (D m) (bor m) m)
        (γ' : ℤ ≃ₗ[ℤ] HRel ℤ (D (m+1)) (bor (m+1)) (m+1)), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ (X : Type) [TopologicalSpace X] (C : CW.{0,0} X)
          (b : Module.Basis (C.Cell m) ℤ (Cel ℤ C m)), (∀ e, b e = char C e m (γ 1)) →
          ∀ (α : C.Cell (m+1)) (β : C.Cell m),
            (IsQuotientMap (pin C s β) ∧ ∀ x y : W C m, pin C s β x = pin C s β y ↔
              x = y ∨ ((¬ ∃ z : D m, ‖z.1‖ < 1 ∧ ch C m β z = x) ∧
                ¬ ∃ z : D m, ‖z.1‖ < 1 ∧ ch C m β z = y)) ∧
            ∃ c : ℤ, (∀ x, mapRed ℤ ((pin C s β).comp (att C α)) (m+1) x = c • x) ∧
              b.repr (dc ℤ C m (char C α (m+1) (γ' 1))) β = ε * c) ∧
    (∀ (F : Type) [Field F] (X : Type) [TopologicalSpace X] (C : CW.{0,0} X)
      [∀ n, Finite (C.Cell n)] (N : ℕ), (∀ n, N ≤ n → IsEmpty (C.Cell n)) →
      (∀ n, finrank F (HAbs F X n) ≤ Nat.card (C.Cell n)) ∧
      ∑ n ∈ Finset.range N, (-1:ℤ)^n * Nat.card (C.Cell n) =
        ∑ n ∈ Finset.range N, (-1:ℤ)^n * finrank F (HAbs F X n)) ∧
    ∀ (R : Type) [CommRing R] (n k : ℕ),
      ((Even k ∧ k ≤ 2*n) → Nonempty (HAbs R (CP n) k ≃ₗ[R] R)) ∧
      (¬ (Even k ∧ k ≤ 2*n) → Subsingleton (HAbs R (CP n) k)) := by
  refine ⟨fun R _ X _ C => ⟨fun n k => ?_,fun n k h => off C h,fun n => ⟨(ball n).1.some.symm⟩,
    fun n γ => cell_basis C n γ,fun n x => dc_dc C n x,fun n => homology C n⟩,
    fun m hm => ⟨(Excision.sphere (R := ℤ) (m+1)).1,shrink_exists m hm,fun s γ γ' => ?_⟩,
    fun F _ X _ C _ N h => partD C N h,fun R _ n k => partE n k⟩
  · exact sub_bij (R := R) (fun _ h => h) (fun x h => ⟨C.sk_mono n.le_succ h,h⟩) k
  · obtain ⟨ε,hε,h⟩ := partC hm s γ γ'
    exact ⟨ε,hε,fun X _ C b hb α β => ⟨pin_quotient C s β,h X C b hb α β⟩⟩
end Arche.Lessons.Singular.Cellular
