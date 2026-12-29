import Arche.Lessons.Astra.GrpCrystalPatterns4.Matrices
import Arche.Lessons.Astra.GrpCrystalPatterns4.Areas

noncomputable section

namespace Arche.Lessons.Astra.GrpCrystalPatterns4.Frames

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations
open Arche.Lessons.Astra.GrpCrystalPatterns1 Shared
open Arche.Lessons.Astra.GrpCrystalPatterns4 Matrices Areas
open scoped BigOperators

theorem on_integer_basis {A B : V ≃ₗ[ℝ] V}
    (h : ∀ v, A (integral v) = B (integral v)) : A = B := by
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun ℝ (Fin 2)).ext
  intro i
  have he : integral (Pi.single i (1 : ℤ)) = Pi.basisFun ℝ (Fin 2) i := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [integral]
    · simp [integral, Pi.single_eq_of_ne hj]
  change A ((Pi.basisFun ℝ (Fin 2)) i) = B ((Pi.basisFun ℝ (Fin 2)) i)
  simpa only [he] using h (Pi.single i 1)

private theorem integral_add (u v : ZV) : integral (u + v) = integral u + integral v := by
  funext i
  exact Int.cast_add _ _

private theorem integral_neg (u : ZV) : integral (-u) = -integral u := by
  funext i
  exact Int.cast_neg _

theorem integer_matrix (A : V ≃ₗ[ℝ] V)
    (h : ∀ x, A x ∈ Set.range integral ↔ x ∈ Set.range integral) :
    ∃ U : GLZ, realAction U = A := by
  have hi (v : ZV) : ∃ w, integral w = A (integral v) :=
    (h _).mpr ⟨v,rfl⟩
  choose f hf using hi
  have add (u v : ZV) : f (u + v) = f u + f v := by
    apply integral_injective
    rw [integral_add, hf, hf, hf, ← map_add, integral_add]
  have bij : Function.Bijective f := by
    refine ⟨fun u v he => integral_injective (A.injective ?_), fun w => ?_⟩
    · rw [← hf, ← hf, he]
    · obtain ⟨v, hv⟩ := (h (A.symm (integral w))).mp ⟨w, (A.apply_symm_apply _).symm⟩
      exact ⟨v, integral_injective (by rw [hf, hv, A.apply_symm_apply])⟩
  let f' : ZV →+ ZV :=
    { toFun := f
      map_add' := add
      map_zero' := by
        apply integral_injective
        exact (hf 0).trans (map_zero A) }
  let e : ZV ≃ₗ[ℤ] ZV := (AddEquiv.ofBijective f' bij).toIntLinearEquiv
  refine ⟨intAction.symm e, on_integer_basis (fun v => ?_)⟩
  rw [action_integral, intAction.apply_symm_apply]
  exact hf v

def coords (F : V ≃ₗ[ℝ] ℂ) : AddSubgroup ℂ where
  carrier := Set.range fun v => F (integral v)
  zero_mem' := ⟨0, map_zero F⟩
  add_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u + v, by change F (integral (u+v)) = _; rw [integral_add, map_add]⟩
  neg_mem' := by
    rintro _ ⟨u,rfl⟩
    exact ⟨-u, by change F (integral (-u)) = _; rw [integral_neg, map_neg]⟩

theorem coords_iff (F : V ≃ₗ[ℝ] ℂ) (v : V) :
    F v ∈ coords F ↔ v ∈ Set.range integral := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, F.injective hu⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩

def firstVector (F : V ≃ₗ[ℝ] ℂ) := F (Pi.single 0 1)
def secondVector (F : V ≃ₗ[ℝ] ℂ) := F (Pi.single 1 1)

theorem coords_pair (F : V ≃ₗ[ℝ] ℂ) :
    coords F = GridLattice (firstVector F) (secondVector F) := by
  have he (v : ZV) : F (integral v) =
      lc (firstVector F) (secondVector F) (v 0, v 1) := by
    have hc : integral v = (v 0 : ℝ) • Pi.single 0 1 + (v 1 : ℝ) • Pi.single 1 1 := by
      funext i
      fin_cases i <;> simp [integral]
    rw [hc, map_add, map_smul, map_smul, lc_apply]
    simp [firstVector, secondVector, Complex.real_smul]
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(v 0, v 1), (he v).symm⟩
  · rintro ⟨⟨a,b⟩, rfl⟩
    exact ⟨![a,b], by simpa using he ![a,b]⟩

theorem frame_det (F : V ≃ₗ[ℝ] ℂ) : D (firstVector F) (secondVector F) ≠ 0 := by
  intro hd
  let p := firstVector F
  let q := secondVector F
  have hp : p ≠ 0 := by
    apply F.map_ne_zero_iff.mpr
    intro h
    have h' := congrFun h 0
    simp at h'
  have hex : ∃ r : ℝ, q = r • p := by
    by_cases h : p.re = 0
    · have h' : p.im ≠ 0 := by
        intro h'
        exact hp (Complex.ext h h')
      refine ⟨q.im / p.im, Complex.ext ?_ ?_⟩
      · change p.re * q.im - p.im * q.re = 0 at hd
        have hq : q.re = 0 := by
          simpa [h, mul_eq_zero, h'] using hd
        simp [h, hq]
      · simp [div_mul_cancel₀ _ h']
    · refine ⟨q.re / p.re, Complex.ext ?_ ?_⟩
      · simp [div_mul_cancel₀ _ h]
      · change p.re * q.im - p.im * q.re = 0 at hd
        simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        rw [div_mul_eq_mul_div, eq_div_iff h]
        linarith
  obtain ⟨r, hr⟩ := hex
  have hk : Pi.single (1 : Fin 2) (1 : ℝ) = r • Pi.single 0 1 := by
    apply F.injective
    rw [map_smul]
    exact hr
  have hu := congrFun hk 1
  norm_num [Pi.single_apply] at hu

end Arche.Lessons.Astra.GrpCrystalPatterns4.Frames
