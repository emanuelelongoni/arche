import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Shared
import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Glue

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Clear

open Set MulOpposite
open scoped unitInterval
open Shared Arche.Lessons.SurfaceWords.PathValues Arche.Lessons.SurfaceWords.VanKampen

variable {E : Set ℂ} {N : Finset ℝ} {r : ℝ}

/-- Push vertically down to height at most -1. -/
private noncomputable def push (t : I) (z : ℂ) : ℂ :=
  ⟨z.re, (1 - t.val) * z.im + t.val * min z.im (-1)⟩

private lemma push_eq (t : I) (z : ℂ) : push t z =
    (z.re : ℂ) + ↑((1 - t.val) * z.im + t.val * min z.im (-1)) * Complex.I := by
  apply Complex.ext <;> simp [push]

private lemma stays (D : Setup E N r) (z : clear E N) (t : I) :
    ∃ h : push t z.val.val ∈ space E N, (⟨push t z.val.val, h⟩ : space E N) ∈ clear E N := by
  have he := D.vertical _ z.val.property.1 (push t z.val.val) rfl
  have hc : ∀ p ∈ N, (push t z.val.val).re = p → (push t z.val.val).im < 0 := by
    intro p hp eq
    have neg := z.property p hp eq
    change (1 - t.val) * z.val.val.im + t.val * min z.val.val.im (-1) < 0
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left z.val.val.im (-1)) t.property.1]
  refine ⟨mem_space.mpr ⟨he, ?_⟩, hc⟩
  intro p hp eq
  have := hc p hp (by rw [eq, Complex.ofReal_re])
  rw [eq, Complex.ofReal_im] at this
  exact lt_irrefl _ this

/-- Step 1. The end of the deformation lies in the convex substrip of
imaginary part at most -1. Points already there do not move. -/
theorem contractible (D : Setup E N r) (b : space E N) (hb : b.val.im < 0) :
    ContractibleSpace (clear E N) := by
  let A := E ∩ {z : ℂ | z.im ≤ -1}
  have cv : Convex ℝ A := D.convex.inter (convex_halfSpace_le Complex.imLm.isLinear _)
  let down : C(clear E N, A) :=
    ⟨fun z => ⟨push 1 z.val.val, D.vertical _ z.val.property.1 _ rfl,
      by change (push 1 z.val.val).im ≤ -1; simp [push]⟩, by
      apply Continuous.subtype_mk
      simp only [push_eq]
      fun_prop⟩
  let up : C(A, clear E N) :=
    ⟨fun z => ⟨⟨z.val, below z.property.1 (lt_of_le_of_lt z.property.2 (by norm_num))⟩,
      fun _ _ _ => lt_of_le_of_lt z.property.2 (by norm_num)⟩, by fun_prop⟩
  have : ContractibleSpace A := cv.contractibleSpace ⟨_, (down ⟨b, fun _ _ _ => hb⟩).property⟩
  have deform : (ContinuousMap.id (clear E N)).Homotopic (up.comp down) := by
    refine ⟨⟨⟨fun p => ⟨⟨push p.1 p.2.val.val, (stays D p.2 p.1).choose⟩,
      (stays D p.2 p.1).choose_spec⟩, ?_⟩, ?_, ?_⟩⟩
    · apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      simp only [push_eq]
      fun_prop
    · intro z
      apply Subtype.ext
      apply Subtype.ext
      change push 0 z.val.val = z.val.val
      simp [push]
    · intro z
      rfl
  obtain ⟨x, h⟩ := ((id_nullhomotopic A).comp_left down).comp_right up
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨x, deform.trans h⟩

/-- Close every path by chosen paths from the base. Choose the paths to
points of the slit strip within that strip, so all safe paths have value one. -/
theorem values (D : Setup E N r) (b : space E N) (hb : b.val.im < 0) :
    ∃ Φ : Val (space E N) (FundamentalGroup (space E N) b)ᵐᵒᵖ,
      (∀ α : Path b b, Φ.val α = op (cls α)) ∧
      ∀ {x y : space E N} (p : Path x y), (∀ t, p t ∈ clear E N) → Φ.val p = 1 := by
  classical
  have : ContractibleSpace (clear E N) := contractible D b hb
  have : PathConnectedSpace (space E N) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (Glue.connected D.isOpen D.convex ⟨b.val, b.property.1⟩ (N.finite_toSet.image Complex.ofReal))
  have base : b ∈ clear E N := fun _ _ _ => hb
  obtain ⟨d, hd⟩ := exists_ways (⟨b, base⟩ : clear E N)
  let c : ∀ x : space E N, Path b x := fun x =>
    if h : x ∈ clear E N then (d ⟨x,h⟩).map continuous_subtypeVal
    else PathConnectedSpace.somePath _ _
  have agrees (y : clear E N) (t : I) : c y.val t = (d y t).val := by
    simp only [c, y.property, dite_true]; rfl
  have cb : c b = Path.refl b := Path.ext (funext fun t => by
    rw [agrees ⟨b,base⟩, hd]; rfl)
  let Φ := valOf c (MonoidHom.id _)
  refine ⟨Φ, fun α => valOf_loop c cb (MonoidHom.id _) α, ?_⟩
  intro x y p hp
  let f := p.toContinuousMap
  have e : Φ.val p = Φ.val (⟨f,rfl,rfl⟩ : Path (f 0) (f 1)) := Φ.congr fun _ => rfl
  rw [e]
  change op (cls (close c _)) = 1
  rw [close_congr base c d agrees f hp, ← map_cls (incl (clear E N))]
  have eq := cls_eq.mpr (SimplyConnectedSpace.paths_homotopic (close d (into f hp)) (Path.refl _))
  rw [eq, cls_refl, map_one, op_one]

end Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Clear
