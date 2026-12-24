import Arche.Lessons.Unbounded.Momentum

/-!
# Symmetric operators do not have a real spectrum

Certificate for `ana.unbounded.false-symmetric.witness`: the derivative on the half-line. For every
number in the lower half-plane one exponential function is perpendicular to the image.
-/

open MeasureTheory Set Filter Topology ComplexConjugate Complex

noncomputable section

namespace Arche.Lessons.Unbounded.FalseSymmetric

open LinearPMap Basics Arche.Lessons.Unbounded.Interval Derivative Deficiency Momentum

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The operator `P f = -i f'` on the half-line, on the functions of `W(0,∞)` that are `0` at `0`. -/
abbrev PHalf : L2 (Ioi (0 : ℝ)) →ₗ.[ℂ] L2 (Ioi (0 : ℝ)) := P openInterval_half

/-- A function `g` is perpendicular to the image of `P - l` exactly if `P* g = l̄ g`. -/
theorem perpendicular_iff (l : ℂ) (g : L2 (Ioi (0 : ℝ))) :
    (∀ f : PHalf.domain, ⟪PHalf f - l • (f : L2 (Ioi (0 : ℝ))), g⟫ = 0) ↔
      g ∈ eigen PHalf† (conj l) := by
  have h := Adjoint.mem_image_orthogonal (P_dense openInterval_half) (-l) g
  have e : g ∈ (image PHalf (-l))ᗮ ↔
      ∀ f : PHalf.domain, ⟪PHalf f - l • (f : L2 (Ioi (0 : ℝ))), g⟫ = 0 := by
    constructor
    · intro hg f
      rw [sub_eq_add_neg, ← neg_smul]
      exact hg _ ⟨f, rfl⟩
    · rintro hg _ ⟨f, rfl⟩
      have := hg f
      rwa [sub_eq_add_neg, ← neg_smul] at this
  rw [← e, h, mem_eigen]
  refine exists_congr fun hd => ?_
  rw [_root_.map_neg, neg_smul, ← sub_eq_add_neg, sub_eq_zero]

/-- The function `e^{i l̄ x}` is square-integrable and perpendicular to the image of `P - l`, for
every `l` in the lower half-plane. -/
theorem exists_perpendicular {l : ℂ} (hl : l.im < 0) :
    ∃ g : L2 (Ioi (0 : ℝ)), g ≠ 0 ∧
      g =ᵐ[volume.restrict (Ioi 0)] (fun x : ℝ => cexp (I * conj l * x)) ∧
      ∀ f : PHalf.domain, ⟪PHalf f - l • (f : L2 (Ioi (0 : ℝ))), g⟫ = 0 := by
  have hm := memLp_exp_half (μ := I * conj l) (by simpa using hl)
  have hp := prim_exp openInterval_half hm
  refine ⟨hm.toLp _, fun h0 => ?_, hm.coeFn_toLp, (perpendicular_iff l _).2 ?_⟩
  · rw [h0, smul_zero] at hp
    exact Complex.exp_ne_zero _ (hp.eqOn openInterval_half (Prim.zero openInterval_half)
      (subset_closure (mem_Ioi.2 one_pos)))
  · rw [P_adjoint]
    exact (mem_eigen_op _).2 ⟨_, trivial, hp⟩

/-- **ana.unbounded.false-symmetric.witness.** The operator `P` on the half-line is closed and
symmetric, and for every number `l` in the lower half-plane `P - l` is not surjective. So the
general claim is false. -/
theorem falseSymmetric :
    (PHalf.IsClosed ∧ Symmetric PHalf ∧ ∀ l : ℂ, l.im < 0 →
      ¬Function.Surjective fun f : PHalf.domain => PHalf f - l • (f : L2 (Ioi (0 : ℝ)))) ∧
    ¬∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : H →ₗ.[ℂ] H), A.IsClosed → Symmetric A → ∀ l : ℂ, l.im ≠ 0 →
        Function.Bijective fun x : A.domain => A x - l • (x : H) := by
  have key : ∀ l : ℂ, l.im < 0 →
      ¬Function.Surjective fun f : PHalf.domain => PHalf f - l • (f : L2 (Ioi (0 : ℝ))) := by
    intro l hl hs
    obtain ⟨g, hg, -, hp⟩ := exists_perpendicular hl
    obtain ⟨f, hf⟩ := hs g
    have h := hp f
    rw [show PHalf f - l • (f : L2 (Ioi (0 : ℝ))) = g from hf, inner_self_eq_zero] at h
    exact hg h
  refine ⟨⟨P_isClosed _, P_symmetric _, key⟩, fun h => ?_⟩
  exact key (-I) (by simp) (h _ PHalf (P_isClosed _) (P_symmetric _) (-I) (by simp)).2

end Arche.Lessons.Unbounded.FalseSymmetric
