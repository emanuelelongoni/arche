import Mathlib

open Matrix Finset Module
namespace Arche.Lessons.CountingAlgebra.Lights

private abbrev K := ZMod 2
variable {V : Type} [Fintype V]

private lemma cancel (a : K) : a+a = 0 := by revert a; decide
private lemma idem (a : K) : a*a = a := by revert a; decide

private lemma quadratic (B : Matrix V V K) (hs : B.IsSymm) (y : V → K) :
    y ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ B.diag := by
  classical
  let t (p : V × V) := y p.1 * (B p.1 p.2 * y p.2)
  let off (p : V × V) := if p.1 = p.2 then 0 else t p
  have vanish : ∑ p, off p = 0 := by
    apply sum_involution (fun p _ => p.swap)
    · rintro ⟨i,j⟩ _
      by_cases h : i = j
      · simp [off,h]
      have eq : B j i = B i j := congrArg (fun M => M i j) hs.eq
      simp only [off, Prod.swap_prod_mk, h, Ne.symm h, ite_false, t, eq]
      rw [show y j * (B i j * y i) = y i * (B i j * y j) by ring, cancel]
    · rintro ⟨i,j⟩ _ hn he
      have e : j = i := congrArg Prod.fst he
      simp [off,e] at hn
    · intros; rfl
    · intros; exact mem_univ _
  have split (p : V × V) :
      t p = off p + if p.2 = p.1 then y p.1 * B p.1 p.1 else 0 := by
    rcases p with ⟨i,j⟩
    by_cases h : i = j
    · subst j
      simp [off,t, ← mul_assoc, mul_right_comm (y i) (B i i), idem]
    simp [off,h,Ne.symm h]
  calc
    _ = ∑ p, t p := by simp [Fintype.sum_prod_type, t, mulVec, dotProduct, mul_sum]
    _ = _ := by
      simp_rw [split]
      rw [sum_add_distrib, vanish]
      simp [Fintype.sum_prod_type,dotProduct]

/-- comb.algebraic.diagonal-in-image.proof — annihilating rows kill the diagonal. -/
theorem diagonalImage (B : Matrix V V K) (hs : B.IsSymm) : ∃ x, B *ᵥ x = B.diag := by
  classical
  have obstruction (y : V → K) (hy : ∀ x, y ⬝ᵥ (B *ᵥ x) = 0) : y ⬝ᵥ B.diag = 0 := by
    rw [← quadratic B hs]
    exact hy y
  change B.diag ∈ LinearMap.range (Matrix.toLin' B)
  by_contra hn
  obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨y,rfl⟩ := (dotProductEquiv K V).surjective f
  apply hf
  apply obstruction y
  intro x
  have h : dotProductEquiv K V y (Matrix.toLin' B x) ∈
      (LinearMap.range (Matrix.toLin' B)).map (dotProductEquiv K V y) :=
    ⟨_, ⟨x,rfl⟩, rfl⟩
  rw [hz, Submodule.mem_bot] at h
  exact h

def buttons [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V K :=
  of fun i j => if i = j ∨ G.Adj i j then 1 else 0

/-- x.comb.algebraic.lights.solution — a press vector clears all ones,
whereas on a single edge unequal states stay unequal. -/
theorem lights [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ x, (1 : V → K) + buttons G *ᵥ x = 0) ∧
    ∀ x : Fin 2 → K, let z := ![(1 : K),0] + buttons (⊤ : SimpleGraph (Fin 2)) *ᵥ x
                     z 0 ≠ z 1 := by
  constructor
  · have hs : (buttons G).IsSymm := by
      ext i j
      simp [buttons, eq_comm, G.adj_comm]
    have hd : (buttons G).diag = 1 := by ext; simp [buttons]
    obtain ⟨x,hx⟩ := diagonalImage _ hs
    refine ⟨x,?_⟩
    rw [hx,hd]
    funext i
    exact cancel 1
  · decide

end Arche.Lessons.CountingAlgebra.Lights
