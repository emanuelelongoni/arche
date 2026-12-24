import Arche.Lessons.Fibrations.QuaternionCover
import Arche.Lessons.Fibrations.FirstColumn
import Arche.Lessons.Fibrations.Consequences
import Arche.Lessons.Fibrations.LowSpheres

/-! Step 2 of top.fibrations.rotation-groups.proof: the full turn in `SO(3)`, and the step from
`SO(n)` to `SO(n+1)`. -/

namespace Arche.Lessons.Fibrations.Turns
open Set Topology Shared Matrix Boundary Sequence Consequences Frames FirstColumn QuaternionCover
open HopfSections
open scoped unitInterval Topology.Homotopy
noncomputable section

/-- The rotation by the angle `θ` in the plane of the last two coordinates of `ℝ^(n+2)`. -/
def full : (n : ℕ) → ℝ → G ℝ (n + 2)
  | 0, θ => rot θ
  | n + 1, θ => emb (full n θ)

lemma rot_continuous : Continuous rot := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma full_continuous (n : ℕ) : Continuous (full n) := by
  induction n with
  | zero => exact rot_continuous
  | succ n ih => exact emb_continuous.comp ih

lemma full_one (n : ℕ) {θ : ℝ} (hc : Real.cos θ = 1) (hs : Real.sin θ = 0) : full n θ = 1 := by
  induction n with
  | zero =>
    refine Subtype.ext ?_
    change !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] = 1
    rw [hc, hs, neg_zero, one_fin_two]
  | succ n ih => exact (congrArg emb ih).trans (map_one emb)

/-- The full turn as a loop. -/
def fullLoop (n : ℕ) : Ω^ (Fin 1) (G ℝ (n + 2)) 1 :=
  ⟨⟨fun t => full n (2 * Real.pi * t 0), (full_continuous n).comp (by fun_prop)⟩, by
    rintro t ⟨i, hi⟩
    obtain rfl := Subsingleton.elim i 0
    rcases hi with h | h
    · exact full_one n (by simp [h]) (by simp [h])
    · exact full_one n (by simp [h]) (by simp [h])⟩

lemma turnS_continuous : Continuous turnS := by
  unfold turnS Quaternions.Hopf.turn
  exact Continuous.subtype_mk (by fun_prop) _

/-- The full turn in `SO(3)` lifts to a path from `1` to `-1`. So its class is not trivial: `∂` sends
it to the component of `-1` in the fibre. -/
lemma full_ne_aux (A : G ℝ 3) (hA : rho (turnS 0) = A) (f : Ω^ (Fin 1) (G ℝ 3) A)
    (hf : ∀ t, f t = rho (turnS (Real.pi * t 0))) : cl f ≠ 1 := by
  subst hA
  intro h
  have hp := CoveringGroups.lifts covering
  let L : C((Fin 0 → I) × I, S3) :=
    ⟨fun z => turnS (Real.pi * z.2), turnS_continuous.comp (by fun_prop)⟩
  have hL : IsLift f L := by
    have j (z : (Fin 0 → I) × I) : join z 0 = z.2 := Fin.snoc_last (α := fun _ => I) z.2 z.1
    refine ⟨fun z => ?_, fun z hz => ?_⟩
    · rw [hf, j]
      rfl
    rcases hz with hz | ⟨i, _⟩
    · change turnS (Real.pi * (z.2 : ℝ)) = _
      rw [hz]
      simp
    · exact i.elim0
  have h1 := (exact_base hp (cl f)).2 ⟨1, (map_one (projHom hp.continuous _ 0)).trans h.symm⟩
  rw [boundary_mk hp hL] at h1
  obtain ⟨H⟩ := cl_eq.1 h1
  have : DiscreteTopology (Fibre rho (turnS 0)) := (covering (rho (turnS 0))).1
  let x : Fin 0 → I := fun i => i.elim0
  have c : Continuous fun s : I => H (s, x) := by fun_prop
  have h2 : H (0, x) = H (1, x) := c.isConst_of_preconnectedSpace 0 1
  rw [H.apply_zero, H.apply_one] at h2
  have h3 : turnS (Real.pi * ((1 : I) : ℝ)) = turnS 0 := congrArg Subtype.val h2
  have h4 := congrArg (fun q : S3 => (q : Quaternion ℝ).re) h3
  simp [turnS, Quaternions.Hopf.turn, Quaternions.Hopf.I] at h4
  norm_num at h4

lemma full_three : cl (fullLoop 1) ≠ 1 := by
  refine full_ne_aux 1 ?_ _ fun t => ?_
  · have := rho_turn 0
    rw [zero_div] at this
    exact this.trans (full_one 1 (by simp) (by simp))
  · change emb (rot _) = _
    rw [← rho_turn]
    ring_nf

/-! The step from one dimension to the next. -/

section Step
variable {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}

/-- The inclusion of the smaller group induces the map `i_*` of the exact sequence. -/
lemma map_emb (x : π_ k (G 𝕜 n) 1) :
    HomotopyGroup.map ⟨emb, emb_continuous⟩ (map_one emb) x =
      incl (first : G 𝕜 (n + 1) → _) 1 k (homeoEquiv (stab (𝕜 := 𝕜) (n := n)) k
        (y := pt first 1) (Subtype.ext (map_one emb)) x) := by
  induction x using Quotient.inductionOn with
  | h f => rfl

/-- If the group `π_k` of the sphere is trivial, the map `i_*` on `π_k` is surjective. -/
theorem emb_surjective (hn : 1 ≤ n) [Subsingleton (π_ k (Sph 𝕜 (n + 1)) (first 1))] :
    Function.Surjective (HomotopyGroup.map (N := Fin k) (x := (1 : G 𝕜 n))
      ⟨emb, emb_continuous⟩ (map_one emb)) := by
  have h := incl_surjective (e := (1 : G 𝕜 (n + 1))) (LiftsCubes.of (locallyTrivial (𝕜 := 𝕜) hn)) k
  rw [show HomotopyGroup.map _ _ = _ from funext map_emb]
  exact h.comp (homeoEquiv _ _ _).surjective

/-- If the group `π_{k+1}` of the sphere is trivial, the map `i_*` on `π_k` is injective. -/
theorem emb_injective (hn : 1 ≤ n) [Subsingleton (π_ (k + 2) (Sph 𝕜 (n + 1)) (first 1))] :
    Function.Injective (HomotopyGroup.map (N := Fin (k + 1)) (x := (1 : G 𝕜 n))
      ⟨emb, emb_continuous⟩ (map_one emb)) := by
  have h := incl_injective (e := (1 : G 𝕜 (n + 1))) (LiftsCubes.of (locallyTrivial (𝕜 := 𝕜) hn)) k
  rw [show HomotopyGroup.map _ _ = _ from funext map_emb]
  exact h.comp (homeoEquiv _ _ _).injective

end Step

/-- Parts (a) and (c) for `n ≥ 3`, at the base point `1`. -/
theorem largeRotations (n : ℕ) : Nat.card (π_ 1 (G ℝ (n + 3)) 1) = 2 ∧
    cl (fullLoop (n + 1)) ≠ 1 ∧ Subsingleton (π_ 2 (G ℝ (n + 3)) 1) := by
  induction n with
  | zero =>
    refine ⟨(Nat.card_congr HomotopyGroup.pi1EquivFundamentalGroup).trans (card_three 1),
      full_three, ?_⟩
    obtain ⟨q, hq⟩ := rho_surjective 1
    have : Subsingleton (π_ 2 S3 q) :=
      have := LowSpheres.lowSpheres (k := 2) (n := 3) (by norm_num) (by norm_num) (Spheres.std3 q)
      homeo_subsingleton Spheres.std3 2 q
    rw [← hq]
    exact (CoveringGroups.iso covering q 0).symm.toEquiv.subsingleton
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have s1 : Subsingleton (π_ 1 (Sph ℝ (n + 3 + 1)) (first 1)) :=
      LowSpheres.lowSpheres (k := 1) (n := n + 3) (by norm_num) (by omega) _
    have s2 : Subsingleton (π_ 2 (Sph ℝ (n + 3 + 1)) (first 1)) :=
      LowSpheres.lowSpheres (k := 2) (n := n + 3) (by norm_num) (by omega) _
    have inj := emb_injective (𝕜 := ℝ) (n := n + 3) (k := 0) (by omega)
    have sur := emb_surjective (𝕜 := ℝ) (n := n + 3) (k := 1) (by omega)
    refine ⟨(Nat.card_congr (Equiv.ofBijective _ ⟨inj, sur⟩)).symm.trans h1, fun h => h2 ?_,
      (emb_surjective (𝕜 := ℝ) (n := n + 3) (k := 2) (by omega)).subsingleton⟩
    exact inj ((h : _ = _).trans (HomotopyGroup.map_one _ _).symm)

end
end Arche.Lessons.Fibrations.Turns
