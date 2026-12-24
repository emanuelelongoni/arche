import Arche.Lessons.CircleMaps.Semiconjugacy

/-! Rotation numbers and changes of variable of circle maps that commute. -/

namespace Arche.Lessons.CircleMaps.Commuting
open Set Filter Topology Function Shared Semiconjugacy
noncomputable section

/-- Step 1: the lifts commute. -/
lemma lifts {F G : Lift} (c : ∀ z, F.circle (G.circle z) = G.circle (F.circle z)) (x : ℝ) :
    F (G x) = G (F x) := by
  obtain ⟨m,hm⟩ := lift_unique (F := G * F) (G := F * G) (circle_ind fun x => (c x).symm)
  -- `F G F⁻¹ = G + m`, and `F` changes the variable from `G` to `F G F⁻¹`
  have h1 (x : ℝ) : (F * G * F⁻¹) x = G x + m := by
    have := hm (F⁻¹ x)
    simpa using this
  have h2 := (Continuity.continuity G (F * G * F⁻¹)).2.2.2.2 F F.strictMono.monotone F.map_add_one
    (fun x => by simp)
  rw [Lift.rho_add_int m h1] at h2
  have := hm x
  rw [show (m:ℝ) = 0 by linarith, add_zero] at this
  exact this

/-- Step 2: the rotation numbers add. -/
lemma sum {F G : Lift} (c : ∀ x, F (G x) = G (F x)) : (F * G).rho = F.rho + G.rho := by
  have it (n : ℕ) : (F * G)^[n] 0 = F^[n] (G^[n] 0) :=
    congrFun ((show Function.Commute F G from c).comp_iterate n) 0
  apply Lift.rho_unique (x := 0)
  apply ((F.rho_limit 0).add (G.rho_limit 0)).congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  intro n
  rw [dist_comm, Real.dist_eq, ← add_div, ← sub_div, abs_div, Nat.abs_cast, it]
  apply div_le_div_of_nonneg_right _ (by positivity)
  convert Continuity.bounded (F ^ n).strictMono.monotone (F ^ n).map_add_one (G^[n] 0) using 2
  rw [F.coe_pow]
  ring

/-- Step 3: the common change of variable. -/
lemma common {F G : Lift} (c : ∀ x, F (G x) = G (F x)) (irr : Irrational F.rho) {h : ℝ → ℝ}
    (ch : Continuous h) (H : Solves F h) (x : ℝ) : h (G x) = h x + G.rho := by
  have K : Solves F (h ∘ G) :=
    ⟨H.mono.comp G.strictMono.monotone, fun x => by simp [H.add_one],
      fun x => by simp only [comp_apply]; rw [← c, H.turn]⟩
  obtain ⟨d,hd⟩ := ((semiconjugacy F irr).2 h ch H).1 _ K
  have eq (x : ℝ) : h (G x) = h x + d := by linarith [hd x, show (h ∘ G) x = h (G x) from rfl]
  have := (Continuity.continuity G (Lift.shift d)).2.2.2.2 h H.mono H.add_one eq
  rw [this, Lift.rho_shift, eq]

/-- Two homeomorphisms that turn `f` into the same rotation differ by a rotation. -/
lemma same {F : Lift} {φ ψ : RZ ≃ₜ RZ} (irr : Irrational F.rho) (a : Conjugates F φ)
    (b : Conjugates F ψ) : ∃ c, ∀ z, φ z = ψ z + c := by
  have it (n : ℕ) : φ (F.circle^[n] 0) - ψ (F.circle^[n] 0) = φ 0 - ψ 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', a, b, ← ih]; abel
  have e : (fun z => φ z - ψ z) = fun _ => φ 0 - ψ 0 :=
    Continuous.ext_on (dense_of_conjugates irr a 0) (φ.continuous.sub ψ.continuous)
      continuous_const (by rintro _ ⟨n,rfl⟩; exact it n)
  exact ⟨φ 0 - ψ 0, fun z => by rw [← congrFun e z]; abel⟩

/-- top.circle-maps.commuting.proof -/
theorem commuting (F G : Lift) (c : ∀ z, F.circle (G.circle z) = G.circle (F.circle z)) :
    (∀ x, F (G x) = G (F x)) ∧
    (F * G).rho = F.rho + G.rho ∧
    (Irrational F.rho → ∀ h : ℝ → ℝ, Continuous h → Solves F h →
      (∀ x, h (G x) = h x + G.rho) ∧
      ((∃ φ, Conjugates F φ) → ∃ φ, (∀ x : ℝ, φ x = (h x : RZ)) ∧ Conjugates F φ ∧
        Conjugates G φ) ∧
      (∀ φ, Conjugates F φ → Conjugates G φ)) := by
  have l := lifts c
  refine ⟨l, sum l, fun irr h ch H => ?_⟩
  have com := common l irr ch H
  have main (e : ∃ φ, Conjugates F φ) : ∃ φ : RZ ≃ₜ RZ, (∀ x : ℝ, φ x = (h x : RZ)) ∧
      Conjugates F φ ∧ Conjugates G φ := by
    have s := ((semiconjugacy F irr).2 h ch H).2.2.1.mpr e
    refine ⟨(H.lift ch s).circle, fun x => rfl, H.conjugates ch s, circle_ind fun x => ?_⟩
    rw [G.circle_coe, Lift.circle_coe, Lift.circle_coe, ← AddCircle.coe_add]
    exact congrArg _ (com x)
  refine ⟨com, main, fun φ a z => ?_⟩
  obtain ⟨ψ,_,b,g⟩ := main ⟨φ,a⟩
  obtain ⟨d,hd⟩ := same irr a b
  rw [hd, hd, g]
  abel

end
end Arche.Lessons.CircleMaps.Commuting
