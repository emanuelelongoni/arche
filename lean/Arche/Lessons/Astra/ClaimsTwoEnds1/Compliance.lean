import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsTwoEnds1.Compliance
noncomputable section

open Set intervalIntegral

abbrev I := Icc (0:ℝ) 1
def u (p : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, 1 / p t
def g (p : ℝ → ℝ) (x : ℝ) := u p x * (u p 1 - u p x) / u p 1

structure Rope (p : ℝ → ℝ) : Prop where
  cont : ContinuousOn p I
  pos : ∀ x ∈ I, 0 < p x

variable {p q : ℝ → ℝ}

lemma Rope.slope (h : Rope p) {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt (u p) (1/p x) I x := by
  let F := fun t => 1 / p (max 0 (min 1 t))
  have C : Continuous F :=
    (continuousOn_const.div h.cont (fun z hz => (h.pos z hz).ne')).comp_continuous
      (by fun_prop : Continuous (fun t : ℝ => max 0 (min 1 t)))
      (fun t => ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩)
  have E : EqOn F (fun t => 1/p t) I :=
    fun t ht => by simp [F, min_eq_right ht.2, max_eq_right ht.1]
  have A : EqOn (u p) (fun y => ∫ t in (0:ℝ)..y, F t) I := by
    intro y hy
    apply integral_congr
    rw [uIcc_of_le hy.1]
    exact fun t ht => (E ⟨ht.1, ht.2.trans hy.2⟩).symm
  have d := integral_hasDerivAt_right (C.intervalIntegrable 0 x)
    (C.stronglyMeasurableAtFilter _ _) C.continuousAt
  rw [E hx] at d
  exact d.hasDerivWithinAt.congr (fun _ ht => A ht) (A hx)

lemma Rope.mono (h : Rope p) : StrictMonoOn (u p) I := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun x hx => (h.slope hx).continuousWithinAt) ?_
  intro x hx
  have mem := interior_subset hx
  rw [((h.slope mem).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv]
  exact one_div_pos.mpr (h.pos _ mem)

lemma start : u p 0 = 0 := by simp [u]
lemma Rope.total (h : Rope p) : 0 < u p 1 := by
  simpa [start] using h.mono (show (0:ℝ) ∈ I by simp [I])
    (show (1:ℝ) ∈ I by simp [I]) zero_lt_one

lemma Rope.middle (h : Rope p) : ∃ t ∈ I, u p t = u p 1 / 2 :=
  intermediate_value_Icc zero_le_one (f := u p)
    (fun _ hx => (h.slope hx).continuousWithinAt)
    (by rw [start]; constructor <;> linarith [h.total])

lemma Rope.le (h : Rope p) (j : Rope q) (e : EqOn (g p) (g q) I) :
    u p 1 ≤ u q 1 := by
  obtain ⟨t,ht,m⟩ := h.middle
  have a : u p 1 / 4 = g p t := by
    unfold g
    rw [m]
    have := h.total
    field_simp
    <;> ring
  have b : g q t ≤ u q 1 / 4 := by
    rw [g, div_le_iff₀ j.total]
    nlinarith [sq_nonneg (u q t - u q 1 / 2)]
  rw [e ht] at a
  linarith

theorem recover (h : Rope p) (j : Rope q) (e : EqOn (g p) (g q) I) : EqOn p q I := by
  have r := (h.le j e).antisymm (j.le h e.symm)
  obtain ⟨t,ht,m⟩ := h.middle
  have choice (y : ℝ) (hy : y ∈ I) :
      u p y = u q y ∨ u p y + u q y = u p 1 := by
    have a := e hy
    unfold g at a
    rw [← r, div_left_inj' h.total.ne'] at a
    have b : (u p y - u q y)*(u p y + u q y - u p 1) = 0 := by linarith
    simpa [sub_eq_zero] using mul_eq_zero.mp b
  have mt : u q t = u p 1/2 := by rcases choice t ht with k|k <;> linarith
  have a : EqOn (u p) (u q) I := by
    intro x hx
    rcases choice x hx with k|k
    · exact k
    rcases le_total x t with lt|lt
    · linarith [h.mono.monotoneOn hx ht lt,j.mono.monotoneOn hx ht lt]
    · linarith [h.mono.monotoneOn ht hx lt,j.mono.monotoneOn ht hx lt]
  intro x hx
  have d := (h.slope hx).congr (f₁ := u q) (fun _ hz => (a hz).symm) (a hx).symm
  have ud := uniqueDiffOn_Icc zero_lt_one x hx
  simpa using (d.derivWithin ud).symm.trans ((j.slope hx).derivWithin ud)

end
end Arche.Lessons.Astra.ClaimsTwoEnds1.Compliance
