import Arche.Lessons.ComplexDynamics.MontelTwo
import Arche.Lessons.ComplexDynamics.Perfect
import Arche.Lessons.Conformal.Injective

/-! Every point of the Julia set of a polynomial is a limit of periodic points. -/

open Set Metric Filter Topology Polynomial Function
open Arche.Lessons.ComplexDynamics.FatouJulia
namespace Arche.Lessons.ComplexDynamics.Periodic

variable {P : ℂ[X]} {U : Set ℂ}

/-! ### Step 1 -/

lemma regular_value (hd : 2 ≤ P.natDegree) (o : IsOpen U) (h : (U ∩ julia P).Nonempty) :
    ∃ z ∈ U ∩ julia P, ∀ q, P.derivative.eval q = 0 → P.eval q ≠ z := by
  have ne : P.derivative ≠ 0 := fun h0 => by
    have := derivative_eq_zero.mp h0
    omega
  obtain ⟨a, ha, hj⟩ := h
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.mp o a ha
  have inf := (Perfect.perfect P hd).1 a hj ε hε
  obtain ⟨z, hz, hn⟩ := (inf.sdiff ((P.derivative.roots.toFinset.finite_toSet).image
    (fun q => P.eval q))).nonempty
  exact ⟨z, ⟨hs hz.1, hz.2⟩, fun q hq e => hn ⟨q, by simpa [ne] using hq, e⟩⟩

lemma two_roots (hd : 2 ≤ P.natDegree) {z : ℂ}
    (h : ∀ q, P.derivative.eval q = 0 → P.eval q ≠ z) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ P.eval w₁ = z ∧ P.eval w₂ = z := by
  have dg : (P - C z).natDegree = P.natDegree := natDegree_sub_C
  have ne : P - C z ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at dg; omega
  have root (w : ℂ) (hw : w ∈ (P - C z).roots) : P.eval w = z := by
    have := (mem_roots'.mp hw).2
    simpa [sub_eq_zero] using this
  have nd : (P - C z).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro w
    rw [count_roots]
    by_contra! m
    have := (one_lt_rootMultiplicity_iff_isRoot ne).mp m
    refine h w ?_ (by simpa [sub_eq_zero] using this.1)
    simpa using this.2
  have card : 1 < (P - C z).roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup nd,
      ← (IsAlgClosed.splits (P - C z)).natDegree_eq_card_roots, dg]
    omega
  obtain ⟨w₁, h₁, w₂, h₂, n⟩ := Finset.one_lt_card.mp card
  exact ⟨w₁, w₂, n, root _ (by simpa using h₁), root _ (by simpa using h₂)⟩

lemma injective_disc {w : ℂ} (h : P.derivative.eval w ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ s > 0, s ≤ ε ∧ InjOn (fun z => P.eval z) (ball w s) := by
  have st := (P.hasStrictDerivAt w).hasStrictFDerivAt_equiv h
  let e := st.toOpenPartialHomeomorph (fun z => P.eval z)
  obtain ⟨s, hs, sub⟩ := Metric.isOpen_iff.mp e.open_source w
    st.mem_toOpenPartialHomeomorph_source
  exact ⟨min s ε, lt_min hs hε, min_le_right _ _,
    e.injOn.mono ((ball_subset_ball (min_le_left _ _)).trans sub)⟩

lemma branches (hd : 2 ≤ P.natDegree) (o : IsOpen U) (h : (U ∩ julia P).Nonempty) :
    ∃ z₁ ∈ U ∩ julia P, ∃ t > 0, ball z₁ t ⊆ U ∧ ∃ φ₁ φ₂ : ℂ → ℂ,
      DifferentiableOn ℂ φ₁ (ball z₁ t) ∧ DifferentiableOn ℂ φ₂ (ball z₁ t) ∧
      ∀ z ∈ ball z₁ t, P.eval (φ₁ z) = z ∧ P.eval (φ₂ z) = z ∧ φ₁ z ≠ φ₂ z := by
  obtain ⟨z₁, hz, reg⟩ := regular_value hd o h
  obtain ⟨w₁, w₂, ne, e₁, e₂⟩ := two_roots hd reg
  have half : 0 < dist w₁ w₂ / 2 := half_pos (dist_pos.mpr ne)
  obtain ⟨s₁, p₁, l₁, i₁⟩ := injective_disc (fun q => reg w₁ q e₁) half
  obtain ⟨s₂, p₂, l₂, i₂⟩ := injective_disc (fun q => reg w₂ q e₂) half
  have dis : Disjoint (ball w₁ s₁) (ball w₂ s₂) := ball_disjoint_ball (by linarith)
  have dP (s : Set ℂ) : DifferentiableOn ℂ (fun z => P.eval z) s := P.differentiable.differentiableOn
  obtain ⟨-, o₁, d₁⟩ := Conformal.Injective.injective isOpen_ball (dP _) i₁
  obtain ⟨-, o₂, d₂⟩ := Conformal.Injective.injective isOpen_ball (dP _) i₂
  obtain ⟨t, ht, hs⟩ := Metric.isOpen_iff.mp (o.inter (o₁.inter o₂)) z₁
    ⟨hz.1, ⟨w₁, mem_ball_self p₁, e₁⟩, ⟨w₂, mem_ball_self p₂, e₂⟩⟩
  refine ⟨z₁, hz, t, ht, fun z h => (hs h).1, _, _, d₁.mono fun z h => (hs h).2.1,
    d₂.mono fun z h => (hs h).2.2, fun z h => ⟨invFunOn_eq (hs h).2.1, invFunOn_eq (hs h).2.2,
      fun e => ?_⟩⟩
  exact disjoint_left.mp dis (invFunOn_mem (hs h).2.1) (e ▸ invFunOn_mem (hs h).2.2)

/-! ### Steps 2 and 3 -/

lemma exists_periodic (hd : 2 ≤ P.natDegree) (o : IsOpen U) (h : (U ∩ julia P).Nonempty) :
    ∃ z ∈ U, ∃ n ≥ 1, iter P n z = z := by
  by_contra! no
  obtain ⟨z₁, hz, t, ht, sub, φ₁, φ₂, d₁, d₂, hφ⟩ := branches hd o h
  have ne (z : ℂ) (h : z ∈ ball z₁ t) : φ₂ z - φ₁ z ≠ 0 := sub_ne_zero.mpr (hφ z h).2.2.symm
  let G := fun n z => (iter P (n+1) z - φ₁ z)/(φ₂ z - φ₁ z)
  -- Step 2: the quotients avoid `0` and `1`.
  have g0 (n : ℕ) (z : ℂ) (h : z ∈ ball z₁ t) : G n z ≠ 0 := by
    refine div_ne_zero (fun e => no z (sub h) (n+2) (by omega) ?_) (ne z h)
    rw [iter_succ, sub_eq_zero.mp e, (hφ z h).1]
  have g1 (n : ℕ) (z : ℂ) (h : z ∈ ball z₁ t) : G n z ≠ 1 := by
    intro e
    refine no z (sub h) (n+2) (by omega) ?_
    rw [iter_succ, sub_left_inj.mp ((div_eq_one_iff_eq (ne z h)).mp e), (hφ z h).2.1]
  have dG (n : ℕ) : DifferentiableOn ℂ (G n) (ball z₁ t) :=
    ((iter_diff (n+1)).differentiableOn.sub d₁).div (d₂.sub d₁) ne
  -- Step 3: normality passes to the iterates.
  obtain ⟨r, hr, hs, N⟩ := (MontelTwo.montel_two isOpen_ball zero_ne_one dG g0 g1 z₁
    (mem_ball_self ht)).1
  refine not_normal hd hz.2 ⟨r, hr, subset_univ _, fun φ hφ' => ?_⟩
  have cpt := isCompact_closedBall z₁ r
  have cB : ContinuousOn (fun z => φ₂ z - φ₁ z) (closedBall z₁ r) :=
    (d₂.sub d₁).continuousOn.mono hs
  obtain ⟨K₁, b₁⟩ := cpt.exists_bound_of_continuousOn (d₁.continuousOn.mono hs)
  obtain ⟨K₂, b₂⟩ := cpt.exists_bound_of_continuousOn cB
  obtain ⟨x, hx, mn⟩ := cpt.exists_isMinOn ⟨z₁, mem_closedBall_self hr.le⟩ cB.norm
  obtain ⟨ψ, hψ, H⟩ := N φ hφ'
  have T := MontelTwo.affine (G := fun k => G (φ (ψ k))) (K := max K₁ K₂)
    (fun z hz => (b₁ z hz).trans (le_max_left _ _)) (fun z hz => (b₂ z hz).trans (le_max_right _ _))
    (norm_pos_iff.mpr (ne x (hs hx))) (fun z hz => mn hz)
  have back (n : ℕ) (z : ℂ) (h : z ∈ closedBall z₁ r) :
      φ₁ z + (φ₂ z - φ₁ z)*G n z = iter P (n+1) z := by
    rw [mul_div_cancel₀ _ (ne z (hs h))]
    ring
  refine ⟨ψ, hψ, H.imp ?_ fun hi M => ((T.2 hi) M).mono fun k hk z hz => ?_⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, (T.1 g hg).congr (.of_forall fun k z hz => back _ z hz)⟩
  · change M ≤ ‖iter P (φ (ψ k)+1) z‖
    rw [← back _ z hz]
    exact hk z hz

/-- ana.complex-dynamics.periodic.proof. Every point of the Julia set of a polynomial of degree
at least `2` is a limit of points `z` with `Pⁿ(z) = z` for some `n ≥ 1`. -/
theorem periodic (P : ℂ[X]) (hd : 2 ≤ P.natDegree) :
    ∀ a ∈ julia P, a ∈ closure {z | ∃ n ≥ 1, iter P n z = z} := by
  intro a ha
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z, hz, h⟩ := exists_periodic hd isOpen_ball ⟨a, mem_ball_self hε, ha⟩
  exact ⟨z, h, by rwa [dist_comm]⟩

end Arche.Lessons.ComplexDynamics.Periodic
