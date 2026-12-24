import Mathlib.Topology.Baire.CompleteMetrizable
import Arche.Lessons.Recognition.Rationals
import Arche.Lessons.Recognition.Irrationals

/-!
# Which of the known spaces is it?

The four steps of `x.top.characterisations.which.solution`.
-/

open Set Filter Topology TopologicalSpace PiNat

namespace Arche.Lessons.Recognition.Which

open Partition Irrationals

/-- The Cantor space. -/
abbrev C : Type := ℕ → Bool

/-- The Baire space. -/
abbrev N : Type := ℕ → ℕ

/-! ### Step 1 -/

/-- Points `(p + δ, q)` with small rational `δ` lie in every neighbourhood of `(p, q)`. -/
theorem plane_not_isolated (x : ℚ × ℚ) : ¬ IsOpen {x} := by
  intro h
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp h x rfl
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hpos : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
  have hmem : ((x.1 + 1 / ((n : ℚ) + 1), x.2) : ℚ × ℚ) ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Rat.dist_eq]
    push_cast
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    exact hn
  have := congrArg Prod.fst (hsub hmem : _ = x)
  simp only at this
  linarith

theorem plane : Nonempty (ℚ × ℚ ≃ₜ ℚ) := Rationals.rationals.1 _ plane_not_isolated

/-! ### Step 2 -/

/-- The set of the points with a given value of a coordinate separates two points. -/
theorem digits_disconnected : TotallyDisconnectedSpace (ℕ → Fin 10) := by
  refine ⟨fun S _ hS x hx y hy => ?_⟩
  by_contra hxy
  obtain ⟨n, hn⟩ := Function.ne_iff.mp hxy
  have hV : IsClopen ((fun z : ℕ → Fin 10 => z n) ⁻¹' {x n}) :=
    (isClopen_discrete _).preimage (continuous_apply n)
  exact hn (hS.subset_isClopen hV ⟨x, hx, rfl⟩ hy : y n = x n).symm

theorem digits : Nonempty ((ℕ → Fin 10) ≃ₜ C) :=
  have := digits_disconnected
  Cantor.cantor.1 _ Cantor.sequences_not_isolated

/-! ### Step 3 -/

/-- The products `[s] × [t]` form a base. -/
theorem boxes {O : Set (C × N)} (hO : IsOpen O) {x : C × N} (hx : x ∈ O) :
    ∃ m n, cylinder x.1 m ×ˢ cylinder x.2 n ⊆ O := by
  obtain ⟨U, V, hU, hV, h1, h2, h⟩ := isOpen_prod_iff.mp hO x.1 x.2 hx
  obtain ⟨-, ⟨y, m, rfl⟩, h3, h4⟩ :=
    (isTopologicalBasis_cylinders fun _ : ℕ => Bool).exists_subset_of_mem_open h1 hU
  obtain ⟨-, ⟨z, n, rfl⟩, h5, h6⟩ :=
    (isTopologicalBasis_cylinders fun _ : ℕ => ℕ).exists_subset_of_mem_open h2 hV
  exact ⟨m, n, fun p hp => h ⟨h4 (mem_cylinder_iff_eq.mp h3 ▸ hp.1),
    h6 (mem_cylinder_iff_eq.mp h5 ▸ hp.2)⟩⟩

theorem product_zeroDim : ZeroDim (C × N) := zeroDim_iff.mpr fun _ hO x hx =>
  let ⟨m, n, h⟩ := boxes hO hx
  ⟨_, (isClopen_cylinder x.1 m).prod (isClopen_cylinder x.2 n),
    ⟨self_mem_cylinder _ _, self_mem_cylinder _ _⟩, h⟩

theorem product_nowhere : NowhereLocallyCompact (C × N) := by
  rintro K hK ⟨U, hU, ⟨x, hx⟩, hUK⟩
  obtain ⟨m, n, h⟩ := boxes hU hx
  -- the projection to the coordinate after `t` is finite and contains all numbers
  have hf := (hK.image ((continuous_apply n).comp continuous_snd)).finite_of_discrete
  refine infinite_univ (hf.subset fun i _ => ?_)
  exact ⟨(x.1, Function.update x.2 n i), hUK (h ⟨self_mem_cylinder _ _,
    update_mem_cylinder _ _ _⟩), by simp⟩

theorem product : Nonempty (C × N ≃ₜ N) :=
  have : PolishSpace C := polish_sequences
  Irrationals.irrationals.1 _ product_zeroDim product_nowhere

/-! ### Step 4 -/

theorem not_rationals : ¬ Nonempty (C × ℚ ≃ₜ ℚ) := by
  rintro ⟨e⟩
  have hi : Function.Injective fun c : C => e (c, 0) := fun a b h =>
    congrArg Prod.fst (e.injective h)
  exact Rationals.not_countable_sequences hi.countable

/-- The closed subset `{0} × ℚ` is not compact. -/
theorem not_cantor : ¬ Nonempty (C × ℚ ≃ₜ C) := by
  rintro ⟨e⟩
  have : CompactSpace (C × ℚ) := e.symm.compactSpace
  have hc : IsCompact (({fun _ => false} : Set C) ×ˢ (univ : Set ℚ)) :=
    (isClosed_singleton.prod isClosed_univ).isCompact
  have h := hc.image continuous_snd
  rw [snd_image_prod (singleton_nonempty _)] at h
  exact noncompact_univ ℚ h

/-- The complement of `C × {q}`. -/
def G (q : ℚ) : Set (C × ℚ) := {x | x.2 ≠ q}

theorem isOpen_G (q : ℚ) : IsOpen (G q) := isOpen_compl_singleton.preimage continuous_snd

theorem dense_G (q : ℚ) : Dense (G q) := by
  have : G q = univ ×ˢ {q}ᶜ := by ext x; simp [G]
  rw [this]
  exact dense_univ.prod (dense_compl_singleton q)

theorem not_baire : ¬ Nonempty (C × ℚ ≃ₜ N) := by
  rintro ⟨e⟩
  -- a metric for which the space is complete
  have : PolishSpace (C × ℚ) := e.isClosedEmbedding.polishSpace
  let := upgradeIsCompletelyMetrizable (C × ℚ)
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen isOpen_G dense_G).nonempty
  exact mem_iInter.mp hx x.2 rfl

/-- x.top.characterisations.which.solution -/
theorem which :
    Nonempty (ℚ × ℚ ≃ₜ ℚ) ∧ Nonempty ((ℕ → Fin 10) ≃ₜ C) ∧ Nonempty (C × N ≃ₜ N) ∧
    (¬ Nonempty (C × ℚ ≃ₜ C) ∧ ¬ Nonempty (C × ℚ ≃ₜ ℚ) ∧ ¬ Nonempty (C × ℚ ≃ₜ N)) :=
  ⟨plane, digits, product, not_cantor, not_rationals, not_baire⟩

end Arche.Lessons.Recognition.Which
