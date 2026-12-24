import Arche.Lessons.Approximate.GoemansWilliamson
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.ZMod.Basic

/-!
The cycle with five edges: its largest cut, five unit vectors that do better, and the random cut
that belongs to these vectors.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace Classical
namespace Arche.Lessons.Approximate.Pentagon
open RandomPlane GoemansWilliamson

/-- The cycle with the vertices `0, 1, 2, 3, 4`. -/
abbrev G : SimpleGraph (Fin 5) := SimpleGraph.cycleGraph 5

/-- Each edge has the weight `1`. -/
def one : Sym2 (Fin 5) → ℝ := fun _ => 1

/-- The five edges lie between `k` and `k + 1` modulo `5`. -/
lemma sum_edges {E : Finset (Sym2 (Fin 5))} {f : Sym2 (Fin 5) → ℝ}
    (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet) : ∑ e ∈ E, f e = ∑ k : Fin 5, f s(k, k + 1) := by
  have adj : ∀ x y : Fin 5, G.Adj x y ↔ ∃ k : Fin 5, s(k, k + 1) = s(x, y) := by decide
  have inj : ∀ k j : Fin 5, s(k, k + 1) = s(j, j + 1) → k = j := by decide
  have e : E = Finset.univ.image fun k : Fin 5 => s(k, k + 1) := by
    ext p
    induction p using Sym2.inductionOn with
    | _ x y => rw [hE, SimpleGraph.mem_edgeSet, adj]; simp
  rw [e, Finset.sum_image fun k _ j _ h => inj k j h]

/-- The number of the vertices `k` where the side changes between `k` and `k + 1`. -/
def changes (A : Set (Fin 5)) : ℕ := ∑ k : Fin 5, if (k ∈ A ↔ k + 1 ∈ A) then 0 else 1

lemma cut_eq (A : Set (Fin 5)) : cutWeight G one A = changes A := by
  rw [cutWeight, changes]
  refine (sum_edges fun _ => by simp only [SimpleGraph.mem_edgeFinset]).trans ?_
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : (k ∈ A ↔ k + 1 ∈ A) <;> simp [one, h]

/-- Going once around the cycle one changes the side an even number of times. -/
lemma even_changes (A : Set (Fin 5)) : Even (changes A) := by
  rw [← ZMod.natCast_eq_zero_iff_even, changes]
  let s : Fin 5 → ZMod 2 := fun k => if k ∈ A then 1 else 0
  have h (k : Fin 5) : (((if (k ∈ A ↔ k + 1 ∈ A) then 0 else 1 : ℕ)) : ZMod 2) = s k + s (k + 1) := by
    simp only [s]
    by_cases h1 : k ∈ A <;> by_cases h2 : k + 1 ∈ A <;> simp [h1, h2]
    decide
  rw [Nat.cast_sum, Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib,
    show ∑ k, s (k + 1) = ∑ k, s k from Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) s, ← two_mul]
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

/-- So a cut separates at most four edges. -/
lemma cut_le (A : Set (Fin 5)) : cutWeight G one A ≤ 4 := by
  have h5 : changes A ≤ 5 := by
    calc changes A ≤ ∑ _k : Fin 5, 1 := Finset.sum_le_sum fun k _ => by split_ifs <;> simp
      _ = 5 := by simp
  have h4 : changes A ≤ 4 := by
    obtain ⟨m, hm⟩ := even_changes A; omega
  rw [cut_eq]; exact_mod_cast h4

/-- The sets `{0, 2}` and `{1, 3, 4}` separate four edges. -/
lemma cut_four : cutWeight G one {0, 2} = 4 := by
  rw [cut_eq, changes, Fin.sum_univ_five]
  norm_num [Fin.ext_iff]

lemma mc : IsMc G one 4 := ⟨⟨_, cut_four⟩, by rintro _ ⟨A, rfl⟩; exact cut_le A⟩

/-- The unit vectors with the angles `4πk/5` in a coordinate plane of `ℝ⁵`. -/
def v (k : Fin 5) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![cos (4 * π * (k : ℕ) / 5), sin (4 * π * (k : ℕ) / 5), 0, 0, 0]

lemma inner_v (k j : Fin 5) : ⟪v k, v j⟫ = cos (4 * π * (k : ℕ) / 5 - 4 * π * (j : ℕ) / 5) := by
  rw [cos_sub]
  simp [v, PiLp.inner_apply, Fin.sum_univ_five]; ring

lemma norm_v (k : Fin 5) : ‖v k‖ = 1 := by
  have h := inner_v k k
  rw [sub_self, cos_zero, real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- Since `v₅ = v₀`, any two neighbours have the angle `4π/5`. -/
lemma inner_next (k : Fin 5) : ⟪v k, v (k + 1)⟫ = cos (4 * π / 5) := by
  rw [inner_v]
  by_cases h : k = 4
  · subst h
    have : 4 * π * ((4 : Fin 5) : ℕ) / 5 - 4 * π * (((4 : Fin 5) + 1 : Fin 5) : ℕ) / 5 =
        -(4 * π / 5) + (2 : ℕ) * (2 * π) := by
      rw [show (((4 : Fin 5) + 1 : Fin 5) : ℕ) = 0 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
      push_cast; ring
    rw [this, cos_add_nat_mul_two_pi, cos_neg]
  · have e : ((k + 1 : Fin 5) : ℕ) = k + 1 := by
      revert h; revert k; decide
    rw [e, ← cos_neg]; congr 1; push_cast; ring

lemma angle_next (k : Fin 5) : InnerProductGeometry.angle (v k) (v (k + 1)) = 4 * π / 5 := by
  have := pi_pos
  rw [InnerProductGeometry.angle, norm_v, norm_v, inner_next, mul_one, div_one,
    arccos_cos (by positivity) (by linarith)]

lemma value : W G one v = 5 * ((1 - cos (4 * π / 5)) / 2) := by
  rw [W]
  refine (sum_edges fun _ => by simp only [SimpleGraph.mem_edgeFinset]).trans ?_
  simp [one, term, inner_next]

lemma value' : W G one v = (25 + 5 * √5) / 8 := by
  rw [value, show 4 * π / 5 = π - π / 5 by ring, cos_pi_sub, cos_pi_div_five]; ring

/-- comb.approx.eg-pentagon. The cuts; the vectors; coming back. -/
theorem pentagon :
    (IsMc G one 4 ∧ cutWeight G one {0, 2} = 4 ∧ ({0, 2} : Set (Fin 5))ᶜ = {1, 3, 4}) ∧
    ((∀ k, ‖v k‖ = 1) ∧ (∀ k, InnerProductGeometry.angle (v k) (v (k + 1)) = 4 * π / 5) ∧
      W G one v = 5 * ((1 - cos (4 * π / 5)) / 2) ∧ W G one v = (25 + 5 * √5) / 8 ∧
      4.52 < W G one v ∧ W G one v < 4.525 ∧
      ∀ σ, IsSigma G one σ → 4.52 ≤ σ ∧ 4 / σ ≤ 0.885 ∧ ¬ 0.89 * σ ≤ 4) ∧
    ((∀ k, (law (Fin 5)).real {g | Separated (side v g) s(k, k + 1)} = 4 / 5) ∧
      ∫ g, cutWeight G one (side v g) ∂law (Fin 5) = 4 ∧
      ∀ᵐ g ∂law (Fin 5), IsMc G one (cutWeight G one (side v g))) := by
  have r1 : 2.236 < √5 := by rw [lt_sqrt (by norm_num)]; norm_num
  have r2 : √5 < 2.237 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have low : 4.52 < W G one v := by rw [value']; norm_num at r1 ⊢; linarith
  have prob (k : Fin 5) : (law (Fin 5)).real {g | Separated (side v g) s(k, k + 1)} = 4 / 5 := by
    rw [chance norm_v, angle_next]; have := pi_pos; field_simp
  have mean : ∫ g, cutWeight G one (side v g) ∂law (Fin 5) = 4 := by
    rw [mean_cut]
    refine (sum_edges fun _ => by simp only [SimpleGraph.mem_edgeFinset]).trans ?_
    simp only [prob, one]; norm_num
  refine ⟨⟨mc, cut_four, by ext k; fin_cases k <;> simp⟩, ⟨norm_v, angle_next, value, value', low, ?_, ?_⟩,
    prob, mean, ?_⟩
  · rw [value']; norm_num at r2 ⊢; linarith
  · intro σ hσ
    have key : ∀ n, n = 5 → ∃ u : Fin 5 → EuclideanSpace ℝ (Fin n),
        (∀ x, ‖u x‖ = 1) ∧ W G one u = W G one v := by
      rintro _ rfl; exact ⟨v, norm_v, rfl⟩
    have large : 4.52 ≤ σ := low.le.trans (hσ.2 (key _ (Fintype.card_fin 5)))
    have : (0 : ℝ) < σ := by linarith
    refine ⟨large, ?_, ?_⟩
    · rw [div_le_iff₀ this]; norm_num at large ⊢; linarith
    · intro h; norm_num at large h; linarith
  · -- the mean is `4`, and no value is larger
    have int := integrable_cut (G := G) (w := one) v
    have zero : ∫ g, (4 - cutWeight G one (side v g)) ∂law (Fin 5) = 0 := by
      rw [integral_sub (integrable_const _) int, mean]; simp
    rw [integral_eq_zero_iff_of_nonneg (fun g => sub_nonneg.mpr (cut_le _))
      ((integrable_const _).sub int)] at zero
    filter_upwards [zero] with g hg
    have : cutWeight G one (side v g) = 4 := by
      have : 4 - cutWeight G one (side v g) = 0 := hg
      linarith
    rw [this]; exact mc

end Arche.Lessons.Approximate.Pentagon
