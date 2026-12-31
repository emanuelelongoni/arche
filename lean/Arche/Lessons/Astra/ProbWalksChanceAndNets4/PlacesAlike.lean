import Arche.Lessons.Astra.ProbWalksChanceAndNets4.ProductWalk
import Arche.Lessons.Astra.ProbWalksChanceAndNets4.Renewal

namespace Arche.Lessons.Astra.ProbWalksChanceAndNets4.PlacesAlike

open Arche.Lessons.Next.N12Walks
open GraphWalk Transition ProductWalk Renewal
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

noncomputable section

variable {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {G : SimpleGraph V} [LF G] {a : V} {X Y : ℕ → Ω → V}

private theorem hit_transport (e : G ≃g G) {A : Set V} (preserve : ∀ x, e x ∈ A ↔ x ∈ A)
    (n : ℕ) (x : V) : w G A ∅ n (e x) = w G A ∅ n x := by
  induction n generalizing x with
  | zero => simp [w, preserve]
  | succ n ih =>
    by_cases h : x ∈ A
    · simp [w, preserve, h]
    · simp only [w, Set.mem_empty_iff_false, ite_false, preserve, h, degree_transport,
        ← nb_transport e x, Finset.sum_map, Equiv.coe_toEmbedding]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      exact ih y

theorem chance_transport (e : G ≃g G) {A : Set V} (preserve : ∀ x, e x ∈ A ↔ x ∈ A) (x : V) :
    nextChance G A (e x) = nextChance G A x := by
  simp only [nextChance, degree_transport, ← nb_transport e x,
    Finset.sum_map, Equiv.coe_toEmbedding]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  exact congrArg iSup (funext fun n => hit_transport e preserve n y)

theorem diagonal_chance (hom : Homogeneous G) (a : V) :
    ∀ x ∈ (diag : Set (V × V)),
      nextChance (productGraph G) diag x = nextChance (productGraph G) diag (a, a) := by
  rintro ⟨x, y⟩ same
  change x = y at same
  subst y
  obtain ⟨e, he⟩ := hom a x
  have preserve (z : V × V) : productIso e z ∈ (diag : Set (V × V)) ↔ z ∈ diag := by
    change e z.1 = e z.2 ↔ z.1 = z.2
    exact e.injective.eq_iff
  have eq : productIso e (a, a) = (x, x) := Prod.ext he he
  rw [← eq, chance_transport (productIso e) preserve]

private theorem visit_mean [Countable V] (walk : IsWalk G a μ X) (A : Set V) :
    (∫⁻ ω, ({n | X n ω ∈ A}.encard : ℝ≥0∞) ∂μ) = ∑' n, μ {ω | X n ω ∈ A} := by
  have count (ω : Ω) : ({n | X n ω ∈ A}.encard : ℝ≥0∞) =
      ∑' n, ({t | X t ω ∈ A} : Set ℕ).indicator 1 n := by
    rw [← ENNReal.tsum_set_one, tsum_subtype _ (fun _ : ℕ => (1 : ℝ≥0∞))]
    rfl
  calc
    _ = ∫⁻ ω, ∑' n, ({ω | X n ω ∈ A} : Set Ω).indicator 1 ω ∂μ := by
      apply lintegral_congr
      intro ω
      rw [count]
      exact tsum_congr fun n => rfl
    _ = _ := Visits.mean_sum (fun n => walk.meas_in n A)

private theorem infinite_of_certain [Countable V] (walk : IsWalk G a μ X)
    (positive : ∀ x, 0 < deg G x) {A : Set V} (ha : a ∈ A)
    (certain : ∀ x ∈ A, nextChance G A x = 1) :
    ∀ᵐ ω ∂μ, {n | hit X A ω n}.Infinite := by
  have := walk.prob
  have probOne (k : ℕ) : μ (Many X A k) = 1 := by
    rw [many_pow walk positive ha certain]
    simp
  have all : ∀ k, ∀ᵐ ω ∂μ, ω ∈ Many X A k := fun k =>
    (mem_ae_iff_prob_eq_one (many_measurable walk A k)).2 (probOne k)
  filter_upwards [ae_all_iff.2 all] with ω hs
  intro finite
  have impossible := hs (finite.toFinset.card + 1)
  change ((finite.toFinset.card + 1 : ℕ) : ℕ∞) ≤ {n | hit X A ω n}.encard at impossible
  rw [finite.encard_eq_coe_toFinset_card] at impossible
  have bad : finite.toFinset.card + 1 ≤ finite.toFinset.card := by exact_mod_cast impossible
  omega

private theorem single_returns [Countable V] (walk : IsWalk G a μ X)
    (positive : ∀ x, 0 < deg G x) (home : ∀ᵐ ω ∂μ, ω ∈ returns X a) :
    ∀ᵐ ω ∂μ, {n | X n ω = a}.Infinite := by
  have := walk.prob
  have event : returns X a = Next X {a} 0 := by
    ext ω
    rw [next_iff]
    simp [returns, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  have mass : μ (returns X a) = 1 := by
    apply (mem_ae_iff_prob_eq_one ?_).mp home
    rw [event]
    exact walk.meas_reach _ _ _
  have appeal : nextChance G {a} a = 1 := by
    rw [nextChance, ← walk.returns_eq positive, measureReal_def, mass, ENNReal.toReal_one]
  have const : ∀ x ∈ ({a} : Set V), nextChance G {a} x = 1 := by
    intro x h
    obtain rfl : x = a := h
    exact appeal
  filter_upwards [infinite_of_certain walk positive (mem_singleton a) const] with ω h
  exact h.mono (show {n | hit X {a} ω n} ⊆ {n | X n ω = a} from fun _ hn => hn.2)

private theorem amgm {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    x * y ≤ (x * x + y * y) * (2 : ℝ≥0∞)⁻¹ := by
  have hxx := ENNReal.mul_ne_top hx hx
  have hyy := ENNReal.mul_ne_top hy hy
  have hsum := ENNReal.add_ne_top.mpr ⟨hxx, hyy⟩
  have nonTop : (x * x + y * y) * (2 : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top hsum (by simp)
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hx hy) nonTop).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add hxx hyy,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num
  nlinarith only [sq_nonneg (x.toReal - y.toReal)]

theorem odd_bound (positive : ∀ x, 0 < deg G x) (regular : ∀ x y, deg G x = deg G y)
    (a : V) (n : ℕ) :
    p G (2 * n + 1) a a ≤
      (p G (2 * n) a a + p G (2 * n + 2) a a) * (2 : ℝ≥0∞)⁻¹ := by
  have odd := composition (G := G) n (n + 1) a a
  have even := composition (G := G) n n a a
  have nextEven := composition (G := G) (n + 1) (n + 1) a a
  rw [show n + (n + 1) = 2 * n + 1 by omega] at odd
  rw [← two_mul] at even
  rw [show (n + 1) + (n + 1) = 2 * n + 2 by omega] at nextEven
  rw [odd, even, nextEven]
  simp_rw [symmetry regular _ _ a]
  rw [← tsum_add, ← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro z
  exact amgm (ne_top_of_le_ne_top ENNReal.one_ne_top (p_le_one positive n a z))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (p_le_one positive (n + 1) a z))

private theorem even_diverges (positive : ∀ x, 0 < deg G x)
    (regular : ∀ x y, deg G x = deg G y) (a : V)
    (all : ∑' n, p G n a a = ∞) : ∑' n, p G (2 * n) a a = ∞ := by
  let E := ∑' n, p G (2 * n) a a
  let O := ∑' n, p G (2 * n + 1) a a
  have tail : ∑' n, p G (2 * n + 2) a a ≤ E := by
    have := tsum_comp_le_tsum_of_injective Nat.succ_injective (fun n => p G (2 * n) a a)
    simpa [Nat.mul_add] using this
  have bound : O ≤ (E + E) * (2 : ℝ≥0∞)⁻¹ := by
    calc
      O ≤ ∑' n, (p G (2 * n) a a + p G (2 * n + 2) a a) * (2 : ℝ≥0∞)⁻¹ :=
        tsum_le_tsum (odd_bound positive regular a)
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_right, tsum_add]
        gcongr
  by_contra ht
  have evenFinite : E ≠ ∞ := ht
  have upperFinite : (E + E) * (2 : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨evenFinite, evenFinite⟩) (by simp)
  have oddFinite := ne_top_of_le_ne_top upperFinite bound
  have split : E + O = ∑' n, p G n a a := by
    exact tsum_even_add_odd (f := fun n => p G n a a) CompleteLattice.summable CompleteLattice.summable
  exact (ENNReal.add_ne_top.mpr ⟨evenFinite, oddFinite⟩) (split.trans all)

local instance : MeasurableSpace V := ⊤

private theorem meeting_mean [Countable V] (hx : IsWalk G a μ X) (hy : IsWalk G a μ Y)
    (ind : IndepFun (fun ω n => X n ω) (fun ω n => Y n ω) μ)
    (positive : ∀ x, 0 < deg G x) (hom : Homogeneous G)
    (home : ∀ᵐ ω ∂μ, ω ∈ returns X a) :
    (∫⁻ ω, ({n | X n ω = Y n ω}.encard : ℝ≥0∞) ∂μ) = ∞ := by
  have := hx.prob
  have divergent : ∑' n, p G n a a = ∞ := by
    simp_rw [← at_time hx positive]
    change (∑' n, μ {ω | X n ω ∈ ({a} : Set V)}) = ∞
    rw [← visit_mean hx ({a} : Set V)]
    calc
      _ = ∫⁻ _ω, (∞ : ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [single_returns hx positive home] with ω h
        change ({n | X n ω = a}.encard : ℝ≥0∞) = ∞
        rw [Set.encard_eq_top_iff.mpr h, ENat.toENNReal_top]
      _ = ∞ := by simp
  have product := paired_walk hx hy ind
  calc
    _ = ∑' n, μ {ω | X n ω = Y n ω} := visit_mean product diag
    _ = ∑' n, p G (2 * n) a a := tsum_congr (meeting_probability hx hy ind positive hom)
    _ = ∞ := even_diverges positive (regular hom) a divergent

private theorem geometric_mean [Countable V] (walk : IsWalk G a μ X)
    (positive : ∀ x, 0 < deg G x) {A : Set V} (ha : a ∈ A) {q : ℝ}
    (constant : ∀ x ∈ A, nextChance G A x = q) :
    (∫⁻ ω, ({n | X n ω ∈ A}.encard : ℝ≥0∞) ∂μ) = ∑' k : ℕ, ENNReal.ofReal q ^ k := by
  have := walk.prob
  have positive_count (ω : Ω) : ({n | hit X A ω n}.encard : ℝ≥0∞) =
      ∑' m : ℕ, (Many X A (m + 1)).indicator 1 ω :=
    OneVisit.as_sum _
  have positive_mean : (∫⁻ ω, ({n | hit X A ω n}.encard : ℝ≥0∞) ∂μ) =
      ∑' m : ℕ, ENNReal.ofReal q ^ (m + 1) := by
    simp_rw [positive_count]
    rw [Visits.mean_sum (fun m => many_measurable walk A (m + 1))]
    exact tsum_congr fun m => many_pow walk positive ha constant (m + 1)
  calc
    _ = ∫⁻ ω, (1 : ℝ≥0∞) + ({n | hit X A ω n}.encard : ℝ≥0∞) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [walk.start] with ω hω
      have e : {n | X n ω ∈ A} = insert 0 {n | hit X A ω n} := by
        ext n
        cases n <;> simp [hit, hω, ha]
      rw [e, Set.encard_insert_of_notMem (by simp [hit]), ENat.toENNReal_add, ENat.toENNReal_one, add_comm]
    _ = 1 + ∑' m : ℕ, ENNReal.ofReal q ^ (m + 1) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, positive_mean]
    _ = _ := by
      have tails : Summable (fun k : ℕ => ENNReal.ofReal q ^ (k + 1)) := CompleteLattice.summable
      have total := tails.hasSum.zero_add (f := fun k : ℕ => ENNReal.ofReal q ^ k)
      simpa only [pow_zero] using total.tsum_eq.symm

theorem solution [Infinite V] (conn : G.Connected) (hom : Homogeneous G)
    (hx : IsWalk G a μ X) (hy : IsWalk G a μ Y)
    (ind : IndepFun (fun ω n => X n ω) (fun ω n => Y n ω) μ) :
    (∀ n, μ {ω | X n ω = Y n ω} = p G (2 * n) a a) ∧
    ((∀ᵐ ω ∂μ, ω ∈ returns X a) →
      (∫⁻ ω, ({n | X n ω = Y n ω}.encard : ℝ≥0∞) ∂μ) = ∞ ∧
      nextChance (productGraph G) diag (a, a) = 1 ∧
      ∀ᵐ ω ∂μ, {n | X n ω = Y n ω}.Infinite) ∧
    (let q := nextChance (productGraph G) diag (a, a);
      (∀ v, nextChance (productGraph G) diag (v, v) = q) ∧
      (∀ k : ℕ, μ {ω | (k : ℕ∞) ≤ {n | 0 < n ∧ X n ω = Y n ω}.encard} = ENNReal.ofReal q ^ k)) := by
  have := hx.prob
  have : Countable V := FewerStreets.countable conn a
  have positive := deg_pos conn
  have prodPositive (x : V × V) : 0 < deg (productGraph G) x := by
    rw [product_degree]
    exact Nat.mul_pos (positive _) (positive _)
  let q := nextChance (productGraph G) diag (a, a)
  have invariant : ∀ x ∈ (diag : Set (V × V)), nextChance (productGraph G) diag x = q :=
    diagonal_chance hom a
  have atDiag : (a, a) ∈ (diag : Set (V × V)) := rfl
  have walk := paired_walk hx hy ind
  refine ⟨meeting_probability hx hy ind positive hom, ?_, ?_⟩
  · intro home
    have mean := meeting_mean hx hy ind positive hom home
    have eqMean := geometric_mean walk prodPositive atDiag invariant
    change (∫⁻ ω, ({n | X n ω = Y n ω}.encard : ℝ≥0∞) ∂μ) = _ at eqMean
    have qOne : q = 1 := by
      have qLe : q ≤ 1 := nextChance_le_one _ _
      by_contra ne
      have hq : q < 1 := lt_of_le_of_ne qLe ne
      have less : ENNReal.ofReal q < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hq
      have finite := tsum_geometric_lt_top.mpr less
      exact finite.ne (eqMean.symm.trans mean)
    have certain : ∀ x ∈ (diag : Set (V × V)), nextChance (productGraph G) diag x = 1 := by
      simpa only [qOne] using invariant
    refine ⟨mean, qOne, ?_⟩
    filter_upwards [infinite_of_certain walk prodPositive atDiag certain] with ω h
    exact h.mono (show {n | hit (paired X Y) diag ω n} ⊆
      {n | X n ω = Y n ω} from fun _ hn => hn.2)
  · exact ⟨fun v => invariant (v, v) rfl, fun k => many_pow walk prodPositive atDiag invariant k⟩

end

end Arche.Lessons.Astra.ProbWalksChanceAndNets4.PlacesAlike
