import Arche.Lessons.DiscreteGeometry.BorsukUlam
import Arche.Lessons.DiscreteGeometry.KneserGraph
import Mathlib.Algebra.Polynomial.Roots

namespace Arche.Lessons.DiscreteGeometry.KneserSphere
open Finset Metric KneserGraph
open scoped RealInnerProductSpace

/-- The vector `(1, t, …, t^d)`. -/
noncomputable def moment (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun i => t ^ (i : ℕ)

lemma moment_ne (d : ℕ) (t : ℝ) : moment d t ≠ 0 := by
  intro h
  have := congrArg (fun y : EuclideanSpace ℝ (Fin (d + 1)) => y 0) h
  simp [moment] at this

/-- Step 2: there are `n` points on `S^d` such that each hyperplane through `0` contains at most
`d` of them. -/
lemma exists_points (n d : ℕ) : ∃ p : Fin n → EuclideanSpace ℝ (Fin (d + 1)),
    (∀ a, ‖p a‖ = 1) ∧ ∀ x : EuclideanSpace ℝ (Fin (d + 1)), x ≠ 0 →
      #{a | ⟪x, p a⟫ = 0} ≤ d := by
  classical
  refine ⟨fun a => ‖moment d (a : ℕ)‖⁻¹ • moment d (a : ℕ), fun a => ?_, fun x hx => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (moment_ne _ _))]
  -- the polynomial of the hyperplane
  let P : Polynomial ℝ := ∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (x i)
  have hcoeff : ∀ i : Fin (d + 1), P.coeff i = x i := by
    intro i
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [sum_eq_single i]
    · simp
    · exact fun j _ h => ite_eq_right fun e => h (Fin.ext e.symm)
    · simp
  have hP : P ≠ 0 := fun h => hx (by
    ext i
    rw [← hcoeff i, h]; simp)
  have hdeg : P.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  have hroot : ∀ a : Fin n, ⟪x, ‖moment d (a : ℕ)‖⁻¹ • moment d (a : ℕ)⟫ = 0 →
      P.eval ((a : ℕ) : ℝ) = 0 := by
    intro a ha
    rw [real_inner_smul_right] at ha
    have h0 := (mul_eq_zero.1 ha).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.2 (moment_ne _ _)))
    rw [← h0]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, PiLp.inner_apply, moment]
    exact sum_congr rfl fun i _ => by simp [mul_comm]
  have hle := card_le_card_of_injOn (s := {a : Fin n | ⟪x, ‖moment d (a : ℕ)‖⁻¹ •
    moment d (a : ℕ)⟫ = 0}) (t := P.roots.toFinset) (fun a => ((a : ℕ) : ℝ))
    (fun a ha => by
      rw [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
      exact hroot a (mem_filter.1 ha).2)
    (fun a _ b _ h => Fin.ext (by simpa using h))
  exact hle.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg))

/-- Step 3: `d = n - 2k + 1` colours are not enough. -/
lemma not_colorable (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ¬ (kneser n k).Colorable (n - 2 * k + 1) := by
  classical
  rintro ⟨C⟩
  obtain ⟨d, hd⟩ : ∃ d, d = n - 2 * k + 1 := ⟨_, rfl⟩
  rw [← hd] at C
  obtain ⟨p, -, hp⟩ := exists_points n d
  -- the points `x` whose open hemisphere contains a set of colour `i`
  let U : Fin d → Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := fun i =>
    ⋃ A : {A : {A : Finset (Fin n) // #A = k} // C A = i}, ⋂ a ∈ A.1.1, {x | 0 < ⟪x.1, p a⟫}
  have hmem : ∀ i x, x ∈ U i ↔ ∃ A, C A = i ∧ ∀ a ∈ A.1, 0 < ⟪x.1, p a⟫ := by
    intro i x
    simp only [U, Set.mem_iUnion, Set.mem_iInter, Subtype.exists, exists_prop]
    rfl
  have hopen : ∀ i, IsOpen (U i) := fun i => isOpen_iUnion fun A =>
    isOpen_biInter_finset fun a _ => isOpen_lt continuous_const
      (continuous_subtypeVal.inner continuous_const)
  -- opposite hemispheres do not contain sets of the same colour
  have hopp : ∀ i x, x ∈ U i → -x ∈ U i → False := by
    intro i x h h'
    obtain ⟨A, hA, hA'⟩ := (hmem i x).1 h
    obtain ⟨B, hB, hB'⟩ := (hmem i (-x)).1 h'
    refine C.valid (adj_of_disjoint hk (A := A) (B := B) ?_) (hA.trans hB.symm)
    rw [disjoint_left]
    intro a ha hb
    have h1 := hA' a ha
    have h2 := hB' a hb
    have e : (-x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).1 = -x.1 := rfl
    rw [e, inner_neg_left] at h2
    linarith
  obtain ⟨x₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  by_cases hfull : ∃ i, U i = Set.univ
  · obtain ⟨i, hi⟩ := hfull
    exact hopp i x₀ (hi ▸ trivial) (hi ▸ trivial)
  have hne : ∀ i, (U i)ᶜ.Nonempty := fun i => by
    rw [Set.nonempty_compl]; exact fun h => hfull ⟨i, h⟩
  obtain ⟨x, hx⟩ := BorsukUlam.borsuk_ulam d (by omega)
    (fun x => WithLp.toLp 2 fun i : Fin d => infDist x (U i)ᶜ)
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_infDist_pt _))
  have hx' : ∀ i : Fin d, infDist x (U i)ᶜ = infDist (-x) (U i)ᶜ := fun i =>
    congrArg (fun y : EuclideanSpace ℝ (Fin d) => y i) hx
  have hzero : ∀ i y, y ∉ U i ↔ infDist y (U i)ᶜ = 0 := fun i y =>
    (hopen i).isClosed_compl.mem_iff_infDist_zero (hne i)
  -- all the numbers are `0`
  have hnot : ∀ i, x ∉ U i ∧ -x ∉ U i := by
    intro i
    by_cases h : infDist x (U i)ᶜ = 0
    · exact ⟨(hzero i x).2 h, (hzero i (-x)).2 (hx' i ▸ h)⟩
    · exact (hopp i x (not_not.1 fun h' => h ((hzero i x).1 h'))
        (not_not.1 fun h' => h (hx' i ▸ (hzero i (-x)).1 h'))).elim
  -- so both hemispheres contain at most `k - 1` points
  have hfew : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, (∀ i, y ∉ U i) →
      #{a | 0 < ⟪y.1, p a⟫} ≤ k - 1 := by
    intro y hy
    by_contra h
    obtain ⟨A, hA, hAk⟩ := exists_subset_card_eq (show k ≤ #{a | 0 < ⟪y.1, p a⟫} by omega)
    exact hy (C ⟨A, hAk⟩) ((hmem _ _).2 ⟨⟨A, hAk⟩, rfl, fun a ha => (mem_filter.1 (hA ha)).2⟩)
  have h1 := hfew x fun i => (hnot i).1
  have h2 := hfew (-x) fun i => (hnot i).2
  have h3 := hp x.1 fun h => by
    have := mem_sphere_zero_iff_norm.1 x.2
    rw [h, norm_zero] at this; exact zero_ne_one this
  have hall : (univ : Finset (Fin n)) ⊆ ({a | 0 < ⟪x.1, p a⟫} : Finset (Fin n)) ∪
      (({a | 0 < ⟪(-x).1, p a⟫} : Finset (Fin n)) ∪ ({a | ⟪x.1, p a⟫ = 0} : Finset (Fin n))) := by
    intro a _
    have e : (-x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).1 = -x.1 := rfl
    simp only [mem_union, mem_filter, mem_univ, true_and, e, inner_neg_left, neg_pos]
    rcases lt_trichotomy ⟪x.1, p a⟫ 0 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  have h4 := card_le_card hall
  have h5 := card_union_le ({a | 0 < ⟪x.1, p a⟫} : Finset (Fin n))
    (({a | 0 < ⟪(-x).1, p a⟫} : Finset (Fin n)) ∪ ({a | ⟪x.1, p a⟫ = 0} : Finset (Fin n)))
  have h6 := card_union_le ({a | 0 < ⟪(-x).1, p a⟫} : Finset (Fin n))
    ({a | ⟪x.1, p a⟫ = 0} : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at h4
  omega

/-- `geo.discrete.kneser.proof-on-the-sphere`. For `k ≥ 1` and `n ≥ 2k` the chromatic number of the
Kneser graph is `n - 2k + 2`. -/
theorem kneser_sphere (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (kneser n k).chromaticNumber = (n - 2 * k + 2 : ℕ) := by
  have := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable
    (G := kneser n k) (n := n - 2 * k + 1)).2 ⟨colorable n k hk hn, not_colorable n k hk hn⟩
  rw [this]; norm_cast

end Arche.Lessons.DiscreteGeometry.KneserSphere
