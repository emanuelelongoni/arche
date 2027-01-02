import Arche.Lessons.Next.N10Walls.UpperBoundSimple
import Arche.Lessons.Next.N10Walls.Simple

/-! Step 4 of geo.walls.upper-bound.proof: the walls of a polytope are moved outwards a little, such
that no `d + 1` of them have a common point. The result is a simple polytope with at least as many
vertices. -/

open Set Module Polynomial
namespace Arche.Lessons.Next.N10Walls.Outward
open Polytopes Polytopes.Shared TwoDescriptions Faces Sections DehnSommerville Shared2 Football
open SharedA SharedB Facets UpperBoundSimple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} {a : Fin n → E →ₗ[ℝ] ℝ} {b : Fin n → ℝ}

omit [FiniteDimensional ℝ E] in
/-- Leave out superfluous inequalities until none is superfluous. -/
lemma shorten (a : Fin n → E →ₗ[ℝ] ℝ) (b : Fin n → ℝ) : ∃ J : Set (Fin n),
    poly (fun i : J => a i) (fun i : J => b i) = poly a b ∧
      Irredundant (fun i : J => a i) (fun i : J => b i) := by
  let S : Set (Set (Fin n)) := {J | poly (fun i : J => a i) (fun i : J => b i) = poly a b}
  have ne : S.Nonempty := ⟨univ, Set.ext fun x => ⟨fun h i => h ⟨i, trivial⟩, fun h i => h i⟩⟩
  obtain ⟨J, hJ, min⟩ := (toFinite S).exists_minimal ne
  refine ⟨J, hJ, fun i => ssubset_iff_subset_ne.mpr ⟨fun x hx j _ => hx j, fun same => ?_⟩⟩
  have : J \ {i.1} ∈ S := by
    change _ = _
    rw [← (hJ : _ = _), same]
    ext x
    constructor
    · exact fun h j ne => h ⟨j, j.2, fun e => ne (Subtype.ext e)⟩
    · exact fun h j => h ⟨j, j.2.1⟩ fun e => j.2.2 (congrArg Subtype.val e)
  exact (min this sdiff_subset i.2).2 rfl

omit [FiniteDimensional ℝ E] in
/-- A direction `w ≠ 0` with `a i w ≤ 0` for all `i` would make the set unbounded. -/
lemma no_direction (bd : Bornology.IsBounded (poly a b)) (ne : (poly a b).Nonempty) {w : E}
    (hw : ∀ i, a i w ≤ 0) : w = 0 := by
  by_contra w0
  obtain ⟨x, hx⟩ := ne
  obtain ⟨R, hR⟩ := bd.exists_norm_le
  have pos := norm_pos_iff.mpr w0
  have R0 : 0 ≤ R := (norm_nonneg x).trans (hR x hx)
  let t := (R + ‖x‖ + 1) / ‖w‖
  have t0 : 0 ≤ t := by positivity
  have := hR (x + t • w) fun i => by
    rw [map_add, map_smul, smul_eq_mul]
    linarith [hx i, mul_nonpos_of_nonneg_of_nonpos t0 (hw i)]
  have h1 : ‖t • w‖ = R + ‖x‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg t0, div_mul_cancel₀ _ pos.ne']
  have h2 := norm_sub_le (x + t • w) x
  rw [add_sub_cancel_left, h1] at h2
  linarith

/-- So the set stays bounded if the right sides are changed: each linear function is a sum of the
`a i` with factors `≥ 0`, so it is bounded. -/
lemma bounded (bd : Bornology.IsBounded (poly a b)) (ne : (poly a b).Nonempty) (b' : Fin n → ℝ) :
    Bornology.IsBounded (poly a b') := by
  have top (c : E →ₗ[ℝ] ℝ) : ∃ M, ∀ x ∈ poly a b', c x ≤ M := by
    obtain ⟨l, pos, rfl⟩ := Walls.farkas a c fun w hw => by
      rw [no_direction bd ne hw, map_zero]
    refine ⟨∑ i, l i * b' i, fun x hx => ?_⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (pos i)
  let B := finBasis ℝ E
  choose U hU using fun j => top (B.coord j)
  choose L hL using fun j => top (-B.coord j)
  have cpt : IsCompact (B.equivFunL.symm '' Icc (fun j => -L j) U) :=
    isCompact_Icc.image B.equivFunL.symm.continuous
  refine cpt.isBounded.subset fun x hx => ⟨B.equivFunL x, ⟨fun j => ?_, fun j => ?_⟩, by simp⟩
  · exact neg_le.mp (hL j x hx)
  · exact hU j x hx

/-- There are small `t i ≥ 0` such that no `d + 1` of the hyperplanes `a i x = b i + t i` have a
common point. For `d + 1` of the `a i` there is an equation `∑ λ i • a i = 0`, and a common point
would give `∑ λ i * (b i + t i) = 0`. For `t i = s ^ (i + 1)` this holds for finitely many `s` only. -/
lemma general (a : Fin n → E →ₗ[ℝ] ℝ) (b : Fin n → ℝ) {δ : ℝ} (pos : 0 < δ) :
    ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ δ) ∧
      ∀ T : Finset (Fin n), finrank ℝ E < T.card → ¬ ∃ x, ∀ i ∈ T, a i x = b i + t i := by
  have each (T : Finset (Fin n)) : ∃ Q : ℝ[X], Q ≠ 0 ∧ (finrank ℝ E < T.card →
      ∀ s, (∃ x, ∀ i ∈ T, a i x = b i + s ^ (i + 1 : ℕ)) → Q.eval s = 0) := by
    by_cases big : finrank ℝ E < T.card
    · have dep : ¬ LinearIndependent ℝ fun i : T => a i := fun li => by
        have := li.fintype_card_le_finrank
        rw [Fintype.card_coe, Subspace.dual_finrank_eq] at this
        omega
      obtain ⟨g, sum, k, hk⟩ := Fintype.not_linearIndependent_iff.mp dep
      refine ⟨C (∑ i, g i * b i) + ∑ i : T, C (g i) * X ^ (i.1 + 1 : ℕ), fun z => hk ?_,
        fun _ s ⟨x, hx⟩ => ?_⟩
      · have := congrArg (fun q : ℝ[X] => q.coeff (k.1 + 1 : ℕ)) z
        simp only [coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
        rw [coeff_C_succ, zero_add, Finset.sum_eq_single k] at this
        · simpa using this
        · intro i _ ne
          rw [ite_eq_right (fun e => ne (Subtype.ext (Fin.ext (by omega)))), mul_zero]
        · simp
      · have := LinearMap.congr_fun sum x
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
          at this
        rw [← this, eval_add, eval_finsetSum, eval_C, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hx i i.2, eval_mul, eval_C, eval_pow, eval_X, mul_add]
    · exact ⟨1, one_ne_zero, fun k => (big k).elim⟩
  choose Q ne zero using each
  have fin : (⋃ T, {s | (Q T).IsRoot s}).Finite := finite_iUnion fun T => finite_setOfPred_isRoot (ne T)
  obtain ⟨s, ⟨s0, s1⟩, out⟩ := (Ioo_infinite (lt_min pos one_pos)).exists_notMem_finite fin
  refine ⟨fun i => s ^ (i + 1 : ℕ), fun i => ⟨by positivity, ?_⟩, fun T big hx => ?_⟩
  · refine le_trans ?_ (s1.le.trans (min_le_left _ _))
    exact pow_le_of_le_one s0.le (s1.le.trans (min_le_right _ _)) (Nat.succ_ne_zero _)
  · exact out (mem_iUnion.mpr ⟨T, zero T big s hx⟩)

/-- If `c` is largest on `P` only at `v`, and the walls are moved by at most a small `δ`, then the
points with `c w ≥ c v` are near `v`. Otherwise a sequence of such points for `δ = 1 / (k + 1)` would
have a limit in `P`. -/
lemma near (bd : Bornology.IsBounded (poly a b)) (ne : (poly a b).Nonempty) {v : E}
    {c : E →ₗ[ℝ] ℝ} (only : ∀ x ∈ poly a b, c v ≤ c x → x = v) {r : ℝ} (hr : 0 < r) :
    ∃ δ₀ > (0:ℝ), ∀ δ ≤ δ₀, ∀ w ∈ poly a (fun i => b i + δ), c v ≤ c w → dist w v < r := by
  by_contra! no
  choose δ le w hw up far using fun k : ℕ => no (1 / ((k : ℝ) + 1)) (by positivity)
  have hw' (k i) : a i (w k) ≤ b i + 1 / ((k : ℝ) + 1) := (hw k i).trans (by linarith [le k])
  have cl : IsClosed (poly a fun i => b i + 1) := by
    rw [show poly a (fun i => b i + 1) = ⋂ i, {x | a i x ≤ b i + 1} by ext; simp [poly]]
    exact isClosed_iInter fun i =>
      isClosed_le (a i).continuous_of_finiteDimensional continuous_const
  have cpt := Metric.isCompact_of_isClosed_isBounded cl (bounded bd ne _)
  obtain ⟨x, -, φ, mono, lim⟩ := cpt.tendsto_subseq (x := w) fun k i => (hw' k i).trans (by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith)
    linarith)
  have val (f : E →ₗ[ℝ] ℝ) : Filter.Tendsto (fun k => f (w (φ k))) Filter.atTop (nhds (f x)) :=
    (f.continuous_of_finiteDimensional.tendsto x).comp lim
  have small : Filter.Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp mono.tendsto_atTop
  have xP : x ∈ poly a b := fun i => by
    have := le_of_tendsto_of_tendsto' (val (a i)) (small.const_add (b i)) fun k => hw' (φ k) i
    rwa [add_zero] at this
  have xv := only x xP (ge_of_tendsto' (val c) fun k => up (φ k))
  have := ge_of_tendsto' (lim.dist tendsto_const_nhds) fun k => far (φ k)
  rw [xv, dist_self] at this
  exact this.not_gt hr

/-- The moved polytope is simple, and it has at most `n` facets. -/
lemma moved_simple (h : IsPolytope (poly a b)) (full : dim (poly a b) = finrank ℝ E)
    (pos : 1 ≤ finrank ℝ E)
    (gen : ∀ T : Finset (Fin n), finrank ℝ E < T.card → ¬ ∃ x, ∀ i ∈ T, a i x = b i) :
    IsSimple (poly a b) ∧ {G | IsFacet (poly a b) G}.ncard ≤ n := by
  classical
  obtain ⟨J, eq, irr⟩ := shorten a b
  let a' : J → E →ₗ[ℝ] ℝ := fun i => a i
  let b' : J → ℝ := fun i => b i
  have eq : poly a' b' = poly a b := eq
  rw [← eq] at h full ⊢
  have fac := (facets _ rfl pos a' b' h full irr).1
  have single (i) : {x | x ∈ poly a' b' ∧ a' i x = b' i} = wall a' b' {i} := by
    ext x
    simp [wall]
  simp only [single] at fac
  have all (i) : IsFacet (poly a' b') (wall a' b' {i}) := by
    have : wall a' b' {i} ∈ {F | IsFacet (poly a' b') F} := fac.1 ▸ ⟨i, rfl⟩
    exact this
  constructor
  · refine Simple.isSimple_of_facets h full (full ▸ pos) fun v hv =>
      le_antisymm ?_ (facets_ge h full (full ▸ pos) hv)
    rw [facets_over h full all hv.1, ncard_image_of_injective _ fac.2, full]
    by_contra! big
    let T : Finset (Fin n) := (toFinite (Subtype.val '' tight a' b' v)).toFinset
    refine gen T ?_ ⟨v, fun i hi => ?_⟩
    · rwa [← ncard_eq_toFinset_card, ncard_image_of_injective _ Subtype.val_injective]
    · obtain ⟨j, hj, rfl⟩ := (Finite.mem_toFinset _).mp hi
      exact hj
  · rw [fac.1, ← image_univ, ncard_image_of_injective _ fac.2, ncard_univ, Nat.card_coe_set_eq]
    exact (ncard_le_card J).trans_eq (by simp)

/-- Step 4. Part (b). -/
theorem walls_bound (h : IsPolytope (poly a b)) (full : dim (poly a b) = finrank ℝ E)
    (pos : 1 ≤ finrank ℝ E) :
    ((poly a b).extremePoints ℝ).ncard ≤ bound n (finrank ℝ E) := by
  have fin := finite_vert h
  have bd := ((twoDescriptions _).1.mp h).1
  have ne : (poly a b).Nonempty := by
    obtain ⟨z, hz⟩ := inner_point h full pos
    exact ⟨z, interior_subset hz⟩
  -- the number `r`
  obtain ⟨r, r0, sep⟩ : ∃ r > (0:ℝ), ∀ v ∈ (poly a b).extremePoints ℝ,
      ∀ w ∈ (poly a b).extremePoints ℝ, v ≠ w → 2 * r ≤ dist v w := by
    have : ∀ᶠ r in nhdsWithin (0:ℝ) (Ioi 0), ∀ v ∈ (poly a b).extremePoints ℝ,
        ∀ w ∈ (poly a b).extremePoints ℝ, v ≠ w → 2 * r ≤ dist v w := by
      refine (Filter.eventually_all_finite fin).mpr fun v _ =>
        (Filter.eventually_all_finite fin).mpr fun w _ => ?_
      by_cases e : v = w
      · exact Filter.Eventually.of_forall fun _ n => (n e).elim
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.mpr e))] with r hr _
        linarith [hr.2]
    obtain ⟨r, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨r, h2, h1⟩
  -- the functions `c_v`
  have ex (v) : ∃ c : E →ₗ[ℝ] ℝ, v ∈ (poly a b).extremePoints ℝ →
      ∀ x ∈ poly a b, c v ≤ c x → x = v := by
    by_cases hv : v ∈ (poly a b).extremePoints ℝ
    · obtain ⟨-, c, hc⟩ := singleton_face h hv
      refine ⟨c, fun _ x hx le => ?_⟩
      have m : v ∈ ({v} : Set E) := rfl
      rw [hc] at m
      have : x ∈ ({v} : Set E) := by
        rw [hc]
        exact ⟨hx, fun y hy => (m.2 y hy).trans le⟩
      exact this
    · exact ⟨0, fun k => (hv k).elim⟩
  choose c hc using ex
  -- the number `δ`
  obtain ⟨δ, close, δ0⟩ : ∃ δ : ℝ, (∀ v ∈ (poly a b).extremePoints ℝ,
      ∀ w ∈ poly a (fun i => b i + δ), c v v ≤ c v w → dist w v < r) ∧ 0 < δ := by
    have : ∀ᶠ δ in nhdsWithin (0:ℝ) (Ioi 0), ∀ v ∈ (poly a b).extremePoints ℝ,
        ∀ w ∈ poly a (fun i => b i + δ), c v v ≤ c v w → dist w v < r := by
      refine (Filter.eventually_all_finite fin).mpr fun v hv => ?_
      obtain ⟨δ₀, pos, k⟩ := near bd ne (hc v hv) r0
      filter_upwards [Ioo_mem_nhdsGT pos] with δ hδ using k δ hδ.2.le
    exact (this.and self_mem_nhdsWithin).exists
  obtain ⟨t, ht, gen⟩ := general a b δ0
  let Q := poly a fun i => b i + t i
  have PQ : poly a b ⊆ Q := fun x hx i => (hx i).trans (le_add_of_nonneg_right (ht i).1)
  have Qδ : Q ⊆ poly a fun i => b i + δ := fun x hx i =>
    (hx i).trans (by linarith [(ht i).2])
  have hQ : IsPolytope Q := (twoDescriptions Q).1.mpr ⟨bounded bd ne _, isPolyhedron_poly _ _⟩
  have fullQ : dim Q = finrank ℝ E := le_antisymm (Submodule.finrank_le _) (full ▸ dim_mono PQ)
  obtain ⟨sQ, few⟩ := moved_simple hQ fullQ pos gen
  have neQ : Q.Nonempty := ne.mono PQ
  -- for each vertex `v` a vertex of `Q` at which `c_v` is largest
  choose f hf top using fun v => highest hQ neQ (c v)
  have dist_f (v) (hv : v ∈ (poly a b).extremePoints ℝ) : dist (f v) v < r :=
    close v hv _ (Qδ (hf v).1) (top v v (PQ hv.1))
  have inj : InjOn f ((poly a b).extremePoints ℝ) := by
    intro v hv w hw e
    by_contra n
    have h1 := dist_f v hv
    have h2 := dist_f w hw
    rw [← e] at h2
    have := dist_triangle_left v w (f v)
    linarith [sep v hv w hw n]
  refine (ncard_le_ncard_of_injOn f (fun v _ => hf v) inj (finite_vert hQ)).trans ?_
  have := simple_bound hQ sQ neQ rfl
  rw [fullQ] at this
  exact this.trans (bound_mono few _)

end Arche.Lessons.Next.N10Walls.Outward
