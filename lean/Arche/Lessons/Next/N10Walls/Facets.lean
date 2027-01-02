import Arche.Lessons.Next.N10Walls.Back
import Arche.Lessons.Next.N10Walls.SharedA

/-! Walls, facets and edges of a polytope of the full dimension. The corollaries `ridge_two`,
`facets_ge` and `edges_ge` at the end do not mention a list of inequalities. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.Facets
open Polytopes.Shared Polytopes.TwoDescriptions Polytopes.Faces Polytopes.Sections SharedA Back

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E} {ι : Type*} [Finite ι] {a : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ}

/-- `P` contains a ball, because it does not lie in a hyperplane. -/
lemma inner_point (h : IsPolytope P) (full : dim P = finrank ℝ E) (pos : 1 ≤ finrank ℝ E) :
    ∃ z, z ∈ interior P := by
  have ne : P.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no, dim, vectorSpan_empty, finrank_bot] at full
    omega
  refine (convex_polytope h).interior_nonempty_iff_affineSpan_eq_top.mpr ?_
  exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ne).mpr
    (span_top full)

omit [FiniteDimensional ℝ E] [Finite ι] in
/-- No `a i` is `0`, because then the inequality would be superfluous. -/
lemma form_ne_zero (ne : (poly a b).Nonempty) (irr : Irredundant a b) (i : ι) : a i ≠ 0 := by
  intro z
  obtain ⟨x, hx, -⟩ := irr.point i
  obtain ⟨y, hy⟩ := ne
  have := hy i
  rw [z] at hx this
  exact hx.not_ge this

omit [FiniteDimensional ℝ E] [Finite ι] in
/-- At the centre of a ball in `P` the inequality `i` is strict. -/
lemma strict {z : E} (hz : z ∈ interior (poly a b)) {i : ι} (ne : a i ≠ 0) : a i z < b i := by
  obtain ⟨u, hu⟩ : ∃ u, 0 < a i u := by
    obtain ⟨u, hu⟩ : ∃ u, a i u ≠ 0 := by
      by_contra! all
      exact ne (LinearMap.ext all)
    rcases lt_or_gt_of_ne hu with n | p
    · exact ⟨-u, by rw [map_neg]; linarith⟩
    · exact ⟨u, p⟩
  have lim : Filter.Tendsto (fun t : ℝ => z + t • u) (nhds 0) (nhds z) := by
    have : Continuous fun t : ℝ => z + t • u := by fun_prop
    simpa using this.tendsto 0
  have ev := (lim.eventually (mem_interior_iff_mem_nhds.mp hz)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t, ht, t0⟩ := (ev.and self_mem_nhdsWithin).exists
  have := ht i
  rw [map_add, map_smul, smul_eq_mul] at this
  linarith [mul_pos (mem_Ioi.mp t0) hu]

omit [FiniteDimensional ℝ E] [Finite ι] in
/-- Step 1. On the way from `z` to a point that violates only the inequality `i` there is a point
at which this inequality is the only equality. -/
lemma lone_point (irr : Irredundant a b) {z : E} (hz : ∀ i, a i z < b i) (i : ι) :
    ∃ p ∈ poly a b, tight a b p = {i} := by
  obtain ⟨x, hx, low⟩ := irr.point i
  have den : 0 < a i x - a i z := by linarith [hz i]
  let t := (b i - a i z) / (a i x - a i z)
  have t0 : 0 < t := div_pos (sub_pos.mpr (hz i)) den
  have t1 : t < 1 := (div_lt_one den).mpr (by linarith)
  have val (j) : a j (z + t • (x - z)) = (1 - t) * a j z + t * a j x := by
    rw [map_add, map_smul, map_sub, smul_eq_mul]
    ring
  have at_i : a i (z + t • (x - z)) = b i := by
    have : t * (a i x - a i z) = b i - a i z := div_mul_cancel₀ _ den.ne'
    rw [val]
    linarith
  have others (j) (ne : j ≠ i) : a j (z + t • (x - z)) < b j := by
    rw [val]
    have h1 := mul_lt_mul_of_pos_left (hz j) (sub_pos.mpr t1)
    have h2 := mul_le_mul_of_nonneg_left (low j ne) t0.le
    linarith
  refine ⟨z + t • (x - z), fun j => ?_, ?_⟩
  · by_cases e : j = i
    · subst e; exact at_i.le
    · exact (others j e).le
  · ext j
    refine ⟨fun hj => ?_, ?_⟩
    · by_contra ne
      exact (others j ne).ne hj
    · rintro rfl
      exact at_i

/-- Step 1. Each `P_i` is a facet. -/
lemma wall_facet (full : dim (poly a b) = finrank ℝ E) (irr : Irredundant a b)
    (nz : ∀ i, a i ≠ 0) {z : E} (hz : ∀ i, a i z < b i) (i : ι) :
    IsFacet (poly a b) (wall a b {i}) := by
  obtain ⟨p, hp, e⟩ := lone_point irr hz i
  have hF := wall_face hp
  have d := dim_wall hp
  rw [e] at hF d
  rw [image_singleton, finrank_span_singleton (nz i)] at d
  exact ⟨hF, d.trans full.symm⟩

omit [FiniteDimensional ℝ E] [Finite ι] in
/-- Step 1. Different `i` give different `P_i`. -/
lemma wall_injective (irr : Irredundant a b) {z : E} (hz : ∀ i, a i z < b i) :
    Function.Injective fun i => wall a b {i} := by
  intro i j e
  have e : wall a b {i} = wall a b {j} := e
  obtain ⟨p, hp, t⟩ := lone_point irr hz i
  have : p ∈ wall a b {i} := t ▸ mem_wall_tight hp
  rw [e] at this
  have : j ∈ tight a b p := this.2 j rfl
  rw [t] at this
  exact this.symm

/-- Step 2. Each facet is one of the `P_i`: the vectors `a i` with `i ∈ I(x₀)` have the rank `1`,
and the facet lies in `P_i`, which has the same dimension. -/
lemma facet_wall (h : IsPolytope (poly a b)) (full : dim (poly a b) = finrank ℝ E)
    (all : ∀ i, IsFacet (poly a b) (wall a b {i})) {F : Set E} (hF : IsFacet (poly a b) F) :
    ∃ i, F = wall a b {i} := by
  obtain ⟨x₀, h₀, e⟩ := face_eq hF.1
  have rank := dim_wall (hF.1.subset h₀)
  rw [← e] at rank
  have d := hF.2
  obtain ⟨i, hi⟩ : (tight a b x₀).Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no, image_empty, Submodule.span_empty, finrank_bot] at rank
    omega
  refine ⟨i, eq_of_dim h hF.1 (all i).1 ?_ (Nat.add_right_cancel (d.trans (all i).2.symm))⟩
  rw [e]
  exact fun x hx => ⟨hx.1, fun j hj => hx.2 j (mem_singleton_iff.mp hj ▸ hi)⟩

omit [FiniteDimensional ℝ E] [Finite ι] in
/-- Step 3. If `α a_i = λ a_k + μ a_l` with `α > 0` and `λ, μ ≥ 0`, and the three inequalities are
equalities at `x₀`, then the inequality `i` is superfluous. -/
lemma no_combination (irr : Irredundant a b) {x₀ : E} {i k l : ι} (ik : k ≠ i) (il : l ≠ i)
    (hi : i ∈ tight a b x₀) (hk : k ∈ tight a b x₀) (hl : l ∈ tight a b x₀) {α lam mu : ℝ}
    (pos : 0 < α) (h1 : 0 ≤ lam) (h2 : 0 ≤ mu) (eq : ∀ x, α * a i x = lam * a k x + mu * a l x) :
    False := by
  obtain ⟨x, hx, low⟩ := irr.point i
  have top := eq x₀
  rw [show a i x₀ = b i from hi, show a k x₀ = b k from hk, show a l x₀ = b l from hl] at top
  have h3 := mul_lt_mul_of_pos_left hx pos
  rw [eq x, top] at h3
  linarith [mul_le_mul_of_nonneg_left (low k ik) h1, mul_le_mul_of_nonneg_left (low l il) h2]

omit [FiniteDimensional ℝ E] in
/-- Step 3. If the rank at `x₀` is `2`, there are exactly two equalities. The `a i` lie on one side
of a line, because all are negative at `z - x₀`; so among three of them one lies between the two
others. -/
lemma two_tight (irr : Irredundant a b) {z : E} (hz : ∀ i, a i z < b i) {x₀ : E}
    (rank : finrank ℝ (Submodule.span ℝ (a '' tight a b x₀)) = 2) : (tight a b x₀).ncard = 2 := by
  refine le_antisymm ?_ (rank ▸ rank_image_le a _)
  by_contra! three
  obtain ⟨i, k, l, hi, hk, hl, ik, il, kl⟩ := (two_lt_ncard_iff (toFinite _)).mp three
  have side {j} (hj : j ∈ tight a b x₀) : a j (z - x₀) < 0 := by
    rw [map_sub, show a j x₀ = b j from hj]
    linarith [hz j]
  have dep : ¬ LinearIndependent ℝ ![a i, a k, a l] := by
    intro li
    have c := finrank_span_eq_card li
    have fin : (a '' tight a b x₀).Finite := toFinite _
    have := FiniteDimensional.span_of_finite ℝ fin
    have sub : range ![a i, a k, a l] ⊆ a '' tight a b x₀ := by
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact mem_image_of_mem a hi
      · exact mem_image_of_mem a hk
      · exact mem_image_of_mem a hl
    have := Submodule.finrank_mono (R := ℝ) (Submodule.span_mono (R := ℝ) sub)
    rw [c, rank] at this
    norm_num at this
  obtain ⟨g, sum, j, hj⟩ := Fintype.not_linearIndependent_iff.mp dep
  have eq (x : E) : g 0 * a i x + g 1 * a k x + g 2 * a l x = 0 := by
    have := LinearMap.congr_fun sum x
    simpa [Fin.sum_univ_three] using this
  have s1 := side hi
  have s2 := side hk
  have s3 := side hl
  have at_w := eq (z - x₀)
  have some : g 0 ≠ 0 ∨ g 1 ≠ 0 ∨ g 2 ≠ 0 := by
    fin_cases j
    · exact .inl hj
    · exact .inr (.inl hj)
    · exact .inr (.inr hj)
  -- not all coefficients have the same sign
  have pos : ¬ (0 ≤ g 0 ∧ 0 ≤ g 1 ∧ 0 ≤ g 2) := by
    rintro ⟨h1, h2, h3⟩
    have k1 := mul_nonpos_of_nonneg_of_nonpos h1 s1.le
    have k2 := mul_nonpos_of_nonneg_of_nonpos h2 s2.le
    have k3 := mul_nonpos_of_nonneg_of_nonpos h3 s3.le
    rcases some with n | n | n
    · exact (mul_neg_of_pos_of_neg (lt_of_le_of_ne h1 n.symm) s1).ne (by linarith)
    · exact (mul_neg_of_pos_of_neg (lt_of_le_of_ne h2 n.symm) s2).ne (by linarith)
    · exact (mul_neg_of_pos_of_neg (lt_of_le_of_ne h3 n.symm) s3).ne (by linarith)
  have neg : ¬ (g 0 ≤ 0 ∧ g 1 ≤ 0 ∧ g 2 ≤ 0) := by
    rintro ⟨h1, h2, h3⟩
    have k1 := mul_nonneg_of_nonpos_of_nonpos h1 s1.le
    have k2 := mul_nonneg_of_nonpos_of_nonpos h2 s2.le
    have k3 := mul_nonneg_of_nonpos_of_nonpos h3 s3.le
    rcases some with n | n | n
    · exact (mul_pos_of_neg_of_neg (lt_of_le_of_ne h1 n) s1).ne' (by linarith)
    · exact (mul_pos_of_neg_of_neg (lt_of_le_of_ne h2 n) s2).ne' (by linarith)
    · exact (mul_pos_of_neg_of_neg (lt_of_le_of_ne h3 n) s3).ne' (by linarith)
  -- so one coefficient has a sign and the two others have the opposite sign or are `0`
  rcases le_or_gt (g 0) 0 with h1 | h1 <;> rcases le_or_gt (g 1) 0 with h2 | h2 <;>
    rcases le_or_gt (g 2) 0 with h3 | h3
  · exact neg ⟨h1, h2, h3⟩
  · exact no_combination irr il kl hl hi hk h3 (neg_nonneg.mpr h1) (neg_nonneg.mpr h2)
      fun x => by linarith [eq x]
  · exact no_combination irr ik kl.symm hk hi hl h2 (neg_nonneg.mpr h1) (neg_nonneg.mpr h3)
      fun x => by linarith [eq x]
  · rcases h1.lt_or_eq with h1 | h1
    · exact no_combination irr ik.symm il.symm hi hk hl (neg_pos.mpr h1) h2.le h3.le
        fun x => by linarith [eq x]
    · exact pos ⟨h1.ge, h2.le, h3.le⟩
  · exact no_combination irr ik.symm il.symm hi hk hl h1 (neg_nonneg.mpr h2) (neg_nonneg.mpr h3)
      fun x => by linarith [eq x]
  · rcases h2.lt_or_eq with h2 | h2
    · exact no_combination irr ik kl.symm hk hi hl (neg_pos.mpr h2) h1.le h3.le
        fun x => by linarith [eq x]
    · exact pos ⟨h1.le, h2.ge, h3.le⟩
  · rcases h3.lt_or_eq with h3 | h3
    · exact no_combination irr il kl hl hi hk (neg_pos.mpr h3) h1.le h2.le
        fun x => by linarith [eq x]
    · exact pos ⟨h1.le, h2.le, h3.ge⟩
  · exact pos ⟨h1.le, h2.le, h3.le⟩

/-- Step 4. At a vertex the rank is the full dimension, because the smallest face that contains it
is the vertex itself. -/
lemma vertex_rank (h : IsPolytope (poly a b)) {v : E} (hv : v ∈ (poly a b).extremePoints ℝ) :
    finrank ℝ (Submodule.span ℝ (a '' tight a b v)) = finrank ℝ E := by
  have hF := ((face_dim_zero h {v}).mpr ⟨v, hv, rfl⟩).1
  have sub := smallest hv.1 hF rfl
  have e : wall a b (tight a b v) = {v} :=
    Subset.antisymm sub (singleton_subset_iff.mpr (mem_wall_tight hv.1))
  have := dim_wall hv.1
  rwa [e, dim_singleton, zero_add] at this

/-- The facets that contain a face `P_{I(x)}` are the `P_i` with `i ∈ I(x)`. -/
lemma facets_over (h : IsPolytope (poly a b)) (full : dim (poly a b) = finrank ℝ E)
    (all : ∀ i, IsFacet (poly a b) (wall a b {i})) {x : E} (hx : x ∈ poly a b) :
    facetsAt (poly a b) x = (fun i => wall a b {i}) '' tight a b x := by
  ext G
  constructor
  · rintro ⟨hG, m⟩
    obtain ⟨i, rfl⟩ := facet_wall h full all hG
    exact ⟨i, m.2 i rfl, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨all i, hx, fun j hj => mem_singleton_iff.mp hj ▸ hi⟩

/-- Step 5. The edges at a vertex `v` do not lie in a common hyperplane of the space that `P`
spans. Otherwise a linear function that is constant on them would not be constant on `P`; it or its
negative would be larger somewhere than at `v`, and an edge leads from `v` to a larger value. This
holds for a polytope of any dimension. -/
lemma span_ends (h : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) :
    Submodule.span ℝ ((· - v) '' ends P v) = vectorSpan ℝ P := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    exact vsub_mem_vectorSpan ℝ hw.1.1 hv.1
  · by_contra no
    obtain ⟨u, hu, out⟩ := not_le_iff_exists_mem_notMem.mp no
    obtain ⟨f, ne, ker⟩ := Submodule.exists_le_ker_of_notMem out
    have key (g : E →ₗ[ℝ] ℝ)
        (kg : Submodule.span ℝ ((· - v) '' ends P v) ≤ LinearMap.ker g) (y) (hy : y ∈ P) :
        g y ≤ g v := by
      by_contra! lt
      obtain ⟨w, hw, up, adj, -⟩ := edge_up h hv g ⟨y, hy, lt⟩
      have := kg (Submodule.subset_span (mem_image_of_mem (· - v) (⟨hw, adj⟩ : w ∈ ends P v)))
      rw [LinearMap.mem_ker, map_sub] at this
      linarith
    have const (y) (hy : y ∈ P) : f y = f v := by
      refine le_antisymm (key f ker y hy) (neg_le_neg_iff.mp (key (-f) (fun x hx => ?_) y hy))
      rw [LinearMap.mem_ker, LinearMap.neg_apply, LinearMap.mem_ker.mp (ker hx), neg_zero]
    have : vectorSpan ℝ P ≤ LinearMap.ker f := by
      rw [vectorSpan, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      change f (x - y) = 0
      rw [map_sub, const x hx, const y hy, sub_self]
    exact ne (this hu)

/-- Step 5. A vertex lies on at least `dim P` edges. This holds for a polytope of any dimension in
any space. -/
theorem edges_ge (h : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) :
    dim P ≤ (edgesAt P v).ncard := by
  have ne : P.Nonempty := ⟨v, hv.1⟩
  rw [← ncard_ends h hv (isFace_self ne) hv.1,
    inter_eq_left.mpr (fun w hw => hw.1.1 : ends P v ⊆ P), dim, ← span_ends h hv]
  exact (rank_le ((finite_ends h v).image _)).trans (ncard_image_le (finite_ends h v))

/-- geo.walls.facets.proof. The space `E` has the dimension `d`. The parts (a), (b), (c). -/
theorem facets (d : ℕ) (hE : finrank ℝ E = d) (hd : 1 ≤ d) (a : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (h : IsPolytope (poly a b)) (full : dim (poly a b) = d) (irr : Irredundant a b) :
    ({F | IsFacet (poly a b) F} = range (fun i => {x | x ∈ poly a b ∧ a i x = b i}) ∧
      Function.Injective fun i => {x | x ∈ poly a b ∧ a i x = b i}) ∧
    (2 ≤ d → ∀ F, IsFace (poly a b) F → dim F = d - 2 →
      {G | IsFacet (poly a b) G ∧ F ⊆ G}.ncard = 2) ∧
    ∀ v ∈ (poly a b).extremePoints ℝ,
      d ≤ {G | IsFacet (poly a b) G ∧ v ∈ G}.ncard ∧ d ≤ (edgesAt (poly a b) v).ncard := by
  subst hE
  have single (i) : {x | x ∈ poly a b ∧ a i x = b i} = wall a b {i} := by
    ext x
    simp [wall]
  simp only [single]
  obtain ⟨z, hz⟩ := inner_point h full hd
  have nz := form_ne_zero ⟨z, interior_subset hz⟩ irr
  have hz (i) : a i z < b i := strict hz (nz i)
  have all (i) := wall_facet full irr nz hz i
  have inj := wall_injective irr hz
  refine ⟨⟨?_, inj⟩, fun two F hF dF => ?_, fun v hv => ⟨?_, full ▸ edges_ge h hv⟩⟩
  · ext F
    constructor
    · intro hF
      obtain ⟨i, rfl⟩ := facet_wall h full all hF
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact all i
  · obtain ⟨x₀, h₀, e⟩ := face_eq hF
    have hx := hF.subset h₀
    have rank := dim_wall hx
    rw [← e] at rank
    have same : {G | IsFacet (poly a b) G ∧ F ⊆ G} = facetsAt (poly a b) x₀ := by
      ext G
      exact and_congr_right fun hG => ⟨fun s => s h₀, fun m => e ▸ smallest hx hG.1 m⟩
    rw [same, facets_over h full all hx, ncard_image_of_injective _ inj]
    exact two_tight irr hz (by omega)
  · change _ ≤ (facetsAt (poly a b) v).ncard
    rw [facets_over h full all hv.1, ncard_image_of_injective _ inj, ← vertex_rank h hv]
    exact rank_image_le a _

/-- Part (b) without a list of inequalities. -/
theorem ridge_two (h : IsPolytope P) (full : dim P = finrank ℝ E) {F : Set E} (hF : IsFace P F)
    (dF : dim F + 2 = dim P) : {G | IsFacet P G ∧ F ⊆ G}.ncard = 2 := by
  obtain ⟨m, a, b, rfl, irr⟩ := exists_irredundant ((twoDescriptions P).1.mp h).2
  exact (facets _ rfl (by omega) a b h full irr).2.1 (by omega) F hF (by omega)

/-- Part (c) for facets without a list of inequalities. For edges it is `edges_ge`. -/
theorem facets_ge (h : IsPolytope P) (full : dim P = finrank ℝ E) (hd : 1 ≤ dim P) {v : E}
    (hv : v ∈ P.extremePoints ℝ) : dim P ≤ (facetsAt P v).ncard := by
  obtain ⟨m, a, b, rfl, irr⟩ := exists_irredundant ((twoDescriptions P).1.mp h).2
  exact full ▸ ((facets _ rfl (by omega) a b h full irr).2.2 v hv).1

end Arche.Lessons.Next.N10Walls.Facets
