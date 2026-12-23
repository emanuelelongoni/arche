import Arche.Lessons.Polytopes.Shared2

/-! Cyclic polytopes: linear functions on the curve `(t, t², ..., t^d)` are polynomials. -/

open Set Module Polynomial
namespace Arche.Lessons.Polytopes.Cyclic
open Shared TwoDescriptions Walls Faces Sections Shared2

/-- The point `(t, t², ..., t^d)`. -/
def curve (d : ℕ) (t : ℝ) : Fin d → ℝ := fun j => t ^ (j + 1 : ℕ)

variable {d n : ℕ} {t : Fin n → ℝ}

/-- The idea, first direction: the linear function whose coefficients are those of `q`. -/
def form (d : ℕ) (q : ℝ[X]) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j : Fin d, q.coeff (j + 1) • LinearMap.proj j

lemma form_curve {q : ℝ[X]} (deg : q.natDegree ≤ d) (s : ℝ) :
    form d q (curve d s) = q.eval s - q.coeff 0 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le deg), Finset.sum_range_succ', pow_zero, mul_one,
    add_sub_cancel_right, ← Fin.sum_univ_eq_sum_range fun i => q.coeff (i + 1) * s ^ (i + 1)]
  simp [form, curve]

/-- The idea, second direction: the polynomial of the affine function `c x - r`. -/
noncomputable def pol (c : (Fin d → ℝ) →ₗ[ℝ] ℝ) (r : ℝ) : ℝ[X] :=
  C (-r) + ∑ j : Fin d, C (c (Pi.single j 1)) * X ^ (j + 1 : ℕ)

lemma pol_eval (c : (Fin d → ℝ) →ₗ[ℝ] ℝ) (r s : ℝ) : (pol c r).eval s = c (curve d s) - r := by
  have : c (curve d s) = ∑ j, c (Pi.single j 1) * s ^ (j + 1 : ℕ) := by
    rw [LinearMap.pi_apply_eq_sum_univ c]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    ext i
    simp [Pi.single_apply, eq_comm]
  rw [this, pol, eval_add, eval_finsetSum, eval_C]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  ring

lemma pol_degree (c : (Fin d → ℝ) →ₗ[ℝ] ℝ) (r : ℝ) : (pol c r).natDegree ≤ d := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans j.2

lemma pol_ne_zero {c : (Fin d → ℝ) →ₗ[ℝ] ℝ} (hc : c ≠ 0) (r : ℝ) : pol c r ≠ 0 := by
  intro z
  refine hc (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)
  have := congrArg (fun q : ℝ[X] => q.coeff (j + 1 : ℕ)) z
  simp only [pol, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
  rw [coeff_C_succ, zero_add, Finset.sum_eq_single j] at this
  · simpa using this
  · intro i _ ne
    rw [ite_eq_right (fun e => ne (Fin.ext (by omega))), mul_zero]
  · simp

/-- A polynomial `q ≠ 0` of degree at most `d` has at most `d` zeros. -/
lemma zeros (mono : StrictMono t) {q : ℝ[X]} (ne : q ≠ 0) (deg : q.natDegree ≤ d)
    (T : Finset (Fin n)) (z : ∀ i ∈ T, q.eval (t i) = 0) : T.card ≤ d := by
  by_contra! lt
  refine ne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q (T.image t) ?_ ?_)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact z i hi
  · rw [Finset.card_image_of_injective _ mono.injective]
    omega

/-- Step 1. A hyperplane contains at most `d` of the points. -/
lemma hyperplane (mono : StrictMono t) {c : (Fin d → ℝ) →ₗ[ℝ] ℝ} (hc : c ≠ 0) (r : ℝ)
    (T : Finset (Fin n)) (h : ∀ i ∈ T, c (curve d (t i)) = r) : T.card ≤ d :=
  zeros mono (pol_ne_zero hc r) (pol_degree c r) T fun i hi => by rw [pol_eval, h i hi, sub_self]

/-- Step 1. Otherwise one could add other points and get `d + 1` points in a hyperplane. -/
lemma independent (mono : StrictMono t) (hn : d < n) (S : Finset (Fin n)) (hS : S.card ≤ d + 1) :
    AffineIndependent ℝ fun i : S => curve d (t i) := by
  obtain ⟨T, sub, card⟩ := Finset.exists_superset_card_eq hS (by simpa using hn)
  let e : S ↪ T := ⟨fun i => ⟨i.1, sub i.2⟩, fun i j e => Subtype.ext (congrArg Subtype.val e :)⟩
  suffices h : AffineIndependent ℝ fun i : T => curve d (t i) from h.comp_embedding e
  rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (by simpa using card : Fintype.card T = d + 1)]
  by_contra ne
  have small : vectorSpan ℝ (range fun i : T => curve d (t i)) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun e => ne ?_
    rw [e, finrank_top, finrank_fin_fun]
  obtain ⟨c, hc, ker⟩ := Submodule.exists_le_ker_of_lt_top _ small
  obtain ⟨j, hj⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  have := hyperplane mono hc (c (curve d (t j))) T fun i hi => by
    have := ker (vsub_mem_vectorSpan ℝ (mem_range_self (⟨i, hi⟩ : T)) (mem_range_self (⟨j, hj⟩ : T)))
    rwa [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
  omega

/-- The cyclic polytope. -/
def cyclic (d : ℕ) (t : Fin n → ℝ) : Set (Fin d → ℝ) := convexHull ℝ (range fun i => curve d (t i))

lemma dim_cyclic (mono : StrictMono t) (hn : d < n) : dim (cyclic d t) = d := by
  obtain ⟨T, -, card⟩ := Finset.exists_superset_card_eq (s := (∅ : Finset (Fin n))) (n := d + 1)
    (by simp) (by simpa using hn)
  refine le_antisymm ((Submodule.finrank_le _).trans_eq (finrank_fin_fun ℝ)) ?_
  refine (dim_hull (p := fun i => curve d (t i)) T (independent mono hn T card.le) card).ge.trans ?_
  exact dim_mono (convexHull_mono (𝕜 := ℝ) (image_subset_range (fun i => curve d (t i)) _))

/-- Step 1. A face except `C` lies in a hyperplane, and it is the hull of at most `d` points. -/
lemma face_simplex (mono : StrictMono t) (hn : d < n) {F : Set (Fin d → ℝ)}
    (hF : IsFace (cyclic d t) F) (ne : F ≠ cyclic d t) : ∃ S : Finset (Fin n), S.card ≤ d ∧
      AffineIndependent ℝ (fun i : S => curve d (t i)) ∧
      F = convexHull ℝ ((fun i => curve d (t i)) '' S) := by
  classical
  have h := polytope_range fun i => curve d (t i)
  have vert := ((twoDescriptions F).2 (face_polytope h hF)).2
  have ext := face_vertices hF
  obtain ⟨⟨z, hz⟩, c, eq⟩ := hF
  have hc : c ≠ 0 := by
    rintro rfl
    exact ne (eq.trans (by simp))
  let S : Finset (Fin n) := {i | curve d (t i) ∈ F}
  have card : S.card ≤ d := by
    refine hyperplane mono hc (c z) S fun i hi => ?_
    have hi : curve d (t i) ∈ F := by simpa [S] using hi
    rw [eq] at hi hz
    exact le_antisymm (hz.2 _ hi.1) (hi.2 _ hz.1)
  refine ⟨S, card, independent mono hn S (by omega), Subset.antisymm ?_ ?_⟩
  · rw [vert]
    refine convexHull_mono fun x hx => ?_
    rw [ext] at hx
    obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hx.1
    exact ⟨i, by simpa [S] using hx.2, rfl⟩
  · have cv : Convex ℝ F := by
      rw [vert]
      exact convex_convexHull ℝ _
    refine convexHull_min ?_ cv
    rintro _ ⟨i, hi, rfl⟩
    simpa [S] using hi

/-- Step 2. For at most `d / 2` indices take the polynomial `-∏ (t - t_i)²`. -/
lemma small_face (mono : StrictMono t) (S : Finset (Fin n)) (ne : S.Nonempty)
    (hS : 2 * S.card ≤ d) :
    IsFace (cyclic d t) (convexHull ℝ ((fun i => curve d (t i)) '' S)) := by
  let q : ℝ[X] := -∏ i ∈ S, (X - C (t i)) ^ 2
  have deg : q.natDegree ≤ d := by
    rw [natDegree_neg]
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans ?_)
    · refine natDegree_pow_le.trans ?_
      rw [natDegree_X_sub_C]
    · rwa [smul_eq_mul, mul_comm]
  have val (s) : q.eval s = -∏ i ∈ S, (s - t i) ^ 2 := by simp [q, eval_prod]
  refine face_hull _ ne (form d q) (-q.coeff 0) (fun i hi => ?_) fun i hi => ?_
  · rw [form_curve deg, val, Finset.prod_eq_zero hi (by simp)]
    simp
  · rw [form_curve deg, val]
    have : 0 < ∏ j ∈ S, (t i - t j) ^ 2 := Finset.prod_pos fun j hj =>
      sq_pos_of_ne_zero (sub_ne_zero.mpr fun e => hi (mono.injective e ▸ hj))
    linarith

lemma vertices (mono : StrictMono t) (hd : 2 ≤ d) :
    (cyclic d t).extremePoints ℝ = range fun i => curve d (t i) := by
  refine extreme_range _ fun i => ?_
  have : IsFace (cyclic d t) {curve d (t i)} := by
    simpa using small_face mono {i} (Finset.singleton_nonempty i) (by simpa using hd)
  exact this

/-- The sign of `∏ (t - t_i)` changes at each `t_i`. So it is the same at `t_j` and `t_k` exactly
if there is an even number of indices of `S` between `j` and `k`. -/
lemma sign (mono : StrictMono t) (S : Finset (Fin n)) {j k : Fin n} (lt : j < k) (hj : j ∉ S)
    (hk : k ∉ S) : 0 < (-1 : ℝ) ^ (S.filter fun i => j < i ∧ i < k).card *
      ((∏ i ∈ S, (t j - t i)) * ∏ i ∈ S, (t k - t i)) := by
  rw [Finset.card_filter, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun i hi => ?_
  have ij : i ≠ j := fun e => hj (e ▸ hi)
  have ik : i ≠ k := fun e => hk (e ▸ hi)
  split_ifs with h
  · have h1 := sub_neg_of_lt (mono h.1)
    have h2 := sub_pos_of_lt (mono h.2)
    nlinarith [mul_neg_of_neg_of_pos h1 h2]
  · rw [pow_zero, one_mul]
    rcases lt_or_gt_of_ne ij with l | g
    · exact mul_pos (sub_pos_of_lt (mono l)) (sub_pos_of_lt (mono (l.trans lt)))
    · have : k < i := lt_of_le_of_ne (not_lt.mp fun l => h ⟨g, l⟩) ik.symm
      exact mul_pos_of_neg_of_neg (sub_neg_of_lt (mono g)) (sub_neg_of_lt (mono this))

/-- Step 3. Up to a factor there is only one polynomial that is `0` at the `d` places of `S`. -/
lemma only_one (mono : StrictMono t) (S : Finset (Fin n)) (card : S.card = d) {q : ℝ[X]}
    (deg : q.natDegree ≤ d) (z : ∀ i ∈ S, q.eval (t i) = 0) :
    ∃ a : ℝ, q = C a * ∏ i ∈ S, (X - C (t i)) := by
  have dvd : ∏ i ∈ S, (X - C (t i)) ∣ q := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ ne => ?_) fun i hi => dvd_iff_isRoot.mpr (z i hi)
    exact pairwise_coprime_X_sub_C mono.injective ne
  obtain ⟨g, rfl⟩ := dvd
  have monic : (∏ i ∈ S, (X - C (t i))).Monic := monic_prod_X_sub_C _ _
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg]⟩
  rw [monic.natDegree_mul' hg, natDegree_finsetProd_X_sub_C_eq_card, card] at deg
  obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp (by omega : g.natDegree = 0)
  exact ⟨a, mul_comm _ _⟩

/-- Step 3, one direction. -/
lemma facet_even (mono : StrictMono t) (hd : 2 ≤ d) (S : Finset (Fin n))
    (card : S.card = d) {F : Set (Fin d → ℝ)} (hF : IsFace (cyclic d t) F) (dF : dim F + 1 = d)
    (ext : F.extremePoints ℝ = (fun i => curve d (t i)) '' S) {j k : Fin n} (lt : j < k)
    (hj : j ∉ S) (hk : k ∉ S) : Even (S.filter fun i => j < i ∧ i < k).card := by
  have inj : Function.Injective fun i => curve d (t i) := fun i j e => mono.injective (by
    have := congrFun e ⟨0, by omega⟩
    simpa [curve] using this)
  have val := face_vertices hF
  obtain ⟨⟨z, hz⟩, c, eq⟩ := hF
  have zero (i) (hi : i ∈ S) : curve d (t i) ∈ F :=
    (ext.symm.subset (mem_image_of_mem _ hi)).1
  have value (y) (hy : y ∈ F) : c y = c z := by
    rw [eq] at hy hz
    exact le_antisymm (hz.2 _ hy.1) (hy.2 _ hz.1)
  -- outside `S` the polynomial is negative
  have neg (i) (hi : i ∉ S) : (pol c (c z)).eval (t i) < 0 := by
    have mem : curve d (t i) ∈ cyclic d t := range_sub (fun i => curve d (t i)) i
    rw [pol_eval, sub_neg]
    have top := hz
    rw [eq] at top
    refine lt_of_le_of_ne (top.2 _ mem) fun e => hi ?_
    have mF : curve d (t i) ∈ F := by
      rw [eq]
      exact ⟨mem, fun y hy => (top.2 y hy).trans e.ge⟩
    have : curve d (t i) ∈ F.extremePoints ℝ := by
      rw [val, vertices mono hd]
      exact ⟨mem_range_self i, mF⟩
    rw [ext] at this
    obtain ⟨i', hi', e⟩ := this
    exact inj e ▸ hi'
  obtain ⟨a, ha⟩ := only_one mono S card (pol_degree c (c z)) fun i hi => by
    rw [pol_eval, value _ (zero i hi), sub_self]
  have pos := mul_pos_of_neg_of_neg (neg j hj) (neg k hk)
  rw [ha] at pos
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] at pos
  have s := sign mono S lt hj hk
  by_contra odd
  rw [(Nat.not_even_iff_odd.mp odd).neg_one_pow] at s
  nlinarith [mul_nonneg (sq_nonneg a) s.le]

/-- Step 3, the other direction. -/
lemma even_facet (mono : StrictMono t) (hd : 2 ≤ d) (hn : d < n) (S : Finset (Fin n))
    (card : S.card = d)
    (even : ∀ j k, j < k → j ∉ S → k ∉ S → Even (S.filter fun i => j < i ∧ i < k).card) :
    ∃ F, IsFace (cyclic d t) F ∧ dim F + 1 = d ∧
      F.extremePoints ℝ = (fun i => curve d (t i)) '' S := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra! all
    have := Finset.eq_univ_iff_forall.mpr all
    rw [this, Finset.card_univ, Fintype.card_fin] at card
    omega
  let v : Fin n → ℝ := fun k => ∏ i ∈ S, (t k - t i)
  have ne (k) (hk : k ∉ S) : v k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
    sub_ne_zero.mpr fun e => hk (mono.injective e ▸ hi)
  have same (k) (hk : k ∉ S) : 0 < v j * v k := by
    rcases lt_trichotomy j k with l | rfl | g
    · simpa [(even j k l hj hk).neg_one_pow] using sign mono S l hj hk
    · exact mul_self_pos.mpr (ne j hj)
    · have := sign mono S g hk hj
      rw [(even k j g hk hj).neg_one_pow, one_mul, mul_comm] at this
      exact this
  let q : ℝ[X] := C (-v j) * ∏ i ∈ S, (X - C (t i))
  have val (k) : q.eval (t k) = -(v j * v k) := by simp [q, eval_prod, v]
  have deg : q.natDegree ≤ d := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_finsetProd_X_sub_C_eq_card, card]
  have e1 : ∀ i ∈ (S : Set (Fin n)), form d q (curve d (t i)) = -q.coeff 0 := fun i hi => by
    rw [form_curve deg, val, show v i = 0 from Finset.prod_eq_zero hi (sub_self _)]
    simp
  have e2 : ∀ i ∉ (S : Set (Fin n)), form d q (curve d (t i)) < -q.coeff 0 := fun i hi => by
    rw [form_curve deg, val]
    linarith [same i hi]
  have sne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hF := face_hull (fun i => curve d (t i)) (S := S) sne (form d q) _ e1 e2
  refine ⟨_, hF, ?_, ?_⟩
  · rw [dim_hull (p := fun i => curve d (t i)) S (independent mono hn S (by omega))
      (k := d - 1) (by omega)]
    omega
  · rw [face_vertices hF]
    change (cyclic d t).extremePoints ℝ ∩ _ = _
    rw [vertices mono hd]
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, m⟩
      exact mem_image_of_mem _ (mem_of_hull e1 e2 m)
    · rintro ⟨i, hi, rfl⟩
      exact ⟨mem_range_self i, subset_convexHull ℝ _ (mem_image_of_mem _ hi)⟩

/-- geo.polytopes.cyclic.proof. The parts (a), (b), (c) in this order. In (b) the set of points is
not empty, because the empty set is not a face. A facet is a face of dimension `d - 1`. -/
theorem cyclicPolytope (hd : 2 ≤ d) (hn : d < n) (mono : StrictMono t) :
    ((∀ T : Finset (Fin n), T.card = d + 1 →
        ¬ ∃ (c : (Fin d → ℝ) →ₗ[ℝ] ℝ) (r : ℝ), c ≠ 0 ∧ ∀ i ∈ T, c (curve d (t i)) = r) ∧
      dim (cyclic d t) = d ∧
      ∀ F, IsFace (cyclic d t) F → F ≠ cyclic d t → ∃ S : Finset (Fin n), S.card ≤ d ∧
        AffineIndependent ℝ (fun i : S => curve d (t i)) ∧
        F = convexHull ℝ ((fun i => curve d (t i)) '' S)) ∧
    ((∀ S : Finset (Fin n), S.Nonempty → 2 * S.card ≤ d →
        IsFace (cyclic d t) (convexHull ℝ ((fun i => curve d (t i)) '' S))) ∧
      (cyclic d t).extremePoints ℝ = range (fun i => curve d (t i)) ∧
      Function.Injective (fun i => curve d (t i)) ∧
      (4 ≤ d → ∀ i j, i ≠ j → Adj (cyclic d t) (curve d (t i)) (curve d (t j)))) ∧
    ∀ S : Finset (Fin n), S.card = d →
      ((∃ F, IsFace (cyclic d t) F ∧ dim F + 1 = d ∧
          F.extremePoints ℝ = (fun i => curve d (t i)) '' S) ↔
        ∀ j k, j < k → j ∉ S → k ∉ S → Even (S.filter fun i => j < i ∧ i < k).card) := by
  have inj : Function.Injective fun i => curve d (t i) := fun i j e => mono.injective (by
    have := congrFun e ⟨0, by omega⟩
    simpa [curve] using this)
  refine ⟨⟨?_, dim_cyclic mono hn, fun F hF ne => face_simplex mono hn hF ne⟩,
    ⟨small_face mono, vertices mono hd, inj, fun four i j ne => ⟨inj.ne ne, ?_⟩⟩, fun S card => ⟨?_, ?_⟩⟩
  · rintro T card ⟨c, r, hc, h⟩
    have := hyperplane mono hc r T h
    omega
  · have := small_face (d := d) mono {i, j} (Finset.insert_nonempty _ _) (by
      rwa [Finset.card_pair ne])
    rwa [Finset.coe_pair, image_pair, convexHull_pair] at this
  · rintro ⟨F, hF, dF, ext⟩ j k lt hj hk
    exact facet_even mono hd S card hF dF ext lt hj hk
  · exact even_facet mono hd hn S card

end Arche.Lessons.Polytopes.Cyclic
