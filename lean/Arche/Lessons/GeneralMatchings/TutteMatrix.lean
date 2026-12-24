import Arche.Lessons.GeneralMatchings.PfaffianPairs
import Arche.Lessons.CountingAlgebra.FewZeros
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing

namespace Arche.Lessons.GeneralMatchings.TutteMatrix
open Finset Equiv Matrix Pfaffian PfaffianPairs

variable {n : ℕ} (G : SimpleGraph (Fin n))

open Classical in
/-- The matrix with the entries `x_{ij}` and `-x_{ij}`, for any values `x` of the edges. -/
noncomputable def fill {R : Type*} [CommRing R] (x : G.edgeSet → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if h : G.Adj i j then (if i < j then x ⟨s(i, j), h⟩ else -x ⟨s(i, j), h⟩) else 0

/-- The field `K(x)` of rational functions in the variables. -/
abbrev Rat (K : Type*) [Field K] := FractionRing (MvPolynomial G.edgeSet K)

/-- The Tutte matrix, with entries in `K(x)`. -/
noncomputable def tutte (K : Type*) [Field K] : Matrix (Fin n) (Fin n) (Rat G K) :=
  fill G fun e => algebraMap (MvPolynomial G.edgeSet K) (Rat G K) (MvPolynomial.X e)

/-- The rows and columns with the indices in `I`. -/
abbrev minor {R : Type*} (T : Matrix (Fin n) (Fin n) R) (I : Finset (Fin n)) : Matrix I I R :=
  T.submatrix Subtype.val Subtype.val

variable {G}

lemma fill_alternating {R : Type*} [CommRing R] (x : G.edgeSet → R) : Alternating (fill G x) := by
  constructor
  · intro i j
    by_cases h : G.Adj i j
    · have e : (⟨s(j, i), h.symm⟩ : G.edgeSet) = ⟨s(i, j), h⟩ := Subtype.ext Sym2.eq_swap
      rcases lt_or_gt_of_ne h.ne with l | l
      · simp [fill, h, h.symm, l, l.not_gt, e]
      · simp [fill, h, h.symm, l, l.not_gt, e]
    · have h' : ¬ G.Adj j i := fun q => h q.symm
      simp [fill, h, h']
  · intro i; simp [fill]

lemma minor_alternating {R : Type*} [CommRing R] (x : G.edgeSet → R) (I : Finset (Fin n)) :
    Alternating (minor (fill G x) I) :=
  ⟨fun i j => (fill_alternating x).1 i j, fun i => (fill_alternating x).2 i⟩

lemma det_minor_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : G.edgeSet → R)
    (I : Finset (Fin n)) :
    φ (minor (fill G x) I).det = (minor (fill G fun e => φ (x e)) I).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  change φ (fill G x i j) = fill G (fun e => φ (x e)) i j
  unfold fill
  split_ifs <;> simp

/-! ### Step 1 -/

open Classical in
/-- With the value `1` on the edges of the matching and `0` elsewhere the determinant is `1`. -/
lemma det_ones {R : Type*} [CommRing R] {M : Finset (Sym2 (Fin n))} (hM : IsMatching G M) :
    (minor (fill G fun e => if e.1 ∈ M then (1 : R) else 0) (covered M)).det = 1 := by
  obtain ⟨p, hp⟩ := partner hM
  let I := covered M
  -- Each edge of the matching is written with its smaller end first.
  let S := {v : I // v.1 < p v.1}
  let g : S × Fin 2 → I := fun q =>
    if q.2 = 0 then q.1.1 else ⟨p q.1.1.1, (hp _ q.1.1.2).2.2.1⟩
  have g0 (v : S) : (g (v, 0)).1 = v.1.1 := rfl
  have g1 (v : S) : (g (v, 1)).1 = p v.1.1 := rfl
  have pp (v : S) : p (p v.1.1) = v.1.1 := (hp _ v.1.2).2.2.2
  have cross (v w : S) : v.1.1 ≠ p w.1.1 := fun h => by
    have a := v.2
    rw [h, pp w] at a
    exact a.asymm w.2
  have inj : Function.Injective g := by
    rintro ⟨v, r⟩ ⟨w, s⟩ h
    have h' := congrArg Subtype.val h
    fin_cases r <;> fin_cases s
    · exact congrArg (·, _) (Subtype.ext (Subtype.ext h'))
    · exact (cross v w h').elim
    · exact (cross w v h'.symm).elim
    · have : v.1.1 = w.1.1 := by
        rw [← pp v, ← pp w]; exact congrArg p h'
      exact congrArg (·, _) (Subtype.ext (Subtype.ext this))
  have onto : Function.Surjective g := by
    intro v
    obtain ⟨-, adj, c, inv⟩ := hp _ v.2
    rcases lt_or_gt_of_ne adj.ne with l | l
    · exact ⟨(⟨v, l⟩, 0), rfl⟩
    · exact ⟨(⟨⟨p v.1, c⟩, by rw [inv]; exact l⟩, 1), Subtype.ext inv⟩
  let e : S × Fin 2 ≃ I := Equiv.ofBijective g ⟨inj, onto⟩
  -- The entries.
  have ent (i j : Fin n) (hi : i ∈ covered M) :
      fill G (fun e => if e.1 ∈ M then (1 : R) else 0) i j =
        if j = p i then (if i < j then 1 else -1) else 0 := by
    obtain ⟨m, adj, -, -⟩ := hp i hi
    by_cases h : j = p i
    · subst h; simp [fill, adj, m]
    · have nm : s(i, j) ∉ M := fun q => h <| by
        have := hM.2 _ q _ m i (by simp) (by simp)
        rcases Sym2.eq_iff.mp this with ⟨-, r⟩ | ⟨r, -⟩
        · exact r
        · exact (adj.ne r).elim
      simp [fill, h, nm]
  have block : (minor (fill G fun e => if e.1 ∈ M then (1 : R) else 0) (covered M)).submatrix
      ((prodComm _ _).trans e) ((prodComm _ _).trans e) =
        blockDiagonal fun _ : S => (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) R) := by
    ext ⟨r, v⟩ ⟨s, w⟩
    rw [blockDiagonal_apply]
    rw [submatrix_apply]
    change fill G (fun e => if e.1 ∈ M then (1 : R) else 0) (g (v, r)).1 (g (w, s)).1 = _
    rw [ent _ _ (g (v, r)).2]
    have vw : w.1.1 = v.1.1 ↔ v = w :=
      ⟨fun h => (Subtype.ext (Subtype.ext h)).symm, fun h => by rw [h]⟩
    have pvw : p w.1.1 = p v.1.1 ↔ v = w :=
      ⟨fun h => vw.mp (by rw [← pp v, ← pp w, h]), fun h => by rw [h]⟩
    fin_cases r <;> fin_cases s
    · change (if w.1.1 = p v.1.1 then _ else _) = _
      simp [cross w v]
    · change (if p w.1.1 = p v.1.1 then (if v.1.1 < p w.1.1 then _ else _) else _) = _
      simp only [pvw]
      by_cases h : v = w
      · subst h; simp [v.2]
      · simp [h]
    · change (if w.1.1 = p (p v.1.1) then (if p v.1.1 < w.1.1 then _ else _) else _) = _
      simp only [pp, vw]
      by_cases h : v = w
      · subst h; simp [v.2.not_gt]
      · simp [h]
    · change (if p w.1.1 = p (p v.1.1) then _ else _) = _
      simp [pp, (cross v w).symm]
  rw [← det_submatrix_equiv_self ((prodComm _ _).trans e), block, det_blockDiagonal]
  simp

/-- Step 1. The minor of a matching is a polynomial different from `0` of degree at most `|I|`. -/
lemma minor_of_matching (K : Type*) [Field K] {M : Finset (Sym2 (Fin n))} (hM : IsMatching G M) :
    (minor (fill G (MvPolynomial.X (R := K))) (covered M)).det ≠ 0 ∧
    (minor (fill G (MvPolynomial.X (R := K))) (covered M)).det.totalDegree ≤ #(covered M) := by
  classical
  constructor
  · intro z
    have h := det_minor_map (MvPolynomial.eval fun e : G.edgeSet => if e.1 ∈ M then (1 : K) else 0)
      MvPolynomial.X (covered M)
    rw [z, map_zero] at h
    simp only [MvPolynomial.eval_X] at h
    rw [det_ones hM] at h
    exact zero_ne_one h
  · rw [det_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
    rw [Units.smul_def]
    refine (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
    have one (i j : Fin n) : (fill G (MvPolynomial.X (R := K)) i j).totalDegree ≤ 1 := by
      unfold fill
      split_ifs <;> simp [MvPolynomial.totalDegree_neg]
    calc
      _ ≤ ∑ _i : covered M, 1 := sum_le_sum fun i _ => one _ _
      _ = _ := by simp

/-! ### Step 2 -/

/-- Step 2. A matrix with `b_{ji} = -b_{ij}` has an invertible minor on the diagonal whose size is
the rank. -/
lemma principal {K : Type*} [Field K] {B : Matrix (Fin n) (Fin n) K} (hB : ∀ i j, B j i = -B i j) :
    ∃ I : Finset (Fin n), #I = B.rank ∧ (minor B I).det ≠ 0 := by
  classical
  -- The rows with the indices `a k` form a basis of the space spanned by all rows.
  obtain ⟨κ, a, inj, spans, li⟩ := exists_linearIndependent' K B.row
  have : Fintype κ := Fintype.ofInjective a inj
  have r1 : B.rank = Fintype.card κ := by
    rw [← B.finrank_span_range_row, ← spans, finrank_span_eq_card li]
  have ex (j) : ∃ c : κ → K, ∑ k, c k • B (a k) = B j := by
    have : B j ∈ Submodule.span K (Set.range (B.row ∘ a)) := by
      rw [spans]; exact Submodule.subset_span ⟨j, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun K).mp this
  choose c hc using ex
  -- So each column is a combination of the columns with these indices, also in the chosen rows.
  have col : B.submatrix a id = B.submatrix a a * (Matrix.of c)ᵀ := by
    ext i j
    rw [submatrix_apply, id, hB j (a i), ← hc j, Finset.sum_apply, Matrix.mul_apply,
      ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    change -(c j k * B (a k) (a i)) = B (a i) (a k) * c j k
    rw [hB (a k) (a i)]
    ring
  have r2 : (B.submatrix a id).rank = Fintype.card κ := by
    rw [← finrank_span_range_row]; exact finrank_span_eq_card li
  have r3 : (B.submatrix a a).rank = Fintype.card κ := by
    refine le_antisymm (rank_le_card_width _) ?_
    rw [← r2, col]; exact rank_mul_le_left _ _
  have d : (B.submatrix a a).det ≠ 0 := by
    have : LinearIndependent K (B.submatrix a a).row := by
      rw [linearIndependent_iff_card_eq_finrank_span, ← r3, ← finrank_span_range_row]; rfl
    exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp this)).ne_zero
  refine ⟨univ.image a, by rw [r1, card_image_of_injective _ inj, card_univ], ?_⟩
  let e : κ ≃ (univ.image a : Finset (Fin n)) :=
    Equiv.ofBijective (fun k => ⟨a k, mem_image_of_mem _ (mem_univ k)⟩)
      ⟨fun k l h => inj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        obtain ⟨k, -, rfl⟩ := mem_image.mp hy; exact ⟨k, rfl⟩⟩
  rw [← det_submatrix_equiv_self e]
  exact d

/-! ### Step 3 -/

/-- If the determinant is not `0`, the term of a permutation with only even cycles is not `0`. -/
lemma exists_even {ι R : Type*} [Fintype ι] [LinearOrder ι] [CommRing R] {A : Matrix ι ι R}
    (hA : Alternating A) (h : A.det ≠ 0) :
    ∃ σ : Perm ι, (∀ i, ¬ OddAt σ i) ∧ ∀ i, A i (σ i) ≠ 0 := by
  classical
  rw [det_even hA] at h
  obtain ⟨σ, hσ, nz⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ, (mem_filter.mp hσ).2, fun i z => nz ?_⟩
  rw [dterm, prod_eq_zero (mem_univ i) z, mul_zero]

/-- Step 3. If the minor is not `0`, a matching covers exactly the vertices in `I`. The terms with
a cycle of odd length cancel by `det_even`, and in the other cycles every second edge is taken. -/
lemma matching_of_minor {R : Type*} [CommRing R] {x : G.edgeSet → R} {I : Finset (Fin n)}
    (h : (minor (fill G x) I).det ≠ 0) : ∃ M, IsMatching G M ∧ covered M = I := by
  classical
  obtain ⟨σ, even, nz⟩ := exists_even (minor_alternating x I) (by convert! h)
  have adj (i : I) : G.Adj i (σ i) := by
    by_contra na
    exact nz i (by simp [fill, na])
  have fl := start_flips even
  have nb (i : I) : G.Adj i.1 (next σ (Start σ) i : I).1 := by
    unfold next
    split_ifs
    · exact adj i
    · have := adj (σ⁻¹ i)
      rw [show σ (σ⁻¹ i) = i by simp] at this
      exact this.symm
  refine of_partner (p := fun v => if hv : v ∈ I then (next σ (Start σ) ⟨v, hv⟩).1 else v)
    fun v hv => ?_
  have e : (if hv : v ∈ I then (next σ (Start σ) ⟨v, hv⟩).1 else v) =
      (next σ (Start σ) ⟨v, hv⟩).1 := dite_eq_left hv
  simp only [e]
  refine ⟨nb ⟨v, hv⟩, Subtype.property _, ?_⟩
  simp [(next_spec fl ⟨v, hv⟩).1]

/-! ### Step 4 -/

lemma card_le_rank {K : Type*} [Field K] {B : Matrix (Fin n) (Fin n) K} {I : Finset (Fin n)}
    (h : (minor B I).det ≠ 0) : #I ≤ B.rank := by
  have u : IsUnit (minor B I) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have := rank_of_isUnit _ u
  rw [Fintype.card_coe] at this
  rw [← this]
  exact rank_submatrix_le _ _ _

lemma algebraMap_minor (K : Type*) [Field K] (I : Finset (Fin n)) :
    (minor (tutte G K) I).det ≠ 0 ↔ (minor (fill G (MvPolynomial.X (R := K))) I).det ≠ 0 := by
  rw [tutte, ← det_minor_map (algebraMap (MvPolynomial G.edgeSet K) (Rat G K)) MvPolynomial.X I]
  exact map_ne_zero_iff _ (IsFractionRing.injective _ _)

variable (G)

/-- Step 4. The rank is twice the number of edges of a maximum matching. -/
theorem rank_tutte (K : Type*) [Field K] : (tutte G K).rank = 2 * nu G := by
  obtain ⟨⟨M, hM, e⟩, largest⟩ := nu_spec G
  refine le_antisymm ?_ ?_
  · obtain ⟨I, r, d⟩ := principal (B := tutte G K) (fill_alternating _).1
    obtain ⟨N, hN, c⟩ := matching_of_minor d
    rw [← r, ← c, card_covered hN]
    exact Nat.mul_le_mul_left 2 (largest ⟨N, hN, rfl⟩)
  · rw [← e, ← card_covered hM]
    exact card_le_rank ((algebraMap_minor K _).mpr (minor_of_matching K hM).1)

/-- Step 4, the second sentence of (a). -/
theorem perfect_iff (K : Type*) [Field K] :
    (∃ M, IsMatching G M ∧ covered M = univ) ↔ (tutte G K).det ≠ 0 := by
  obtain ⟨⟨M, hM, e⟩, largest⟩ := nu_spec G
  have full : (∃ M, IsMatching G M ∧ covered M = univ) ↔ 2 * nu G = n := by
    constructor
    · rintro ⟨N, hN, c⟩
      have a := card_covered hN
      have b := card_covered hM
      have b' := card_le_univ (covered M)
      have l := largest ⟨N, hN, rfl⟩
      rw [c, card_univ, Fintype.card_fin] at a
      rw [Fintype.card_fin] at b'
      omega
    · intro h
      refine ⟨M, hM, (card_eq_iff_eq_univ _).mp ?_⟩
      rw [card_covered hM, e, h, Fintype.card_fin]
  rw [full, ← rank_tutte G K, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← linearIndependent_row_iff_isUnit, linearIndependent_iff_card_eq_finrank_span,
    ← finrank_span_range_row, Fintype.card_fin]
  exact eq_comm

/-! ### Step 5 -/

/-- Values for the variables do not make the rank larger. -/
theorem rank_fill_le {K : Type*} [Field K] (x : G.edgeSet → K) :
    (fill G x).rank ≤ 2 * nu G := by
  -- By (a) the minors with more rows are `0`, and they remain `0` when values are put in.
  have zero (I : Finset (Fin n)) (h : 2 * nu G < #I) : (minor (fill G x) I).det = 0 := by
    have z : (minor (fill G (MvPolynomial.X (R := K))) I).det = 0 := by
      by_contra q
      have := card_le_rank ((algebraMap_minor K I).mpr q)
      rw [rank_tutte] at this
      omega
    have := det_minor_map (MvPolynomial.eval x) MvPolynomial.X I
    rw [z, map_zero] at this
    simpa using this.symm
  obtain ⟨I, r, d⟩ := principal (fill_alternating x).1
  by_contra h
  exact d (zero I (by omega))

/-- The theorem on the zeros of a polynomial, for variables with any names. If there are no
variables, the polynomial is a constant. -/
lemma zeros {E K : Type*} [Fintype E] [DecidableEq E] [Field K] [DecidableEq K] (F : Finset K)
    (hF : F.Nonempty) (f : MvPolynomial E K) (hf : f ≠ 0) :
    #{x ∈ Fintype.piFinset fun _ : E => F | MvPolynomial.eval x f = 0} * #F ≤
      f.totalDegree * #F ^ Fintype.card E := by
  rcases Nat.eq_zero_or_pos (Fintype.card E) with h0 | pos
  · have : IsEmpty E := Fintype.card_eq_zero_iff.mp h0
    rw [f.eq_C_of_isEmpty] at hf ⊢
    simp [MvPolynomial.C_ne_zero.mp hf]
  · let e := Fintype.equivFin E
    let g := MvPolynomial.renameEquiv K e f
    have hg : g ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.renameEquiv K e).injective).mpr hf
    have few := CountingAlgebra.FewZeros.few pos F hF g hg
    rw [show g.totalDegree = f.totalDegree from MvPolynomial.totalDegree_renameEquiv e f] at few
    have c : #{x ∈ Fintype.piFinset fun _ : E => F | MvPolynomial.eval x f = 0} =
        #{x ∈ Fintype.piFinset fun _ : Fin (Fintype.card E) => F | MvPolynomial.eval x g = 0} := by
      refine card_equiv (e.arrowCongr (Equiv.refl K)) fun x => ?_
      have ev : MvPolynomial.eval (e.arrowCongr (Equiv.refl K) x) g = MvPolynomial.eval x f := by
        simp only [g, MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
        congr 2
        funext i; simp
      simp only [mem_filter, Fintype.mem_piFinset, ev]
      refine and_congr_left fun _ => ⟨fun h i => h _, fun h i => ?_⟩
      simpa using h (e i)
    rw [c]
    calc
      _ ≤ f.totalDegree * #F ^ (Fintype.card E - 1) * #F := Nat.mul_le_mul_right _ few
      _ = _ := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel pos]

open Classical in
/-- comb.matchings.tutte-matrix.proof. (a) The rank of the Tutte matrix over `K(x)` is `2ν(G)`, and
there is a perfect matching if and only if its determinant is not `0`. (b) For all values in `F` the
rank is at most `2ν(G)`, and the proportion of the values with a smaller rank is at most
`2ν(G)/q`. -/
theorem tutteMatrix (K : Type*) [Field K] :
    ((tutte G K).rank = 2 * nu G ∧
      ((∃ M, IsMatching G M ∧ covered M = univ) ↔ (tutte G K).det ≠ 0)) ∧
    ∀ F : Finset K, 1 ≤ #F →
      (∀ x ∈ Fintype.piFinset fun _ : G.edgeSet => F, (fill G x).rank ≤ 2 * nu G) ∧
      (#{x ∈ Fintype.piFinset fun _ : G.edgeSet => F | (fill G x).rank < 2 * nu G} : ℚ) /
        #(Fintype.piFinset fun _ : G.edgeSet => F) ≤ (2 * nu G : ℚ) / #F := by
  refine ⟨⟨rank_tutte G K, perfect_iff G K⟩, fun F hF => ⟨fun x _ => rank_fill_le G x, ?_⟩⟩
  obtain ⟨⟨M, hM, e⟩, -⟩ := nu_spec G
  obtain ⟨nz, deg⟩ := minor_of_matching K hM
  set f := (minor (fill G (MvPolynomial.X (R := K))) (covered M)).det
  rw [card_covered hM, e] at deg
  -- If the determinant of the minor does not become `0`, the rank is `2ν(G)`.
  have sub : #{x ∈ Fintype.piFinset fun _ : G.edgeSet => F | (fill G x).rank < 2 * nu G} ≤
      #{x ∈ Fintype.piFinset fun _ : G.edgeSet => F | MvPolynomial.eval x f = 0} := by
    refine card_le_card fun x hx => ?_
    obtain ⟨m, l⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨m, ?_⟩
    by_contra q
    rw [det_minor_map] at q
    simp only [MvPolynomial.eval_X] at q
    have := card_le_rank (B := fill G x) q
    rw [card_covered hM, e] at this
    omega
  have key := (Nat.mul_le_mul_right #F sub).trans
    ((zeros F (card_pos.mp hF) f nz).trans (Nat.mul_le_mul_right _ deg))
  have q : (0 : ℚ) < #F := by exact_mod_cast hF
  have tot : #(Fintype.piFinset fun _ : G.edgeSet => F) = #F ^ Fintype.card G.edgeSet := by
    simp [Fintype.card_piFinset]
  rw [tot, div_le_div_iff₀ (by push_cast; positivity) q]
  exact_mod_cast key

end Arche.Lessons.GeneralMatchings.TutteMatrix
