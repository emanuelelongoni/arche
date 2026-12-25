import Arche.Lessons.First.W7Symmetry.Roots
import Arche.Lessons.First.W7Symmetry.SharedSigns

/-!
# The product of two signs is the third

Certifies `x.fld.symmetry.three-pairs.solution`: the splitting field `S` in `ℂ` of
`f = (X² - 2)(X² - 3)(X² - 6)` over `ℚ`.
-/

namespace Arche.Lessons.First.W7Symmetry.ThreePairs

open Polynomial IntermediateField W7Embeddings.EgCount W7Extensions

noncomputable section

/-- The polynomial `(X² - 2)(X² - 3)(X² - 6)`. -/
def f : ℚ[X] := (X ^ 2 - C 2) * (X ^ 2 - C 3) * (X ^ 2 - C 6)

/-- The splitting field of `f` in `ℂ`. -/
def S : IntermediateField ℚ ℂ := adjoin ℚ (f.rootSet ℂ)

theorem f_monic : f.Monic :=
  ((monic_X_pow_sub_C _ two_ne_zero).mul (monic_X_pow_sub_C _ two_ne_zero)).mul
    (monic_X_pow_sub_C _ two_ne_zero)

theorem f_degree : f.natDegree = 6 := by
  rw [f, Monic.natDegree_mul ((monic_X_pow_sub_C _ two_ne_zero).mul (monic_X_pow_sub_C _ two_ne_zero))
    (monic_X_pow_sub_C _ two_ne_zero), Monic.natDegree_mul (monic_X_pow_sub_C _ two_ne_zero)
    (monic_X_pow_sub_C _ two_ne_zero), natDegree_X_pow_sub_C, natDegree_X_pow_sub_C,
    natDegree_X_pow_sub_C]

theorem splitting : IsSplittingField ℚ S f :=
  adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

/-- The roots of `X² - d` are the two square roots of `d`. -/
theorem quadratic_roots {E : Type*} [Field E] [Algebra ℚ E] {d : ℚ} {a : E}
    (ha : a ^ 2 = algebraMap ℚ E d) : (X ^ 2 - C d : ℚ[X]).rootSet E = {a, -a} := by
  ext x
  rw [mem_rootSet, and_iff_right (monic_X_pow_sub_C d two_ne_zero).ne_zero]
  simp only [map_sub, map_pow, aeval_X, aeval_C, ← ha, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  rfl

theorem f_roots {E : Type*} [Field E] [Algebra ℚ E] {a b d : E} (ha : a ^ 2 = 2) (hb : b ^ 2 = 3)
    (hd : d ^ 2 = 6) : f.rootSet E = {a, -a} ∪ {b, -b} ∪ {d, -d} := by
  rw [← quadratic_roots (d := 2) (by rw [ha, map_ofNat]),
    ← quadratic_roots (d := 3) (by rw [hb, map_ofNat]),
    ← quadratic_roots (d := 6) (by rw [hd, map_ofNat])]
  ext x
  simp only [Set.mem_union, mem_rootSet, f_monic.ne_zero,
    (monic_X_pow_sub_C _ two_ne_zero).ne_zero, ne_eq, not_false_eq_true, true_and]
  simp only [f, map_mul, mul_eq_zero]

/-- The square root of 6 in `ℚ(√2, √3)`, as the product. -/
def s6 : L := s2 * s3

theorem s6_val : (s6 : ℝ) = √6 := FourNumbers.root6.symm

theorem sq_s6 : s6 ^ 2 = 6 := by
  rw [s6, mul_pow, sq_s2, sq_s3]; norm_num

/-- Since `√6 = √2 √3`, the splitting field is `ℚ(√2, √3)`. -/
theorem same_field : incl.fieldRange = S := by
  have hr := f_roots (E := ℂ) (a := incl s2) (b := incl s3) (d := incl s6)
    (by rw [← map_pow, sq_s2, map_ofNat]) (by rw [← map_pow, sq_s3, map_ofNat])
    (by rw [← map_pow, sq_s6, map_ofNat])
  have mem : f.rootSet ℂ ⊆ incl.fieldRange := by
    rw [hr]
    rintro x (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl))
    exacts [⟨s2, rfl⟩, ⟨-s2, map_neg _ _⟩, ⟨s3, rfl⟩, ⟨-s3, map_neg _ _⟩, ⟨s6, rfl⟩,
      ⟨-s6, map_neg _ _⟩]
  refine le_antisymm ?_ (adjoin_le_iff.mpr mem)
  have : (⊤ : IntermediateField ℚ L) ≤ S.comap incl := by
    rw [← gen_L, adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact subset_adjoin ℚ _ (by rw [hr]; simp)
    · exact subset_adjoin ℚ _ (by rw [hr]; simp)
  rintro _ ⟨x, rfl⟩
  exact this (mem_top (x := x))

/-- `ℚ(√2, √3)`, which lies in `ℝ`, and its copy `S` in `ℂ`. -/
def e : L ≃ₐ[ℚ] S := (AlgEquiv.ofInjectiveField incl).trans (equivOfEq same_field)

theorem e_val (x : L) : (e x : ℂ) = ((x : ℝ) : ℂ) := rfl

/-- The numbers `√2`, `√3`, `√6` in `S`. -/
def q2 : S := e s2
def q3 : S := e s3
def q6 : S := e s6

theorem q6_eq : q6 = q2 * q3 := map_mul e s2 s3
theorem sq_q2 : q2 ^ 2 = 2 := by rw [q2, ← map_pow, sq_s2, map_ofNat]
theorem sq_q3 : q3 ^ 2 = 3 := by rw [q3, ← map_pow, sq_s3, map_ofNat]
theorem sq_q6 : q6 ^ 2 = 6 := by rw [q6, ← map_pow, sq_s6, map_ofNat]

/-- The four automorphisms, one for each pair of signs. -/
theorem all_signs (ε δ : ℤˣ) :
    ∃! σ : S ≃ₐ[ℚ] S, σ q2 = ((ε : ℤ) : S) * q2 ∧ σ q3 = ((δ : ℤ) : S) * q3 := by
  have eqv (σ : L ≃ₐ[ℚ] L) : (σ s2 = ((ε : ℤ) : L) * s2 ∧ σ s3 = ((δ : ℤ) : L) * s3) ↔
      (e.autCongr σ q2 = ((ε : ℤ) : S) * q2 ∧ e.autCongr σ q3 = ((δ : ℤ) : S) * q3) := by
    have h (x : L) (η : ℤˣ) : σ x = ((η : ℤ) : L) * x ↔
        e.autCongr σ (e x) = ((η : ℤ) : S) * e x := by
      have : e.autCongr σ (e x) = e (σ x) := congrArg (fun y => e (σ y)) (e.symm_apply_apply x)
      rw [this, ← e.injective.eq_iff, map_mul, map_intCast]
    exact and_congr (h _ _) (h _ _)
  obtain ⟨σ, hσ, hu⟩ := SharedSigns.all_signs ε δ
  refine ⟨e.autCongr σ, (eqv σ).mp hσ, fun τ hτ => ?_⟩
  obtain ⟨τ, rfl⟩ := e.autCongr.surjective τ
  rw [hu τ ((eqv τ).mpr hτ)]

theorem card : Nat.card (S ≃ₐ[ℚ] S) = 4 := by
  rw [← Nat.card_congr e.autCongr.toEquiv, SharedSigns.card]

/-- `X² - d` has no rational root if `d` is not a square in `ℚ`, so it is irreducible. -/
theorem irreducible {d : ℚ} (hd : ¬ IsSquare d) : Irreducible (X ^ 2 - C d : ℚ[X]) := by
  have hm := monic_X_pow_sub_C d two_ne_zero
  have hn : (X ^ 2 - C d : ℚ[X]).natDegree = 2 := natDegree_X_pow_sub_C _
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hn]) (by rw [hn]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => hd ⟨x, ?_⟩
  have := (mem_roots'.mp hx).2
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at this
  linear_combination -this

/-- Step 1. The orbits are the root sets of the three irreducible factors
(`fld.symmetry.roots`). -/
theorem orbits : (Set.range fun a : f.rootSet S => Set.range fun σ : S ≃ₐ[ℚ] S => σ a) =
    {{q2, -q2}, {q3, -q3}, {q6, -q6}} := by
  have r2 := quadratic_roots (d := 2) (a := q2) (by rw [sq_q2, map_ofNat])
  have r3 := quadratic_roots (d := 3) (a := q3) (by rw [sq_q3, map_ofNat])
  have r6 := quadratic_roots (d := 6) (a := q6) (by rw [sq_q6, map_ofNat])
  rw [((Roots.roots (by rw [f_degree]; norm_num) splitting).2.2.1).2]
  -- two associated polynomials have the same roots
  have assoc {m g : ℚ[X]} (hm : Irreducible m) (hg : Irreducible g) (h : m ∣ g) :
      m.rootSet S = g.rootSet S := by
    obtain ⟨u, rfl⟩ := hm.associated_of_dvd hg h
    ext x
    have hu : aeval x (u : ℚ[X]) ≠ 0 := (u.isUnit.map (aeval x)).ne_zero
    simp [mem_rootSet, hm.ne_zero, hu]
  ext T
  constructor
  · rintro ⟨m, hm, hd, rfl⟩
    rcases hm.prime.dvd_or_dvd hd with hd | hd
    · rcases hm.prime.dvd_or_dvd hd with hd | hd
      · exact Or.inl ((assoc hm (irreducible FourNumbers.ns2) hd).trans r2)
      · exact Or.inr (Or.inl ((assoc hm (irreducible FourNumbers.ns3) hd).trans r3))
    · exact Or.inr (Or.inr ((assoc hm (irreducible FourNumbers.ns6) hd).trans r6))
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, irreducible FourNumbers.ns2, dvd_mul_of_dvd_left (dvd_mul_right _ _) _, r2.symm⟩
    · exact ⟨_, irreducible FourNumbers.ns3, dvd_mul_of_dvd_left (dvd_mul_left _ _) _, r3.symm⟩
    · exact ⟨_, irreducible FourNumbers.ns6, dvd_mul_left _ _, r6.symm⟩

theorem q_ne : q2 ≠ 0 ∧ q3 ≠ 0 ∧ q6 ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa [h] using sq_q2
  · simpa [h] using sq_q3
  · simpa [h] using sq_q6

/-- A nonzero element differs from its negative, so the sign is determined. -/
theorem sign_unique {ε δ : ℤˣ} {x : S} (hx : x ≠ 0) (h : ((ε : ℤ) : S) * x = ((δ : ℤ) : S) * x) :
    ε = δ := by
  have := mul_right_cancel₀ hx h
  exact Units.ext (by exact_mod_cast this)

/-- The three orbits have two elements each and are different, so there are six roots. -/
theorem counts : (f.rootSet S).ncard = 6 ∧
    ({{q2, -q2}, {q3, -q3}, {q6, -q6}} : Set (Set S)).ncard = 3 := by
  obtain ⟨h2, h3, h6⟩ := q_ne
  have ne {x : S} (hx : x ≠ 0) : x ≠ -x := fun h => hx (self_eq_neg.mp h)
  -- the squares 2, 3, 6 are different
  have sq {x y z : S} (h : z ∈ ({x, -x} : Set S)) (h' : z ∈ ({y, -y} : Set S)) :
      x ^ 2 = y ^ 2 := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg.mpr h, ← sq_eq_sq_iff_eq_or_eq_neg.mpr h']
  have h23 : q2 ^ 2 ≠ q3 ^ 2 := by rw [sq_q2, sq_q3]; norm_num
  have h26 : q2 ^ 2 ≠ q6 ^ 2 := by rw [sq_q2, sq_q6]; norm_num
  have h36 : q3 ^ 2 ≠ q6 ^ 2 := by rw [sq_q3, sq_q6]; norm_num
  constructor
  · rw [f_roots sq_q2 sq_q3 sq_q6, Set.ncard_union_eq, Set.ncard_union_eq, Set.ncard_pair (ne h2),
      Set.ncard_pair (ne h3), Set.ncard_pair (ne h6)]
    · exact Set.disjoint_left.mpr fun z h h' => h23 (sq h h')
    · exact Set.disjoint_left.mpr fun z h h' => h.elim (fun h => h26 (sq h h'))
        fun h => h36 (sq h h')
  · have differ {x y : S} (h : x ^ 2 ≠ y ^ 2) : ({x, -x} : Set S) ≠ {y, -y} := fun e =>
      h (sq (z := x) (by simp) (e ▸ by simp))
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair (differ h36)]
    rintro (h | h)
    exacts [differ h23 h, differ h26 h]

/-- Step 2. `σ(√6) = σ(√2) σ(√3) = εδ √6`. -/
theorem third_sign {σ : S ≃ₐ[ℚ] S} {ε δ : ℤˣ} (h2 : σ q2 = ((ε : ℤ) : S) * q2)
    (h3 : σ q3 = ((δ : ℤ) : S) * q3) : σ q6 = (((ε * δ : ℤˣ) : ℤ) : S) * q6 := by
  rw [q6_eq, map_mul, h2, h3, Units.val_mul, Int.cast_mul]
  ring

/-- `x.fld.symmetry.three-pairs.solution`, for the splitting field `S` in `ℂ`. -/
theorem three_pairs :
    -- the field and the six roots
    (IsSplittingField ℚ S f ∧ S = ℚ⟮((√2 : ℝ) : ℂ), ((√3 : ℝ) : ℂ)⟯ ∧
      (q2 : ℂ) = (√2 : ℝ) ∧ (q3 : ℂ) = (√3 : ℝ) ∧ (q6 : ℂ) = (√6 : ℝ) ∧
      f.rootSet S = {q2, -q2} ∪ {q3, -q3} ∪ {q6, -q6} ∧ (f.rootSet S).ncard = 6) ∧
    -- (a) four elements and three orbits
    (Nat.card (S ≃ₐ[ℚ] S) = 4 ∧
      (Set.range fun a : f.rootSet S => Set.range fun σ : S ≃ₐ[ℚ] S => σ a) =
        {{q2, -q2}, {q3, -q3}, {q6, -q6}} ∧
      ({{q2, -q2}, {q3, -q3}, {q6, -q6}} : Set (Set S)).ncard = 3) ∧
    -- (b) each automorphism is described by three signs
    ((∀ σ : S ≃ₐ[ℚ] S, ∃! t : ℤˣ × ℤˣ × ℤˣ, σ q2 = ((t.1 : ℤ) : S) * q2 ∧
        σ q3 = ((t.2.1 : ℤ) : S) * q3 ∧ σ q6 = ((t.2.2 : ℤ) : S) * q6) ∧
      (∀ ε δ : ℤˣ, ∃! σ : S ≃ₐ[ℚ] S, σ q2 = ((ε : ℤ) : S) * q2 ∧ σ q3 = ((δ : ℤ) : S) * q3) ∧
      -- the triples that occur
      {t : ℤˣ × ℤˣ × ℤˣ | ∃ σ : S ≃ₐ[ℚ] S, σ q2 = ((t.1 : ℤ) : S) * q2 ∧
        σ q3 = ((t.2.1 : ℤ) : S) * q3 ∧ σ q6 = ((t.2.2 : ℤ) : S) * q6} =
          {t | ∃ ε δ : ℤˣ, t = (ε, δ, ε * δ)} ∧
      -- the equation, and that it forbids exactly the other four triples
      q2 * q3 - q6 = 0 ∧
      (∀ t : ℤˣ × ℤˣ × ℤˣ, (((t.1 : ℤ) : S) * q2) * (((t.2.1 : ℤ) : S) * q3) -
        ((t.2.2 : ℤ) : S) * q6 = 0 ↔ ∃ ε δ : ℤˣ, t = (ε, δ, ε * δ)) ∧
      {t : ℤˣ × ℤˣ × ℤˣ | ¬ ∃ ε δ : ℤˣ, t = (ε, δ, ε * δ)}.ncard = 4) := by
  obtain ⟨n2, n3, n6⟩ := q_ne
  have signs (σ : S ≃ₐ[ℚ] S) :
      ∃ ε δ : ℤˣ, σ q2 = ((ε : ℤ) : S) * q2 ∧ σ q3 = ((δ : ℤ) : S) * q3 := by
    have sgn {x y : S} (h : x ^ 2 = y ^ 2) : ∃ ε : ℤˣ, x = ((ε : ℤ) : S) * y := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
      exacts [⟨1, by simp [h]⟩, ⟨-1, by simp [h]⟩]
    obtain ⟨ε, hε⟩ := sgn (x := σ q2) (y := q2) (by rw [← map_pow, sq_q2, map_ofNat])
    obtain ⟨δ, hδ⟩ := sgn (x := σ q3) (y := q3) (by rw [← map_pow, sq_q3, map_ofNat])
    exact ⟨ε, δ, hε, hδ⟩
  refine ⟨⟨splitting, ?_, rfl, rfl, by rw [q6, e_val, s6_val], f_roots sq_q2 sq_q3 sq_q6, counts.1⟩,
    ⟨card, orbits, counts.2⟩, fun σ => ?_, all_signs, ?_, by rw [q6_eq, sub_self], fun t => ?_, ?_⟩
  · rw [← same_field, AlgHom.fieldRange_eq_map, ← gen_L, adjoin_map, Set.image_pair]
    rfl
  · obtain ⟨ε, δ, h2, h3⟩ := signs σ
    refine ⟨(ε, δ, ε * δ), ⟨h2, h3, third_sign h2 h3⟩, ?_⟩
    rintro ⟨a, b, d⟩ ⟨h2', h3', h6'⟩
    exact Prod.ext (sign_unique n2 (h2'.symm.trans h2)) (Prod.ext
      (sign_unique n3 (h3'.symm.trans h3))
      (sign_unique n6 (h6'.symm.trans (third_sign h2 h3))))
  · ext ⟨a, b, d⟩
    constructor
    · rintro ⟨σ, h2, h3, h6⟩
      exact ⟨a, b, Prod.ext rfl (Prod.ext rfl
        (sign_unique n6 (h6.symm.trans (third_sign h2 h3))))⟩
    · rintro ⟨ε, δ, h⟩
      obtain ⟨σ, ⟨h2, h3⟩, -⟩ := all_signs ε δ
      cases h
      exact ⟨σ, h2, h3, third_sign h2 h3⟩
  · obtain ⟨a, b, d⟩ := t
    have key : (((a : ℤ) : S) * q2) * (((b : ℤ) : S) * q3) = (((a * b : ℤˣ) : ℤ) : S) * q6 := by
      rw [q6_eq, Units.val_mul, Int.cast_mul]; ring
    simp only [key, sub_eq_zero]
    constructor
    · intro h
      exact ⟨a, b, by rw [sign_unique n6 h]⟩
    · rintro ⟨ε, δ, h⟩
      cases h
      rfl
  · rw [Set.ncard_eq_toFinset_card']
    decide

end

end Arche.Lessons.First.W7Symmetry.ThreePairs
