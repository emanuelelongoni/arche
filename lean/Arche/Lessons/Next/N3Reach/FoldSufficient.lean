import Arche.Lessons.Next.N3Reach.FoldNecessary
import Arche.Lessons.Galois.Correspondence

/-! Polygons that can be drawn with folds, steps 4 and 5: calculating with folds, and the chain of
fields with steps of degree 2 and 3. -/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.FoldSufficient

open Module EuclideanGeometry Polynomial IntermediateField
open Arche.Straightedge Arche.Straightedge.Figure
open Arche.Lessons.Constructions.Fold Arche.Lessons.Next.N3Reach.Fold

/-! ### Step 4 -/

/-- The fold of geo.constructions.origami is a crease for the lines `y = -1` and `x = -e`. -/
lemma isCrease_iff (a b e : ℝ) (ℓ : AffineSubspace ℝ Plane) :
    IsCrease !₂[a, 1] 0 1 1 !₂[e, b] 1 0 e ℓ ↔ IsFold a b e ℓ := by
  have h1 (x y : ℝ) : L 0 1 1 x y ↔ y = -1 := by
    unfold L; constructor <;> intro h <;> linarith
  have h2 (x y : ℝ) : L 1 0 e x y ↔ x = -e := by
    unfold L; constructor <;> intro h <;> linarith
  simp only [IsCrease, IsFold, h1, h2]

/-- The real roots of a cubic polynomial: there are only finitely many. -/
lemma roots_finite (a b e : ℝ) : {t : ℝ | t^3 + a*t^2 + b*t + e = 0}.Finite := by
  let p : ℝ[X] := X^3 + C a * X^2 + C b * X + C e
  have m : p.Monic := by unfold p; monicity!
  refine (p.rootSet_finite ℝ).subset fun t ht => mem_rootSet.mpr ⟨m.ne_zero, ?_⟩
  simpa [p] using ht

/-- Step 4. The numbers that can be reached with folds contain the real roots of the polynomials
`T³ + a T² + b T + e` with coefficients that can be reached. -/
theorem cubic_root {a b e t : ℝ} (ha : a ∈ reached) (hb : b ∈ reached) (he : e ∈ reached)
    (ht : t^3 + a*t^2 + b*t + e = 0) : t ∈ reached := by
  by_cases e0 : e = 0
  · -- 0 is a root, and the others satisfy a quadratic equation
    by_cases t0 : t = 0
    · rw [t0]; exact reached.zero_mem
    · refine squareTrick (SharedD.closed rules) reached.one_mem ha hb one_ne_zero ?_
      apply mul_left_cancel₀ t0
      rw [e0] at ht
      linear_combination ht
  -- the marks `P`, `Q` and the lines `g`, `h`
  have P : Drawn (point a 1) := rules.mark ha reached.one_mem
  have Q : Drawn (point e b) := rules.mark he hb
  have g : Drawn (.line 0 1 1) := by simpa using rules.row (reached.neg_mem reached.one_mem)
  have h : Drawn (.line 1 0 e) := by simpa using rules.column (reached.neg_mem he)
  have all := (beloch.1 a b e e0).1
  have fin : {k | IsCrease !₂[a, 1] 0 1 1 !₂[e, b] 1 0 e k}.Finite := by
    simp only [isCrease_iff]
    rw [all]
    exact (roots_finite a b e).image _
  have crease : IsCrease !₂[a, 1] 0 1 1 !₂[e, b] 1 0 e (slopeLine t (-a*t - t^2)) := by
    rw [isCrease_iff]
    exact all.symm.subset (Set.mem_image_of_mem _ ht)
  have line : Drawn (.line t (-1) (-a*t - t^2)) :=
    .fold P Q g h fin crease (.inr (by norm_num)) fun z => by
      rw [mem_slopeLine, L]; constructor <;> intro h <;> linarith
  -- the heights at `x = 0` and `x = 1`
  have atZero : Drawn (point 0 (-a*t - t^2)) :=
    .ll rules.upright line (by norm_num) (by unfold L; ring) (by unfold L; ring)
  have atOne : Drawn (point 1 (t + (-a*t - t^2))) :=
    .ll (rules.column rules.unit) line (by norm_num) (by unfold L; ring) (by unfold L; ring)
  have := rules.subtract (rules.height rules.unit atOne) (rules.height rules.origin atZero)
  rwa [add_sub_cancel_right] at this

/-! ### Step 5 -/

/-- A subgroup with more than one element of a finite commutative group contains a subgroup of
prime index: a greatest proper subgroup. -/
lemma prime_step {G : Type*} [Group G] [Finite G] (comm : ∀ x y : G, x * y = y * x)
    (H : Subgroup G) (ne : H ≠ ⊥) : ∃ J ≤ H, ∃ p : ℕ, p.Prime ∧ Nat.card H = p * Nat.card J := by
  let _ : CommGroup H :=
    { (inferInstance : Group H) with mul_comm := fun x y => Subtype.ext (comm x y) }
  have nt : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr ne
  obtain ⟨K, co, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup H)).resolve_left bot_ne_top
  -- the quotient has no subgroups except itself and the trivial one
  have simple : IsSimpleGroup (H ⧸ K) := by
    have : Nontrivial (H ⧸ K) := QuotientGroup.nontrivial_iff.mpr co.1
    refine ⟨fun S _ => ?_⟩
    have le : K ≤ S.comap (QuotientGroup.mk' K) := by
      intro x hx
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact S.one_mem
    have back := Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) S
    obtain h | h := co.le_iff.mp le
    · right; rw [← back, h, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective K)]
    · left; rw [← back, h, QuotientGroup.map_mk'_self]
  refine ⟨K.map H.subtype, Subgroup.map_subtype_le K, _, IsSimpleGroup.prime_card (α := H ⧸ K), ?_⟩
  rw [Subgroup.card_map_of_injective H.subtype_injective, ← Subgroup.card_eq_card_quotient_mul_card_subgroup]

/-- An element of prime degree 2 or 3 over a field that is contained in the reached numbers. -/
lemma small_step {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] (j : E →ₐ[ℚ] ℝ)
    (N : IntermediateField ℚ E) (hN : ∀ x ∈ N, j x ∈ reached) (x : E)
    (deg : (minpoly N x).natDegree = 2 ∨ (minpoly N x).natDegree = 3) : j x ∈ reached := by
  have mon := (minpoly.monic (IsIntegral.of_finite N x)).coeff_natDegree
  have root := minpoly.aeval N x
  have co (i : ℕ) : j (algebraMap N E ((minpoly N x).coeff i)) ∈ reached :=
    hN _ ((minpoly N x).coeff i).property
  rw [aeval_eq_sum_range] at root
  obtain d | d := deg <;> rw [d] at root mon <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mon, Algebra.smul_def,
      map_one, one_mul, pow_zero, pow_one, mul_one] at root <;>
    replace root := congrArg j root <;>
    simp only [map_add, map_mul, map_pow, map_zero] at root
  · -- adjoin a square root
    exact squareTrick (SharedD.closed rules) reached.one_mem (co 1) (co 0) one_ne_zero
      (by linear_combination root)
  · -- a real root of a cubic polynomial
    exact cubic_root (co 2) (co 1) (co 0) (by linear_combination root)

/-- Step 5 for the field: go down from `⊤` to `⊥` in the Galois group by subgroups of prime index,
and up in the field from `ℚ` to `E`. -/
theorem climb {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    (j : E →ₐ[ℚ] ℝ) {a b : ℕ} (card : finrank ℚ E ∣ 2^a * 3^b) (x : E) : j x ∈ reached := by
  obtain ⟨-, -, anti, -, deg⟩ := Galois.Correspondence.correspondence (K := ℚ) (L := E)
  have comm (s t : E ≃ₐ[ℚ] E) : s * t = t * s := mul_comm' s t
  have go (k : ℕ) : ∀ H : Subgroup (E ≃ₐ[ℚ] E), Nat.card H = k →
      (∀ x ∈ fixedField H, j x ∈ reached) → ∀ x : E, j x ∈ reached := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro H hk all x
      by_cases bot : H = ⊥
      · exact all x (by rw [bot, fixedField_bot]; exact mem_top)
      obtain ⟨J, le, p, pp, hp⟩ := prime_step comm H bot
      have J0 : 0 < Nat.card J := Nat.card_pos
      refine ih (Nat.card J) ?_ J rfl (fun y hy => ?_) x
      · rw [← hk, hp]; nlinarith [pp.two_le]
      by_cases yH : y ∈ fixedField H
      · exact all y yH
      -- the degree of the step is `p`
      have hle : fixedField H ≤ fixedField J := anti le
      have step : finrank (fixedField H) (extendScalars hle) = p := by
        have h1 := finrank_bot_mul_relfinrank hle
        rw [relfinrank_eq_finrank_of_le hle, (deg H).2.2, (deg J).2.2] at h1
        have h2 := H.index_mul_card.trans J.index_mul_card.symm
        rw [hp, ← h1] at h2
        have i0 : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos i0 J0)
        linarith
      -- `p` is 2 or 3
      have p23 : p = 2 ∨ p = 3 := by
        have d : p ∣ 2^a * 3^b := by
          refine dvd_trans ?_ card
          rw [← IsGalois.card_aut_eq_finrank]
          exact (Dvd.intro _ hp.symm).trans H.card_subgroup_dvd_card
        exact ((Nat.Prime.dvd_mul pp).mp d).imp
          (fun h => (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h))
          (fun h => (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (pp.dvd_of_dvd_pow h))
      -- so `y` generates the step
      have int : IsIntegral (fixedField H) y := .of_finite _ y
      have dy : (minpoly (fixedField H) y).natDegree = p := by
        have sub : (fixedField H)⟮y⟯ ≤ extendScalars hle := adjoin_simple_le_iff.mpr hy
        have dv := TowerBasis.obstruction sub
        rw [step, adjoin.finrank int] at dv
        refine ((Nat.dvd_prime pp).mp dv).resolve_left fun one => ?_
        obtain ⟨w, rfl⟩ := minpoly.natDegree_eq_one_iff.mp one
        exact yH w.property
      exact small_step j _ all y (by rwa [dy])
  refine go _ ⊤ rfl (fun x hx => ?_) x
  rw [IsGalois.fixedField_top] at hx
  obtain ⟨q, rfl⟩ := hx
  exact (j.commutes q).symm ▸ reached.algebraMap_mem q

/-- Step 5. If `φ(n) = 2^a 3^b`, the polygon can be drawn with folds. -/
theorem sufficient {n : ℕ} (hn : 3 ≤ n) (h : ∃ a b : ℕ, n.totient = 2^a * 3^b) :
    PolygonDrawn n := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨abel, degree⟩ := FoldNecessary.cosine_field hn
  have fin : FiniteDimensional ℚ (FoldNecessary.M n) := Module.finite_of_finrank_pos (by
    have := Nat.totient_pos.mpr (show 0 < n by omega)
    omega)
  exact climb (FoldNecessary.M n).val (a := a) (b := b)
    (hab ▸ degree ▸ Dvd.intro_left 2 rfl) ⟨_, FoldNecessary.cos_mem n⟩

end Arche.Lessons.Next.N3Reach.FoldSufficient
