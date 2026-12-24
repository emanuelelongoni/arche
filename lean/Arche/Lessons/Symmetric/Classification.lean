import Arche.Lessons.Symmetric.Standard
import Arche.Lessons.Symmetric.Rational
import Arche.Lessons.Symmetric.Multiplicity

/-!
# The irreducible representations of the symmetric groups

Certificate of `grp.symmetric.classification.proof`. A partition is a Young diagram with `n` boxes,
`srep K a` is the representation on the Specht module spanned by the polytabloids of all numberings
of the diagram `a` (`Shared.lean`), and `f a` counts the standard tableaux.
-/
namespace Arche.Lessons.Symmetric.Classification
open Arche.Lessons.Symmetric.Standard Arche.Lessons.Symmetric.Rational
open Arche.Lessons.Symmetric.Submodule Arche.Lessons.Symmetric.Shared Finset Module
open Arche.Lessons.TableauxAndPaths.Tableaux (Y Shape f)
open Representation (IsIrreducible IntertwiningMap)
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {n : ℕ}

section Dominance
variable (K : Type) [Field K]

/-- `grp.symmetric.submodule`, part (a), for a tabloid given by its row function. -/
lemma dominance' (t : Numbering n) {r : Row n} (h : alt K t r ≠ 0) (i : ℕ) :
    #(topRows r i) ≤ #(topRows t.row i) := by
  rw [count t r, count t t.row]
  exact sum_le_sum fun j _ => capacity (separated K h) i j

/-- The polytabloid is `k_t` applied to the tabloid. -/
lemma poly_eq_k (t : Numbering n) : poly K t = k K t (Finsupp.single t.row 1) := by
  rw [Submodule.expand, Finsupp.linearCombination_single, one_smul]
  rfl

/-- `k_t` commutes with homomorphisms. -/
lemma k_comm (t : Numbering n) (g : V K n →ₗ[K] V K n)
    (h : ∀ p x, g (act K p x) = act K p (g x)) (x : V K n) : g (k K t x) = k K t (g x) := by
  simp only [k, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
  exact sum_congr rfl fun p _ => by rw [LinearEquiv.coe_toLinearMap, h]
end Dominance

variable (K : Type) [Field K] [CharZero K]

/-! ### The splitting of the tabloid module by the form -/

lemma restrict_inj (a : Shape n) : Function.Injective
    (((form K).compl₂ (inc K a)).comp (inc K a) : Sp K a →ₗ[K] Sp K a →ₗ[K] K) := by
  rw [injective_iff_map_eq_zero]
  intro x h
  apply inc_inj K a
  rw [map_zero]
  refine S_perp K a (inc_mem K x) fun y hy => ?_
  exact LinearMap.congr_fun h (ofS K y hy)

/-- The projection onto the Specht module along the perpendicular space. -/
def proj (a : Shape n) : V K n →ₗ[K] Sp K a :=
  (LinearEquiv.ofInjectiveOfFinrankEq _ (restrict_inj K a)
    (Subspace.dual_finrank_eq (K := K) (V := Sp K a)).symm).symm.toLinearMap.comp
    ((form K).compl₂ (inc K a))

lemma proj_form (a : Shape n) (x : V K n) (y : Sp K a) :
    form K (inc K a (proj K a x)) (inc K a y) = form K x (inc K a y) := by
  have := (LinearEquiv.ofInjectiveOfFinrankEq _ (restrict_inj K a)
    (Subspace.dual_finrank_eq (K := K) (V := Sp K a)).symm).apply_symm_apply
    ((form K).compl₂ (inc K a) x)
  exact LinearMap.congr_fun this y

lemma proj_unique (a : Shape n) {x : V K n} {z : Sp K a}
    (h : ∀ y : Sp K a, form K (inc K a z) (inc K a y) = form K x (inc K a y)) : proj K a x = z := by
  apply restrict_inj K a
  ext y
  exact (proj_form K a x y).trans (h y).symm

lemma proj_inc (a : Shape n) (z : Sp K a) : proj K a (inc K a z) = z :=
  proj_unique K a fun _ => rfl

lemma proj_act (a : Shape n) (p : G n) (x : V K n) :
    proj K a (act K p x) = srep K a p (proj K a x) := by
  apply proj_unique
  intro y
  have e : inc K a y = act K p (inc K a (srep K a p⁻¹ y)) := by
    rw [inc_srep, ← act_mul, mul_inv_cancel, act_one]
  rw [inc_srep, e, form_act, form_act, proj_form]

/-! ### Step 1 -/

lemma nontrivial_Sp (a : Shape n) : Nontrivial (Sp K a) := by
  obtain ⟨t, h⟩ := fills_ex a
  refine ⟨pt K h, 0, fun e => poly_ne K t ?_⟩
  rw [← inc_pt K h, e, map_zero]

/-- `grp.symmetric.classification.proof`, step 1. -/
theorem irreducible (a : Shape n) : IsIrreducible (srep K a) := by
  have := nontrivial_Sp K a
  have nt : Nontrivial (Subrepresentation (srep K a)) :=
    ⟨⊥, ⊤, fun h => (bot_ne_top : (⊥ : Submodule K (Sp K a)) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)⟩
  refine { eq_bot_or_eq_top := fun U => ?_ }
  obtain ⟨t, ht⟩ := fills_ex a
  let W : Submodule K (V K n) := U.toSubmodule.map (inc K a)
  have shape : ∀ x ∈ W, ∀ r ∈ (x : V K n).support, Same t r := by
    rintro _ ⟨x, _, rfl⟩ r hr
    exact (tabloid_iff ht r).mpr ((mem_M K).mp (S_le_M K a (inc_mem K x)) r hr)
  have stable : ∀ p x, x ∈ W → act K p x ∈ W := by
    rintro p _ ⟨x, hx, rfl⟩
    exact ⟨srep K a p x, U.apply_mem_toSubmodule p hx, rfl⟩
  rcases (james K t).2.2 W shape stable with h | h
  · right
    apply Subrepresentation.toSubmodule_injective
    refine Submodule.eq_top_iff'.mpr fun x => ?_
    obtain ⟨y, hy, e⟩ := h (by rw [← S_eq K ht]; exact inc_mem K x : inc K a x ∈ specht K t)
    rwa [← inc_inj K a e]
  · left
    apply Subrepresentation.toSubmodule_injective
    refine (Submodule.eq_bot_iff _).mpr fun x hx => inc_inj K a ?_
    rw [map_zero]
    refine S_perp K a (inc_mem K x) fun y hy => ?_
    rw [← form_eq]
    exact h _ ⟨x, hx, rfl⟩ y (by rwa [← S_eq K ht])

/-! ### Step 2 -/

/-- A homomorphism from `S^a` to a space of row functions is extended by `0`. Its value on `e_t` is
`k_t` applied to a vector of the target. -/
lemma value (a : Shape n) {t : Numbering n} (ht : Fills t a) (g : Sp K a →ₗ[K] V K n)
    (hg : ∀ p x, g (srep K a p x) = act K p (g x)) :
    g (pt K ht) = k K t (g (proj K a (Finsupp.single t.row 1))) := by
  have := k_comm K t (g.comp (proj K a)) (fun p x => by
    rw [LinearMap.comp_apply, proj_act, hg]; rfl) (Finsupp.single t.row 1)
  rw [← poly_eq_k, LinearMap.comp_apply, ← inc_pt K ht, proj_inc] at this
  exact this

lemma ne_on_pt (a : Shape n) {t : Numbering n} (ht : Fills t a) (g : Sp K a →ₗ[K] V K n)
    (hg : ∀ p x, g (srep K a p x) = act K p (g x)) (ne : g ≠ 0) : g (pt K ht) ≠ 0 := by
  intro z
  apply ne
  ext1 x
  have : Submodule.span K (Set.range fun p : G n => srep K a p (pt K ht)) ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    change g (srep K a p (pt K ht)) = 0
    rw [hg, z, map_zero]
  exact this (span_pt K ht x)

/-- A nonzero homomorphism gives a tabloid of the target that `k_t` does not send to `0`. -/
lemma tabloid_ex (a : Shape n) {t : Numbering n} (ht : Fills t a) (g : Sp K a →ₗ[K] V K n)
    (hg : ∀ p x, g (srep K a p x) = act K p (g x)) (ne : g ≠ 0) :
    ∃ r ∈ (g (proj K a (Finsupp.single t.row 1))).support, alt K t r ≠ 0 := by
  by_contra! no
  apply ne_on_pt K a ht g hg ne
  rw [value K a ht g hg, Submodule.expand, Finsupp.linearCombination_apply]
  refine sum_eq_zero fun r hr => ?_
  change _ • alt K t r = 0
  rw [no r hr, smul_zero]

/-- A nonzero homomorphism from `S^a` to `S^b` forces the dominance of `a` over `b`. -/
lemma hom_top {a b : Shape n} (φ : (srep K a).IntertwiningMap (srep K b)) (ne : φ ≠ 0) (i : ℕ) :
    top b i ≤ top a i := by
  obtain ⟨t, ht⟩ := fills_ex a
  obtain ⟨r, hr, h⟩ := tabloid_ex K a ht ((inc K b).comp φ.toLinearMap)
    (fun p x => by
      change inc K b (φ (srep K a p x)) = act K p (inc K b (φ x))
      rw [φ.isIntertwining, inc_srep])
    (fun z => ne (by
      ext x
      exact inc_inj K b ((LinearMap.congr_fun z x).trans (map_zero _).symm)))
  have tr := (mem_M K).mp (S_le_M K b (inc_mem K _)) r hr
  rw [← tr i, ← top_fills ht]
  exact dominance' K t h i

/-- `grp.symmetric.classification.proof`, step 2. -/
theorem distinct {a b : Shape n} (h : Nonempty ((srep K a).Equiv (srep K b))) : a = b := by
  obtain ⟨φ⟩ := h
  have ne {a b : Shape n} (φ : (srep K a).Equiv (srep K b)) : φ.toIntertwiningMap ≠ 0 := by
    intro z
    have := nontrivial_Sp K a
    obtain ⟨x, hx⟩ := exists_ne (0 : Sp K a)
    apply hx
    rw [← φ.symm_apply_apply x]
    have : φ x = 0 := congrArg (fun g : (srep K a).IntertwiningMap (srep K b) => g x) z
    rw [this, map_zero]
  exact shape_ext fun i =>
    le_antisymm (hom_top K _ (ne φ.symm) i) (hom_top K _ (ne φ) i)

/-! ### Step 3 -/

/-- In `e_t` the tabloid of a standard `t` is the largest one: compare the rows of the largest
number whose row is different. -/
lemma drops {t : Numbering n} (ht : Std t) (p : G n) (hp : p ∈ C t) (ne : p ≠ 1) :
    toColex (relabel p t.row) < toColex t.row := by
  let moved := univ.filter fun i => p⁻¹ i ≠ i
  have someMoved : moved.Nonempty := by
    by_contra h
    apply ne
    apply inv_eq_one.mp
    apply Equiv.ext; intro i
    exact by_contra fun a => h ⟨i, mem_filter.mpr ⟨mem_univ _, a⟩⟩
  let j := moved.max' someMoved
  have changed := (mem_filter.mp (max'_mem moved someMoved)).2
  have fixed (i : Fin n) (hi : j < i) : p⁻¹ i = i := by
    by_contra h
    exact hi.not_ge (le_max' moved i (mem_filter.mpr ⟨mem_univ _, h⟩))
  have earlier : p⁻¹ j < j := by
    apply lt_of_le_of_ne _ changed
    exact le_of_not_gt fun h => changed (p⁻¹.injective (fixed _ h))
  refine ⟨j, fun i hi => congrArg t.row (fixed i hi), ?_⟩
  change t.row (p⁻¹ j) < t.row j
  by_contra! le
  exact earlier.not_ge (std_mono ht le (colMem.mp (invCol hp) j).ge)

lemma row_inj {a : Shape n} : Function.Injective fun t : StdTab a => t.val.row := by
  intro t s e
  apply Subtype.ext
  have e : t.val.row = s.val.row := e
  -- the place in the row is the number of smaller labels in this row
  have place {t : StdTab a} (x : Fin n) :
      t.val.col x = #{y : Fin n | t.val.row y = t.val.row x ∧ y < x} := by
    have : #(range (t.val.col x)) = #{y : Fin n | t.val.row y = t.val.row x ∧ y < x} := by
      symm
      refine card_bij (fun y _ => t.val.col y) ?_ ?_ ?_
      · intro y hy
        obtain ⟨_, h, l⟩ := mem_filter.mp hy
        rw [mem_range]
        by_contra! g
        exact l.not_ge (std_mono t.property.2 h.ge g)
      · intro y hy z hz g
        exact t.val.unique y z ((mem_filter.mp hy).2.1.trans (mem_filter.mp hz).2.1.symm) g
      · intro j hj
        obtain ⟨y, h, g⟩ := t.val.down x _ j le_rfl (mem_range.mp hj).le
        exact ⟨y, mem_filter.mpr ⟨mem_univ _, h, t.property.2.1 y x h (by
          rw [g]; exact mem_range.mp hj)⟩, g⟩
    rwa [card_range] at this
  refine ext_num (funext fun x => Prod.ext (congrFun e x) ?_)
  change t.val.col x = s.val.col x
  rw [place x, place x, e]

lemma leading {a : Shape n} (t u : StdTab a) (h : toColex u.val.row ≤ toColex t.val.row) :
    poly K u.val t.val.row = if u = t then 1 else 0 := by
  unfold poly alt
  rw [sum_apply, sum_eq_single (1 : G n)]
  · rw [relabel_one, Finsupp.single_apply]
    have eq : t.val.row = u.val.row ↔ u = t := eq_comm.trans row_inj.eq_iff
    simp only [eq, ε, Equiv.Perm.sign_one, Units.val_one, Int.cast_one]
  · intro p hp ne
    have d := (drops u.property.2 p hp ne).trans_le h
    exact Finsupp.single_eq_of_ne fun e => d.ne (congrArg toColex e.symm)
  · exact fun h => absurd (one_mem_C _) h

/-- `grp.symmetric.classification.proof`, step 3. In a relation the coefficient of the polytabloid
with the largest tabloid is `0`. -/
theorem independent (a : Shape n) :
    LinearIndependent K fun t : StdTab a => pt K t.property.1 := by
  apply LinearIndependent.of_comp (inc K a)
  rw [linearIndependent_iff']
  intro s c rel i hi
  by_contra ne
  let active := s.filter fun t => c t ≠ 0
  obtain ⟨t, ht, largest⟩ := exists_max_image active (fun u => toColex u.val.row)
    ⟨i, mem_filter.mpr ⟨hi, ne⟩⟩
  have eq := congrArg (fun x : V K n => x t.val.row) rel
  simp only [Function.comp_apply, inc_pt, sum_apply, smul_apply, smul_eq_mul, zero_apply] at eq
  rw [sum_eq_single_of_mem t (mem_filter.mp ht).1, leading K t t le_rfl] at eq
  · exact (mem_filter.mp ht).2 (by simpa using eq)
  · intro u hu diff
    by_cases hz : c u = 0
    · simp [hz]
    rw [leading K t u (largest u (mem_filter.mpr ⟨hu, hz⟩)), ite_eq_right diff, mul_zero]

/-! ### Step 4 -/

lemma dim_ge (a : Shape n) : f a ≤ finrank K (Sp K a) := by
  rw [← card_std a]
  exact (independent K a).fintype_card_le_finrank

lemma card_G : Nat.card (G n) = n.factorial := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Over an algebraically closed field Schur's lemma counts the endomorphisms. -/
lemma end_closed [IsAlgClosed K] (a : Shape n) :
    finrank K ((srep K a).IntertwiningMap (srep K a)) = 1 := by
  have := irreducible K a
  have h := LinearEquiv.finrank_eq (LinearEquiv.ofBijective
    (Algebra.linearMap K ((srep K a).IntertwiningMap (srep K a)))
    IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed)
  rw [← h, finrank_self]

/-- `n! ≥ ∑ (dim S^a)² ≥ ∑ (f a)² = n!` over an algebraically closed field. -/
lemma dim_closed [IsAlgClosed K] (a : Shape n) : finrank K (Sp K a) = f a := by
  have le := Multiplicity.squares_le (fun a : Shape n => srep K a) (irreducible K)
    (end_closed K) (fun _ _ => distinct K)
  rw [card_G, ← Arche.Lessons.TableauxAndPaths.SquareSumGrowth.squareSum n] at le
  by_contra ne
  apply le.not_gt
  exact sum_lt_sum (fun b _ => Nat.pow_le_pow_left (dim_ge K b) 2)
    ⟨a, mem_univ _, Nat.pow_lt_pow_left (lt_of_le_of_ne (dim_ge K a) (Ne.symm ne)) two_ne_zero⟩

/-- The dimension over every field, since `S^a` has a basis over the rational numbers. -/
theorem dim (a : Shape n) : finrank K (Sp K a) = f a := by
  rw [finrank_Sp, ← finrank_Sp (AlgebraicClosure K), dim_closed]

/-- The numbers of homomorphisms between Specht modules do not change if the field is enlarged. -/
lemma hom_up (a b : Shape n) : finrank K ((srep K a).IntertwiningMap (srep K b)) =
    finrank ℚ ((srep ℚ a).IntertwiningMap (srep ℚ b)) := by
  have h : (finrank K ((srep K a).IntertwiningMap (srep K b)) : K) =
      algebraMap ℚ K (finrank ℚ ((srep ℚ a).IntertwiningMap (srep ℚ b)) : ℚ) := by
    rw [← Induction.Support.pr_char, ← Induction.Support.pr_char]
    unfold Induction.Support.pr
    simp only [char_up K, map_mul, map_inv₀, map_natCast, map_sum]
  rw [map_natCast] at h
  exact_mod_cast h

/-- Only the scalars are endomorphisms of a Specht module, over every field. -/
theorem end_one (a : Shape n) : finrank K ((srep K a).IntertwiningMap (srep K a)) = 1 := by
  rw [hom_up, ← hom_up (AlgebraicClosure K), end_closed]

/-- `grp.symmetric.classification.proof`, step 4. Nothing is left. -/
theorem exhausted {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (σ : Representation K (G n) W) (h : IsIrreducible σ) :
    ∃ a : Shape n, Nonempty ((srep K a).Equiv σ) := by
  refine Multiplicity.complete (fun a : Shape n => srep K a) (irreducible K) (end_one K)
    (fun _ _ => distinct K) ?_ σ
  simp only [dim K]
  rw [card_G, Arche.Lessons.TableauxAndPaths.SquareSumGrowth.squareSum]

/-- The standard polytabloids are a basis. -/
lemma std_span (a : Shape n) :
    Submodule.span K (Set.range fun t : StdTab a => pt K t.property.1) = ⊤ :=
  (independent K a).span_eq_top_of_card_eq_finrank' (by rw [card_std, dim])

/-- **`grp.symmetric.classification.proof`.** Let `K` be a field of characteristic `0`. The Specht
modules of the diagrams with `n` boxes are irreducible, no two of them are isomorphic, and every
irreducible representation of `S_n` of finite dimension is isomorphic to one of them. The dimension
of `S^a` is the number of the standard tableaux of the shape `a`, and the vectors `e_t` for the
standard tableaux `t` are a basis. -/
theorem classification (n : ℕ) :
    (∀ a : Shape n, IsIrreducible (srep K a)) ∧
    (∀ a b : Shape n, a ≠ b → ¬ Nonempty ((srep K a).Equiv (srep K b))) ∧
    (∀ {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (σ : Representation K (G n) W), IsIrreducible σ →
      ∃ a : Shape n, Nonempty (σ.Equiv (srep K a))) ∧
    ∀ a : Shape n, finrank K (S K a) = Fintype.card (StdTab a) ∧
      LinearIndependent K (fun t : StdTab a => poly K t.val) ∧
      Submodule.span K (Set.range fun t : StdTab a => poly K t.val) = S K a := by
  refine ⟨irreducible K, fun a b ne h => ne (distinct K h), fun σ h => ?_, fun a => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨a, ⟨e⟩⟩ := exhausted K σ h
    exact ⟨a, ⟨e.symm⟩⟩
  · rw [card_std]
    exact dim K a
  · exact (independent K a).map' (inc K a) (LinearMap.ker_eq_bot.mpr (inc_inj K a))
  · have := congrArg (Submodule.map (inc K a)) (std_span K a)
    rw [Submodule.map_span, Submodule.map_top, inc_range, ← Set.range_comp] at this
    exact this

end
end Arche.Lessons.Symmetric.Classification
