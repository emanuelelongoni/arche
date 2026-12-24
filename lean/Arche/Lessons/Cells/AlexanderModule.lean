import Arche.Lessons.Knots.Colouring

/-! `top.knots.alexander.proof`, steps 1 and 2: the module of a diagram, its invariance under
Reidemeister's moves (in the model of `Knots.Diagram`), and the ideal of the minors of size `r-1`. -/

set_option autoImplicit false

namespace Arche.Lessons.Cells.AlexanderModule
open Arche.Lessons.Knots Diagram Colouring
open scoped LaurentPolynomial
open LaurentPolynomial (T)

abbrev Λ := ℤ[T;T⁻¹]
/-- The variable. -/
noncomputable abbrev t : Λ := T 1
lemma t_inv : (T (-1) : Λ) * t = 1 := by rw [← LaurentPolynomial.T_add]; simp

section laws
variable {M : Type} [AddCommGroup M] [Module Λ M]

/-- `T_x(y) = ty + (1-t)x` at a positive crossing and its inverse at a negative one. -/
noncomputable def op (s : Bool) (x y : M) : M :=
  if s then t • y + (1 - t) • x else (T (-1) : Λ) • (y - (1 - t) • x)

lemma op_true (x y : M) : op true x y = t • y + (1 - t) • x := rfl
lemma op_false (x y : M) : op false x y = (T (-1) : Λ) • (y - (1 - t) • x) := rfl

lemma op_false_iff (x y z : M) : op false x y = z ↔ y = t • z + (1 - t) • x := by
  rw [op_false]
  constructor
  · rintro rfl
    rw [smul_smul, mul_comm, t_inv, one_smul, sub_add_cancel]
  · rintro rfl
    rw [add_sub_cancel_right, smul_smul, t_inv, one_smul]

lemma op_sub (s : Bool) (x y z : M) : op s x y - op s x z = (if s then t else T (-1) : Λ) • (y - z) := by
  cases s
  · simp only [op_false, Bool.false_eq_true, ite_false, ← smul_sub]; congr 1; abel
  · simp only [op_true, ite_true, smul_sub]; abel

lemma op_self (s : Bool) (x : M) : op s x x = x := by
  cases s
  · rw [op_false_iff, ← add_smul]; simp
  · rw [op_true, ← add_smul]; simp

/-- Step 1. The rule `T_x T_y T_x⁻¹ = T_(T_x(y))`: both sides are affine maps with the same factor and
the same fixed point. -/
theorem rules : Laws (op (M := M)) where
  one := op_self
  two := by
    intro s x y
    cases s
    · change op true x (op false x y) = y
      exact ((op_false_iff x y _).mp rfl).symm
    · change op false x (op true x y) = y
      exact (op_false_iff x _ y).mpr rfl
  three := by
    intro s r x y z
    -- compare both sides with the common fixed point `T_x(y)`
    have a : op r (op s x y) (op s x z) - op s x y =
        (if r then t else T (-1) : Λ) • (op s x z - op s x y) := by
      conv_lhs => rw [← op_self r (op s x y)]
      rw [op_self r (op s x y)]
      nth_rw 2 [← op_self r (op s x y)]
      rw [op_sub]
    have b : op s x (op r y z) - op s x y = (if r then t else T (-1) : Λ) • (op s x z - op s x y) := by
      rw [op_sub]
      nth_rw 2 [← op_self r y]
      rw [op_sub, op_sub, smul_comm]
    exact sub_left_injective (a.trans b.symm)
end laws

variable {A B : Type}

/-- The relations at the crossings, `z = ty+(1-t)x` and `y = tz+(1-t)x`; for a patch with inner
underpasses the relation between its ends. -/
noncomputable def words {M : Type} [AddCommGroup M] [Module Λ M] (f : A → M) : Patch A → List M
  | .straight x y => [f x.label - f y.label]
  | .cross s x y z => [if s then f z.label - (t • f y.label + (1 - t) • f x.label)
      else f y.label - (t • f z.label + (1 - t) • f x.label)]
  | .curl s x z => [op s (f x.label) (f x.label) - f z.label]
  | .pair s x y z => [op (!s) (f x.label) (op s (f x.label) (f y.label)) - f z.label]
  | .slide b s r x y z v w =>
    let i := op s (f x.label) (f y.label)
    let j := if b then op r i (op s (f x.label) (f z.label))
      else op s (f x.label) (op r (f y.label) (f z.label))
    [i - f v.label, j - f w.label]

noncomputable abbrev free (a : A) : A →₀ Λ := Finsupp.single a 1
def rels (D : Code A) : Set (A →₀ Λ) := {r | ∃ p ∈ D, r ∈ words free p}

/-- The module `A(D)`: one generator for each arc, with the relations of the crossings. -/
abbrev Mod (D : Code A) := (A →₀ Λ) ⧸ Submodule.span Λ (rels D)
noncomputable def gen (D : Code A) (a : A) : Mod D := Submodule.Quotient.mk (free a)

section
variable {M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]

lemma map_op (F : M →ₗ[Λ] N) (s : Bool) (x y : M) : F (op s x y) = op s (F x) (F y) := by
  cases s <;> simp [op_true, op_false]

theorem rel_iff (D : Code A) (F : (A →₀ Λ) →ₗ[Λ] M) :
    (∀ r ∈ rels D, F r = 0) ↔ Valid op D (F ∘ free) := by
  have one (p : Patch A) : (∀ r ∈ words free p, F r = 0) ↔ holds op (F ∘ free) p := by
    cases p with
    | cross s x y z =>
      cases s
      · simp only [words, holds, List.mem_singleton, forall_eq, op_false_iff, Bool.false_eq_true,
          ite_false, map_sub, map_add, map_smul, sub_eq_zero, Function.comp_apply]
      · simp only [words, holds, List.mem_singleton, forall_eq, op_true,
          ite_true, map_sub, map_add, map_smul, sub_eq_zero, Function.comp_apply]
        exact eq_comm
    | slide b s r x y z v w =>
      cases b <;> simp [words, holds, map_op, sub_eq_zero]
    | _ => simp [words, holds, map_op, sub_eq_zero]
  rw [Valid]
  simp only [← one]
  exact ⟨fun h p hp r hr => h r ⟨p, hp, hr⟩, fun h r ⟨p, hp, hr⟩ => h p hp r hr⟩

theorem sound {D : Code A} (F : Mod D →ₗ[Λ] M) : Valid op D (F ∘ gen D) :=
  (rel_iff D (F ∘ₗ Submodule.mkQ _)).mp fun r hr => by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hr), map_zero]

noncomputable def lift {D : Code A} (f : A → M) (h : Valid op D f) : Mod D →ₗ[Λ] M :=
  Submodule.liftQ _ (Finsupp.linearCombination Λ f) (Submodule.span_le.mpr
    ((rel_iff D (Finsupp.linearCombination Λ f)).mpr (by simpa [Function.comp_def] using h)))

@[simp] theorem lift_gen {D : Code A} (f : A → M) (h : Valid op D f) (a : A) :
    lift f h (gen D a) = f a := by
  change Finsupp.linearCombination Λ f (free a) = _
  simp

theorem generators (D : Code A) : Valid op D (gen D) := sound LinearMap.id

theorem hom_ext {D : Code A} {F G : Mod D →ₗ[Λ] M} (h : ∀ a, F (gen D a) = G (gen D a)) : F = G := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_)
  exact h a
end

/-- Express the generators inside a disc by those of the arcs that enter. -/
theorem eliminate {D : Code A} {E : Code B} (i : A → B)
    (e : ∀ (M : Type) [AddCommGroup M] [Module Λ M], Sol (op (M := M)) E ≃ Sol op D)
    (proj : ∀ (M : Type) [AddCommGroup M] [Module Λ M] (f : Sol (op (M := M)) E),
      (e M f).val = f.val ∘ i) : Nonempty (Mod D ≃ₗ[Λ] Mod E) := by
  let a := e (Mod E) ⟨gen E, generators E⟩
  let b := (e (Mod D)).symm ⟨gen D, generators D⟩
  let u := lift a.val a.property
  let v := lift b.val b.property
  have hu (x) : u (gen D x) = gen E (i x) := by
    rw [show u (gen D x) = a.val x from lift_gen .., show a.val = _ from proj _ _]; rfl
  have hv (x) : v (gen E (i x)) = gen D x := by
    rw [show v (gen E (i x)) = b.val (i x) from lift_gen ..]
    change (b.val ∘ i) x = _
    rw [← proj _ b]
    simp [b]
  have vu : v ∘ₗ u = LinearMap.id := hom_ext fun x => (congrArg v (hu x)).trans (hv x)
  have uv : u ∘ₗ v = LinearMap.id := by
    let c : Sol op E := ⟨(u ∘ₗ v) ∘ gen E, sound _⟩
    have eq : c = ⟨gen E, generators E⟩ := by
      apply (e _).injective
      apply Subtype.ext
      rw [proj, proj]
      funext x
      exact (congrArg u (hv x)).trans (hu x)
    exact hom_ext fun x => congrFun (congrArg Subtype.val eq) x
  exact ⟨LinearEquiv.ofLinearMap u v uv vu⟩

/-- Step 1, part (a): equivalent diagrams have isomorphic modules. -/
theorem invariant {D : Code A} {E : Code B} (h : Chain D E) : Nonempty (Mod D ≃ₗ[Λ] Mod E) := by
  induction h with
  | localMoves h =>
    exact eliminate id (fun _ _ _ => Equiv.subtypeEquivRight
      (fun f => (transport rules h f).symm)) (by intros; rfl)
  | otherCurl s x z _ D =>
    exact eliminate id (fun _ _ _ => (Equiv.subtypeEquivRight (other_one rules s x z D)).symm)
      (by intros; rfl)
  | otherSlide s r x y z v w D =>
    have e (side : Bool) : Nonempty (Mod (.slide side s r x y z v w :: D) ≃ₗ[Λ]
        Mod (backward side s r x y z v w D)) :=
      eliminate some (fun _ _ _ => backEquiv rules side s r x y z v w D) (by intros; rfl)
    have mid : Nonempty (Mod (.slide true s r x y z v w :: D) ≃ₗ[Λ]
        Mod (.slide false s r x y z v w :: D)) :=
      eliminate id (fun _ _ _ => Equiv.subtypeEquivRight (fun f =>
        (transport rules (.rel _ _ (.disc (.three ..) D)) f).symm)) (by intros; rfl)
    exact ⟨(e true).some.symm.trans (mid.some.trans (e false).some)⟩
  | join => exact eliminate id (fun _ _ _ => Equiv.subtypeEquivRight
      (fun _ => by simp [cons_valid, holds])) (by intros; rfl)
  | curl => exact eliminate id (fun _ _ _ => Equiv.subtypeEquivRight
      (fun _ => by rw [cons_valid, cons_valid]; rfl)) (by intros; rfl)
  | expose d D => exact eliminate some (fun _ _ _ => (expose op d D).symm) (by intros; rfl)
  | split D x => exact (eliminate some (fun _ _ _ => (subdivision op D x).symm)
      (by intros; rfl)).map LinearEquiv.symm
  | rename D e =>
    refine eliminate e (fun M _ _ => Equiv.subtypeEquiv
      (Equiv.arrowCongr e.symm (Equiv.refl M)) ?_) (by intros; rfl)
    intro f
    exact rename_valid ..
  | symm _ i => exact ⟨i.some.symm⟩
  | trans _ _ i j => exact ⟨i.some.trans j.some⟩

/-! Step 2. The ideal of the determinants of size `r-1`. A determinant of size `r-1` is written as one of
size `r` with one free row, and the other rows run through all relations between the generators. -/
section fitting
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- All rows of `N` but one are relations between the generators `g`. -/
def Near (g : ι → M) (N : Matrix ι ι R) : Prop := ∃ i₀, ∀ i ≠ i₀, ∑ j, N i j • g j = 0

/-- The ideal of the determinants of size `r-1`. -/
def minors (R : Type*) [CommRing R] [Module R M] (g : ι → M) : Ideal R :=
  Ideal.span {d | ∃ N : Matrix ι ι R, Near g N ∧ N.det = d}

lemma minors_reindex_le (e : κ ≃ ι) (g : ι → M) : minors R (g ∘ e) ≤ minors R g := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨N, ⟨i₀, h⟩, rfl⟩
  refine Ideal.subset_span ⟨N.submatrix e.symm e.symm, ⟨e i₀, fun i hi => ?_⟩,
    Matrix.det_submatrix_equiv_self _ _⟩
  rw [← h (e.symm i) (fun h' => hi (by rw [← h', e.apply_symm_apply])), ← Equiv.sum_comp e]
  simp

lemma minors_reindex (e : κ ≃ ι) (g : ι → M) : minors R (g ∘ e) = minors R g := by
  refine le_antisymm (minors_reindex_le e g) ?_
  have := minors_reindex_le (R := R) e.symm (g ∘ e)
  rwa [Function.comp_assoc, e.self_comp_symm, Function.comp_id] at this

/-- A determinant whose first row is zero except for the first entry. -/
lemma det_row (N : Matrix (Option ι) (Option ι) R) (h : ∀ j, N none (some j) = 0) :
    N.det = N none none * (N.submatrix some some).det := by
  let e := (Equiv.optionEquivSumPUnit.{0} ι).symm
  rw [← Matrix.det_submatrix_equiv_self e N]
  have : N.submatrix e e = Matrix.fromBlocks (N.submatrix some some) (Matrix.of fun i _ => N (some i) none)
      0 (Matrix.of fun _ _ => N none none) := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact h j
    · rfl
  rw [this, Matrix.det_fromBlocks_zero₂₁, mul_comm]
  simp

lemma det_col (N : Matrix (Option ι) (Option ι) R) (h : ∀ j, N (some j) none = 0) :
    N.det = N none none * (N.submatrix some some).det := by
  rw [← Matrix.det_transpose N, det_row _ h]
  congr 1
  rw [← Matrix.det_transpose (N.submatrix some some)]; rfl

/-- Adding a generator `∑ b_i g_i` with its relation does not change the ideal. -/
theorem minors_add [Nonempty ι] (g : ι → M) (b : ι → R) :
    minors R (fun o : Option ι => o.elim (∑ i, b i • g i) g) = minors R g := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨N, ⟨i₀, h⟩, rfl⟩
    -- add multiples of the new column to the others
    let U : Matrix (Option ι) (Option ι) R := fun i j =>
      i.elim (j.elim 1 b) fun i => j.elim 0 fun j => if i = j then 1 else 0
    have hU : U.det = 1 := by
      rw [det_col U fun _ => rfl]
      have : U.submatrix some some = 1 := by
        ext i j
        rw [Matrix.one_apply]; rfl
      rw [this, Matrix.det_one, mul_one]; rfl
    have hN : N.det = (N * U).det := by rw [Matrix.det_mul, hU, mul_one]
    have e1 : ∀ i j, (N * U) i (some j) = N i none * b j + N i (some j) := fun i j => by
      rw [Matrix.mul_apply, Fintype.sum_option]; simp [U]
    have rel : ∀ i ≠ i₀, ∑ j, (N * U) i (some j) • g j = 0 := fun i hi => by
      rw [← h i hi, Fintype.sum_option]
      simp only [e1, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, Option.elim]
    -- expand along the new column
    have ex : (N * U).det = ∑ i, (N * U) i none * (N * U).adjugate none i := by
      have := congrFun (congrFun (Matrix.adjugate_mul (N * U)) none) none
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    change N.det ∈ minors R g
    rw [hN, ex]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
    rw [Matrix.adjugate_apply]
    let s := Equiv.swap i none
    let N' := ((N * U).updateRow i (Pi.single none 1)).submatrix s id
    have hd : ((N * U).updateRow i (Pi.single none 1)).det = (Equiv.Perm.sign s : R) * N'.det := by
      change _ = _ * (((N * U).updateRow i (Pi.single none 1)).submatrix s id).det
      rw [Matrix.det_permute, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    have r0 : ∀ j, N' none j = Pi.single (M := fun _ => R) none 1 j := fun j => by
      simp [N', s]
    rw [hd, det_row N' fun j => by rw [r0]; simp]
    refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ?_, rfl⟩))
    have row : ∀ k j, N'.submatrix some some k j = (N * U) (s (some k)) (some j) := fun k j => by
      have : s (some k) ≠ i := fun h' => by
        have := s.injective (h'.trans (Equiv.swap_apply_right i none).symm)
        exact absurd this (by simp)
      change (N * U).updateRow i _ (s (some k)) (some j) = _
      rw [Matrix.updateRow_ne this]
    by_cases hk : ∃ k, s (some k) = i₀
    · obtain ⟨k₀, hk⟩ := hk
      refine ⟨k₀, fun k hk' => ?_⟩
      simp only [row]
      exact rel _ fun h' => hk' (Option.some.inj (s.injective (h'.trans hk.symm)))
    · push Not at hk
      refine ⟨Classical.arbitrary ι, fun k _ => ?_⟩
      simp only [row]
      exact rel _ (hk k)
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨N, ⟨i₀, h⟩, rfl⟩
    let N' : Matrix (Option ι) (Option ι) R := fun i j =>
      i.elim (j.elim 1 fun j => - b j) fun i => j.elim 0 fun j => N i j
    refine Ideal.subset_span ⟨N', ⟨some i₀, ?_⟩, ?_⟩
    · rintro (_ | i) hi
      · simp [N', Fintype.sum_option]
      · rw [Fintype.sum_option]
        simpa [N'] using h i fun h' => hi (congrArg some h')
    · rw [det_col N' fun _ => rfl]
      exact one_mul _

/-- Adding finitely many generators that the old ones generate. -/
theorem minors_join [Nonempty ι] (g : ι → M) (hg : Submodule.span R (Set.range g) = ⊤) (a : κ → M) :
    minors R (Sum.elim g a) = minors R g := by
  classical
  refine Finite.induction_empty_option (P := fun κ => ∀ [Fintype κ] [DecidableEq κ] (a : κ → M),
    minors R (Sum.elim g a) = minors R g) ?_ ?_ ?_ κ a
  · intro α β e ih _ _ a
    let _ := Fintype.ofEquiv β e.symm
    let _ := Classical.decEq α
    rw [← ih (a ∘ e), ← minors_reindex ((Equiv.refl ι).sumCongr e) (Sum.elim g a)]
    congr 1
    ext (i | i) <;> rfl
  · intro _ _ a
    rw [← minors_reindex (Equiv.sumEmpty ι PEmpty).symm (Sum.elim g a)]
    congr 1
  · intro κ _ ih _ _ a
    let _ := Classical.decEq κ
    let e : Option (ι ⊕ κ) ≃ ι ⊕ Option κ :=
      { toFun := fun o => o.elim (.inr none) (Sum.elim .inl (.inr ∘ some))
        invFun := Sum.elim (some ∘ .inl) fun o => o.elim none (some ∘ .inr)
        left_inv := by rintro (_ | i | k) <;> rfl
        right_inv := by rintro (i | _ | k) <;> rfl }
    have top : a none ∈ Submodule.span R (Set.range (Sum.elim g (a ∘ some))) :=
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩) (hg ▸ Submodule.mem_top)
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp top
    rw [← ih (a ∘ some), ← minors_add _ b, hb, ← minors_reindex e (Sum.elim g a)]
    congr 1
    ext (_ | i | k) <;> rfl

/-- Step 2. The ideal depends only on the module. -/
theorem minors_eq {M' : Type*} [AddCommGroup M'] [Module R M'] [Nonempty ι] [Nonempty κ] (φ : M ≃ₗ[R] M')
    (g : ι → M) (hg : Submodule.span R (Set.range g) = ⊤) (g' : κ → M')
    (hg' : Submodule.span R (Set.range g') = ⊤) : minors R g = minors R g' := by
  have move : minors R (φ.symm ∘ g') = minors R g' := by
    have : ∀ N : Matrix κ κ R, Near (φ.symm ∘ g') N ↔ Near g' N := fun N => by
      refine exists_congr fun i₀ => forall₂_congr fun i _ => ?_
      have : ∑ j, N i j • (φ.symm ∘ g') j = φ.symm (∑ j, N i j • g' j) := by simp
      rw [this, LinearEquiv.map_eq_zero_iff]
    simp only [minors, this]
  have hs : Submodule.span R (Set.range (φ.symm ∘ g')) = ⊤ := by
    rw [Set.range_comp, ← LinearEquiv.coe_toLinearMap, Submodule.span_image, hg', Submodule.map_top,
      LinearEquiv.range]
  rw [← minors_join g hg (φ.symm ∘ g'), ← move, ← minors_join (φ.symm ∘ g') hs g,
    ← minors_reindex (Equiv.sumComm ι κ) (Sum.elim (φ.symm ∘ g') g)]
  congr 1
  ext (i | i) <;> rfl
end fitting
end Arche.Lessons.Cells.AlexanderModule
