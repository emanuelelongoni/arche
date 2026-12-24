import Arche.Lessons.LieStructure.CharacterFormula

/-! `ring.lie-structure.weyl-character.proof`, step 7: the traceless matrices with the diagonal ones
as `H`, their roots, simple roots and `ρ`. The indices run from 0. -/
namespace Arche.Lessons.LieStructure.SlModel
open Module LieAlgebra LieAlgebra.SpecialLinear LieAlgebras.Semisimple Shared Toral RootSpaces Roots
  Base Weights CasimirValue Pieces
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}

/-- `𝔰𝔩_n(ℂ)`. -/
abbrev Sl (n : ℕ) := sl (Fin n) ℂ

instance : FiniteDimensional ℂ (Sl n) := inferInstanceAs (FiniteDimensional ℂ (sl (Fin n) ℂ).toSubmodule)

lemma sl_trace (x : Sl n) : ∑ i, x.1 i i = 0 := x.2

/-- The diagonal matrices of trace 0. -/
def Hd (n : ℕ) : LieSubalgebra ℂ (Sl n) where
  carrier := {x | ∀ i j, i ≠ j → x.1 i j = 0}
  add_mem' hx hy i j h := by
    change _ + _ = (0 : ℂ); rw [hx i j h, hy i j h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c x hx i j h := by
    change c * _ = (0 : ℂ); rw [hx i j h, mul_zero]
  lie_mem' {x y} hx hy i j h := by
    change (x.1 * y.1 - y.1 * x.1) i j = 0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_zero, Finset.sum_eq_zero,
      sub_zero]
    · intro k _
      by_cases e : i = k
      · subst e; rw [hx i j h, mul_zero]
      · rw [hy i k e, zero_mul]
    · intro k _
      by_cases e : i = k
      · subst e; rw [hy i j h, mul_zero]
      · rw [hx i k e, zero_mul]

/-- `ε_i` is the `i`-th diagonal entry. -/
def ε (i : Fin n) : Dual ℂ (Hd n) where
  toFun x := x.1.1 i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ε_sum : ∑ i : Fin n, ε i = 0 := LinearMap.ext fun x => by
  rw [LinearMap.sum_apply]; exact sl_trace x.1

lemma lie_entry (h : Hd n) (x : Sl n) (i j : Fin n) :
    (⁅(h : Sl n), x⁆ : Sl n).1 i j = (ε i h - ε j h) * x.1 i j := by
  change (h.1.1 * x.1 - x.1 * h.1.1) i j = _
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single i (fun k _ hk => by rw [h.2 i k hk.symm, zero_mul]) (by simp),
    Finset.sum_eq_single j (fun k _ hk => by rw [h.2 k j hk, mul_zero]) (by simp)]
  change _ = (h.1.1 i i - h.1.1 j j) * _
  ring

/-- The matrix `E_ii - E_jj`. -/
def T (i j : Fin n) : Hd n := ⟨singleSubSingle i j 1, fun k l h => by
  rw [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply,
    if_neg (fun e => h (e.1.symm.trans e.2)), if_neg (fun e => h (e.1.symm.trans e.2)), sub_zero]⟩

lemma ε_T (k i j : Fin n) : ε k (T i j) = (if i = k then 1 else 0) - if j = k then 1 else 0 := by
  change (singleSubSingle i j 1 : Sl n).1 k k = _
  rw [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
  simp

/-- The matrix `E_ij`. -/
def e {i j : Fin n} (h : i ≠ j) : Sl n := single i j h 1

lemma e_entry {i j : Fin n} (h : i ≠ j) (k l : Fin n) :
    (e h).1 k l = if i = k ∧ j = l then 1 else 0 := by
  rw [e, val_single, Matrix.single_apply]

lemma e_mem {i j : Fin n} (h : i ≠ j) : e h ∈ rootSpace (Hd n) (ε i - ε j) := fun t => by
  refine Subtype.ext (Matrix.ext fun k l => ?_)
  rw [lie_entry]
  change _ = (ε i t - ε j t) * _
  rw [e_entry]
  split_ifs with q
  · rw [q.1, q.2]
  · rw [mul_zero, mul_zero]

lemma e_ne {i j : Fin n} (h : i ≠ j) : e h ≠ 0 := fun z => by
  have := congrArg (fun x : Sl n => x.1 i j) z
  simp only [e_entry] at this
  simp at this

lemma e_e {i j : Fin n} (h : i ≠ j) : ⁅e h, e h.symm⁆ = (T i j : Sl n) := by
  refine Subtype.ext ?_
  change (e h).1 * (e h.symm).1 - (e h.symm).1 * (e h).1 = (singleSubSingle i j 1 : Sl n).1
  rw [e, e, val_single, val_single, val_singleSubSingle, Matrix.single_mul_single_same,
    Matrix.single_mul_single_same, one_mul]

/-- `ε_k - ε_l = ε_i - ε_j` only for `k = i`, `l = j`. -/
lemma ε_sub {i j k l : Fin n} (h : i ≠ j) (q : ε k - ε l = ε i - ε j) : k = i ∧ l = j := by
  have := congrArg (fun x : Dual ℂ (Hd n) => x (T i j)) q
  simp only [LinearMap.sub_apply, ε_T, if_true, if_neg h, if_neg h.symm] at this
  split_ifs at this <;>
    first
    | (exfalso; norm_num at this; done)
    | exact ⟨by symm; assumption, by symm; assumption⟩

lemma ε_ne {i j : Fin n} (h : i ≠ j) : ε i - ε j ≠ 0 := fun z => by
  have := congrArg (fun x : Dual ℂ (Hd n) => x (T i j)) z
  simp only [LinearMap.sub_apply, ε_T, if_true, if_neg h, if_neg h.symm] at this
  norm_num at this

/-- `𝔰𝔩_n` is the sum of the spaces for the weights 0 and `ε_i - ε_j`. -/
lemma sl_top : ⨆ μ, rootSpace (Hd n) μ = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  let off : Sl n := ∑ p : {p : Fin n × Fin n // p.1 ≠ p.2}, x.1 p.1.1 p.1.2 • e p.2
  have offm : off ∈ ⨆ μ, rootSpace (Hd n) μ := Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (e_mem p.2))
  have ent (i j : Fin n) : off.1 i j = if i = j then 0 else x.1 i j := by
    have : off.1 = ∑ p : {p : Fin n × Fin n // p.1 ≠ p.2}, x.1 p.1.1 p.1.2 • (e p.2).1 :=
      map_sum (sl (Fin n) ℂ).toSubmodule.subtype _ _
    rw [this, Matrix.sum_apply]
    simp only [Matrix.smul_apply, e_entry, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with q
    · exact Finset.sum_eq_zero fun p _ => if_neg fun r => p.2 (r.1.trans (q.trans r.2.symm))
    · rw [Finset.sum_eq_single ⟨(i, j), q⟩ (fun p _ hp => if_neg fun r => hp
        (Subtype.ext (Prod.ext r.1 r.2))) (by simp), if_pos ⟨rfl, rfl⟩]
  have dm : x - off ∈ rootSpace (Hd n) 0 := fun t => by
    refine Subtype.ext (Matrix.ext fun k l => ?_)
    rw [lie_entry, LinearMap.zero_apply, zero_smul]
    change _ * (x.1 k l - off.1 k l) = 0
    rw [ent]
    split_ifs with q
    · rw [q, sub_self, zero_mul]
    · rw [sub_self, mul_zero]
  have := Submodule.add_mem _ (Submodule.mem_iSup_of_mem _ dm) offm
  rwa [sub_add_cancel] at this

/-- A matrix with a weight is diagonal, and the weight is 0, or it is a multiple of some `E_ij`. -/
lemma weight_cases {μ : Dual ℂ (Hd n)} {x : Sl n} (hx : x ∈ rootSpace (Hd n) μ) :
    x ∈ Hd n ∨ ∃ (i j : Fin n) (h : i ≠ j) (c : ℂ), c ≠ 0 ∧ μ = ε i - ε j ∧ x = c • e h := by
  by_cases d : x ∈ Hd n
  · exact .inl d
  have : ∃ i j, i ≠ j ∧ x.1 i j ≠ 0 := by
    by_contra no
    push Not at no
    exact d no
  obtain ⟨i, j, h, ne⟩ := this
  have wt (k l : Fin n) (ne : x.1 k l ≠ 0) : μ = ε k - ε l := LinearMap.ext fun t => by
    have := congrArg (fun y : Sl n => y.1 k l) (hx t)
    simp only [lie_entry] at this
    exact (mul_right_cancel₀ ne (this : _ = μ t * x.1 k l)).symm
  refine .inr ⟨i, j, h, x.1 i j, ne, wt i j ne, Subtype.ext (Matrix.ext fun k l => ?_)⟩
  change _ = x.1 i j * (e h).1 k l
  rw [e_entry]
  split_ifs with q
  · rw [q.1, q.2, mul_one]
  · rw [mul_zero]
    by_contra no
    have := ε_sub h ((wt k l no).symm.trans (wt i j ne))
    exact q ⟨this.1.symm, this.2.symm⟩

/-- `𝔰𝔩_n` has no solvable ideal other than 0. -/
theorem noSolvable : NoSolvable (Sl n) := by
  intro S hS
  by_contra ne
  let A := derivedAbelianOfIdeal S
  have ab : IsLieAbelian A := abelian_derivedAbelianOfIdeal S
  have nA : A ≠ ⊥ := fun b => ne ((abelian_of_solvable_ideal_eq_bot_iff S).mp b)
  have comm {x y : Sl n} (hx : x ∈ A) (hy : y ∈ A) : ⁅x, y⁆ = 0 :=
    congrArg Subtype.val (ab.trivial (⟨x, hx⟩ : A) (⟨y, hy⟩ : A))
  -- some `E_ij` lies in `A`
  have : ∃ (i j : Fin n) (h : i ≠ j), e h ∈ A := by
    obtain ⟨x, hx, nx⟩ : ∃ x ∈ A, x ≠ 0 := by
      by_contra no
      push Not at no
      exact nA ((LieSubmodule.eq_bot_iff A).mpr no)
    obtain ⟨u, hu, hA, hs⟩ := component (Y := Sl n) (H := Hd n) sl_top A hx
    have : ∃ μ, u μ ≠ 0 := by
      by_contra no
      push Not at no
      exact nx (by rw [← hs]; exact Finset.sum_eq_zero fun μ _ => no μ)
    obtain ⟨μ, nμ⟩ := this
    rcases weight_cases (hu μ) with d | ⟨i, j, h, c, c0, -, q⟩
    · let t : Hd n := ⟨u μ, d⟩
      have : ∃ i j, ε i t ≠ ε j t := by
        by_contra no
        push Not at no
        refine nμ (Subtype.ext (Matrix.ext fun i j => ?_))
        by_cases q : i = j
        · subst q
          have s := sl_trace (u μ)
          have : ∑ k : Fin n, ε k t = 0 := s
          rw [Finset.sum_congr rfl fun k _ => no k i, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul] at this
          exact (mul_eq_zero.mp this).resolve_left (by have := i.pos; exact_mod_cast this.ne')
        · exact d i j q
      obtain ⟨i, j, q⟩ := this
      have h : i ≠ j := fun r => q (by rw [r])
      refine ⟨i, j, h, ?_⟩
      have m : ⁅u μ, e h⁆ ∈ A := lie_mem_left ℂ (Sl n) A _ _ (hA μ)
      rw [show ⁅u μ, e h⁆ = (ε i - ε j) t • e h from e_mem h t] at m
      exact (A.toSubmodule.smul_mem_iff (sub_ne_zero.mpr q)).mp m
    · refine ⟨i, j, h, ?_⟩
      have := hA μ
      rw [q] at this
      exact (A.toSubmodule.smul_mem_iff c0).mp this
  obtain ⟨i, j, h, m⟩ := this
  have m2 : (T i j : Sl n) ∈ A := by rw [← e_e h]; exact lie_mem_left ℂ (Sl n) A _ _ m
  have := comm m2 m
  rw [show ⁅(T i j : Sl n), e h⁆ = (ε i - ε j) (T i j) • e h from e_mem h _, smul_eq_zero] at this
  refine this.elim (fun z => ?_) (e_ne h)
  simp only [LinearMap.sub_apply, ε_T, if_true, if_neg h, if_neg h.symm] at z
  norm_num at z

/-- The diagonal matrices are a largest toral subalgebra. -/
theorem maxToral : IsMaxToral (Hd n) := by
  constructor
  · intro x hx
    change ⨆ c : ℂ, (ad ℂ (Sl n) x).eigenspace c = ⊤
    rw [eq_top_iff, ← sl_top]
    exact iSup_le fun μ => le_iSup_of_le (μ ⟨x, hx⟩) fun y hy =>
      End.mem_eigenspace_iff.mpr (hy ⟨x, hx⟩)
  · intro H' hH' le
    refine le_antisymm (fun x hx i j h => ?_) le
    have c := commutative hH' (T i j) x (le (T i j).2) hx
    have := congrArg (fun y : Sl n => y.1 i j) c
    simp only [lie_entry, ε_T, if_true, if_neg h, if_neg h.symm] at this
    have this : ((1 - 0 : ℂ) - (0 - 1)) * x.1 i j = 0 := this
    linear_combination this / 2

theorem roots_eq : roots (Hd n) = {α | ∃ i j : Fin n, i ≠ j ∧ α = ε i - ε j} := by
  ext α
  constructor
  · rintro ⟨n0, ne⟩
    obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    rcases weight_cases hx with d | ⟨i, j, h, -, -, q, -⟩
    · exfalso
      refine n0 (LinearMap.ext fun t => ?_)
      have := hx t
      rw [commutative maxToral.1 t x t.2 d] at this
      exact (smul_eq_zero.mp this.symm).resolve_right nx
    · exact ⟨i, j, h, q⟩
  · rintro ⟨i, j, h, rfl⟩
    exact ⟨ε_ne h, fun b => e_ne h (by have := e_mem h; rw [b] at this; exact this)⟩

lemma cow_eq {i j : Fin n} (h : i ≠ j) : cow noSolvable maxToral (ε i - ε j) = T i j := by
  refine (SerreStructure.cow_unique noSolvable maxToral (e_mem h) (y := e h.symm) ?_ (e_e h) ?_).symm
  · rw [neg_sub]; exact e_mem h.symm
  · simp only [LinearMap.sub_apply, ε_T, if_true, if_neg h, if_neg h.symm]; norm_num

/-- The positive roots `ε_i - ε_j` with `i < j`. -/
def Pos (n : ℕ) : Set (Dual ℂ (Hd n)) := {α | ∃ i j : Fin n, i < j ∧ α = ε i - ε j}

/-- The simple roots `ε_i - ε_(i+1)`. -/
def al (n : ℕ) (i : Fin (n - 1)) : Dual ℂ (Hd n) :=
  ε (⟨i, by omega⟩ : Fin n) - ε (⟨i + 1, by omega⟩ : Fin n)

/-- The sum of the positive roots. -/
lemma sum_pos : ∑ p : Fin n × Fin n with p.1 < p.2, (ε p.1 - ε p.2) =
    ∑ i : Fin n, (2 * ((n - 1 - i : ℕ) : ℂ)) • ε i := by
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ p : Fin n × Fin n with p.1 < p.2, ε p.1 = ∑ i : Fin n, ((n - 1 - i : ℕ) : ℂ) • ε i := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    change ∑ j with i < j, ε i = _
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 2
    rw [show (Finset.univ.filter fun j => i < j) = Finset.Ioi i from by ext; simp, Fin.card_Ioi]
  have h2 : ∑ p : Fin n × Fin n with p.1 < p.2, ε p.2 = ∑ i : Fin n, ((i : ℕ) : ℂ) • ε i := by
    rw [Finset.sum_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    change ∑ j with j < i, ε i = _
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 2
    rw [show (Finset.univ.filter fun j => j < i) = Finset.Iio i from by ext; simp, Fin.card_Iio]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have h3 : ∑ i : Fin n, ((n : ℂ) - 1) • ε i = 0 := by rw [← Finset.smul_sum, ε_sum, smul_zero]
  rw [← add_zero (∑ i : Fin n, _), ← h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ((n - 1 - i : ℕ) : ℂ) = n - 1 - i := by
    have := i.2
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [this]; module

/-- `ρ = ∑ (n - i) ε_i`. -/
theorem rho_eq : rho (Pos n) = ∑ i : Fin n, ((n - 1 - i : ℕ) : ℂ) • ε i := by
  have : (∑ᶠ α ∈ Pos n, α) = ∑ p : Fin n × Fin n with p.1 < p.2, (ε p.1 - ε p.2) := by
    have im : Pos n = (fun p : Fin n × Fin n => ε p.1 - ε p.2) ''
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 : Finset _) := by
      ext α
      simp only [Pos, Set.mem_setOf_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and,
        Prod.exists]
      exact ⟨fun ⟨i, j, h, q⟩ => ⟨i, j, h, q.symm⟩, fun ⟨i, j, h, q⟩ => ⟨i, j, h, q.symm⟩⟩
    rw [im, finsum_mem_image, finsum_mem_coe_finset]
    rintro ⟨i, j⟩ h ⟨k, l⟩ h' q
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h h'
    obtain ⟨a, b⟩ := ε_sub h'.ne q
    exact Prod.ext a b
  rw [rho, this, sum_pos, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]; congr 1; ring

/-- The `ε_i - ε_(i+1)` are the simple roots. -/
theorem isSimple : IsSimpleSystem noSolvable maxToral (al n) (Pos n) := by
  let hL := noSolvable (n := n)
  let hH := maxToral (n := n)
  let _ := (core hL hH).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (E (Hd n)) := InnerProductSpace.ofCore (core hL hH).toCore
  let Φ : Set (E (Hd n)) := {x | (x : Dual ℂ (Hd n)) ∈ roots (Hd n)}
  have rt {i j : Fin n} (h : i ≠ j) : ε i - ε j ∈ roots (Hd n) := by
    rw [roots_eq]; exact ⟨i, j, h, rfl⟩
  let v : E (Hd n) := ⟨∑ p : Fin n × Fin n with p.1 < p.2, (ε p.1 - ε p.2),
    Submodule.sum_mem _ fun p hp => Submodule.subset_span (rt (Finset.mem_filter.mp hp).2.ne)⟩
  have ip {i j : Fin n} (h : i ≠ j) (α : E (Hd n)) (q : (α : Dual ℂ (Hd n)) = ε i - ε j) :
      ∃ p : ℚ, 0 < p ∧ inner ℝ v α = ((j : ℕ) - (i : ℕ) : ℝ) * p := by
    obtain ⟨p, p0, hp⟩ := rational_self hL hH (rt h)
    refine ⟨p, p0, ?_⟩
    have c := cow_form hL hH (rt h) (v : Dual ℂ (Hd n))
    rw [cow_eq h, hp] at c
    have val : (v : Dual ℂ (Hd n)) (T i j) = 2 * ((j : ℂ) - i) := by
      change (∑ p : Fin n × Fin n with p.1 < p.2, (ε p.1 - ε p.2)) (T i j) = _
      rw [sum_pos, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, ε_T, smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have := i.2
      have := j.2
      rw [Nat.cast_sub (show (i : ℕ) ≤ n - 1 by omega), Nat.cast_sub (show (j : ℕ) ≤ n - 1 by omega)]
      ring
    rw [val] at c
    change (form hL hH v α).re = _
    rw [q, show form hL hH v (ε i - ε j) = ((((j : ℕ) - (i : ℕ) : ℝ) * p : ℝ) : ℂ) by
      push_cast; linear_combination -c / 2, Complex.ofReal_re]
  have pos_iff (α : E (Hd n)) : α ∈ RootSystems.Shared.pos Φ v ↔ (α : Dual ℂ (Hd n)) ∈ Pos n := by
    constructor
    · rintro ⟨h, h'⟩
      have h : (α : Dual ℂ (Hd n)) ∈ roots (Hd n) := h
      rw [roots_eq] at h
      obtain ⟨i, j, h, q⟩ := h
      obtain ⟨p, p0, hp⟩ := ip h α q
      rw [hp] at h'
      have p0 : (0 : ℝ) < p := by exact_mod_cast p0
      have := pos_of_mul_pos_left h' p0.le
      refine ⟨i, j, ?_, q⟩
      have : ((i : ℕ) : ℝ) < (j : ℕ) := by linarith
      exact Fin.lt_def.mpr (by exact_mod_cast this)
    · rintro ⟨i, j, h, q⟩
      obtain ⟨p, p0, hp⟩ := ip h.ne α q
      refine ⟨by change (α : Dual ℂ (Hd n)) ∈ roots (Hd n); rw [q]; exact rt h.ne, ?_⟩
      rw [hp]
      have p0 : (0 : ℝ) < p := by exact_mod_cast p0
      have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast Fin.lt_def.mp h
      exact mul_pos (by linarith) p0
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro α hα
    have h : (α : Dual ℂ (Hd n)) ∈ roots (Hd n) := hα
    rw [roots_eq] at h
    obtain ⟨i, j, h, q⟩ := h
    obtain ⟨p, p0, hp⟩ := ip h α q
    rw [hp]
    have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast p0.ne'
    refine mul_ne_zero (fun z => h (Fin.ext ?_)) p0
    have : ((i : ℕ) : ℝ) = (j : ℕ) := by linarith
    exact_mod_cast this
  · ext α
    constructor
    · intro h
      have : α ∈ roots (Hd n) := by obtain ⟨i, j, h, rfl⟩ := h; exact rt h.ne
      exact ⟨⟨α, Submodule.subset_span this⟩, (pos_iff _).mpr h, rfl⟩
    · rintro ⟨α, h, rfl⟩; exact (pos_iff α).mp h
  · intro i j q
    have := (ε_sub (by simp [Fin.ext_iff]) q).1
    exact Fin.ext (by simpa [Fin.ext_iff] using this)
  · -- the values at a matrix with the diagonal `c, c - 1, c - 2, …`
    have level : ∃ t : Hd n, ∀ i j : Fin n, (ε i - ε j) t = (j : ℕ) - (i : ℕ) := by
      let m : ℂ := (∑ i : Fin n, ((i : ℕ) : ℂ)) / n
      let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => m - (i : ℕ)
      have tr : D ∈ sl (Fin n) ℂ := by
        change D.trace = 0
        rw [Matrix.trace_diagonal, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        by_cases z : n = 0
        · subst z; simp
        · have : (n : ℂ) ≠ 0 := by exact_mod_cast z
          simp only [m]; field_simp; ring
      refine ⟨⟨⟨D, tr⟩, fun i j h => Matrix.diagonal_apply_ne _ h⟩, fun i j => ?_⟩
      change D i i - D j j = _
      simp only [D, Matrix.diagonal_apply_eq]; ring
    obtain ⟨t, ht⟩ := level
    ext α
    constructor
    · rintro ⟨i, rfl⟩
      have mp : al n i ∈ Pos n := ⟨_, _, Fin.lt_def.mpr (Nat.lt_succ_self _), rfl⟩
      have mr : al n i ∈ roots (Hd n) := by obtain ⟨i, j, h, q⟩ := mp; rw [q]; exact rt h.ne
      refine ⟨⟨al n i, Submodule.subset_span mr⟩, ⟨(pos_iff _).mpr mp, ?_⟩, rfl⟩
      rintro ⟨β, hβ, γ, hγ, q⟩
      obtain ⟨k, l, h, qβ⟩ := (pos_iff β).mp hβ
      obtain ⟨k', l', h', qγ⟩ := (pos_iff γ).mp hγ
      have q : al n i = β + γ := congrArg Subtype.val q
      have := congrArg (fun x : Dual ℂ (Hd n) => x t) q
      rw [qβ, qγ] at this
      simp only [LinearMap.add_apply, ht, al] at this
      have : ((i : ℕ) : ℤ) + 1 - i = (l : ℕ) - (k : ℕ) + ((l' : ℕ) - (k' : ℕ)) := by
        push_cast at this; exact_mod_cast this
      have := Fin.lt_def.mp h
      have := Fin.lt_def.mp h'
      omega
    · rintro ⟨α, ⟨hp, no⟩, rfl⟩
      obtain ⟨i, j, h, q⟩ := (pos_iff α).mp hp
      have h' := Fin.lt_def.mp h
      by_cases s : (j : ℕ) = i + 1
      · refine ⟨⟨i, by omega⟩, ?_⟩
        rw [q, al]
        congr 2
        exact Fin.ext s.symm
      · exfalso
        let k : Fin n := ⟨i + 1, by omega⟩
        have ik : i < k := Fin.lt_def.mpr (Nat.lt_succ_self _)
        have kj : k < j := Fin.lt_def.mpr (by change (i : ℕ) + 1 < j; omega)
        refine no ⟨⟨ε i - ε k, Submodule.subset_span (rt ik.ne)⟩, (pos_iff _).mpr ⟨i, k, ik, rfl⟩,
          ⟨ε k - ε j, Submodule.subset_span (rt kj.ne)⟩, (pos_iff _).mpr ⟨k, j, kj, rfl⟩,
          Subtype.ext ?_⟩
        change (α : Dual ℂ (Hd n)) = (ε i - ε k) + (ε k - ε j)
        rw [q]; abel

end Arche.Lessons.LieStructure.SlModel
