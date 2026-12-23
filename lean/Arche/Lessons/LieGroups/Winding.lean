import Mathlib
import Arche.Lessons.Haar.ClosedSubgroups

noncomputable section
namespace Arche.Lessons.LieGroups.Winding
open NormedSpace Matrix Haar.ClosedSubgroups
open scoped Topology Matrix.Norms.Operator

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The matrix `diag(ix, iy)`. -/
def lin (x y : ℝ) : M2 := diagonal ![x * Complex.I, y * Complex.I]

/-- The matrix `diag(e^{ix}, e^{iy})` as an element of the group. -/
def d (x y : ℝ) : M2ˣ := ex (lin x y)

lemma d_val (x y : ℝ) :
    (d x y).val = diagonal ![Complex.exp (x * Complex.I), Complex.exp (y * Complex.I)] := by
  refine (Matrix.exp_diagonal _).trans ?_
  congr 1
  funext i
  rw [Pi.coe_exp]
  fin_cases i <;> simp [Complex.exp_eq_exp_ℂ]

lemma d_eq {x y x' y' : ℝ} : d x y = d x' y' ↔
    Complex.exp (x * Complex.I) = Complex.exp (x' * Complex.I) ∧
    Complex.exp (y * Complex.I) = Complex.exp (y' * Complex.I) := by
  constructor
  · intro h
    have h := congrArg Units.val h
    rw [d_val, d_val] at h
    have h := diagonal_injective h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨h, h'⟩
    refine Units.ext ?_
    rw [d_val, d_val, h, h']

lemma d_mul (x y x' y' : ℝ) : d x y * d x' y' = d (x + x') (y + y') := by
  refine Units.ext ?_
  rw [Units.val_mul, d_val, d_val, d_val, diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [← Complex.exp_add, add_mul]

lemma d_zero : d 0 0 = 1 := by
  refine Units.ext ?_
  rw [d_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma d_cont : Continuous fun p : ℝ × ℝ => d p.1 p.2 := by
  refine Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr ?_
  change Continuous fun p : ℝ × ℝ => (d p.1 p.2).val
  simp only [d_val]
  refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

lemma line_cont {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun t => d (a t) (b t) := by
  have h : Continuous ((fun p : ℝ × ℝ => d p.1 p.2) ∘ fun t => (a t, b t)) :=
    d_cont.comp (ha.prodMk hb)
  exact h

/-- The torus `T`. -/
def T : Set M2ˣ := Set.range fun p : ℝ × ℝ => d p.1 p.2

variable (α : ℝ)

/-- The line `X_t = diag(it, iαt)`. -/
def X (t : ℝ) : M2 := lin t (α * t)

/-- The group `L` of the exponentials `e^{X_t}`. -/
def L : Subgroup M2ˣ where
  carrier := Set.range fun t : ℝ => ex (X α t)
  one_mem' := ⟨0, by change d 0 (α * 0) = 1; rw [mul_zero, d_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    refine ⟨s + t, ?_⟩
    change d _ _ = d _ _ * d _ _
    rw [d_mul, mul_add]
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    refine ⟨-t, eq_inv_of_mul_eq_one_left ?_⟩
    change d _ _ * d _ _ = 1
    rw [d_mul, mul_neg, neg_add_cancel, neg_add_cancel, d_zero]

lemma mem_L {g : M2ˣ} : g ∈ L α ↔ ∃ t, d t (α * t) = g := Iff.rfl

/-- The elements `diag(1, e^{2πiαm})` lie in `L`. -/
lemma special (m : ℤ) : d 0 (2 * Real.pi * α * m) ∈ L α := by
  refine ⟨2 * Real.pi * m, d_eq.mpr ⟨?_, ?_⟩⟩
  · rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.exp_eq_one_iff]
    exact ⟨m, by push_cast; ring⟩
  · congr 2; push_cast; ring

/-- They are all the elements of `L` with the first entry `1`. -/
lemma first_one : {g ∈ (L α : Set M2ˣ) | g.val 0 0 = 1} =
    Set.range fun m : ℤ => d 0 (2 * Real.pi * α * m) := by
  ext g
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    change (d t (α * t)).val 0 0 = 1 at h
    rw [d_val, diagonal_apply_eq] at h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨m, d_eq.mpr ⟨?_, ?_⟩⟩
    · rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]; exact h.symm
    · have e : (t : ℂ) = 2 * Real.pi * m := by
        have : ((t : ℂ) - 2 * Real.pi * m) * Complex.I = 0 := by linear_combination hm
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right Complex.I_ne_zero)
      congr 2
      push_cast
      rw [e]; ring
  · rintro ⟨m, rfl⟩
    refine ⟨special α m, ?_⟩
    change (d 0 _).val 0 0 = 1
    rw [d_val, diagonal_apply_eq]; simp

/-- The circle `{diag(1, e^{iy})}`. -/
def C : Set M2ˣ := Set.range fun y : ℝ => d 0 y

variable {α} (hα : Irrational α)
include hα

/-- The elements `diag(1, e^{2πiαm})` are infinitely many. -/
lemma infinite : (Set.range fun m : ℤ => d 0 (2 * Real.pi * α * m)).Infinite := by
  refine Set.infinite_range_of_injective fun m k h => ?_
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp (d_eq.mp h).2
  by_contra hne
  have e : ((2 * Real.pi * α * m : ℝ) : ℂ) = ((2 * Real.pi * α * k + j * (2 * Real.pi) : ℝ) : ℂ) := by
    refine mul_right_cancel₀ Complex.I_ne_zero ?_
    rw [hj]; push_cast; ring
  have e := Complex.ofReal_injective e
  have e' : α * (m - k) = j := by
    have : (2 * Real.pi) * (α * (m - k)) = (2 * Real.pi) * j := by linarith
    exact mul_left_cancel₀ (by positivity) this
  have mk : (m - k : ℤ) ≠ 0 := sub_ne_zero.mpr hne
  refine (hα.mul_intCast mk).ne_int j ?_
  push_cast; exact e'

/-- They are dense in the circle. -/
lemma dense : C ⊆ closure (Set.range fun m : ℤ => d 0 (2 * Real.pi * α * m)) := by
  have dn := dense_addSubgroupClosure_pair_iff (a := 2 * Real.pi * α) (b := 2 * Real.pi) |>.mpr (by
    rwa [mul_div_cancel_left₀ _ (by positivity)])
  have cont : Continuous fun y : ℝ => d 0 y := line_cont continuous_const continuous_id
  rintro _ ⟨y, rfl⟩
  have im : d 0 y ∈ closure ((fun y : ℝ => d 0 y) ''
      (AddSubgroup.closure {2 * Real.pi * α, 2 * Real.pi} : Set ℝ)) :=
    image_closure_subset_closure_image cont ⟨y, dn y, rfl⟩
  refine closure_mono ?_ im
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨m, k, rfl⟩ := AddSubgroup.mem_closure_pair.mp hz
  refine ⟨m, d_eq.mpr ⟨rfl, ?_⟩⟩
  refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨-k, ?_⟩
  simp only [zsmul_eq_mul]
  push_cast; ring

omit hα in
lemma uncountable : ¬ C.Countable := by
  intro h
  have inj : Set.InjOn (fun y : ℝ => d 0 y) (Set.Ioo 0 1) := by
    intro y hy z hz e
    have e := (d_eq.mp e).2
    have a (w : ℝ) (hw : w ∈ Set.Ioo (0 : ℝ) 1) : Complex.arg (Complex.exp (w * Complex.I)) = w := by
      rw [Complex.arg_exp_mul_I]
      refine (toIocMod_eq_self _).mpr ⟨?_, ?_⟩ <;> linarith [hw.1, hw.2, Real.pi_gt_three]
    rw [← a y hy, e, a z hz]
  have c := Set.countable_of_injective_of_countable_image inj
    (h.mono (by rintro _ ⟨y, -, rfl⟩; exact ⟨y, rfl⟩))
  rw [Cardinal.Real.Ioo_countable_iff] at c
  norm_num at c

/-- `L` is not closed: otherwise it would contain the whole circle, but it has only countably many
elements with the first entry `1`. -/
lemma not_closed : ¬ IsClosed (L α : Set M2ˣ) := by
  intro h
  have sub : C ⊆ (L α : Set M2ˣ) := (dense hα).trans
    (closure_minimal (Set.range_subset_iff.mpr (special α)) h)
  refine uncountable ((Set.countable_range fun m : ℤ => d 0 (2 * Real.pi * α * m)).mono ?_)
  rw [← first_one]
  rintro _ ⟨y, rfl⟩
  refine ⟨sub ⟨y, rfl⟩, ?_⟩
  change (d 0 y).val 0 0 = 1
  rw [d_val, diagonal_apply_eq]; simp

omit hα in
lemma T_closed : IsClosed T := by
  have e : T = {g : M2ˣ | g.val 0 1 = 0 ∧ g.val 1 0 = 0 ∧ ‖g.val 0 0‖ = 1 ∧ ‖g.val 1 1‖ = 1} := by
    ext g
    constructor
    · rintro ⟨p, rfl⟩
      simp [d_val, Complex.norm_exp_ofReal_mul_I]
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨x, hx⟩ := Complex.norm_eq_one_iff _ |>.mp h3
      obtain ⟨y, hy⟩ := Complex.norm_eq_one_iff _ |>.mp h4
      refine ⟨(x, y), Units.ext ?_⟩
      rw [d_val]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, hx, hy]
  rw [e]
  have c (i j : Fin 2) : Continuous fun g : M2ˣ => g.val i j :=
    Units.continuous_val.matrix_elem i j
  exact (isClosed_eq (c 0 1) continuous_const).inter ((isClosed_eq (c 1 0) continuous_const).inter
    ((isClosed_eq (c 0 0).norm continuous_const).inter (isClosed_eq (c 1 1).norm continuous_const)))

/-- The closure of `L` is the torus. -/
lemma closure_L : closure (L α : Set M2ˣ) = T := by
  refine Set.Subset.antisymm (closure_minimal ?_ T_closed) ?_
  · rintro _ ⟨t, rfl⟩; exact ⟨(t, α * t), rfl⟩
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    have a : d x (α * x) ∈ (L α).topologicalClosure := (L α).le_topologicalClosure ⟨x, rfl⟩
    have b : d 0 (y - α * x) ∈ (L α).topologicalClosure :=
      closure_mono (Set.range_subset_iff.mpr (special α)) (dense hα ⟨_, rfl⟩)
    have := (L α).topologicalClosure.mul_mem a b
    rw [d_mul, add_zero, add_sub_cancel] at this
    exact this

/-- The line is not the Lie algebra of a closed subgroup. -/
lemma not_algebra (G : Subgroup M2ˣ) (cG : IsClosed (G : Set M2ˣ)) :
    directions G ≠ Set.range (X α) := by
  intro h
  have LG : (L α : Set M2ˣ) ⊆ G := by
    rintro _ ⟨t, rfl⟩
    have := (h ▸ Set.mem_range_self t : X α t ∈ directions G) 1
    rwa [one_smul] at this
  have TG : T ⊆ G := closure_L hα ▸ closure_minimal LG cG
  have m : lin 1 0 ∈ directions G := fun t => TG ⟨(t, 0), by
    change ex _ = ex _
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [lin]⟩
  rw [h] at m
  obtain ⟨t, ht⟩ := m
  have ht := diagonal_injective ht
  have h0 : t = 1 := by simpa using congrFun ht 0
  have h1 : α * t = 0 := by simpa using congrFun ht 1
  rw [h0, mul_one] at h1
  exact hα.ne_zero h1

/-- grp.lie.eg-winding. The exponentials of a line of irrational slope in the Lie algebra of the
torus form a connected subgroup that is not closed. -/
theorem winding :
    (∀ s t, X α s * X α t - X α t * X α s = 0) ∧
    IsConnected (L α : Set M2ˣ) ∧
    ({g ∈ (L α : Set M2ˣ) | g.val 0 0 = 1} = Set.range fun m : ℤ => d 0 (2 * Real.pi * α * m)) ∧
    (Set.range fun m : ℤ => d 0 (2 * Real.pi * α * m)).Infinite ∧
    C ⊆ closure (Set.range fun m : ℤ => d 0 (2 * Real.pi * α * m)) ∧
    ¬ IsClosed (L α : Set M2ˣ) ∧
    closure (L α : Set M2ˣ) = T ∧
    ∀ G : Subgroup M2ˣ, IsClosed (G : Set M2ˣ) → directions G ≠ Set.range (X α) := by
  refine ⟨fun s t => ?_, ?_, first_one α, infinite hα, dense hα, not_closed hα, closure_L hα,
    not_algebra hα⟩
  · rw [X, X, lin, lin, diagonal_mul_diagonal, diagonal_mul_diagonal, sub_eq_zero]
    congr 1; funext i; exact mul_comm _ _
  · exact isConnected_range (line_cont continuous_id (continuous_const.mul continuous_id))

end Arche.Lessons.LieGroups.Winding
