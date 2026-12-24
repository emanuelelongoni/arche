import Arche.Lessons.IsingModel.Griffiths

/-!
Step 1 of `prob.ising.phase-transition.proof`: with plus boundary conditions the average of a
product of spins does not increase with the set and does not decrease with `β`, in every dimension.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.Monotone
open Finset

variable {d : ℕ}

/-- The set `A` of points of the grid as a set of points of `Λ`. -/
def inside (Λ A : Finset (Fin d → ℤ)) : Finset Λ := A.subtype (· ∈ Λ)

/-- The spins on `Λ` of a configuration on the whole grid. -/
def res (Λ : Finset (Fin d → ℤ)) (s : (Fin d → ℤ) → Bool) : Λ → Bool := fun x => s x.1

/-- A configuration on `Λ`, continued by the spin 1. -/
def ext (Λ : Finset (Fin d → ℤ)) (τ : Λ → Bool) : (Fin d → ℤ) → Bool :=
  fun x => if h : x ∈ Λ then τ ⟨x, h⟩ else true

lemma res_ext (Λ : Finset (Fin d → ℤ)) (τ : Λ → Bool) : res Λ (ext Λ τ) = τ := by
  funext x; simp [res, ext]

lemma ext_out {Λ : Finset (Fin d → ℤ)} (τ : Λ → Bool) {x : Fin d → ℤ} (h : x ∉ Λ) :
    ext Λ τ x = true := by simp [ext, h]

lemma mon_res {Λ A : Finset (Fin d → ℤ)} (sub : A ⊆ Λ) (s : (Fin d → ℤ) → Bool) :
    mon (res Λ s) (inside Λ A) = ∏ x ∈ A, sp (s x) :=
  prod_subtype_of_mem (fun x => sp (s x)) sub

/-- The coupling between points of the grid. -/
def a (β : ℝ) (x y : Fin d → ℤ) : ℝ := if Nb x y then β else 0

lemma a_symm (β : ℝ) (x y : Fin d → ℤ) : a β x y = a β y x := by simp only [a, nb_comm]

/-- The exponent for plus boundary conditions, written on the grid. -/
def E (Λ : Finset (Fin d → ℤ)) (β : ℝ) (s : (Fin d → ℤ) → Bool) : ℝ :=
  (∑ x ∈ Λ, ∑ y ∈ Λ, a β x y * sp (s x) * sp (s y)) / 2 +
    ∑ x ∈ Λ, β * #((nbs x).filter (· ∉ Λ)) * sp (s x)

lemma weight_grid (Λ : Finset (Fin d → ℤ)) (β : ℝ) (s : (Fin d → ℤ) → Bool) :
    weight (bc Λ β plus) (res Λ s) = Real.exp (E Λ β s) := by
  rw [bc, weight_ising, E]
  congr 2
  · congr 1
    rw [← sum_coe_sort Λ]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_coe_sort Λ]
    exact sum_erase _ (by rw [ite_eq_right fun h => h.ne rfl]; ring)
  · rw [← sum_coe_sort Λ]
    refine sum_congr rfl fun x _ => ?_
    simp [plus, res]

/-- If all spins outside `Λ` are 1, the exponents for `Λ'` and for `Λ` differ by a constant. -/
lemma energy_split {Λ Λ' : Finset (Fin d → ℤ)} (sub : Λ ⊆ Λ') (β : ℝ) :
    ∃ C : ℝ, ∀ s : (Fin d → ℤ) → Bool, (∀ x ∉ Λ, s x = true) → E Λ' β s = E Λ β s + C := by
  set D := Λ' \ Λ
  refine ⟨(∑ x ∈ D, ∑ y ∈ D, a β x y) / 2 + ∑ x ∈ D, β * #((nbs x).filter (· ∉ Λ')),
    fun s hs => ?_⟩
  have one : ∀ x ∈ D, sp (s x) = 1 := fun x hx => by rw [hs x (mem_sdiff.mp hx).2, sp_true]
  have cut (f : (Fin d → ℤ) → ℝ) : ∑ x ∈ Λ', f x = ∑ x ∈ D, f x + ∑ x ∈ Λ, f x :=
    (sum_sdiff sub).symm
  have count (x : Fin d → ℤ) : β * #((nbs x).filter (· ∉ Λ)) =
      β * #((nbs x).filter (· ∉ Λ')) + ∑ y ∈ D, a β x y := by
    have : (nbs x).filter (· ∉ Λ) = (nbs x).filter (· ∉ Λ') ∪ D.filter (Nb x) := by
      ext y
      simp only [mem_filter, mem_union, mem_nbs, D, mem_sdiff]
      have := @sub y
      tauto
    rw [this, card_union_of_disjoint]
    · simp only [a]
      rw [← sum_filter, sum_const, nsmul_eq_mul]; push_cast; ring
    · rw [disjoint_left]
      intro y h k
      exact (mem_filter.mp h).2 (mem_sdiff.mp (mem_filter.mp k).1).1
  have dd : ∑ x ∈ D, ∑ y ∈ D, a β x y * sp (s x) * sp (s y) = ∑ x ∈ D, ∑ y ∈ D, a β x y :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [one x hx, one y hy]; ring
  have ld : ∑ x ∈ Λ, ∑ y ∈ D, a β x y * sp (s x) * sp (s y) =
      ∑ x ∈ Λ, (∑ y ∈ D, a β x y) * sp (s x) :=
    sum_congr rfl fun x _ => by
      rw [sum_mul]; exact sum_congr rfl fun y hy => by rw [one y hy, mul_one]
  have dl : ∑ x ∈ D, ∑ y ∈ Λ, a β x y * sp (s x) * sp (s y) =
      ∑ x ∈ Λ, (∑ y ∈ D, a β x y) * sp (s x) := by
    rw [sum_comm, ← ld]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [a_symm]; ring
  have fd : ∑ x ∈ D, β * #((nbs x).filter (· ∉ Λ')) * sp (s x) =
      ∑ x ∈ D, β * #((nbs x).filter (· ∉ Λ')) :=
    sum_congr rfl fun x hx => by rw [one x hx, mul_one]
  rw [E, E]
  simp only [cut, sum_add_distrib, dd, ld, dl, fd, count, add_mul]
  ring

/-- The function `e`: it is 1 if all spins in `Λ' \ Λ` are 1, and 0 otherwise. -/
def e (Λ Λ' : Finset (Fin d → ℤ)) (σ : Λ' → Bool) : ℝ :=
  ∏ y ∈ (univ : Finset Λ').filter (·.1 ∉ Λ), (1 + sp (σ y)) / 2

/-- Multiplied out, `e` is a sum of products of spins with positive coefficients. -/
lemma e_expand (Λ Λ' : Finset (Fin d → ℤ)) (σ : Λ' → Bool) :
    e Λ Λ' σ = ∑ B ∈ ((univ : Finset Λ').filter (·.1 ∉ Λ)).powerset,
      (1 / 2 ^ #((univ : Finset Λ').filter (·.1 ∉ Λ))) * mon σ B := by
  rw [e, prod_div_distrib, prod_const, prod_one_add, ← mul_sum]
  simp only [mon]; ring

/-- Averages for `Λ` are conditional averages for `Λ'`: a common constant `c` appears. -/
lemma conditional {Λ Λ' : Finset (Fin d → ℤ)} (sub : Λ ⊆ Λ') (β : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A ⊆ Λ, ∑ σ, mon σ (inside Λ' A) * e Λ Λ' σ * weight (bc Λ' β plus) σ =
      c * ∑ τ, mon τ (inside Λ A) * weight (bc Λ β plus) τ := by
  obtain ⟨C, hC⟩ := energy_split sub β
  refine ⟨Real.exp C, Real.exp_pos _, fun A hA => ?_⟩
  rw [mul_sum]
  symm
  refine Fintype.sum_of_injective (fun τ => res Λ' (ext Λ τ)) ?_ _ _ ?_ ?_
  · intro τ τ' h
    rw [← res_ext Λ τ, ← res_ext Λ τ']
    funext x
    exact congrFun h ⟨x.1, sub x.2⟩
  · intro σ no
    have : e Λ Λ' σ = 0 := by
      by_contra ne
      refine no ⟨fun x => σ ⟨x.1, sub x.2⟩, ?_⟩
      funext y
      by_cases h : y.1 ∈ Λ
      · simp [res, ext, h]
      · have := prod_ne_zero_iff.mp ne y (mem_filter.mpr ⟨mem_univ _, h⟩)
        have : σ y = true := by
          cases k : σ y
          · simp [k] at this
          · rfl
        simp [res, ext, h, this]
    rw [this]; ring
  · intro τ
    have one : e Λ Λ' (res Λ' (ext Λ τ)) = 1 := by
      refine prod_eq_one fun y hy => ?_
      rw [res, ext_out τ (mem_filter.mp hy).2]; norm_num
    have w : weight (bc Λ β plus) τ = Real.exp (E Λ β (ext Λ τ)) := by
      rw [← weight_grid, res_ext]
    have m : mon τ (inside Λ A) = ∏ x ∈ A, sp (ext Λ τ x) := by rw [← mon_res hA, res_ext]
    rw [one, weight_grid, mon_res (hA.trans sub), hC _ fun x hx => ext_out τ hx, w, m, Real.exp_add]
    ring

/-- With plus boundary conditions the interaction is nonnegative. -/
lemma bc_nonneg (Λ : Finset (Fin d → ℤ)) {β : ℝ} (hβ : 0 ≤ β) (C : Finset Λ) :
    0 ≤ bc Λ β plus C :=
  ising_nonneg (fun x y => by split_ifs <;> simp [hβ])
    (fun x => mul_nonneg hβ (sum_nonneg fun y _ => by simp [plus])) C

lemma bc_mono (Λ : Finset (Fin d → ℤ)) {β β' : ℝ} (h : β ≤ β') (C : Finset Λ) :
    bc Λ β plus C ≤ bc Λ β' plus C :=
  ising_mono (fun x y => by split_ifs <;> simp [h])
    (fun x => mul_le_mul_of_nonneg_right h (sum_nonneg fun y _ => by simp [plus])) C

/-- Step 1 of `prob.ising.phase-transition.proof`, which is part (a) of the statement. -/
theorem monotone (A Λ : Finset (Fin d → ℤ)) (hA : A ⊆ Λ) (β : ℝ) (hβ : 0 ≤ β) :
    (∀ Λ', Λ ⊆ Λ' → avg (bc Λ' β plus) (fun σ => mon σ (inside Λ' A)) ≤
      avg (bc Λ β plus) (fun σ => mon σ (inside Λ A))) ∧
    ∀ β', β ≤ β' → avg (bc Λ β plus) (fun σ => mon σ (inside Λ A)) ≤
      avg (bc Λ β' plus) (fun σ => mon σ (inside Λ A)) := by
  constructor
  · intro Λ' sub
    set J := bc Λ' β plus
    set M := inside Λ' A
    have nonneg : ∀ C : Finset Λ', C.Nonempty → 0 ≤ J C := fun C _ => bc_nonneg Λ' hβ C
    obtain ⟨c, hc, cond⟩ := conditional sub β
    have top := cond A hA
    have bot : ∑ σ, e Λ Λ' σ * weight J σ = c * part (bc Λ β plus) := by
      have := cond ∅ (empty_subset _)
      have z (L : Finset (Fin d → ℤ)) : inside L ∅ = ∅ := by ext x; simp [inside]
      simpa only [z, mon_empty, one_mul, part] using this
    -- `e` is positively correlated with the product of the spins in `A`
    have corr : avg J (fun σ => mon σ M) * avg J (e Λ Λ') ≤ avg J (fun σ => mon σ M * e Λ Λ' σ) := by
      set S := ((univ : Finset Λ').filter (·.1 ∉ Λ)).powerset
      set r : ℝ := 1 / 2 ^ #((univ : Finset Λ').filter (·.1 ∉ Λ))
      have r0 : 0 ≤ r := by positivity
      have e1 : avg J (e Λ Λ') = ∑ B ∈ S, r * avg J (fun σ => mon σ B) := by
        simp only [avg, e_expand]
        simp_rw [sum_mul]
        rw [sum_comm, sum_div]
        refine sum_congr rfl fun B _ => ?_
        rw [mul_div_assoc', mul_sum]
        exact congrArg (· / _) (sum_congr rfl fun σ _ => by ring)
      have e2 : avg J (fun σ => mon σ M * e Λ Λ' σ) =
          ∑ B ∈ S, r * avg J (fun σ => mon σ M * mon σ B) := by
        simp only [avg, e_expand]
        simp_rw [mul_sum, sum_mul]
        rw [sum_comm, sum_div]
        refine sum_congr rfl fun B _ => ?_
        rw [mul_div_assoc', mul_sum]
        exact congrArg (· / _) (sum_congr rfl fun σ _ => by ring)
      rw [e1, e2, mul_sum]
      refine sum_le_sum fun B _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (Griffiths.certificate J nonneg M B).2.1 r0
    have Z := part_pos J
    have z := part_pos (bc Λ β plus)
    have x1 : avg J (e Λ Λ') = c * part (bc Λ β plus) / part J := by rw [avg, bot]
    have x2 : avg J (fun σ => mon σ M * e Λ Λ' σ) =
        avg (bc Λ β plus) (fun σ => mon σ (inside Λ A)) * (c * part (bc Λ β plus) / part J) := by
      rw [avg, top, avg]; field_simp
    rw [x1, x2] at corr
    exact le_of_mul_le_mul_right corr (div_pos (mul_pos hc z) Z)
  · intro β' h
    exact (Griffiths.certificate (bc Λ β plus) (fun C _ => bc_nonneg Λ hβ C) (inside Λ A) ∅).2.2 _
      fun C _ => bc_mono Λ h C

end Arche.Lessons.IsingModel.Monotone
