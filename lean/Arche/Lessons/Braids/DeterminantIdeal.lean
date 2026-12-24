import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic

/-!
# The ideals of determinants of a module (`grp.braids.determinant-ideal`)

The generators are indexed by a finite type `ι`; in the main theorem this is `Fin n`.
-/

namespace Arche.Lessons.Braids.DeterminantIdeal
open Matrix

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The module of all relations: the rows `a` with `∑ aᵢ gᵢ = 0`. -/
def Rel {ι : Type*} [Fintype ι] (g : ι → M) : Submodule R (ι → R) where
  carrier := {a | ∑ i, a i • g i = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, add_smul, Finset.sum_add_distrib] at *
    rw [ha, hb, add_zero]
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum] at *
    rw [ha, smul_zero]

lemma mem_Rel {ι : Type*} [Fintype ι] {g : ι → M} {a : ι → R} :
    a ∈ Rel g ↔ ∑ i, a i • g i = 0 := Iff.rfl

/-- The determinants of size `s` that one gets by choosing `s` different rows from `A` and `s`
different columns, in any order. -/
def Minors {ι : Type*} (A : Set (ι → R)) (s : ℕ) : Set R :=
  {x | ∃ (r : Fin s → ι → R) (c : Fin s → ι), (∀ i, r i ∈ A) ∧ r.Injective ∧ c.Injective ∧
    x = (Matrix.of fun i j => r i (c j)).det}

/-- The ideal `E_k` for `n = |ι|` generators and the set `A` of relations. -/
noncomputable def E {ι : Type*} [Fintype ι] (A : Set (ι → R)) (k : ℕ) : Ideal R :=
  if Fintype.card ι ≤ k then ⊤ else Ideal.span (Minors A (Fintype.card ι - k))

/-- The ideal of all determinants of size `s`; rows and columns may be repeated. -/
def J {ι : Type*} (A : Set (ι → R)) (s : ℕ) : Ideal R :=
  Ideal.span {x | ∃ (r : Fin s → ι → R) (c : Fin s → ι), (∀ i, r i ∈ A) ∧
    x = (Matrix.of fun i j => r i (c j)).det}

variable {ι : Type*}

lemma det_mem_J {A : Set (ι → R)} {s : ℕ} (r : Fin s → ι → R) (c : Fin s → ι)
    (h : ∀ i, r i ∈ A) : (Matrix.of fun i j => r i (c j)).det ∈ J A s :=
  Ideal.subset_span ⟨r, c, h, rfl⟩

lemma J_le {A : Set (ι → R)} {s : ℕ} {I : Ideal R}
    (h : ∀ (r : Fin s → ι → R) (c : Fin s → ι), (∀ i, r i ∈ A) →
      (Matrix.of fun i j => r i (c j)).det ∈ I) : J A s ≤ I := by
  rw [J, Ideal.span_le]
  rintro _ ⟨r, c, hr, rfl⟩
  exact h r c hr

/-- A determinant with a repeated row or column is `0`. -/
lemma span_Minors (A : Set (ι → R)) (s : ℕ) : Ideal.span (Minors A s) = J A s := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨r, c, hr, -, -, rfl⟩
    exact det_mem_J r c hr
  · refine J_le fun r c hr => ?_
    by_cases h1 : r.Injective
    · by_cases h2 : c.Injective
      · exact Ideal.subset_span ⟨r, c, hr, h1, h2, rfl⟩
      · obtain ⟨i, j, e, ne⟩ : ∃ i j, c i = c j ∧ i ≠ j := by
          simpa [Function.Injective] using h2
        rw [det_zero_of_column_eq ne fun a => by simp [e]]; exact zero_mem _
    · obtain ⟨i, j, e, ne⟩ : ∃ i j, r i = r j ∧ i ≠ j := by
        simpa [Function.Injective] using h1
      rw [det_zero_of_row_eq ne (by funext a; simp [e])]; exact zero_mem _

lemma J_zero (A : Set (ι → R)) : J A 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  simpa using det_mem_J (A := A) (s := 0) Fin.elim0 Fin.elim0 (fun i => i.elim0)

lemma E_eq [Fintype ι] (A : Set (ι → R)) (k : ℕ) : E A k = J A (Fintype.card ι - k) := by
  rw [E]
  split_ifs with h
  · rw [Nat.sub_eq_zero_of_le h, J_zero]
  · exact span_Minors _ _

/-! ### Step 1 -/

/-- A determinant is linear in each row. So a determinant whose rows are combinations of elements of
`C` is a combination of determinants whose rows belong to `C`. -/
lemma det_mem {s : ℕ} {I : Ideal R} {C : Set (Fin s → R)}
    (h : ∀ N : Matrix (Fin s) (Fin s) R, (∀ i, N i ∈ C) → N.det ∈ I)
    (N : Matrix (Fin s) (Fin s) R) (hN : ∀ i, N i ∈ Submodule.span R C) : N.det ∈ I := by
  have key : ∀ (S : Finset (Fin s)) (N : Matrix (Fin s) (Fin s) R),
      (∀ i ∈ S, N i ∈ Submodule.span R C) → (∀ i ∉ S, N i ∈ C) → N.det ∈ I := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun N _ h2 => h N fun i => h2 i (by simp)
    | insert a S ha ih =>
      intro N h1 h2
      have step : ∀ x ∈ Submodule.span R C, (N.updateRow a x).det ∈ I := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          refine ih _ (fun i hi => ?_) fun i hi => ?_
          · rw [updateRow_ne (by rintro rfl; exact ha hi)]
            exact h1 i (Finset.mem_insert_of_mem hi)
          · by_cases e : i = a
            · subst e; rwa [updateRow_self]
            · rw [updateRow_ne e]; exact h2 i (by simp [e, hi])
        | zero => rw [det_eq_zero_of_row_eq_zero a (by simp)]; exact zero_mem _
        | add x y _ _ hx hy => rw [det_updateRow_add]; exact add_mem hx hy
        | smul c x _ hx => rw [det_updateRow_smul]; exact I.mul_mem_left c hx
      have := step (N a) (h1 a (Finset.mem_insert_self _ _))
      rwa [updateRow_eq_self] at this
  exact key Finset.univ N (fun i _ => hN i) (by simp)

/-- Step 1. The ideal does not depend on the set that generates the relations. -/
lemma J_span (A : Set (ι → R)) (s : ℕ) : J (Submodule.span R A : Set (ι → R)) s = J A s := by
  apply le_antisymm
  · refine J_le fun r c hr => ?_
    refine det_mem (C := LinearMap.funLeft R R c '' A) (fun N hN => ?_) _ fun i => ?_
    · choose a ha e using hN
      have : N = Matrix.of fun i j => a i (c j) := by
        funext i; rw [← e i]; rfl
      rw [this]; exact det_mem_J a c ha
    · rw [← Submodule.map_span]
      exact ⟨r i, hr i, rfl⟩
  · exact J_le fun r c hr => det_mem_J r c fun i => Submodule.subset_span (hr i)

/-! ### Step 2 -/

/-- Add `b_i` times the last column to the column `i`. The last column has the index `none`. -/
def shear (b : ι → R) : (Option ι → R) →ₗ[R] (Option ι → R) where
  toFun x := fun o => x o + o.elim 0 b * x none
  map_add' x y := by funext o; simp; ring
  map_smul' c x := by funext o; simp; ring

lemma shear_none (b : ι → R) (x : Option ι → R) : shear b x none = x none := by simp [shear]
lemma shear_some (b : ι → R) (x : Option ι → R) (i : ι) :
    shear b x (some i) = x (some i) + b i * x none := by simp [shear]

lemma shear_neg (b : ι → R) (x : Option ι → R) : shear (-b) (shear b x) = x := by
  funext o
  cases o with
  | none => simp [shear_none]
  | some i => simp [shear_some, shear_none]

/-- Each new determinant is a combination of old ones, because it is linear in the columns. -/
lemma J_shear_le (b : ι → R) (A : Set (Option ι → R)) (s : ℕ) : J (shear b '' A) s ≤ J A s := by
  refine J_le fun r c hr => ?_
  choose a ha e using hr
  rw [← det_transpose]
  refine det_mem (C := Set.range fun o => fun i => a i o) (fun N hN => ?_) _ fun j => ?_
  · choose c' e' using hN
    have : N = (Matrix.of fun i j => a i (c' j))ᵀ := by
      funext i; rw [← e' i]; rfl
    rw [this, det_transpose]; exact det_mem_J a c' ha
  · have : (Matrix.of fun i j => r i (c j))ᵀ j =
        (fun i => a i (c j)) + (c j).elim 0 b • fun i => a i none := by
      funext i
      simp only [transpose_apply, of_apply, ← e i]
      rfl
    rw [this]
    exact add_mem (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

/-- The operation can be reversed, so the ideal does not change. -/
lemma J_shear (b : ι → R) (A : Set (Option ι → R)) (s : ℕ) : J (shear b '' A) s = J A s := by
  apply le_antisymm (J_shear_le b A s)
  have : A = shear (-b) '' (shear b '' A) := by
    rw [Set.image_image]; simp [shear_neg]
  conv_lhs => rw [this]
  exact J_shear_le _ _ _

/-- The row `(a, 0)`. -/
def pad (a : ι → R) : Option ι → R := fun o => o.elim 0 a
/-- The row `(0, …, 0, 1)`. -/
def lastRow : Option ι → R := fun o => o.elim 1 0

@[simp] lemma pad_none (a : ι → R) : pad a none = 0 := rfl
@[simp] lemma pad_some (a : ι → R) (i : ι) : pad a (some i) = a i := rfl
@[simp] lemma lastRow_none : (lastRow : Option ι → R) none = 1 := rfl
@[simp] lemma lastRow_some (i : ι) : (lastRow : Option ι → R) (some i) = 0 := rfl

/-- A determinant with rows `(a, 0)` is one with rows from `A`, or it has a column `0`. -/
lemma pad_minor (A : Set (ι → R)) {s : ℕ} (r : Fin s → Option ι → R) (c : Fin s → Option ι)
    (h : ∀ i, r i ∈ pad '' A) : (Matrix.of fun i j => r i (c j)).det ∈ J A s := by
  choose a ha e using h
  by_cases hc : ∃ j, c j = none
  · obtain ⟨j, hj⟩ := hc
    rw [det_eq_zero_of_column_eq_zero j fun i => by simp [hj, ← e i]]; exact zero_mem _
  · have : ∀ j, ∃ i, c j = some i := fun j => Option.ne_none_iff_exists'.1 fun h => hc ⟨j, h⟩
    choose c' hc' using this
    have : (Matrix.of fun i j => r i (c j)) = Matrix.of fun i j => a i (c' j) := by
      funext i j; simp [hc', ← e i]
    rw [this]; exact det_mem_J a c' ha

/-- The comparison of the determinants of size `s+1` of the matrix with the rows `(a,0)` and
`(0,…,0,1)` with those of size `s` of the old matrix. For `s = 0` the entry `1` occurs. -/
lemma J_border (A : Set (ι → R)) (s : ℕ) : J (insert lastRow (pad '' A)) (s + 1) = J A s := by
  apply le_antisymm
  · refine J_le fun r c hr => ?_
    -- expansion along a row `i₀` such that all other rows are `(a, 0)`
    have expand : ∀ i₀, (∀ i, i ≠ i₀ → r i ∈ pad '' A) →
        (Matrix.of fun i j => r i (c j)).det ∈ J A s := by
      intro i₀ h
      rw [det_succ_row _ i₀]
      refine sum_mem fun j _ => Ideal.mul_mem_left _ _ ?_
      exact pad_minor A (fun i => r (i₀.succAbove i)) (fun k => c (j.succAbove k))
        fun i => h _ (Fin.succAbove_ne _ _)
    by_cases h : ∃ i₀, r i₀ = lastRow
    · obtain ⟨i₀, h₀⟩ := h
      by_cases h' : ∃ i, i ≠ i₀ ∧ r i = lastRow
      · obtain ⟨i, ne, hi⟩ := h'
        rw [det_zero_of_row_eq ne (by funext j; simp [h₀, hi])]; exact zero_mem _
      · exact expand i₀ fun i ne => (hr i).resolve_left fun e => h' ⟨i, ne, e⟩
    · exact expand 0 fun i _ => (hr i).resolve_left fun e => h ⟨i, e⟩
  · refine J_le fun r c hr => ?_
    have := det_mem_J (A := insert lastRow (pad '' A)) (s := s + 1)
      (Fin.cons lastRow fun i => pad (r i)) (Fin.cons none fun j => some (c j))
      (fun i => by
        cases i using Fin.cases with
        | zero => exact Or.inl rfl
        | succ i => exact Or.inr ⟨r i, hr i, rfl⟩)
    rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero (fun j _ => by simp)] at this
    simpa [submatrix] using this

/-- The ideal for all relations between the generators `g`. -/
noncomputable def F [Fintype ι] (g : ι → M) (k : ℕ) : Ideal R := J (Rel (R := R) g : Set (ι → R)) (Fintype.card ι - k)

/-- Step 2. One more generator `∑ bᵢ gᵢ` does not change the ideal. -/
lemma F_option [Fintype ι] (g : ι → M) (g' : Option ι → M) (h : ∀ i, g' (some i) = g i)
    (b : ι → R) (hb : g' none = ∑ i, b i • g i) (k : ℕ) :
    F (R := R) g' k = F (R := R) g k := by
  -- the relations are generated by the rows `(a, 0)` and `(-b, 1)`
  set last : Option ι → R := fun o => o.elim 1 (-b)
  have span : Submodule.span R (insert last (pad '' (Rel (R := R) g : Set (ι → R)))) = Rel g' := by
    apply le_antisymm
    · rw [Submodule.span_le, Set.insert_subset_iff]
      constructor
      · rw [SetLike.mem_coe, mem_Rel, Fintype.sum_option]
        simp [last, h, hb]
      · rintro _ ⟨a, ha, rfl⟩
        rw [SetLike.mem_coe, mem_Rel, Fintype.sum_option]
        simpa [h] using mem_Rel.1 ha
    · intro x hx
      rw [mem_Rel, Fintype.sum_option] at hx
      have e : x = x none • last + pad (fun i => x (some i) + x none * b i) := by
        funext o; cases o <;> simp [last]
      rw [e]
      refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.subset_span (Or.inr ⟨_, ?_, rfl⟩))
      rw [SetLike.mem_coe, mem_Rel]
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [hb] at hx; simp only [h] at hx; rw [add_comm]; exact hx
  -- the column operation
  have image : shear b '' (insert last (pad '' (Rel (R := R) g : Set (ι → R)))) =
      insert lastRow (pad '' (Rel (R := R) g : Set (ι → R))) := by
    have e1 : shear b last = lastRow := by
      funext o; cases o <;> simp [shear_none, shear_some, last]
    have e2 : ∀ a, shear b (pad a) = pad a := fun a => by
      funext o; cases o <;> simp [shear_none, shear_some]
    rw [Set.image_insert_eq, e1, Set.image_image]; simp only [e2]
  rw [F, F, ← span, J_span, ← J_shear b, image, Fintype.card_option]
  rcases le_or_gt k (Fintype.card ι) with hk | hk
  · rw [Nat.sub_add_comm hk, J_border]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le hk.le, J_zero, J_zero]

/-! ### Step 3 -/

/-- The order and the names of the generators do not matter. -/
lemma F_equiv {κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (g : κ → M) (k : ℕ) :
    F (R := R) (g ∘ e) k = F (R := R) g k := by
  rw [F, F, Fintype.card_congr e]
  apply le_antisymm <;> refine J_le fun r c hr => ?_
  · have := det_mem_J (A := (Rel (R := R) g : Set (κ → R))) (fun i => r i ∘ e.symm) (e ∘ c)
      (fun i => by
        have := hr i
        rw [SetLike.mem_coe, mem_Rel] at this ⊢
        rw [← this, ← e.sum_comp]; simp)
    simpa using this
  · have := det_mem_J (A := (Rel (R := R) (g ∘ e) : Set (ι → R))) (fun i => r i ∘ e) (e.symm ∘ c)
      (fun i => by
        have := hr i
        rw [SetLike.mem_coe, mem_Rel] at this ⊢
        rw [← this, ← e.sum_comp]; rfl)
    simpa using this

/-- Finitely many further elements do not change the ideal. -/
lemma F_sum [Fintype ι] (g : ι → M) (hg : Submodule.span R (Set.range g) = ⊤) {m : ℕ}
    (h : Fin m → M) (k : ℕ) : F (R := R) (Sum.elim g h) k = F (R := R) g k := by
  induction m with
  | zero =>
    rw [← F_equiv (Equiv.sumEmpty ι (Fin 0)).symm]; rfl
  | succ m ih =>
    rw [← ih (h ∘ Fin.castSucc)]
    -- the new element is a combination of the elements before it
    obtain ⟨b, hb⟩ : ∃ b : ι ⊕ Fin m → R,
        ∑ x, b x • Sum.elim g (h ∘ Fin.castSucc) x = h (Fin.last m) := by
      have : h (Fin.last m) ∈ Submodule.span R (Set.range g) := by rw [hg]; trivial
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 this
      exact ⟨Sum.elim a 0, by simpa using ha⟩
    let e : Option (ι ⊕ Fin m) ≃ ι ⊕ Fin (m + 1) :=
      { toFun := fun o => o.elim (.inr (Fin.last m)) (Sum.map id Fin.castSucc)
        invFun := Sum.elim (fun i => some (.inl i))
          (Fin.lastCases (motive := fun _ => Option (ι ⊕ Fin m)) none fun j => some (.inr j))
        left_inv := by rintro (_ | _ | _) <;> simp
        right_inv := by
          rintro (_ | j)
          · simp
          · cases j using Fin.lastCases <;> simp }
    rw [← F_equiv e]
    refine F_option _ _ (fun x => ?_) b hb.symm k
    cases x <;> rfl

/-- `grp.braids.determinant-ideal.proof`. The ideal `E_k` depends only on the module `M` and on `k`. -/
theorem determinant_ideal {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {n m : ℕ} (g : Fin n → M) (h : Fin m → M)
    (hg : Submodule.span R (Set.range g) = ⊤) (hh : Submodule.span R (Set.range h) = ⊤)
    (A : Set (Fin n → R)) (A' : Set (Fin m → R))
    (hA : Submodule.span R A = Rel g) (hA' : Submodule.span R A' = Rel h) (k : ℕ) :
    E A k = E A' k := by
  have e1 : E A k = F (R := R) g k := by rw [E_eq, F, ← hA, J_span]
  have e2 : E A' k = F (R := R) h k := by rw [E_eq, F, ← hA', J_span]
  rw [e1, e2, ← F_sum g hg h k, ← F_sum h hh g k, ← F_equiv (Equiv.sumComm (Fin n) (Fin m))]
  congr 1
  funext x
  cases x <;> rfl

end Arche.Lessons.Braids.DeterminantIdeal
