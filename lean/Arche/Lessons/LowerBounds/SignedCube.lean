import Arche.Lessons.LowerBounds.Query
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Huang's theorem on the subsets of the cube with more than half of the points. -/

namespace Arche.Lessons.LowerBounds.SignedCube

open Finset Query

variable {n : ℕ}

/-- Two inputs are neighbours if they differ in exactly one place. -/
def Neigh (u v : Cube n) : Prop := (univ.filter fun i => u i ≠ v i).card = 1

instance (u v : Cube n) : Decidable (Neigh u v) := by unfold Neigh; infer_instance

theorem Neigh.symm {u v : Cube n} (h : Neigh u v) : Neigh v u := by
  unfold Neigh at *; rw [← h]; congr 1; ext i; simp [ne_comm]

/-- The neighbours are the inputs with one changed place. -/
theorem Neigh.eq_change {u v : Cube n} (h : Neigh u v) : ∃ i, v = change u i := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
  refine ⟨i, funext fun j => ?_⟩
  have hj : u j ≠ v j ↔ j = i := by
    have := Finset.ext_iff.1 hi j; simpa using this
  by_cases e : j = i
  · subst e
    have := hj.2 rfl
    simp only [change, Function.update_self]
    revert this; cases u j <;> cases v j <;> simp
  · rw [change, Function.update_of_ne e]
    by_contra h'; exact e (hj.1 (Ne.symm h'))

/-! ### Step 1: the matrix -/

/-- The entries of `A_n`: `A_{n+1}` has the blocks `A_n`, `1`, `1`, `-A_n`; the blocks belong to
the last place. -/
def A : (n : ℕ) → Cube n → Cube n → ℝ
  | 0, _, _ => 0
  | n + 1, u, v =>
      if u (Fin.last n) = v (Fin.last n) then
        (if u (Fin.last n) then -A n (Fin.init u) (Fin.init v) else A n (Fin.init u) (Fin.init v))
      else if (Fin.init u : Cube n) = Fin.init v then 1 else 0

theorem A_symm : ∀ (n : ℕ) (u v : Cube n), A n u v = A n v u
  | 0, _, _ => rfl
  | n + 1, u, v => by
    unfold A
    rw [A_symm n (Fin.init u) (Fin.init v)]
    by_cases h : u (Fin.last n) = v (Fin.last n)
    · simp [h]
    · simp [h, Ne.symm h, eq_comm]

theorem diff_succ (u v : Cube (n + 1)) :
    (univ.filter fun i => u i ≠ v i).card =
      (univ.filter fun i : Fin n => (Fin.init u : Cube n) i ≠ (Fin.init v : Cube n) i).card +
        if u (Fin.last n) = v (Fin.last n) then 0 else 1 := by
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  congr 1
  by_cases h : u (Fin.last n) = v (Fin.last n) <;> simp [h]

theorem diff_zero (u v : Cube n) : (univ.filter fun i => u i ≠ v i).card = 0 ↔ u = v := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, funext_iff]; simp

/-- The entry is `1` or `-1` for neighbours, and `0` otherwise. -/
theorem A_entries : ∀ (n : ℕ) (u v : Cube n),
    (Neigh u v → A n u v = 1 ∨ A n u v = -1) ∧ (¬ Neigh u v → A n u v = 0)
  | 0, u, v => ⟨fun h => by simp [Neigh] at h, fun _ => rfl⟩
  | n + 1, u, v => by
    have ih := A_entries n (Fin.init u) (Fin.init v)
    unfold Neigh at ih ⊢
    rw [diff_succ]
    unfold A
    by_cases h : u (Fin.last n) = v (Fin.last n)
    · simp only [h, ite_true, add_zero]
      cases v (Fin.last n)
      · simpa using ih
      · simp only [ite_true]
        refine ⟨fun h' => ?_, fun h' => by rw [ih.2 h', neg_zero]⟩
        rcases ih.1 h' with e | e <;> simp [e]
    · simp only [h, ite_false, Nat.add_eq_right, diff_zero]
      exact ⟨fun h' => .inl (by simp [h']), fun h' => by simp [h']⟩

theorem A_diag (u : Cube n) : A n u u = 0 := (A_entries n u u).2 (by simp [Neigh])

theorem sum_cube (g : Cube (n + 1) → ℝ) :
    ∑ w, g w = ∑ w : Cube n, g (Fin.snoc (α := fun _ => Bool) w false) +
      ∑ w : Cube n, g (Fin.snoc (α := fun _ => Bool) w true) := by
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  rfl

/-- `A_n² = n`. -/
theorem A_sq : ∀ (n : ℕ) (u v : Cube n),
    ∑ w, A n u w * A n w v = if u = v then (n : ℝ) else 0
  | 0, u, v => by simp [A]
  | n + 1, u, v => by
    have ih := A_sq n (Fin.init u) (Fin.init v)
    have huv : u = v ↔ (Fin.init u : Cube n) = Fin.init v ∧ u (Fin.last n) = v (Fin.last n) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        rw [← Fin.snoc_init_self (α := fun _ => Bool) u, h1, h2, Fin.snoc_init_self]
    rw [sum_cube]
    simp only [A, Fin.snoc_last, Fin.init_snoc, huv]
    cases hu : u (Fin.last n) <;> cases hv : v (Fin.last n) <;>
      simp [ih, Finset.sum_ite_eq, Finset.sum_ite_eq'] <;>
      split_ifs <;> simp [add_comm]

/-! ### Step 2: a large eigenspace -/

/-- The matrix as a linear map. -/
noncomputable def L (n : ℕ) : (Cube n → ℝ) →ₗ[ℝ] (Cube n → ℝ) := (Matrix.of (A n)).mulVecLin

theorem L_apply (v : Cube n → ℝ) (u : Cube n) : L n v u = ∑ w, A n u w * v w := by
  simp [L, Matrix.mulVec, dotProduct]

theorem L_L (v : Cube n → ℝ) : L n (L n v) = (n : ℝ) • v := by
  funext u
  simp only [L_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, A_sq]
  simp

theorem L_trace : LinearMap.trace ℝ _ (L n) = 0 := by
  rw [L, Matrix.trace_mulVecLin_eq, Matrix.trace]
  exact Finset.sum_eq_zero fun u _ => A_diag u

/-- The eigenspace of the number `r`. -/
noncomputable def V (n : ℕ) (r : ℝ) : Submodule ℝ (Cube n → ℝ) := LinearMap.ker (L n - r • LinearMap.id)

theorem mem_V {r : ℝ} {v : Cube n → ℝ} : v ∈ V n r ↔ L n v = r • v := by
  simp [V, LinearMap.mem_ker, sub_eq_zero]

/-- The eigenspaces of `√n` and of `-√n` have the dimension `N/2`. The map
`v ↦ ½ (v + r⁻¹ A v)` is the projection to the eigenspace of `r = ±√n`, and its trace is `N/2`,
since the trace of `A` is `0`. -/
theorem dim_V (hn : 1 ≤ n) {r : ℝ} (hr : r ^ 2 = n) : 2 * Module.finrank ℝ (V n r) = 2 ^ n := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    norm_num at hr; linarith
  let p : (Cube n → ℝ) →ₗ[ℝ] (Cube n → ℝ) := (1 / 2 : ℝ) • (LinearMap.id + r⁻¹ • L n)
  have hp : LinearMap.IsProj (V n r) p := by
    constructor
    · intro v
      rw [mem_V]
      simp only [p, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul,
        map_add, L_L, ← hr]
      funext u
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp
      ring
    · intro v hv
      rw [mem_V] at hv
      simp only [p, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hv]
      funext u
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp
      ring
  have h := hp.trace
  simp only [p, map_smul, map_add, L_trace, LinearMap.trace_id,
    smul_eq_mul] at h
  have hN : Module.finrank ℝ (Cube n → ℝ) = 2 ^ n := by
    rw [Module.finrank_fintype_fun_eq_card]; simp [Cube]
  rw [hN] at h
  have : (2 * Module.finrank ℝ (V n r) : ℝ) = 2 ^ n := by rw [← h]; push_cast; ring
  exact_mod_cast this

/-! ### Step 3 -/

/-- The vectors that are `0` outside `H`. -/
noncomputable def Z (H : Finset (Cube n)) : Submodule ℝ (Cube n → ℝ) :=
  LinearMap.ker (LinearMap.funLeft ℝ ℝ (Subtype.val : {u // u ∉ H} → Cube n))

theorem mem_Z {H : Finset (Cube n)} {v : Cube n → ℝ} : v ∈ Z H ↔ ∀ u ∉ H, v u = 0 := by
  rw [Z, LinearMap.mem_ker, funext_iff]
  simp [LinearMap.funLeft_apply]

theorem dim_Z (H : Finset (Cube n)) : H.card ≤ Module.finrank ℝ (Z H) := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.funLeft ℝ ℝ (Subtype.val : {u // u ∉ H} → Cube n))
  have h2 := Submodule.finrank_le (LinearMap.range
    (LinearMap.funLeft ℝ ℝ (Subtype.val : {u // u ∉ H} → Cube n)))
  rw [Module.finrank_fintype_fun_eq_card] at h h2
  have h3 : Fintype.card {u // u ∉ H} = Fintype.card (Cube n) - H.card := by
    rw [Fintype.card_subtype_compl]; simp
  have h4 := Finset.card_le_univ H
  unfold Z
  omega

theorem many_neighbours (hn : 1 ≤ n) (H : Finset (Cube n)) (hH : 2 ^ (n - 1) < H.card) :
    ∃ u ∈ H, √(n : ℝ) ≤ ((H.filter fun v => Neigh u v).card : ℝ) := by
  -- Grassmann's formula gives a vector `v ≠ 0` in both spaces
  have hdim := dim_V hn (Real.sq_sqrt (Nat.cast_nonneg n))
  have hG := Submodule.finrank_sup_add_finrank_inf_eq (V n √(n : ℝ)) (Z H)
  have hsup := Submodule.finrank_le (V n √(n : ℝ) ⊔ Z H)
  rw [Module.finrank_fintype_fun_eq_card, show Fintype.card (Cube n) = 2 ^ n by simp [Cube]] at hsup
  have hZ := dim_Z H
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : 0 < Module.finrank ℝ (V n √(n : ℝ) ⊓ Z H : Submodule ℝ (Cube n → ℝ)) := by omega
  obtain ⟨⟨v, hv⟩, hv0⟩ := (Module.finrank_pos_iff_exists_ne_zero.1 hpos)
  have hv0 : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hV := mem_V.1 (Submodule.mem_inf.1 hv).1
  have hZ' := mem_Z.1 (Submodule.mem_inf.1 hv).2
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image univ (fun u => |v u|) univ_nonempty
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hv0
  have hupos : 0 < |v u| := (abs_pos.2 hw).trans_le (hu w (mem_univ w))
  refine ⟨u, by_contra fun h => (abs_pos.1 hupos) (hZ' u h), ?_⟩
  have hrow : √(n : ℝ) * v u = ∑ w, A n u w * v w := by
    rw [← L_apply, hV]; rfl
  refine le_of_mul_le_mul_right ?_ hupos
  calc √(n : ℝ) * |v u| = |∑ w, A n u w * v w| := by
        rw [← hrow, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ ∑ w, |A n u w * v w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w, if w ∈ H.filter (fun v => Neigh u v) then |v u| else 0 := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [abs_mul]
        by_cases hN : Neigh u w
        · have h1 : |A n u w| = 1 := by rcases (A_entries n u w).1 hN with e | e <;> simp [e]
          by_cases hwH : w ∈ H
          · rw [ite_eq_left (Finset.mem_filter.2 ⟨hwH, hN⟩), h1, one_mul]
            exact hu w (mem_univ w)
          · rw [hZ' w hwH, ite_eq_right (fun h => hwH (Finset.mem_filter.1 h).1)]; simp
        · rw [(A_entries n u w).2 hN, ite_eq_right (fun h => hN (Finset.mem_filter.1 h).2)]; simp
    _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-! ### Exactly half of the points is not enough -/

theorem ones_change (x : Cube n) (i : Fin n) :
    (univ.filter fun j => change x i j = true) = symmDiff (univ.filter fun j => x j = true) {i} := by
  ext j
  rw [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_singleton]
  simp only [change, mem_univ, true_and]
  by_cases h : j = i
  · subst h; cases x j <;> simp
  · simp [h]

/-- Adding or removing one element changes the parity of the number of elements. -/
theorem odd_symmDiff {α : Type*} [DecidableEq α] (T : Finset α) (i : α) :
    Odd (symmDiff T {i}).card ↔ ¬ Odd T.card := by
  by_cases h : i ∈ T
  · have : symmDiff T {i} = T.erase i := by
      ext j
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (h' | ⟨rfl, h'⟩)
        · exact h'.symm
        · exact absurd h h'
      · exact fun h' => .inl h'.symm
    rw [this, ← Finset.card_erase_add_one h, Nat.odd_add_one, not_not]
  · have : symmDiff T {i} = insert i T := by
      ext j
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (h' | h')
        · exact .inr h'.1
        · exact .inl h'.1
      · rintro (rfl | h')
        · exact .inr ⟨rfl, h⟩
        · exact .inl ⟨h', fun e => h (e ▸ h')⟩
    rw [this, Finset.card_insert_of_notMem h, Nat.odd_add_one]

/-- The inputs with an even number of ones. -/
def evens (n : ℕ) : Finset (Cube n) :=
  univ.filter fun x => ¬ Odd (univ.filter fun j => x j = true).card

theorem half (hn : 1 ≤ n) :
    (evens n).card = 2 ^ (n - 1) ∧ ∀ u ∈ evens n, ∀ v ∈ evens n, ¬ Neigh u v := by
  have hodd : ∀ (x : Cube n) i, Odd (univ.filter fun j => change x i j = true).card ↔
      ¬ Odd (univ.filter fun j => x j = true).card := fun x i => by rw [ones_change, odd_symmDiff]
  constructor
  · let i : Fin n := ⟨0, hn⟩
    have hinv : ∀ x : Cube n, change (change x i) i = x := fun x => by simp [change]
    have h1 : (evens n).card =
        (univ.filter fun x : Cube n => Odd (univ.filter fun j => x j = true).card).card := by
      refine Finset.card_nbij' (fun x => change x i) (fun x => change x i) ?_ ?_ ?_ ?_
      · intro x hx
        have hx := (Finset.mem_filter.1 hx).2
        exact Finset.mem_filter.2 ⟨mem_univ _, (hodd x i).2 hx⟩
      · intro x hx
        have hx := (Finset.mem_filter.1 hx).2
        exact Finset.mem_filter.2 ⟨mem_univ _, fun h => (hodd x i).1 h hx⟩
      · intro x _; exact hinv x
      · intro x _; exact hinv x
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Cube n)))
      (fun x => Odd (univ.filter fun j => x j = true).card)
    rw [card_univ, show Fintype.card (Cube n) = 2 ^ n by simp [Cube]] at h2
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    unfold evens at h1 ⊢
    omega
  · intro u hu v hv h
    obtain ⟨i, rfl⟩ := h.eq_change
    exact (Finset.mem_filter.1 hv).2 ((hodd u i).2 (Finset.mem_filter.1 hu).2)

/-- `logic.lower-bounds.cube.proof`. If `H` has more than `2^(n-1)` elements, some element of `H`
has at least `√n` neighbours in `H`. With exactly `2^(n-1)` elements this is false: no two inputs
with an even number of ones are neighbours. -/
theorem certificate (n : ℕ) (hn : 1 ≤ n) :
    (∀ H : Finset (Cube n), 2 ^ (n - 1) < H.card →
      ∃ u ∈ H, √(n : ℝ) ≤ ((H.filter fun v => Neigh u v).card : ℝ)) ∧
    ∃ H : Finset (Cube n), H.card = 2 ^ (n - 1) ∧ ∀ u ∈ H, ∀ v ∈ H, ¬ Neigh u v :=
  ⟨many_neighbours hn, evens n, half hn⟩

end Arche.Lessons.LowerBounds.SignedCube
