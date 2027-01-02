import Arche.Lessons.Next.N10Walls.OrdersFaces
import Arche.Lessons.Polytopes.Football

/-! x.geo.walls.orders.solution: the solid of all orders is simple, and its numbers `h_i` count the
orders by the number of the `k` to the left of `k + 1`. The faces are in `OrdersFaces`. -/

open Set Module Nat
namespace Arche.Lessons.Next.N10Walls.Orders
open Polytopes Polytopes.Shared TwoDescriptions Faces Sections DehnSommerville Shared2 OrdersFaces

variable {m : ℕ} (σ : Order m)

/-- Coefficients that grow along the sequence of the places of `1, 2, ...`, except between the
numbers `k` and `k + 1` with `k ∈ S`. -/
noncomputable def coeff (S : Set (Fin m)) : Fin (m + 1) → ℝ := fun i =>
  ({k : Fin m | k ∉ S ∧ k.castSucc < σ i}.ncard : ℝ)

lemma coeff_top (S : Set (Fin m)) : σ ∈ Top (coeff σ S) := by
  rw [top_iff]
  intro k l kl
  refine Nat.cast_le.mpr (ncard_le_ncard (fun j hj => ⟨hj.1, ?_⟩) (toFinite _))
  have := hj.2
  rw [Equiv.apply_symm_apply] at this ⊢
  exact this.trans_le kl

/-- Step 3. Each set of the `k` is possible. -/
lemma coeff_joined (S : Set (Fin m)) : joined (coeff σ S) σ = S := by
  ext k
  change (_ : ℝ) = _ ↔ _
  rw [coeff, coeff, Nat.cast_inj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  by_cases hk : k ∈ S
  · refine iff_of_true (congrArg _ ?_) hk
    ext j
    refine and_congr_right fun hj => ?_
    have : j ≠ k := fun e => hj (e ▸ hk)
    rw [Fin.lt_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc]
    have := fun e => this (Fin.ext e)
    omega
  · refine iff_of_false (fun e => ?_) hk
    have lt : {j : Fin m | j ∉ S ∧ j.castSucc < k.castSucc}.ncard <
        {j : Fin m | j ∉ S ∧ j.castSucc < k.succ}.ncard := by
      refine ncard_lt_ncard ⟨fun j hj => ⟨hj.1, hj.2.trans k.castSucc_lt_succ⟩, fun sub => ?_⟩
        (toFinite _)
      exact lt_irrefl _ (sub ⟨hk, k.castSucc_lt_succ⟩ : k ∈ {j : Fin m | j ∉ S ∧ _}).2
    exact lt.ne e

lemma next_ne (k : Fin m) : next σ k ≠ σ := fun e => by
  have := congrFun (congrArg p e) (σ.symm k.castSucc)
  simp [p, next] at this

lemma next_inj : Function.Injective (next σ) := fun k l e => by
  have : diff σ k = diff σ l := by rw [← next_sub, ← next_sub, e]
  exact (diff_independent σ).injective this

/-- Step 3. The edges at an order go to the orders with two consecutive numbers exchanged. -/
lemma adj_iff (τ : Order m) : Adj (P m) (p σ) (p τ) ↔ ∃ k, τ = next σ k := by
  have vert (ρ : Order m) : p ρ ∈ (P m).extremePoints ℝ := by
    rw [vertices]; exact mem_range_self ρ
  constructor
  · rintro ⟨ne, hF⟩
    obtain ⟨c, e⟩ := face_form hF
    have hσ : σ ∈ Top c := mem_face.mp (e ▸ left_mem_segment ℝ _ _)
    have one := dim_segment ne
    rw [e, face_dim hσ, ncard_eq_one] at one
    obtain ⟨k, hk⟩ := one
    have hn := mem_face.mpr ((next_top hσ k).mpr (hk ▸ rfl))
    rw [← e] at hn
    have : p (next σ k) ∈ (segment ℝ (p σ) (p τ)).extremePoints ℝ := by
      rw [face_vertices hF]
      exact ⟨vert _, hn⟩
    rw [← convexHull_pair] at this
    rcases extremePoints_convexHull_subset this with h | h
    · exact (next_ne σ k (p_inj h)).elim
    · exact ⟨k, (p_inj h).symm⟩
  · rintro ⟨k, rfl⟩
    have ne : p σ ≠ p (next σ k) := fun e => next_ne σ k (p_inj e).symm
    refine ⟨ne, ?_⟩
    have hσ := coeff_top σ {k}
    have hF := face_isFace (coeff σ {k})
    have d : dim (face (coeff σ {k})) ≤ 1 := by rw [face_dim hσ, coeff_joined, ncard_singleton]
    rw [← eq_segment (face_polytope polytope hF) d
      (by rw [face_vertices hF]; exact ⟨vert _, mem_face.mpr hσ⟩)
      (by rw [face_vertices hF]; exact ⟨vert _, mem_face.mpr ((next_top hσ k).mpr
        (by rw [coeff_joined]; rfl))⟩) ne]
    exact hF

/-- The edge for the number `k`. -/
def edge (k : Fin m) : Set (Fin (m + 1) → ℝ) := segment ℝ (p σ) (p (next σ k))

lemma edge_inj' : Function.Injective (edge σ) := fun k l e =>
  next_inj σ (p_inj (edge_inj (by rw [vertices]; exact mem_range_self _)
    ((adj_iff σ _).mpr ⟨k, rfl⟩) ((adj_iff σ _).mpr ⟨l, rfl⟩) e))

/-- Step 3. The edges of a face at one of its orders belong to the `k` for which `k` and `k + 1` are
in the same block. -/
lemma edges_face {c : Fin (m + 1) → ℝ} (h : σ ∈ Top c) :
    edgesAt (face c) (p σ) = edge σ '' joined c σ := by
  rw [edges_ends polytope (by rw [vertices]; exact mem_range_self σ) (face_isFace c)
    (mem_face.mpr h), vertices]
  ext K
  constructor
  · rintro ⟨_, ⟨⟨τ, rfl⟩, a, hτ⟩, rfl⟩
    obtain ⟨k, rfl⟩ := (adj_iff σ τ).mp a
    exact ⟨k, (next_top h k).mp (mem_face.mp hτ), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, ⟨mem_range_self _, (adj_iff σ _).mpr ⟨k, rfl⟩, mem_face.mpr ((next_top h k).mpr hk)⟩,
      rfl⟩

lemma face_zero : face (0 : Fin (m + 1) → ℝ) = P m := by
  have : Top (0 : Fin (m + 1) → ℝ) = univ :=
    eq_univ_of_forall fun _ _ _ h => (lt_irrefl _ h).elim
  rw [face, this, image_univ, P]

lemma mem_top_zero : σ ∈ Top (0 : Fin (m + 1) → ℝ) := fun _ _ h => (lt_irrefl _ h).elim

lemma joined_zero : joined (0 : Fin (m + 1) → ℝ) σ = univ := eq_univ_of_forall fun _ => rfl

lemma edges_all : edgesAt (P m) (p σ) = range (edge σ) := by
  rw [← face_zero, edges_face σ (mem_top_zero σ), joined_zero, image_univ]

/-- For one block the dimension is `n - 1`. -/
lemma dim_P : dim (P m) = m := by
  rw [← face_zero, face_dim (mem_top_zero (Equiv.refl _)), joined_zero, ncard_univ]
  simp

/-- Part (b). -/
lemma simple : IsSimple (P m) := by
  intro v hv
  have hv' := hv
  rw [vertices] at hv'
  obtain ⟨σ, rfl⟩ := hv'
  refine ⟨?_, fun A hA => ?_⟩
  · rw [edges_all, ← image_univ, ncard_image_of_injective _ (edge_inj' σ), ncard_univ, dim_P]
    simp
  · rw [edges_all] at hA
    obtain ⟨S, rfl⟩ := subset_range_iff_exists_image_eq.mp hA
    have h := coeff_top σ S
    have e : edgesAt (face (coeff σ S)) (p σ) = edge σ '' S := by rw [edges_face σ h, coeff_joined]
    refine ⟨face (coeff σ S), ⟨face_isFace _, ?_, mem_face.mpr h, e⟩, fun G hG => ?_⟩
    · rw [face_dim h, coeff_joined, ncard_image_of_injective _ (edge_inj' σ)]
    · exact face_unique polytope hv hG.1 (face_isFace _) hG.2.2.1 (mem_face.mpr h)
        (hG.2.2.2.trans e.symm)

/-- The number of the `k` that stand to the left of `k + 1`. -/
def ups : ℕ := (Finset.univ.filter fun k : Fin m => σ.symm k.castSucc < σ.symm k.succ).card

/-- The number of the `k` that stand to the right of `k + 1`. -/
def downs : ℕ := (Finset.univ.filter fun k : Fin m => σ.symm k.succ < σ.symm k.castSucc).card

/-- Step 4. For increasing coefficients the edge for `k` arrives exactly if `k` stands to the left of
`k + 1`. -/
lemma arriving_card {c : Fin (m + 1) → ℝ} (mono : StrictMono c) :
    (arriving (P m) (lin c) (p σ)).ncard = ups σ := by
  have eq : arriving (P m) (lin c) (p σ) =
      edge σ '' (Finset.univ.filter fun k : Fin m => σ.symm k.castSucc < σ.symm k.succ :
        Finset _) := by
    -- the value at the order, minus the value after the exchange
    have val (k : Fin m) : lin c (p (next σ k)) - lin c (p σ) =
        c (σ.symm k.castSucc) - c (σ.symm k.succ) := by
      rw [← map_sub, next_sub, diff, map_sub]
      simp [lin_apply, Pi.single_apply]
    ext K
    rw [arriving, edges_all]
    constructor
    · rintro ⟨⟨k, rfl⟩, low⟩
      have := low _ (right_mem_segment ℝ _ _)
      have := val k
      have ne : σ.symm k.castSucc ≠ σ.symm k.succ := σ.symm.injective.ne k.castSucc_lt_succ.ne
      have lt := lt_of_le_of_ne (mono.le_iff_le.mp (by linarith)) ne
      exact ⟨k, by simpa using lt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have hk : σ.symm k.castSucc < σ.symm k.succ := by simpa using hk
      refine ⟨⟨k, rfl⟩, (convex_halfSpace_le (lin c).isLinear _).segment_subset
        (le_refl (lin c (p σ))) ?_⟩
      have := val k
      have := mono hk
      change lin c (p (next σ k)) ≤ lin c (p σ)
      linarith
  rw [eq, ncard_image_of_injective _ (edge_inj' σ), ncard_coe_finset, ups]

/-- Step 4. There are increasing coefficients with different values at all orders. We take the powers
of `n`, and the values are then different numbers in the base `n`. -/
lemma good_coefficients (hm : 1 ≤ m) :
    ∃ c : Fin (m + 1) → ℝ, StrictMono c ∧ InjOn (lin c) ((P m).extremePoints ℝ) := by
  refine ⟨fun j => ((m + 1 : ℕ) : ℝ) ^ (j : ℕ), fun i j ij =>
    pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < m + 1)) ij, ?_⟩
  rw [vertices]
  rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩ e
  have val (ρ : Order m) : lin (fun j : Fin (m + 1) => ((m + 1 : ℕ) : ℝ) ^ (j : ℕ)) (p ρ) =
      ((finFunctionFinEquiv (ρ : Fin (m + 1) → Fin (m + 1)) : ℕ) : ℝ) +
        ∑ j : Fin (m + 1), ((m + 1 : ℕ) : ℝ) ^ (j : ℕ) := by
    rw [lin_apply, finFunctionFinEquiv_apply, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [p, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [val, val, add_left_inj, Nat.cast_inj] at e
  have := finFunctionFinEquiv.injective (Fin.ext e)
  rw [show σ = τ from Equiv.ext (congrFun this)]

/-- Part (c). -/
lemma h_eq (hm : 1 ≤ m) {f : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ} (inj : InjOn f ((P m).extremePoints ℝ))
    (i : ℕ) : hNumber (P m) f i = {σ : Order m | ups σ = i}.ncard := by
  obtain ⟨c, mono, inj'⟩ := good_coefficients hm
  rw [independent polytope simple inj inj', hNumber, ← ncard_image_of_injective _ p_inj, vertices]
  congr 1
  ext v
  constructor
  · rintro ⟨⟨σ, rfl⟩, e⟩
    exact ⟨σ, (arriving_card σ mono).symm.trans e, rfl⟩
  · rintro ⟨σ, e, rfl⟩
    exact ⟨⟨σ, rfl⟩, (arriving_card σ mono).trans e⟩

lemma ups_add_downs : ups σ + downs σ = m := by
  have : (Finset.univ.filter fun k : Fin m => σ.symm k.succ < σ.symm k.castSucc) =
      Finset.univ.filter fun k : Fin m => ¬ σ.symm k.castSucc < σ.symm k.succ := by
    refine Finset.filter_congr fun k _ => ?_
    have ne : σ.symm k.castSucc ≠ σ.symm k.succ := σ.symm.injective.ne k.castSucc_lt_succ.ne
    rw [not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h ne.symm⟩
  rw [ups, downs, this, Finset.card_filter_add_card_filter_not, Finset.card_fin]

/-- Step 4. Reading from right to left exchanges the two directions. -/
lemma reversed : ups (Fin.revPerm.trans σ) = downs σ := by
  simp only [ups, downs, Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    Fin.rev_lt_rev]

/-- As many orders have `i` numbers `k` to the left of `k + 1` as have `i` such numbers to the
right. -/
lemma reading (i : ℕ) : {σ : Order m | ups σ = i}.ncard = {σ : Order m | downs σ = i}.ncard := by
  refine (ncard_congr (fun σ _ => Fin.revPerm.trans σ) (fun σ h => ?_) (fun σ τ _ _ e => ?_)
    fun σ h => ⟨Fin.revPerm.trans σ, ?_, ?_⟩).symm
  · exact (reversed σ).trans h
  · exact Equiv.ext fun j => by simpa using Equiv.congr_fun e (Fin.rev j)
  · change downs _ = i
    rw [← reversed, ← show ups σ = i from h]
    congr 1
    ext j
    simp
  · ext j
    simp

/-- Step 4. For `n = 4` only one order has `i = 0`. The rest follows from the symmetry and from the
number `24` of all orders. -/
lemma four {f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ} (inj : InjOn f ((P 3).extremePoints ℝ)) :
    (∀ σ : Order 3, ups σ = 0 ↔ p σ = ![4, 3, 2, 1]) ∧ hNumber (P 3) f 0 = 1 ∧
      hNumber (P 3) f 1 = 11 ∧ hNumber (P 3) f 2 = 11 ∧ hNumber (P 3) f 3 = 1 := by
  have rev : p (Fin.revPerm : Order 3) = ![4, 3, 2, 1] := by
    ext j
    fin_cases j <;> simp [p, Fin.rev] <;> norm_num
  have only : ∀ σ : Order 3, ups σ = 0 ↔ σ = Fin.revPerm := by decide +kernel
  have sym := ((dehnSommerville polytope (simple (m := 3))).2 f inj).2
  rw [dim_P] at sym
  have h0 : hNumber (P 3) f 0 = 1 := by
    rw [h_eq (by norm_num) inj, ncard_eq_one]
    exact ⟨Fin.revPerm, ext only⟩
  have h3 := sym 0 (by norm_num)
  have h1 := sym 1 (by norm_num)
  have total : hNumber (P 3) f 0 + hNumber (P 3) f 1 + hNumber (P 3) f 2 + hNumber (P 3) f 3 = 24 := by
    have a := part_a polytope (simple (m := 3)) inj 0
    rw [dim_P, Football.vertex_number polytope, vertices, ← image_univ,
      ncard_image_of_injective _ p_inj, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin, show Finset.Icc 0 3 = Finset.range 4 from rfl] at a
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, one_mul,
      zero_add] at a
    exact a.symm
  simp only [Nat.sub_zero] at h3
  norm_num at h1
  refine ⟨fun σ => ?_, h0, by omega, by omega, by omega⟩
  rw [only, ← rev]
  exact p_inj.eq_iff.symm

/-- x.geo.walls.orders.solution, for `n = m + 1 ≥ 2`. In this order: (a) the orders with the largest
sum; (b) the solid is a simple polytope of dimension `n - 1` with all orders as vertices, and its
edges; the faces, each with its dimension as `n` minus the number of blocks and as the number of the
`k` that are in a block with `k + 1`; at each order each set of the `k` belongs to one face; (c) the
numbers `h_i` count the orders, what the symmetry says, and the numbers for `n = 4`. -/
theorem orders (hm : 1 ≤ m) :
    (∀ (c : Fin (m + 1) → ℝ) (σ : Order m), (∀ τ : Order m, ∑ j, c j * p τ j ≤ ∑ j, c j * p σ j) ↔
      ∀ i j, c i < c j → p σ i < p σ j) ∧
    ((IsPolytope (P m) ∧ dim (P m) = m ∧ IsSimple (P m)) ∧
      ((P m).extremePoints ℝ = range (p (m := m)) ∧ ((P m).extremePoints ℝ).ncard = (m + 1)!) ∧
      ∀ σ τ : Order m, Adj (P m) (p σ) (p τ) ↔
        ∃ k : Fin m, τ = σ.trans (Equiv.swap k.castSucc k.succ)) ∧
    ((∀ F, IsFace (P m) F ↔ ∃ c, F = face c) ∧
      (∀ (c : Fin (m + 1) → ℝ), ∀ σ ∈ Top c, dim (face c) + (range c).ncard = m + 1 ∧
        dim (face c) = {k : Fin m | c (σ.symm k.castSucc) = c (σ.symm k.succ)}.ncard) ∧
      ∀ (σ : Order m) (S : Set (Fin m)), ∃! F, IsFace (P m) F ∧ p σ ∈ F ∧
        ∀ k, p (σ.trans (Equiv.swap k.castSucc k.succ)) ∈ F ↔ k ∈ S) ∧
    (∀ f : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ, InjOn f ((P m).extremePoints ℝ) →
      (∀ i, hNumber (P m) f i = {σ : Order m | ups σ = i}.ncard) ∧
      ∀ i ≤ m, hNumber (P m) f i = hNumber (P m) f (m - i) ∧
        hNumber (P m) f (m - i) = {σ : Order m | downs σ = i}.ncard) ∧
    (∀ i, {σ : Order m | ups σ = i}.ncard = {σ : Order m | downs σ = i}.ncard) ∧
    ((∃ f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ, InjOn f ((P 3).extremePoints ℝ)) ∧
      ∀ f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ, InjOn f ((P 3).extremePoints ℝ) →
        hNumber (P 3) f 0 = 1 ∧ hNumber (P 3) f 1 = 11 ∧ hNumber (P 3) f 2 = 11 ∧
          hNumber (P 3) f 3 = 1) := by
  refine ⟨fun c σ => ?_, ⟨⟨polytope, dim_P, simple⟩, ⟨vertices, ?_⟩, adj_iff⟩,
    ⟨fun F => ⟨face_form, ?_⟩, fun c σ h => ⟨?_, face_dim h⟩, fun σ S => ?_⟩,
    fun f inj => ⟨h_eq hm inj, fun i hi => ⟨?_, ?_⟩⟩, reading, ⟨?_, fun f inj => (four inj).2⟩⟩
  · have := max_iff c σ
    simp only [lin_apply] at this
    rw [this]
    simp only [p_lt]
    rfl
  · rw [vertices, ← image_univ, ncard_image_of_injective _ p_inj, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  · rintro ⟨c, rfl⟩
    exact face_isFace c
  · rw [face_dim h]
    exact blocks h
  · have h := coeff_top σ S
    refine ⟨face (coeff σ S), ⟨face_isFace _, mem_face.mpr h, fun k => ?_⟩, ?_⟩
    · exact mem_face.trans ((next_top h k).trans (by rw [coeff_joined]))
    · rintro G ⟨hG, m1, m2⟩
      obtain ⟨c, rfl⟩ := face_form hG
      have hc := mem_face.mp m1
      have e : joined c σ = S := by
        ext k
        rw [← next_top hc k, ← mem_face]
        exact m2 k
      refine face_unique polytope (by rw [vertices]; exact mem_range_self σ) hG (face_isFace _) m1
        (mem_face.mpr h) ?_
      rw [edges_face σ hc, edges_face σ h, e, coeff_joined]
  · have := ((dehnSommerville polytope simple).2 f inj).2 i (by rwa [dim_P])
    rwa [dim_P] at this
  · rw [h_eq hm inj]
    congr 1
    ext σ
    have := ups_add_downs σ
    change ups σ = _ ↔ downs σ = _
    omega
  · exact generic ((twoDescriptions _).2 polytope).1

end Arche.Lessons.Next.N10Walls.Orders
