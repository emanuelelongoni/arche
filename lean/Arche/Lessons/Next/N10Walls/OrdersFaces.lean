import Arche.Lessons.Next.N10Walls.SharedC

/-! Steps 1 and 2 of x.geo.walls.orders.solution: the faces of the solid of all orders.

There are `m + 1` places, numbered from `0`. A permutation `σ` puts the number `σ j + 1` at the place
`j`. So `σ.symm k` is the place of the number `k + 1`, and `p_k` of the text is `σ.symm (k - 1)`. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.OrdersFaces
open Polytopes Polytopes.Shared TwoDescriptions Faces Sections Shared2

variable {m : ℕ}

/-- The orders of the numbers. -/
abbrev Order (m : ℕ) := Equiv.Perm (Fin (m + 1))

/-- The order as a point. -/
def p (σ : Order m) : Fin (m + 1) → ℝ := fun j => (σ j : ℕ) + 1

/-- The solid of all orders. -/
def P (m : ℕ) : Set (Fin (m + 1) → ℝ) := convexHull ℝ (range (p (m := m)))

/-- The function `∑ c_j x_j`. -/
def lin (c : Fin (m + 1) → ℝ) : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ j, c j • LinearMap.proj j

lemma lin_apply (c x : Fin (m + 1) → ℝ) : lin c x = ∑ j, c j * x j := by simp [lin]

lemma eq_lin (f : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ) : f = lin fun j => f (Pi.single j 1) := by
  refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
  change f (Pi.single k 1) = lin _ (Pi.single k 1)
  simp [lin_apply, Pi.single_apply]

lemma p_inj : Function.Injective (p (m := m)) := fun σ τ e => Equiv.ext fun j => Fin.ext (by
  have := congrFun e j
  simpa [p] using this)

lemma p_lt {σ : Order m} {i j : Fin (m + 1)} : p σ i < p σ j ↔ σ i < σ j := by simp [p]

/-- The orders in which a larger coefficient has a larger number. -/
def Top (c : Fin (m + 1) → ℝ) : Set (Order m) := {σ | ∀ i j, c i < c j → σ i < σ j}

/-- In other words: the coefficients grow along the sequence of the places of `1, 2, ...`. -/
lemma top_iff {c : Fin (m + 1) → ℝ} {σ : Order m} : σ ∈ Top c ↔ Monotone (c ∘ σ.symm) := by
  constructor
  · intro h k l kl
    by_contra! lt
    have := h _ _ lt
    simp only [Equiv.apply_symm_apply] at this
    exact this.not_ge kl
  · intro h i j lt
    by_contra! le
    have := h le
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
    exact lt.not_ge this

/-- Step 1. If the order is wrong at two places, an exchange makes the sum larger. -/
lemma exchange (c : Fin (m + 1) → ℝ) (σ : Order m) {i j : Fin (m + 1)} (ij : i ≠ j) :
    lin c (p (Equiv.swap i j |>.trans σ)) - lin c (p σ) = (c j - c i) * (p σ i - p σ j) := by
  rw [lin_apply, lin_apply, ← Finset.sum_sub_distrib,
    Finset.sum_eq_add_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) ij fun k _ hk => by
      simp [p, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]]
  simp [p]
  ring

/-- Step 1. The sum along the numbers `1, 2, ...`. -/
lemma along (c : Fin (m + 1) → ℝ) (σ : Order m) :
    lin c (p σ) = ∑ k : Fin (m + 1), (c ∘ σ.symm) k * ((k : ℕ) + 1) := by
  rw [lin_apply, ← Equiv.sum_comp σ.symm]
  simp [p]

/-- Step 1. Two such orders differ only at places with equal coefficients. -/
lemma same_places {c : Fin (m + 1) → ℝ} {σ τ : Order m} (hσ : σ ∈ Top c) (hτ : τ ∈ Top c) :
    c ∘ σ.symm = c ∘ τ.symm := Tuple.unique_monotone (top_iff.mp hσ) (top_iff.mp hτ)

lemma same_sum {c : Fin (m + 1) → ℝ} {σ τ : Order m} (hσ : σ ∈ Top c) (hτ : τ ∈ Top c) :
    lin c (p σ) = lin c (p τ) := by rw [along, along, same_places hσ hτ]

/-- Step 1. At a largest value a larger coefficient has a larger number. -/
lemma top_of_max {c : Fin (m + 1) → ℝ} {σ : Order m} (h : ∀ τ, lin c (p τ) ≤ lin c (p σ)) :
    σ ∈ Top c := by
  intro i j lt
  by_contra! le
  have ij : i ≠ j := by rintro rfl; exact lt_irrefl _ lt
  have gt : σ j < σ i := lt_of_le_of_ne le fun e => ij (σ.injective e.symm)
  have := exchange c σ ij
  have pos := mul_pos (sub_pos.mpr lt) (sub_pos.mpr (p_lt.mpr gt))
  linarith [h (Equiv.swap i j |>.trans σ)]

/-- Part (a). -/
lemma max_iff (c : Fin (m + 1) → ℝ) (σ : Order m) :
    (∀ τ, lin c (p τ) ≤ lin c (p σ)) ↔ σ ∈ Top c := by
  refine ⟨top_of_max, fun h τ => ?_⟩
  obtain ⟨ρ, hρ⟩ := Finite.exists_max fun τ : Order m => lin c (p τ)
  exact (hρ τ).trans (same_sum (top_of_max hρ) h).le

lemma polytope : IsPolytope (P m) := polytope_range _

/-- The hull of the orders with the largest value is a face. -/
def face (c : Fin (m + 1) → ℝ) : Set (Fin (m + 1) → ℝ) := convexHull ℝ (p '' Top c)

lemma top_nonempty (c : Fin (m + 1) → ℝ) : (Top c).Nonempty := by
  obtain ⟨ρ, hρ⟩ := Finite.exists_max fun τ : Order m => lin c (p τ)
  exact ⟨ρ, top_of_max hρ⟩

lemma values (c : Fin (m + 1) → ℝ) :
    ∃ M : ℝ, (∀ σ ∈ Top c, lin c (p σ) = M) ∧ ∀ σ ∉ Top c, lin c (p σ) < M := by
  obtain ⟨ρ, hρ⟩ := top_nonempty c
  refine ⟨lin c (p ρ), fun σ hσ => same_sum hσ hρ, fun σ hσ => ?_⟩
  refine lt_of_le_of_ne ((max_iff c ρ).mpr hρ σ) fun e => hσ (top_of_max fun τ => ?_)
  rw [e]
  exact (max_iff c ρ).mpr hρ τ

lemma face_isFace (c : Fin (m + 1) → ℝ) : IsFace (P m) (face c) := by
  obtain ⟨M, h1, h2⟩ := values c
  exact face_hull p (top_nonempty c) (lin c) M h1 h2

lemma mem_face {c : Fin (m + 1) → ℝ} {σ : Order m} : p σ ∈ face c ↔ σ ∈ Top c := by
  obtain ⟨M, h1, h2⟩ := values c
  exact ⟨mem_of_hull h1 h2, fun h => subset_convexHull ℝ _ (mem_image_of_mem p h)⟩

/-- Step 3. For different coefficients the face is one order. So all orders are vertices. -/
lemma vertices : (P m).extremePoints ℝ = range (p (m := m)) := by
  refine extreme_range p fun σ => ?_
  have : Top (p σ) = {σ} := by
    ext τ
    constructor
    · intro h
      have id : τ ∘ σ.symm = id := (StrictMono.range_inj_of_wellFoundedLT (f := τ ∘ σ.symm) (g := id)
        (fun k l kl => h _ _ (p_lt.mpr (by simpa using kl))) strictMono_id).mp (by
          rw [(τ.surjective.comp σ.symm.surjective).range_eq, range_id])
      exact Equiv.ext fun j => by simpa using congrFun id (σ j)
    · rintro rfl
      exact fun i j => p_lt.mp
  have := face_isFace (p σ)
  rwa [face, ‹Top (p σ) = {σ}›, image_singleton, convexHull_singleton] at this

/-- Each face is the hull of the orders with the largest value of some `∑ c_j x_j`. -/
lemma face_form {F : Set (Fin (m + 1) → ℝ)} (hF : IsFace (P m) F) : ∃ c, F = face c := by
  obtain ⟨f, e⟩ := hF.2
  refine ⟨fun j => f (Pi.single j 1), ?_⟩
  rw [((twoDescriptions F).2 (face_polytope polytope hF)).2, face, face_vertices hF, vertices]
  congr 1
  ext x
  have key (σ : Order m) : p σ ∈ F ↔ σ ∈ Top fun j => f (Pi.single j 1) := by
    rw [← max_iff, ← eq_lin, e]
    constructor
    · exact fun h τ => h.2 _ (range_sub p τ)
    · intro h
      refine ⟨range_sub p σ, fun y hy => ?_⟩
      refine convexHull_min (?_ : range p ⊆ {x | f x ≤ f (p σ)}) (convex_halfSpace_le f.isLinear _) hy
      rintro _ ⟨τ, rfl⟩
      exact h τ
  constructor
  · rintro ⟨⟨σ, rfl⟩, h⟩
    exact ⟨σ, (key σ).mp h, rfl⟩
  · rintro ⟨σ, h, rfl⟩
    exact ⟨mem_range_self σ, (key σ).mpr h⟩

section Steps
variable (σ : Order m)

/-- The order with the numbers `k` and `k + 1` exchanged. -/
def next (k : Fin m) : Order m := σ.trans (Equiv.swap k.castSucc k.succ)

/-- The difference `e_i - e_j` for the places `i` and `j` of two consecutive numbers. -/
def diff (k : Fin m) : Fin (m + 1) → ℝ :=
  Pi.single (σ.symm k.castSucc) 1 - Pi.single (σ.symm k.succ) 1

lemma diff_apply (k : Fin m) (l : Fin (m + 1)) : diff σ k (σ.symm l) =
    (if l = k.castSucc then 1 else 0) - if l = k.succ then 1 else 0 := by
  simp [diff, Pi.single_apply]

lemma next_sub (k : Fin m) : p (next σ k) - p σ = diff σ k := by
  ext i
  obtain ⟨l, rfl⟩ := σ.symm.surjective i
  have ne : k.castSucc ≠ k.succ := k.castSucc_lt_succ.ne
  rw [diff_apply, Pi.sub_apply]
  simp only [p, next, Equiv.trans_apply, Equiv.apply_symm_apply]
  by_cases h1 : l = k.castSucc
  · subst h1
    simp [ne]
  · by_cases h2 : l = k.succ
    · subst h2
      simp [h1]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]

/-- The sum of the values at the places of the first numbers, up to `j`. -/
def upTo (j : Fin (m + 1)) (x : Fin (m + 1) → ℝ) : ℝ := ∑ l ∈ Finset.Iic j, x (σ.symm l)

lemma upTo_diff (j k : Fin m) : upTo σ j.castSucc (diff σ k) = if j = k then 1 else 0 := by
  simp only [upTo, diff_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_Iic]
  have h1 : k.castSucc ≤ j.castSucc ↔ k ≤ j := Fin.castSucc_le_castSucc_iff
  have h2 : k.succ ≤ j.castSucc ↔ k < j := Fin.succ_le_castSucc_iff
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  rcases lt_trichotomy j k with h | h | h
  · simp [h.not_ge, h.not_gt, h.ne]
  · simp [h]
  · simp [h.le, h, h.ne']

/-- These differences are linearly independent. -/
lemma diff_independent : LinearIndependent ℝ (diff σ) := by
  rw [Fintype.linearIndependent_iff]
  intro g h j
  have := congrArg (upTo σ j.castSucc) h
  have lin : upTo σ j.castSucc (∑ k, g k • diff σ k) = ∑ k, g k * upTo σ j.castSucc (diff σ k) := by
    simp only [upTo, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [lin] at this
  simp only [upTo_diff] at this
  simpa [upTo] using this

/-- A vector with the sum `0` is a sum of these differences, with the partial sums as factors. -/
lemma telescope {x : Fin (m + 1) → ℝ} (zero : ∑ i, x i = 0) :
    x = ∑ k : Fin m, upTo σ k.castSucc x • diff σ k := by
  have last : upTo σ (Fin.last m) x = 0 := by
    rw [upTo, show Finset.Iic (Fin.last m) = Finset.univ from by ext l; simp [Fin.le_last],
      Equiv.sum_comp σ.symm]
    exact zero
  have succ (k : Fin m) : upTo σ k.succ x = upTo σ k.castSucc x + x (σ.symm k.succ) := by
    have : Finset.Iic k.succ = insert k.succ (Finset.Iic k.castSucc) := by
      ext l
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ,
        Fin.val_castSucc]
      omega
    rw [upTo, this, Finset.sum_insert (by simp), add_comm]
    rfl
  ext i
  obtain ⟨l, rfl⟩ := σ.symm.surjective i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diff_apply, mul_sub, mul_ite, mul_one,
    mul_zero, Finset.sum_sub_distrib]
  have h1 : ∑ k : Fin m, (if l = k.castSucc then upTo σ k.castSucc x else 0) = upTo σ l x := by
    induction l using Fin.lastCases with
    | last => rw [last]; exact Finset.sum_eq_zero fun k _ => by simp [(Fin.castSucc_lt_last k).ne']
    | cast j => simp
  have h2 : ∑ k : Fin m, (if l = k.succ then upTo σ k.castSucc x else 0) =
      upTo σ l x - x (σ.symm l) := by
    induction l using Fin.cases with
    | zero =>
      have : upTo σ 0 x = x (σ.symm 0) := by
        rw [upTo, show Finset.Iic (0 : Fin (m + 1)) = {0} from by ext l; simp, Finset.sum_singleton]
      rw [this, sub_self]
      exact Finset.sum_eq_zero fun k _ => by simp [(Fin.succ_ne_zero k).symm]
    | succ j => simp [succ]
  rw [h1, h2]
  ring

end Steps

/-- The `k` for which the numbers `k` and `k + 1` are in the same block, that is, at places with
equal coefficients. -/
def joined (c : Fin (m + 1) → ℝ) (σ : Order m) : Set (Fin m) :=
  {k | c (σ.symm k.castSucc) = c (σ.symm k.succ)}

/-- Such an exchange stays in the face, and no other one does. -/
lemma next_top {c : Fin (m + 1) → ℝ} {σ : Order m} (h : σ ∈ Top c) (k : Fin m) :
    next σ k ∈ Top c ↔ k ∈ joined c σ := by
  have mono := top_iff.mp h
  have form : c ∘ (next σ k).symm = (c ∘ σ.symm) ∘ Equiv.swap k.castSucc k.succ := by
    ext l
    simp [next]
  constructor
  · intro h'
    have := top_iff.mp h' k.castSucc_lt_succ.le
    rw [form] at this
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at this
    exact le_antisymm (mono k.castSucc_lt_succ.le) this
  · intro hk
    have hk : c (σ.symm k.castSucc) = c (σ.symm k.succ) := hk
    have : (c ∘ σ.symm) ∘ Equiv.swap k.castSucc k.succ = c ∘ σ.symm := by
      ext l
      simp only [Function.comp_apply]
      by_cases h1 : l = k.castSucc
      · subst h1
        rw [Equiv.swap_apply_left, hk]
      · by_cases h2 : l = k.succ
        · subst h2
          rw [Equiv.swap_apply_right, hk]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [top_iff, form, this]
    exact mono

/-- Step 2. The differences of the orders in the face have the sum `0` over the first blocks, and
these vectors are spanned by the `e_i - e_j` for consecutive numbers in a common block. -/
lemma span_face {c : Fin (m + 1) → ℝ} {σ : Order m} (h : σ ∈ Top c) :
    vectorSpan ℝ (face c) = Submodule.span ℝ (diff σ '' joined c σ) := by
  apply le_antisymm
  · rw [face, vectorSpan_hull, vectorSpan_eq_span_vsub_set_right ℝ (mem_image_of_mem p h),
      Submodule.span_le]
    rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    have same := same_places hτ h
    -- the numbers at the places with a coefficient at most `t` are the same in both orders
    have block (t : ℝ) : ∑ i, (if c i ≤ t then p τ i - p σ i else 0) = 0 := by
      have half (ρ : Order m) : ∑ i, (if c i ≤ t then p ρ i else 0) =
          ∑ k : Fin (m + 1), if (c ∘ ρ.symm) k ≤ t then ((k : ℕ) : ℝ) + 1 else 0 := by
        rw [← Equiv.sum_comp ρ.symm]
        simp [p]
      rw [Finset.sum_congr rfl fun i _ => (by split_ifs <;> ring : (if c i ≤ t then p τ i - p σ i
        else 0) = (if c i ≤ t then p τ i else 0) - if c i ≤ t then p σ i else 0),
        Finset.sum_sub_distrib, half, half, same, sub_self]
    have zero : ∑ i, (p τ - p σ) i = 0 := by
      obtain ⟨t, ht⟩ := (finite_range c).bddAbove
      rw [← block t]
      exact Finset.sum_congr rfl fun i _ => (ite_eq_left (ht (mem_range_self i))).symm
    change p τ - p σ ∈ Submodule.span ℝ (diff σ '' joined c σ)
    rw [telescope σ zero]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : k ∈ joined c σ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ hk))
    · have mono := top_iff.mp h
      have lt : c (σ.symm k.castSucc) < c (σ.symm k.succ) :=
        lt_of_le_of_ne (mono k.castSucc_lt_succ.le) hk
      have : upTo σ k.castSucc (p τ - p σ) = 0 := by
        rw [← block (c (σ.symm k.castSucc)), ← Equiv.sum_comp σ.symm, ← Finset.sum_filter, upTo]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext l
        simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hl => mono hl, fun hl => ?_⟩
        by_contra! gt
        exact (lt.trans_le (mono (Fin.castSucc_lt_iff_succ_le.mp gt))).not_ge hl
      rw [this, zero_smul]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rw [← next_sub]
    exact vsub_mem_vectorSpan ℝ (mem_face.mpr ((next_top h k).mpr hk)) (mem_face.mpr h)

/-- Step 3. If `m` of the pairs are in common blocks, the dimension is `m`. -/
lemma face_dim {c : Fin (m + 1) → ℝ} {σ : Order m} (h : σ ∈ Top c) :
    dim (face c) = (joined c σ).ncard := by
  classical
  have := Fintype.ofFinite (joined c σ)
  have li : LinearIndependent ℝ fun k : joined c σ => diff σ k :=
    (diff_independent σ).comp _ Subtype.val_injective
  rw [dim, span_face h, image_eq_range, finrank_span_eq_card li, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Step 2. The number of the pairs is `n - r`, where `r` is the number of the blocks. The last
number of each block is the largest one, or its successor is in another block. -/
lemma blocks {c : Fin (m + 1) → ℝ} {σ : Order m} (h : σ ∈ Top c) :
    (joined c σ).ncard + (range c).ncard = m + 1 := by
  classical
  have mono := top_iff.mp h
  let L : Set (Fin (m + 1)) := insert (Fin.last m) (Fin.castSucc '' (joined c σ)ᶜ)
  have inj : InjOn (c ∘ σ.symm) L := by
    have key {x y : Fin (m + 1)} (hx : x ∈ L) (lt : x < y) : (c ∘ σ.symm) x < (c ∘ σ.symm) y := by
      rcases hx with rfl | ⟨k, hk, rfl⟩
      · exact absurd lt (Fin.le_last y).not_gt
      · exact (lt_of_le_of_ne (mono k.castSucc_lt_succ.le) hk).trans_le
          (mono (Fin.castSucc_lt_iff_succ_le.mp lt))
    intro x hx y hy e
    rcases lt_trichotomy x y with lt | e' | lt
    · exact absurd e (key hx lt).ne
    · exact e'
    · exact absurd e (key hy lt).ne'
  have im : range c = (c ∘ σ.symm) '' L := by
    ext t
    constructor
    · rintro ⟨i, rfl⟩
      let S := Finset.univ.filter fun l => (c ∘ σ.symm) l = c i
      have ne : S.Nonempty := ⟨σ i, by simp [S]⟩
      have hl : (c ∘ σ.symm) (S.max' ne) = c i := (Finset.mem_filter.mp (S.max'_mem ne)).2
      refine ⟨S.max' ne, ?_, hl⟩
      rcases Fin.eq_castSucc_or_eq_last (S.max' ne) with ⟨k, e⟩ | e
      · refine .inr ⟨k, fun hk => ?_, e.symm⟩
        have hk : c (σ.symm k.castSucc) = c (σ.symm k.succ) := hk
        have : k.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Function.comp_apply, ← hk, ← e]; exact hl⟩
        have := S.le_max' _ this
        rw [e] at this
        exact this.not_gt k.castSucc_lt_succ
      · exact .inl e
    · rintro ⟨l, -, rfl⟩
      exact ⟨σ.symm l, rfl⟩
  have cL : L.ncard = (joined c σ)ᶜ.ncard + 1 := by
    rw [ncard_insert_of_notMem, ncard_image_of_injective _ (Fin.castSucc_injective m)]
    rintro ⟨k, -, e⟩
    exact (Fin.castSucc_lt_last k).ne e
  have := ncard_add_ncard_compl (joined c σ)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  rw [im, inj.ncard_image, cL]
  omega

end Arche.Lessons.Next.N10Walls.OrdersFaces
