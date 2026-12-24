import Arche.Lessons.RootSystems.Forest
import Arche.Lessons.RootSystems.Orders
import Arche.Lessons.RootSystems.Perron
import Arche.Lessons.RootSystems.Sectors

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.RootSystems.Shared Arche.Lessons.RootSystems.Simple
  Arche.Lessons.RootSystems.WeylGroup Arche.Lessons.RootSystems.CartanMatrix
  Arche.Lessons.RootSystems.Forest
namespace Arche.Lessons.RootSystems.CoxeterNumber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Φ : Set E} {v : E} (h : IsRootSystem Φ) (hv : Regular Φ v)

/-- `l` lists the simple roots for `v` in some order, each one once. -/
def IsOrder (Φ : Set E) (v : E) (l : List E) : Prop := l.Nodup ∧ ∀ α, α ∈ l ↔ α ∈ simple Φ v

/-! ### Step 1: the order of the factors -/

lemma commute_s {α β : E} (h0 : ⟪α, β⟫ = 0) : Commute (s α) (s β) := by
  have h1 : s β * s α * (s β)⁻¹ = s α := by
    rw [conj_s, s_of_inner_zero h0]
  exact (mul_inv_eq_iff_eq_mul.1 h1).symm

include h hv in
/-- One set of simple roots, two orders. -/
theorem order_conj {l l' : List E} (hl : IsOrder Φ v l) (hl' : IsOrder Φ v l') :
    ∃ w ∈ weyl Φ, word l' = w * word l * w⁻¹ := by
  classical
  have hp : l.Perm l' := (List.perm_ext_iff_of_nodup hl.1 hl'.1).2 fun α => by
    rw [hl.2, hl'.2]
  have hm : Orders.Moves (s : E → E ≃ₗᵢ[ℝ] E) l l' := by
    refine Orders.moves_of_perm (D := simple Φ v) ?_ (fun i hi => (hl.2 i).1 hi) hl.1 hp
    intro S hS hSD
    let T : Finset (simple Φ v) := S.subtype (· ∈ simple Φ v)
    have hT : T.Nonempty := by
      obtain ⟨α, hα⟩ := hS
      exact ⟨⟨α, hSD hα⟩, by simpa [T] using hα⟩
    obtain ⟨k, hk, h1⟩ := exists_leaf h hv hT
    have hk' : (k : E) ∈ S := by simpa [T] using hk
    by_cases h2 : ∃ j ∈ T, (graph Φ v).Adj k j
    · obtain ⟨j, hj, h3⟩ := h2
      refine ⟨k, hk', j, fun i hi hik hij => ?_⟩
      apply commute_s
      by_contra h4
      have h5 : (graph Φ v).Adj k ⟨i, hSD hi⟩ :=
        ⟨fun h6 => hik (congrArg Subtype.val h6).symm, by rw [real_inner_comm]; exact h4⟩
      have h6 : (⟨i, hSD hi⟩ : simple Φ v) = j :=
        Finset.card_le_one.1 h1 _ (by simpa [T, h5] using hi) j (by simp [hj, h3])
      exact hij (congrArg Subtype.val h6)
    · refine ⟨k, hk', k, fun i hi hik _ => ?_⟩
      apply commute_s
      by_contra h4
      exact h2 ⟨⟨i, hSD hi⟩, by simpa [T] using hi,
        fun h6 => hik (congrArg Subtype.val h6).symm, by rw [real_inner_comm]; exact h4⟩
  exact hm.conj fun i hi => IsRootSystem.s_mem_weyl (simple_subset ((hl.2 i).1 hi))

lemma word_map (w : E ≃ₗᵢ[ℝ] E) (l : List E) : word (l.map w) = w * word l * w⁻¹ := by
  induction l with
  | nil => simp
  | cons α l ih => rw [List.map_cons, word_cons, word_cons, ih, ← conj_s]; group

include h in
/-- Part (a): the products for any two choices of the positive roots and any two orders are
conjugate in `W`. -/
theorem coxeter_conj {v v' : E} (hv : Regular Φ v) (hv' : Regular Φ v') {l l' : List E}
    (hl : IsOrder Φ v l) (hl' : IsOrder Φ v' l') :
    ∃ w ∈ weyl Φ, word l' = w * word l * w⁻¹ := by
  obtain ⟨g, hg, h1⟩ := exists_simple_image h hv hv'
  have h2 : IsOrder Φ v' (l.map g) := by
    refine ⟨hl.1.map g.injective, fun α => ?_⟩
    rw [← h1, List.mem_map]
    exact ⟨fun ⟨β, hβ, h3⟩ => ⟨β, (hl.2 β).1 hβ, h3⟩, fun ⟨β, hβ, h3⟩ => ⟨β, (hl.2 β).2 hβ, h3⟩⟩
  obtain ⟨w, hw, h3⟩ := order_conj h hv' h2 hl'
  exact ⟨w * g, mul_mem hw hg, by rw [h3, word_map]; group⟩

include h in
theorem coxeter_orderOf {v v' : E} (hv : Regular Φ v) (hv' : Regular Φ v') {l l' : List E}
    (hl : IsOrder Φ v l) (hl' : IsOrder Φ v' l') : orderOf (word l') = orderOf (word l) := by
  obtain ⟨w, _, h1⟩ := coxeter_conj h hv hv' hl hl'
  exact (SemiconjBy.orderOf_eq w (by rw [SemiconjBy, h1]; group)).symm

/-! ### Step 3: the plane -/

section Plane
variable [Fintype (simple Φ v)]

include h hv in
/-- A vector is determined by its products with the unit vectors `u_i`. -/
lemma ext_u {x y : E} (h1 : ∀ i : simple Φ v, ⟪x, u (i : E)⟫ = ⟪y, u (i : E)⟫) : x = y := by
  rw [← sub_eq_zero]
  have h2 : ∀ i : simple Φ v, ⟪x - y, (i : E)⟫ = 0 := fun i => by
    rw [← inner_u_eq_zero_iff _ (h.ne_zero (simple_subset i.2)), inner_sub_left, h1, sub_self]
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  nth_rw 2 [← sum_repr h hv (x - y)]
  rw [inner_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right, h2, mul_zero]

include h hv in
/-- The dual basis: a vector with given products with the `u_i` exists. -/
lemma exists_dual (f : simple Φ v → ℝ) : ∃ x : E, ∀ i : simple Φ v, ⟪x, u (i : E)⟫ = f i := by
  have : FiniteDimensional ℝ E := (basis h hv).finiteDimensional_of_finite
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let L : E →ₗ[ℝ] ℝ := (basis h hv).constr ℝ fun i => ‖(i : E)‖ * f i
  refine ⟨(InnerProductSpace.toDual ℝ E).symm L.toContinuousLinearMap, fun i => ?_⟩
  have h1 := norm_pos_iff.2 (h.ne_zero (simple_subset i.2))
  have h2 : L (i : E) = ‖(i : E)‖ * f i := by
    have := (basis h hv).constr_basis ℝ (fun i => ‖(i : E)‖ * f i) i
    rwa [basis_apply] at this
  rw [inner_u_right, InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap', h2]
  field_simp

/-- The product of the reflections in roots that are orthogonal to each other. -/
lemma word_orth {l : List E} (h0 : ∀ α ∈ l, α ≠ 0) (h1 : l.Pairwise fun α β => ⟪α, β⟫ = 0)
    (z : E) : word l z = z - (l.map fun α => (2 * ⟪z, u α⟫) • u α).sum := by
  induction l with
  | nil => simp
  | cons α l ih =>
    rw [List.pairwise_cons] at h1
    have h2 : ⟪(l.map fun α => (2 * ⟪z, u α⟫) • u α).sum, α⟫ = 0 := by
      have h3 := h1.1
      clear ih h1 h0
      induction l with
      | nil => simp
      | cons β l ih =>
        rw [List.map_cons, List.sum_cons, inner_add_left,
          ih fun γ hγ => h3 γ (List.mem_cons_of_mem _ hγ), u, real_inner_smul_left,
          real_inner_smul_left, real_inner_comm α β, h3 β List.mem_cons_self]
        simp
    rw [word_cons, mul_app, ih (fun β hβ => h0 β (List.mem_cons_of_mem _ hβ)) h1.2, s_apply,
      n_sub, (n_eq_zero_iff (h0 α List.mem_cons_self)).2 h2, sub_zero,
      n_smul_eq _ (h0 α List.mem_cons_self), List.map_cons, List.sum_cons]
    abel

open Classical in
/-- The simple roots of one class. -/
def cls (c : simple Φ v → Bool) : List E :=
  ((Finset.univ.filter fun i => c i = true).toList).map Subtype.val

/-- The matrix `M` of Step 2. -/
def mat (Φ : Set E) (v : E) : Matrix (simple Φ v) (simple Φ v) ℝ :=
  open Classical in fun i j => if i = j then 0 else -2 * ⟪u (i : E), u (j : E)⟫

variable {c : simple Φ v → Bool} {x : simple Φ v → ℝ} {μ : ℝ} {lam nu : E}

include h hv in
/-- Step 3 for one of the two classes: the product of its reflections fixes `ν` and maps `λ`
to `λ - 2y` with `y = λ - (μ/2) ν`. -/
lemma half (hc : ∀ i j, (graph Φ v).Adj i j → c i ≠ c j)
    (hx : ∀ i, ∑ j, mat Φ v i j * x j = μ * x i)
    (hlam : ∀ i : simple Φ v, ⟪lam, u (i : E)⟫ = if c i then x i else 0)
    (hnu : ∀ i : simple Φ v, ⟪nu, u (i : E)⟫ = if c i then 0 else x i) :
    word (cls c) lam = -lam + μ • nu ∧ word (cls c) nu = nu := by
  classical
  have hne : ∀ i : simple Φ v, (i : E) ≠ 0 := fun i => h.ne_zero (simple_subset i.2)
  -- two different vertices of one class are orthogonal
  have horth : ∀ i j, c i = c j → i ≠ j → ⟪(i : E), (j : E)⟫ = 0 := by
    intro i j h1 h2
    by_contra h3; exact hc i j ⟨h2, h3⟩ h1
  have horth' : ∀ i j, c i = c j → i ≠ j → ⟪u (i : E), u (j : E)⟫ = 0 := by
    intro i j h1 h2
    rw [inner_u_eq_zero_iff _ (hne j), real_inner_comm, inner_u_eq_zero_iff _ (hne i),
      real_inner_comm]
    exact horth i j h1 h2
  have hform : ∀ z, word (cls c) z
      = z - ∑ i ∈ Finset.univ.filter (fun i => c i = true), (2 * ⟪z, u (i : E)⟫) • u (i : E) := by
    intro z
    rw [cls, word_orth]
    · rw [List.map_map, ← Finset.sum_map_toList]; rfl
    · intro α hα
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hα
      exact hne i
    · rw [List.pairwise_map]
      refine (Finset.nodup_toList _).pairwise_of_forall_ne fun i hi j hj hij => ?_
      simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact horth i j (hi.trans hj.symm) hij
  constructor
  · rw [hform]
    let y := ∑ i ∈ Finset.univ.filter (fun i => c i = true), x i • u (i : E)
    have hy : y = lam - (μ / 2) • nu := by
      apply ext_u h hv
      intro i
      rw [inner_sub_left, real_inner_smul_left, hlam, hnu, sum_inner]
      simp only [real_inner_smul_left]
      by_cases hi : c i = true
      · rw [ite_eq_left hi, ite_eq_left hi, Finset.sum_eq_single i]
        · rw [inner_u_u (hne i)]; ring
        · intro j hj hji
          rw [horth' j i ((Finset.mem_filter.1 hj).2.trans hi.symm) hji, mul_zero]
        · intro h1; simp [hi] at h1
      · rw [ite_eq_right hi, ite_eq_right hi]
        have h1 : ∑ j ∈ Finset.univ.filter (fun i => c i = true), x j * ⟪u (j : E), u (i : E)⟫
            = -(1 / 2) * ∑ j, mat Φ v i j * x j := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · subst hij; simp [mat, hi]
          · rw [mat, ite_eq_right hij, real_inner_comm]
            split_ifs with h2
            · ring
            · rw [horth' i j (by simp_all) hij]; ring
        rw [h1, hx]; ring
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => c i = true),
        (2 * ⟪lam, u (i : E)⟫) • u (i : E) = (2 : ℝ) • y := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hlam, ite_eq_left (Finset.mem_filter.1 hi).2, smul_smul]
    rw [h2, hy]; module
  · rw [hform, Finset.sum_eq_zero, sub_zero]
    intro i hi
    rw [hnu, ite_eq_left (Finset.mem_filter.1 hi).2]; simp

/-! ### Step 5: roots that are orthogonal to a side -/

omit [Fintype (simple Φ v)] in
include h hv in
/-- A positive root that is orthogonal to `ν` is a simple root of the class `c`. -/
lemma orth_side (hc : ∀ i j, (graph Φ v).Adj i j → c i ≠ c j) (hx : ∀ i, 0 < x i)
    (hnu : ∀ i : simple Φ v, ⟪nu, u (i : E)⟫ = if c i then 0 else x i)
    {β : E} (hβ : β ∈ pos Φ v) (h0 : ⟪β, nu⟫ = 0) : ∃ i, c i = true ∧ β = (i : E) := by
  have hnn : ∀ α ∈ simple Φ v, 0 ≤ ⟪α, nu⟫ ∧ (⟪α, nu⟫ = 0 → ∃ i, c i = true ∧ α = (i : E)) := by
    intro α hα
    have h1 := hnu ⟨α, hα⟩
    have h2 := norm_pos_iff.2 (h.ne_zero (simple_subset hα))
    rw [inner_u_right, real_inner_comm, inv_mul_eq_iff_eq_mul₀ h2.ne'] at h1
    by_cases h3 : c ⟨α, hα⟩ = true
    · rw [ite_eq_left h3, mul_zero] at h1
      exact ⟨h1.ge, fun _ => ⟨⟨α, hα⟩, h3, rfl⟩⟩
    · rw [ite_eq_right h3] at h1
      have h4 : 0 < ⟪α, nu⟫ := by rw [h1]; exact mul_pos h2 (hx _)
      exact ⟨h4.le, fun h5 => absurd h5 h4.ne'⟩
  obtain ⟨l, hl, hsum, hpart⟩ := partial_sums h hv hβ
  -- all summands of `β` are orthogonal to `ν`
  have h1 : ∀ α ∈ l, ⟪α, nu⟫ = 0 := by
    subst hsum
    clear hpart hβ
    induction l with
    | nil => simp
    | cons a l ih =>
      have h2 : 0 ≤ ⟪l.sum, nu⟫ := by
        have h3 : ∀ α ∈ l, 0 ≤ ⟪α, nu⟫ := fun α hα => (hnn α (hl α (List.mem_cons_of_mem _ hα))).1
        clear ih hl h0
        induction l with
        | nil => simp
        | cons b l ih' =>
          rw [List.sum_cons, inner_add_left]
          exact add_nonneg (h3 b List.mem_cons_self)
            (ih' fun α hα => h3 α (List.mem_cons_of_mem _ hα))
      have h3 := (hnn a (hl a List.mem_cons_self)).1
      rw [List.sum_cons, inner_add_left] at h0
      intro α hα
      rcases List.mem_cons.1 hα with rfl | hα
      · linarith
      · exact ih (fun α hα => hl α (List.mem_cons_of_mem _ hα)) (by linarith) α hα
  match l, hl, hsum, hpart, h1 with
  | [], _, hsum, _, _ => exact absurd hsum.symm (h.ne_zero hβ.1)
  | [α], hl, hsum, _, h1 =>
    have h2 : β = α := by simpa using hsum.symm
    subst h2
    exact (hnn β (hl β (by simp))).2 h0
  | α :: γ :: l, hl, _, hpart, h1 =>
    -- otherwise the sum of two simple roots of the class is a root
    exfalso
    have hα := hl α (by simp)
    have hγ := hl γ (by simp)
    obtain ⟨i, hi, rfl⟩ := (hnn α hα).2 (h1 α (by simp))
    obtain ⟨k, hk, rfl⟩ := (hnn γ hγ).2 (h1 γ (by simp))
    have h2 : (i : E) + (k : E) ∈ Φ := by
      have := (hpart 2 (by norm_num) (by simp)).1
      simpa using this
    have hik : i ≠ k := by
      rintro rfl
      rcases h.reduced _ (simple_subset hα) 2 (by rwa [two_smul]) with h3 | h3 <;> norm_num at h3
    have h3 : ⟪(k : E), (i : E)⟫ = 0 := by
      by_contra h4; exact hc k i ⟨hik.symm, h4⟩ (hk.trans hi.symm)
    have h4 : (k : E) - (i : E) ∈ Φ := by
      have := h.refl_mem _ (simple_subset hα) _ h2
      rwa [map_add, s_self (h.ne_zero (simple_subset hα)), s_of_inner_zero h3,
        neg_add_eq_sub] at this
    have h5 : (basis h hv).repr ((k : E) - (i : E)) k = 1 := by
      have := repr_sub_smul h hv (k : E) 1 hik.symm
      rw [one_smul] at this
      rw [this, repr_self]; simp
    have h6 : (basis h hv).repr ((k : E) - (i : E)) i = -1 := by
      rw [map_sub, repr_self, repr_self]; simp [hik.symm]
    have h7 := repr_nonneg h hv (pos_of_repr h hv h4 (i := k) (by rw [h5]; exact one_pos)) i
    rw [h6] at h7; linarith

open Classical in
include h hv in
/-- The number of roots that are orthogonal to `ν` is twice the number of vertices in `c`. -/
lemma card_orth (hc : ∀ i j, (graph Φ v).Adj i j → c i ≠ c j) (hx : ∀ i, 0 < x i)
    (hnu : ∀ i : simple Φ v, ⟪nu, u (i : E)⟫ = if c i then 0 else x i) :
    (h.finite.toFinset.filter fun β => ⟪β, nu⟫ = 0).card
      = 2 * (Finset.univ.filter fun i => c i = true).card := by
  set I := Finset.univ.filter fun i => c i = true
  let f : simple Φ v ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  let f' : simple Φ v ↪ E := ⟨fun i => -(i : E), neg_injective.comp Subtype.val_injective⟩
  have hz : ∀ i, c i = true → ⟪(i : E), nu⟫ = 0 := fun i hi => by
    have := hnu i
    rwa [ite_eq_left hi, inner_u_eq_zero_iff _ (h.ne_zero (simple_subset i.2)),
      real_inner_comm] at this
  have h1 : (h.finite.toFinset.filter fun β => ⟪β, nu⟫ = 0) = I.map f ∪ I.map f' := by
    ext β
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_union, Finset.mem_map, I,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hβ, h2⟩
      rcases h.pos_or_neg hv hβ with h3 | h3
      · obtain ⟨i, hi, rfl⟩ := orth_side h hv hc hx hnu h3 h2
        exact Or.inl ⟨i, hi, rfl⟩
      · obtain ⟨i, hi, h4⟩ := orth_side h hv hc hx hnu h3 (by rw [inner_neg_left, h2, neg_zero])
        exact Or.inr ⟨i, hi, by change -(i : E) = β; rw [← h4, neg_neg]⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨simple_subset i.2, hz i hi⟩
      · refine ⟨h.neg_mem (simple_subset i.2), ?_⟩
        change ⟪-(i : E), nu⟫ = 0
        rw [inner_neg_left, hz i hi, neg_zero]
  rw [h1, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, two_mul]
  rw [Finset.disjoint_left]
  intro β h2 h3
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 h2
  obtain ⟨j, _, h4⟩ := Finset.mem_map.1 h3
  have h5 := i.2.1.2
  have h6 : -(j : E) = (i : E) := h4
  rw [← h6, inner_neg_right] at h5
  linarith [j.2.1.2]

end Plane

/-! ### Steps 4 and 6: the count -/

lemma sum_parity (A B k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), (if i % 2 = 0 then A else B) = k * (A + B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      ite_eq_left (by omega), ite_eq_right (by omega)]
    ring

include h hv in
/-- Part (b) for `r ≥ 2` and the order in which the two classes stand one after the other. -/
theorem count_roots [Fintype (simple Φ v)] [Nontrivial (simple Φ v)] (hi : Irreducible Φ) :
    ∃ l, IsOrder Φ v l ∧ Φ.ncard = Fintype.card (simple Φ v) * orderOf (word l) := by
  classical
  have hne : ∀ i : simple Φ v, (i : E) ≠ 0 := fun i => h.ne_zero (simple_subset i.2)
  obtain ⟨c, hc⟩ := exists_colouring h hv
  have hc' : ∀ i j, (graph Φ v).Adj i j → (!c i) ≠ (!c j) := fun i j hij h1 =>
    hc i j hij (by simpa using h1)
  -- Step 2
  obtain ⟨μ, hμ, x, hx, hMx⟩ := Perron.perron (mat Φ v)
    (fun i j => by simp only [mat, eq_comm (a := i), real_inner_comm (u (i : E))])
    (fun i j => by
      unfold mat; split_ifs with h1
      · exact le_rfl
      · have := inner_u_nonpos h hv i.2 j.2 (fun h2 => h1 (Subtype.ext h2)); linarith)
    (fun i j => by
      have := (SimpleGraph.reachable_iff_reflTransGen i j).1 (preconnected h hv hi i j)
      induction this with
      | refl => exact .refl
      | tail _ h2 ih =>
        refine ih.tail ?_
        rename_i k l _
        rw [mat, ite_eq_right h2.1]
        refine mul_ne_zero (by norm_num) ?_
        rw [Ne, inner_u_eq_zero_iff _ (hne l), real_inner_comm, inner_u_eq_zero_iff _ (hne k),
          real_inner_comm]
        exact h2.2)
  -- Step 3
  obtain ⟨lam, hlam⟩ := exists_dual h hv fun i => if c i then x i else 0
  obtain ⟨nu, hnu⟩ := exists_dual h hv fun i => if c i then 0 else x i
  have hlam' : ∀ i : simple Φ v, ⟪lam, u (i : E)⟫ = if (!c i) then 0 else x i := fun i => by
    rw [hlam]; cases c i <;> simp
  have hnu' : ∀ i : simple Φ v, ⟪nu, u (i : E)⟫ = if (!c i) then x i else 0 := fun i => by
    rw [hnu]; cases c i <;> simp
  obtain ⟨hal, han⟩ := half h hv hc hMx hlam hnu
  obtain ⟨hbn, hbl⟩ := half h hv (c := fun i => !c i) hc' hMx hnu' hlam'
  set a := word (cls c) with ha
  set b := word (cls fun i => !c i) with hb
  have hmem : ∀ d : simple Φ v → Bool, word (cls d) ∈ weyl Φ := fun d => word_mem fun α hα => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hα
    exact simple_subset i.2
  have hD : Subgroup.closure {a, b} ≤ weyl Φ := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    exacts [hmem _, hmem _]
  -- both classes are nonempty, since there is an edge
  obtain ⟨i₀, hi₀, j₀, hj₀⟩ : ∃ i, c i = true ∧ ∃ j, c j = false := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne (simple Φ v)
    obtain ⟨p⟩ := preconnected h hv hi i j
    cases p with
    | nil => exact absurd rfl hij
    | cons h1 _ =>
      rename_i k _
      have h2 := hc i k h1
      cases h3 : c i <;> cases h4 : c k
      · exact absurd (h3.trans h4.symm) h2
      · exact ⟨k, h4, i, h3⟩
      · exact ⟨i, h3, k, h4⟩
      · exact absurd (h3.trans h4.symm) h2
  have hin : ∀ (s t : ℝ) (i : simple Φ v), ⟪s • lam + t • nu, u (i : E)⟫
      = if c i then s * x i else t * x i := by
    intro s t i
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hlam, hnu]
    split_ifs <;> ring
  have hindep : ∀ s t : ℝ, s • lam + t • nu = 0 → s = 0 ∧ t = 0 := by
    intro s t h1
    have h2 := hin s t i₀
    have h3 := hin s t j₀
    rw [h1, inner_zero_left, ite_eq_left hi₀] at h2
    rw [h1, inner_zero_left, ite_eq_right (by simp [hj₀])] at h3
    exact ⟨(mul_eq_zero.1 h2.symm).resolve_right (hx _).ne',
      (mul_eq_zero.1 h3.symm).resolve_right (hx _).ne'⟩
  -- the open sector lies in the chamber `C`
  have hsec : ∀ s t : ℝ, 0 < s → 0 < t → s • lam + t • nu ∈ C Φ v := by
    intro s t hs ht α hα
    have h1 := hin s t ⟨α, hα⟩
    have h2 := norm_pos_iff.2 (h.ne_zero (simple_subset hα))
    have h3 : 0 < ⟪s • lam + t • nu, u α⟫ := by
      rw [h1]; have := hx ⟨α, hα⟩
      split_ifs <;> positivity
    rw [inner_u_right] at h3
    exact (pos_iff_pos_of_mul_pos h3).1 (inv_pos.2 h2)
  -- the angle of the sector
  have hμ2 : μ < 2 := by
    have e1 := inner_map a lam nu
    have e2 := inner_map b nu lam
    rw [hal, han, inner_add_left, inner_neg_left, real_inner_smul_left] at e1
    rw [hbn, hbl, inner_add_left, inner_neg_left, real_inner_smul_left,
      real_inner_comm lam nu] at e2
    have e3 : 0 < ⟪lam - nu, lam - nu⟫ := inner_self_pos fun h1 => by
      have := hindep 1 (-1) (by rw [← h1]; module)
      linarith [this.1]
    have e4 : 0 < ⟪lam, lam⟫ := inner_self_pos fun h1 => by
      have := hindep 1 0 (by rw [h1]; simp)
      linarith [this.1]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm lam nu] at e3
    by_contra! h1
    have e5 : ⟪nu, nu⟫ = ⟪lam, lam⟫ := by
      apply mul_left_cancel₀ hμ.ne'; linarith
    rw [e5] at e3
    nlinarith
  have hcos : 2 * Real.cos (Real.arccos (μ / 2)) = μ := by
    rw [Real.cos_arccos (by linarith) (by linarith)]; ring
  have P : Sectors.Plane a b lam nu (Real.arccos (μ / 2)) :=
    { pos := Real.arccos_pos.2 (by linarith)
      lt := Real.arccos_lt_pi_div_two.2 (by linarith)
      ax := by rw [hcos]; exact hal
      ay := han
      bx := hbl
      by' := by rw [hcos]; exact hbn
      indep := hindep
      sector := fun g hg s t s' t' hs ht hs' ht' h1 =>
        eq_one_of_C h hv (hD hg) (hsec s t hs ht) (h1 ▸ hsec s' t' hs' ht') }
  have hab : a * b = word (cls c ++ cls fun i => !c i) := by rw [word_append]
  have hfin : 0 < orderOf (a * b) := by
    have := h.weyl_finite
    have h1 : 0 < orderOf (⟨a * b, mul_mem (hmem _) (hmem _)⟩ : weyl Φ) := orderOf_pos _
    rwa [← Subgroup.orderOf_coe] at h1
  refine ⟨cls c ++ cls fun i => !c i, ⟨?_, ?_⟩, ?_⟩
  · rw [List.nodup_append]
    refine ⟨(Finset.nodup_toList _).map Subtype.val_injective,
      (Finset.nodup_toList _).map Subtype.val_injective, ?_⟩
    intro α h1 β h2 h3
    obtain ⟨i, h4, rfl⟩ := List.mem_map.1 h1
    obtain ⟨j, h5, rfl⟩ := List.mem_map.1 h2
    have := Subtype.ext h3
    subst this
    simp at h4 h5
    simp [h4] at h5
  · intro α
    constructor
    · intro h1
      rcases List.mem_append.1 h1 with h2 | h2 <;>
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h2; exact i.2
    · intro hα
      rw [List.mem_append]
      cases h1 : c ⟨α, hα⟩
      · exact Or.inr (List.mem_map.2 ⟨⟨α, hα⟩, by simp [h1], rfl⟩)
      · exact Or.inl (List.mem_map.2 ⟨⟨α, hα⟩, by simp [h1], rfl⟩)
  rw [← hab]
  set k := orderOf (a * b) with hk
  set θ := Real.arccos (μ / 2) with hθ
  have hsin : Real.sin θ ≠ 0 := P.sin_pos'.ne'
  -- the number of roots orthogonal to one ray
  let R := h.finite.toFinset
  have hmove : ∀ g ∈ weyl Φ, ∀ z : E,
      (R.filter fun β => ⟪β, g z⟫ = 0).card = (R.filter fun β => ⟪β, z⟫ = 0).card := by
    intro g hg z
    symm
    refine Finset.card_bij' (fun β _ => g β) (fun β _ => g⁻¹ β) ?_ ?_ (by simp) (by simp)
    · intro β hβ
      simp only [R, Finset.mem_filter, Set.Finite.mem_toFinset] at hβ ⊢
      exact ⟨h.weyl_mem hg hβ.1, by rw [inner_map]; exact hβ.2⟩
    · intro β hβ
      simp only [R, Finset.mem_filter, Set.Finite.mem_toFinset] at hβ ⊢
      exact ⟨h.weyl_mem (inv_mem hg) hβ.1, by rw [inner_map_left, inv_inv]; exact hβ.2⟩
  have hsmul : ∀ z : E, (R.filter fun β => ⟪β, Real.sin θ • z⟫ = 0)
      = R.filter fun β => ⟪β, z⟫ = 0 := by
    intro z
    refine Finset.filter_congr fun β _ => ?_
    rw [real_inner_smul_right, mul_eq_zero, or_iff_right hsin]
  have hray : ∀ m : ℕ, (R.filter fun β => ⟪β, Sectors.q lam nu θ (m * θ)⟫ = 0).card
      = if m % 2 = 0 then 2 * (Finset.univ.filter fun i => (!c i) = true).card
        else 2 * (Finset.univ.filter fun i => c i = true).card := by
    intro m
    have hpw : ∀ j : ℕ, (a * b) ^ j ∈ weyl Φ := fun j => hD (Sectors.Plane.pow_mem j)
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have h1 : Sectors.q lam nu θ (((2 * j : ℕ) : ℝ) * θ)
          = ((a * b) ^ j) (Real.sin θ • lam) := by
        have := P.pow_q j 0
        rw [show Sectors.q lam nu θ 0 = Real.sin θ • lam by simp [Sectors.q]] at this
        rw [this]; congr 1; push_cast; ring
      rw [ite_eq_left (by omega), h1, hmove _ (hpw j), hsmul]
      exact card_orth h hv (c := fun i => !c i) hc' hx hlam'
    · have h1 : Sectors.q lam nu θ (((2 * j + 1 : ℕ) : ℝ) * θ)
          = ((a * b) ^ j) (Real.sin θ • nu) := by
        have := P.pow_q j θ
        rw [show Sectors.q lam nu θ θ = Real.sin θ • nu by simp [Sectors.q]] at this
        rw [this]; congr 1; push_cast; ring
      rw [ite_eq_right (by omega), h1, hmove _ (hpw j), hsmul]
      exact card_orth h hv hc hx hnu
  -- count the pairs of a root and a ray in two ways
  have hcount : ∑ m ∈ Finset.range (2 * k),
      (R.filter fun β => ⟪β, Sectors.q lam nu θ (m * θ)⟫ = 0).card = 2 * R.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, show 2 * R.card = ∑ _β ∈ R, 2 by simp [mul_comm]]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [← Finset.card_filter]
    refine P.two_rays hfin fun g hg s t hs ht => ?_
    have h1 := regular_of_C h hv (hsec s t hs ht)
    have h2 := h.regular_weyl (hD hg) h1 β (h.finite.mem_toFinset.1 hβ)
    rwa [real_inner_comm] at h2
  rw [Finset.sum_congr rfl fun m _ => hray m, sum_parity] at hcount
  have hsplit : (Finset.univ.filter fun i => (!c i) = true).card
      + (Finset.univ.filter fun i => c i = true).card = Fintype.card (simple Φ v) := by
    rw [add_comm, ← Finset.card_univ (α := simple Φ v),
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => c i = true)]
    congr 2
  have hR : Φ.ncard = R.card := Set.ncard_eq_toFinset_card _ h.finite
  rw [hR, ← hsplit]
  nlinarith

include h hv in
/-- Part (b) for `r = 1`: the roots are `α` and `-α`, and `h = 2`. -/
lemma rank_one [Fintype (simple Φ v)] (h1 : Fintype.card (simple Φ v) = 1) {l : List E}
    (hl : IsOrder Φ v l) : Φ.ncard = Fintype.card (simple Φ v) * orderOf (word l) := by
  obtain ⟨⟨α, hα⟩, h2⟩ := Fintype.card_eq_one_iff.1 h1
  have hsim : ∀ β, β ∈ simple Φ v ↔ β = α := fun β =>
    ⟨fun hβ => congrArg Subtype.val (h2 ⟨β, hβ⟩), fun h3 => h3 ▸ hα⟩
  have h0 := h.ne_zero (simple_subset hα)
  have hl1 : l = [α] := by
    have h3 : l.Perm [α] := (List.perm_ext_iff_of_nodup hl.1 (List.nodup_singleton α)).2
      fun β => by rw [hl.2, hsim]; simp
    exact List.perm_singleton.1 h3
  have hpos : ∀ β ∈ pos Φ v, β = α := by
    intro β hβ
    by_contra h3
    obtain ⟨i, h4, _⟩ := exists_other h hv hβ ⟨α, hα⟩ h3
    exact h4 (h2 i)
  have hneg : α ≠ -α := fun h3 => h0 (by
    have h4 : (2 : ℝ) • α = 0 := by rw [two_smul]; nth_rw 2 [h3]; simp
    simpa using h4)
  have hΦ : Φ = {α, -α} := by
    ext β
    constructor
    · intro hβ
      rcases h.pos_or_neg hv hβ with h3 | h3
      · exact Or.inl (hpos β h3)
      · exact Or.inr (by rw [Set.mem_singleton_iff, ← hpos _ h3, neg_neg])
    · rintro (rfl | rfl)
      · exact simple_subset hα
      · exact h.neg_mem (simple_subset hα)
  have hord : orderOf (s α) = 2 := by
    refine orderOf_eq_prime (by rw [pow_two, s_mul_s]) fun h3 => hneg ?_
    rw [← s_self h0, h3]; rfl
  have hw : word l = s α := by rw [hl1]; simp
  rw [h1, hw, hord, one_mul, hΦ, Set.ncard_pair hneg]

/-- Certifies grp.root-systems.coxeter-number.proof: (a) and (b), for every choice of the
positive roots and every order of the simple roots. -/
theorem coxeter_number (h : IsRootSystem Φ) (hi : Irreducible Φ) :
    (∀ v v', Regular Φ v → Regular Φ v' → ∀ l l', IsOrder Φ v l → IsOrder Φ v' l' →
      (∃ w ∈ weyl Φ, word l' = w * word l * w⁻¹) ∧ orderOf (word l') = orderOf (word l)) ∧
    ∀ v, Regular Φ v → ∀ l, IsOrder Φ v l →
      Φ.ncard = Module.finrank ℝ E * orderOf (word l) := by
  refine ⟨fun v v' hv hv' l l' hl hl' =>
    ⟨coxeter_conj h hv hv' hl hl', coxeter_orderOf h hv hv' hl hl'⟩, fun v hv l hl => ?_⟩
  have := (finite_simple (v := v) h).fintype
  rw [Module.finrank_eq_card_basis (basis h hv)]
  rcases Nat.lt_trichotomy (Fintype.card (simple Φ v)) 1 with h1 | h1 | h1
  · -- the excluded case `E = 0`
    have h2 : IsEmpty (simple Φ v) := Fintype.card_eq_zero_iff.1 (by omega)
    have h3 : Φ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro β hβ
      obtain ⟨_, _, α, hα, _⟩ := root_orbit h hv hβ
      exact h2.false ⟨α, hα⟩
    rw [Nat.lt_one_iff.1 h1, zero_mul, h3, Set.ncard_empty]
  · exact rank_one h hv h1 hl
  · have := Fintype.one_lt_card_iff_nontrivial.1 h1
    obtain ⟨l₀, h2, h3⟩ := count_roots h hv hi
    rw [h3, coxeter_orderOf h hv hv h2 hl]

end Arche.Lessons.RootSystems.CoxeterNumber
