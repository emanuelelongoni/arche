import Mathlib

open Finset Module
namespace Arche.Lessons.Convex.Hull

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*}

/-- geo.convex.radon.proof. Dependence of the lifted columns gives the
nonzero kernel vector of the coefficient map. -/
theorem radon [Fintype ι] (x : ι → E) (hd : finrank ℝ E + 2 ≤ Fintype.card ι) :
    ∃ I : Set ι, ∃ z, z ∈ convexHull ℝ (x '' I) ∧ z ∈ convexHull ℝ (x '' Iᶜ) := by
  classical
  have dep : ¬ LinearIndependent ℝ (fun i => ((1:ℝ), x i)) := by
    intro h
    have d := h.fintype_card_le_finrank
    rw [finrank_prod, finrank_self] at d
    omega
  obtain ⟨c,h,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  have hs : ∑ j, c j = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst h
  have hv : ∑ j, c j • x j = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd h
  let I := univ.filter (fun j => 0 < c j)
  let J := univ.filter (fun j => ¬ 0 < c j)
  obtain ⟨j,hj,hpos⟩ := exists_pos_of_sum_zero_of_exists_nonzero c hs ⟨i,mem_univ _,hi⟩
  have pos : 0 < ∑ k ∈ I, c k :=
    sum_pos' (fun k hk => (mem_filter.mp hk).2.le) ⟨j,mem_filter.mpr ⟨hj,hpos⟩,hpos⟩
  have tot : ∑ k ∈ I, c k + ∑ k ∈ J, c k = 0 :=
    (sum_filter_add_sum_filter_not univ (fun j => 0 < c j) c).trans hs
  have eq : I.centerMass c x = J.centerMass c x :=
    centerMass_of_sum_add_sum_eq_zero tot
      ((sum_filter_add_sum_filter_not univ (fun j => 0 < c j) _).trans hv)
  refine ⟨I, I.centerMass c x, I.centerMass_mem_convexHull
    (fun k hk => (mem_filter.mp hk).2.le) pos (fun k hk => Set.mem_image_of_mem x hk), ?_⟩
  rw [eq]
  exact J.centerMass_mem_convexHull_of_nonpos (fun k hk => le_of_not_gt (mem_filter.mp hk).2)
    (by linarith) (fun k hk => Set.mem_image_of_mem x fun hI =>
      (mem_filter.mp hk).2 (mem_filter.mp hI).2)

omit [FiniteDimensional ℝ E] in
/-- geo.convex.caratheodory.proof (b). A cone point is given by its nonnegative sum. -/
theorem cone (a : ι → E) (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ I ⊆ s, ∃ x : ι → ℝ, (∀ i ∈ I, 0 ≤ x i) ∧
      ∑ i ∈ I, x i • a i = ∑ i ∈ s, w i • a i ∧ LinearIndepOn ℝ a I := by
  classical
  let P (I : Finset ι) := ∃ x : ι → ℝ, (∀ i ∈ I, 0 ≤ x i) ∧
    ∑ i ∈ I, x i • a i = ∑ i ∈ s, w i • a i
  obtain ⟨I,hI,minimal⟩ := exists_min_image (s.powerset.filter P) card
    ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),w,hw,rfl⟩⟩
  obtain ⟨hs,x,hx,he⟩ := mem_filter.mp hI
  refine ⟨I,mem_powerset.mp hs,x,hx,he,?_⟩
  have positive (i) (hi : i ∈ I) : 0 < x i := by
    refine (hx i hi).lt_of_ne fun e => ?_
    have sh := sum_erase_add I (fun j => x j • a j) hi
    rw [← e,zero_smul,add_zero] at sh
    exact (card_erase_lt_of_mem hi).not_ge (minimal _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hs)),x,
        fun j hj => hx j (mem_of_mem_erase hj),sh.trans he⟩))
  by_contra dep
  obtain ⟨b,hb,j,hj,hne⟩ := not_linearIndepOn_finset_iff.mp dep
  have rel : ∃ c : ι → ℝ, ∑ i ∈ I, c i • a i = 0 ∧ 0 < c j := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨fun i => -b i, by simp [neg_smul, sum_neg_distrib,hb], neg_pos.mpr h⟩
    exact ⟨b,hb,h⟩
  obtain ⟨c,hc,hj'⟩ := rel
  obtain ⟨k,hk,hmin⟩ := exists_min_image (I.filter fun i => 0 < c i)
    (fun i => x i / c i) ⟨j,mem_filter.mpr ⟨hj,hj'⟩⟩
  obtain ⟨hkI,hkpos⟩ := mem_filter.mp hk
  let t := x k / c k
  have ht : 0 ≤ t := (div_pos (positive k hkI) hkpos).le
  let v (i : ι) := x i - t * c i
  have hv (i) (hi : i ∈ I) : 0 ≤ v i := by
    apply sub_nonneg.mpr
    by_cases h : 0 < c i
    · exact (le_div_iff₀ h).mp (hmin i (mem_filter.mpr ⟨hi,h⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt h)).trans (hx i hi)
  have zero : v k = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hkpos.ne').symm
  have same : ∑ i ∈ I.erase k, v i • a i = ∑ i ∈ s, w i • a i := by
    rw [← he, ← add_zero (∑ i ∈ I.erase k, v i • a i),
      show (0:E) = v k • a k by rw [zero,zero_smul], sum_erase_add _ _ hkI]
    simp only [v, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum,hc,smul_zero,sub_zero]
  exact (card_erase_lt_of_mem hkI).not_ge (minimal _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hs)),v,
      fun i hi => hv i (mem_of_mem_erase hi),same⟩))

/-- geo.convex.caratheodory.proof (a). -/
theorem small {S : Set E} {p : E} (hp : p ∈ convexHull ℝ S) :
    ∃ (α : Type) (_ : Fintype α) (z : α → E) (I : Finset α) (x : α → ℝ),
      I.card ≤ finrank ℝ E + 1 ∧ (∀ i ∈ I, z i ∈ S) ∧ (∀ i ∈ I, 0 ≤ x i) ∧
      ∑ i ∈ I, x i = 1 ∧ ∑ i ∈ I, x i • z i = p := by
  obtain ⟨α,f,w,z,hw,hs,hz,hp'⟩ := mem_convexHull_iff_exists_fintype.mp hp
  obtain ⟨I,_,x,hx,he,hi⟩ := cone (fun i => (z i,(1:ℝ))) univ w (fun i _ => hw i)
  have d := hi.fintype_card_le_finrank
  refine ⟨α,f,z,I,x,?_,fun i _ => hz i,hx,?_,?_⟩
  · simpa [finrank_prod] using d
  · simpa [Prod.snd_sum,hs] using congrArg Prod.snd he
  · simpa [Prod.fst_sum,hp'] using congrArg Prod.fst he

/-- geo.convex.caratheodory.proof. Convex and conic forms together. -/
theorem caratheodory (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] :
    (∀ (S : Set E) (p : E), p ∈ convexHull ℝ S →
      ∃ (α : Type) (_ : Fintype α) (z : α → E) (I : Finset α) (x : α → ℝ),
        I.card ≤ finrank ℝ E + 1 ∧ (∀ i ∈ I, z i ∈ S) ∧ (∀ i ∈ I, 0 ≤ x i) ∧
        ∑ i ∈ I, x i = 1 ∧ ∑ i ∈ I, x i • z i = p) ∧
    (∀ (α : Type) (a : α → E) (s : Finset α) (w : α → ℝ), (∀ i ∈ s, 0 ≤ w i) →
      ∃ I ⊆ s, ∃ x : α → ℝ, (∀ i ∈ I, 0 ≤ x i) ∧
        ∑ i ∈ I, x i • a i = ∑ i ∈ s, w i • a i ∧ LinearIndepOn ℝ a I) :=
  ⟨fun _ _ hp => small hp, fun _ => cone⟩

def triangle : Set (ℝ × ℝ) := {(0,0),(1,0),(0,1)}

/-- geo.convex.false-n-points.witness -/
theorem thirds : ((1/3,1/3) : ℝ × ℝ) ∈ convexHull ℝ triangle ∧
    ∀ a ∈ triangle, ∀ b ∈ triangle, ∀ r s : ℝ, r+s = 1 →
      r • a + s • b ≠ ((1/3,1/3) : ℝ × ℝ) := by
  constructor
  · let z : Fin 3 → ℝ × ℝ := ![(0,0),(1,0),(0,1)]
    refine mem_convexHull_iff_exists_fintype.mpr
      ⟨Fin 3,inferInstance,fun _ => 1/3,z,fun _ => by norm_num,?_,?_,?_⟩
    · norm_num [Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> simp [z,triangle]
    · ext <;> norm_num [Fin.sum_univ_succ,z]
  · simp only [triangle, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro a (rfl|rfl|rfl) b (rfl|rfl|rfl) r s h e <;>
      simp [Prod.mk.injEq] at e <;> linarith


def vertex (n : ℕ) (j : Option (Fin n)) (k : Fin n) : ℝ := if j = some k then 1 else 0

/-- geo.convex.false-n-points.witness. Sharpness in each dimension,
with the origin and the coordinate unit vectors. -/
theorem sharp (n : ℕ) :
    ∃ p ∈ convexHull ℝ (Set.range (vertex n)), ∀ I : Finset (Option (Fin n)),
      I.card ≤ n → ∀ w : Option (Fin n) → ℝ, ∑ i ∈ I, w i = 1 →
      ∑ i ∈ I, w i • vertex n i ≠ p := by
  classical
  let r : ℝ := ((n:ℝ)+1)⁻¹
  have pos : 0 < r := by unfold r; positivity
  have total : ((n:ℝ)+1)*r = 1 := mul_inv_cancel₀ (by positivity)
  have avg : ∑ i : Option (Fin n), r • vertex n i = fun _ => r := by
    funext k
    simp [vertex]
  refine ⟨fun _ => r,?_,?_⟩
  · rw [← avg]
    exact (convex_convexHull ℝ _).sum_mem (fun _ _ => pos.le)
      (by simpa using total) (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
  intro I d w hw he
  have all (k : Fin n) : some k ∈ I ∧ w (some k) = r := by
    have e := congrFun he k
    simp [vertex] at e
    split at e
    · exact ⟨by assumption,e⟩
    linarith
  let J := univ.image (some : Fin n → Option (Fin n))
  have sub : J ⊆ I := image_subset_iff.mpr fun k _ => (all k).1
  have card : J.card = n := by simp [J,card_image_of_injective _ (Option.some_injective (Fin n))]
  have eq := eq_of_subset_of_card_le sub (d.trans card.ge)
  rw [← eq] at hw
  unfold J at hw
  rw [sum_image ((Option.some_injective (Fin n)).injOn)] at hw
  simp [fun k => (all k).2] at hw
  linarith

end Arche.Lessons.Convex.Hull
