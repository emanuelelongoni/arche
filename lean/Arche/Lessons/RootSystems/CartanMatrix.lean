import Arche.Lessons.RootSystems.WeylGroup

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.RootSystems.Shared Arche.Lessons.RootSystems.Simple
  Arche.Lessons.RootSystems.WeylGroup
namespace Arche.Lessons.RootSystems.CartanMatrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
variable {Φ : Set E} {v : E} (h : IsRootSystem Φ) (hv : Regular Φ v)
variable {Φ' : Set E'} {v' : E'} (h' : IsRootSystem Φ') (hv' : Regular Φ' v')
variable {ι : Type*}

/-- The Cartan matrix for a numbering `a` of the simple roots. -/
def cartan (a : ι ≃ simple Φ v) : Matrix ι ι ℝ := fun i j => n (a i : E) (a j : E)

include h in
/-- Step 1, part (a). -/
theorem cartan_choice {w : E} (hv : Regular Φ v) (hw : Regular Φ w)
    (a : ι ≃ simple Φ v) (b : ι ≃ simple Φ w) :
    ∃ σ : Equiv.Perm ι, ∀ i j, cartan b (σ i) (σ j) = cartan a i j := by
  obtain ⟨g, _, h1⟩ := exists_simple_image h hv hw
  let f : simple Φ v ≃ simple Φ w := (Equiv.Set.image g _ g.injective).trans 
    (Equiv.subtypeEquivRight fun x => by rw [h1])
  have hf : ∀ α, (f α : E) = g α := fun α => rfl
  refine ⟨(a.trans f).trans b.symm, fun i j => ?_⟩
  simp [cartan, hf, n_map]

/-- The basis of simple roots, numbered. -/
def numbered (a : ι ≃ simple Φ v) : Module.Basis ι ℝ E := (basis h hv).reindex a.symm
@[simp] lemma numbered_apply (a : ι ≃ simple Φ v) (i : ι) : numbered h hv a i = a i := by
  simp [numbered]

/-- The linear bijection with `α_i ↦ α'_i`. -/
def phi (a : ι ≃ simple Φ v) (a' : ι ≃ simple Φ' v') : E ≃ₗ[ℝ] E' :=
  (numbered h hv a).equiv (numbered h' hv' a') (Equiv.refl ι)

lemma phi_apply (a : ι ≃ simple Φ v) (a' : ι ≃ simple Φ' v') (i : ι) :
    phi h hv h' hv' a a' (a i : E) = a' i := by
  have := (numbered h hv a).equiv_apply i (b' := numbered h' hv' a') (e := Equiv.refl ι)
  simpa [phi] using this

lemma phi_symm (a : ι ≃ simple Φ v) (a' : ι ≃ simple Φ' v') (x : E') :
    (phi h hv h' hv' a a').symm x = phi h' hv' h hv a' a x := by
  rw [LinearEquiv.symm_apply_eq]
  have : LinearMap.id = (phi h hv h' hv' a a' : E →ₗ[ℝ] E') ∘ₗ
      (phi h' hv' h hv a' a : E' →ₗ[ℝ] E) := by
    apply (numbered h' hv' a').ext
    intro i
    simp [phi_apply]
  exact LinearMap.congr_fun this x

section
variable (a : ι ≃ simple Φ v) (a' : ι ≃ simple Φ' v')

/-- Step 2: `φ s_j = s'_j φ`. -/
lemma phi_s (hc : cartan a = cartan a') (j : ι) (x : E) :
    phi h hv h' hv' a a' (s (a j : E) x) = s (a' j : E') (phi h hv h' hv' a a' x) := by
  have : (phi h hv h' hv' a a' : E →ₗ[ℝ] E') ∘ₗ ((s (a j : E)).toLinearEquiv : E →ₗ[ℝ] E)
      = ((s (a' j : E')).toLinearEquiv : E' →ₗ[ℝ] E') ∘ₗ
        (phi h hv h' hv' a a' : E →ₗ[ℝ] E') := by
    apply (numbered h hv a).ext
    intro i
    have h1 : n (a i : E) (a j : E) = n (a' i : E') (a' j : E') := congrFun (congrFun hc i) j
    simp [s_apply, phi_apply, h1]
  exact LinearMap.congr_fun this x

/-- Step 2: conjugation with `φ` maps `W` into the other Weyl group. -/
lemma phi_weyl (hc : cartan a = cartan a') {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ weyl Φ) :
    ∃ w' ∈ weyl Φ', ∀ x, phi h hv h' hv' a a' (w x) = w' (phi h hv h' hv' a a' x) := by
  obtain ⟨l, h1, rfl⟩ := exists_word h hv hw
  clear hw
  induction l with
  | nil => exact ⟨1, one_mem _, fun x => rfl⟩
  | cons α l ih =>
    obtain ⟨w', hw', h2⟩ := ih fun β hβ => h1 β (List.mem_cons_of_mem _ hβ)
    obtain ⟨j, hj⟩ := a.surjective ⟨α, h1 α List.mem_cons_self⟩
    have hj' : (a j : E) = α := by rw [hj]
    refine ⟨s (a' j : E') * w', mul_mem (IsRootSystem.s_mem_weyl (simple_subset (a' j).2)) hw',
      fun x => ?_⟩
    rw [word_cons, mul_app, ← hj', phi_s h hv h' hv' a a' hc, h2, mul_app]

/-- Steps 2 and 3 for one root `α = w α_i`. -/
lemma phi_root (hc : cartan a = cartan a') {α : E} (hα : α ∈ Φ) :
    phi h hv h' hv' a a' α ∈ Φ' ∧ ∀ x, phi h hv h' hv' a a' (s α x)
      = s (phi h hv h' hv' a a' α) (phi h hv h' hv' a a' x) := by
  obtain ⟨w, hw, γ, hγ, rfl⟩ := root_orbit h hv hα
  obtain ⟨w', hw', h1⟩ := phi_weyl h hv h' hv' a a' hc hw
  obtain ⟨i, hi⟩ := a.surjective ⟨γ, hγ⟩
  have hi' : (a i : E) = γ := by rw [hi]
  subst hi'
  rw [h1, phi_apply]
  refine ⟨h'.weyl_mem hw' (simple_subset (a' i).2), fun x => ?_⟩
  have h2 : ∀ y, phi h hv h' hv' a a' (w⁻¹ y) = w'⁻¹ (phi h hv h' hv' a a' y) := by
    intro y
    apply w'.injective
    rw [← h1]; simp
  rw [← conj_s, ← conj_s]
  simp only [mul_app]
  rw [h1, phi_s h hv h' hv' a a' hc, h2]

/-- Step 3, part (b). -/
theorem phi_isIso (hc : cartan a = cartan a') : IsIso Φ Φ' (phi h hv h' hv' a a') := by
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨α, hα, rfl⟩; exact (phi_root h hv h' hv' a a' hc hα).1
    · intro α hα
      refine ⟨phi h' hv' h hv a' a α, (phi_root h' hv' h hv a' a hc.symm hα).1, ?_⟩
      rw [← phi_symm h hv h' hv']; simp
  · intro α hα β _
    obtain ⟨h1, h2⟩ := phi_root h hv h' hv' a a' hc hα
    have h3 := h2 β
    rw [s_apply, s_apply, map_sub, map_smul] at h3
    have h4 := sub_right_injective h3
    exact (smul_left_injective ℝ (h'.ne_zero h1) h4).symm
end

section Connected
include h hv

/-- If the simple roots are two orthogonal nonempty sets, then so are the roots. -/
lemma split {D : Set E} (hD : D ⊆ simple Φ v) (h1 : D.Nonempty) (h2 : (simple Φ v \ D).Nonempty)
    (h3 : ∀ α ∈ D, ∀ β ∈ simple Φ v \ D, ⟪α, β⟫ = 0) : ¬ Irreducible Φ := by
  -- the two spaces are orthogonal
  have h4 : ∀ x ∈ Submodule.span ℝ D, ∀ y ∈ Submodule.span ℝ (simple Φ v \ D), ⟪x, y⟫ = 0 := by
    intro x hx y hy
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy => exact h3 x hx y hy
    | zero_left y _ => exact inner_zero_left _
    | zero_right x _ => exact inner_zero_right _
    | add_left x y z _ _ _ h5 h6 => rw [inner_add_left, h5, h6, add_zero]
    | add_right x y z _ _ _ h5 h6 => rw [inner_add_right, h5, h6, add_zero]
    | smul_left r x y _ _ h5 => rw [real_inner_smul_left, h5, mul_zero]
    | smul_right r x y _ _ h5 => rw [real_inner_smul_right, h5, mul_zero]
  -- the simple reflections preserve each of them
  have h5 : ∀ α ∈ simple Φ v, (∀ x ∈ Submodule.span ℝ D, s α x ∈ Submodule.span ℝ D) ∧
      ∀ x ∈ Submodule.span ℝ (simple Φ v \ D), s α x ∈ Submodule.span ℝ (simple Φ v \ D) := by
    intro α hα
    by_cases h6 : α ∈ D
    · have h7 := Submodule.subset_span (R := ℝ) h6
      exact ⟨fun x hx => sub_mem hx (Submodule.smul_mem _ _ h7), fun x hx => by
        rw [s_of_inner_zero (by rw [real_inner_comm]; exact h4 α h7 x hx)]; exact hx⟩
    · have h7 := Submodule.subset_span (R := ℝ) (show α ∈ simple Φ v \ D from ⟨hα, h6⟩)
      exact ⟨fun x hx => by rw [s_of_inner_zero (h4 x hx α h7)]; exact hx,
        fun x hx => sub_mem hx (Submodule.smul_mem _ _ h7)⟩
  -- so every root lies in one of them
  have h6 : ∀ β ∈ Φ, β ∈ Submodule.span ℝ D ∨ β ∈ Submodule.span ℝ (simple Φ v \ D) := by
    intro β hβ
    obtain ⟨w, hw, α, hα, rfl⟩ := root_orbit h hv hβ
    obtain ⟨l, hl, rfl⟩ := exists_word h hv hw
    have h7 : α ∈ Submodule.span ℝ D ∨ α ∈ Submodule.span ℝ (simple Φ v \ D) := by
      by_cases h8 : α ∈ D
      · exact Or.inl (Submodule.subset_span h8)
      · exact Or.inr (Submodule.subset_span ⟨hα, h8⟩)
    clear hw hβ
    induction l with
    | nil => exact h7
    | cons γ l ih =>
      have h9 := h5 γ (hl γ List.mem_cons_self)
      exact (ih fun δ hδ => hl δ (List.mem_cons_of_mem _ hδ)).imp (h9.1 _) (h9.2 _)
  intro hirr
  apply hirr
  refine ⟨Φ ∩ Submodule.span ℝ D, Φ ∩ Submodule.span ℝ (simple Φ v \ D), ?_, ?_, ?_, ?_⟩
  · obtain ⟨α, hα⟩ := h1
    exact ⟨α, simple_subset (hD hα), Submodule.subset_span hα⟩
  · obtain ⟨α, hα⟩ := h2
    exact ⟨α, simple_subset hα.1, Submodule.subset_span hα⟩
  · rw [← Set.inter_union_distrib_left]
    exact (Set.inter_eq_left.2 fun β hβ => h6 β hβ).symm
  · exact fun α hα β hβ => h4 α hα.2 β hβ.2

/-- Step 4: for an irreducible system the graph of the simple roots is connected. -/
theorem preconnected (hi : Irreducible Φ) : (graph Φ v).Preconnected := by
  intro i j
  by_contra h1
  let D : Set E := {α | ∃ k : simple Φ v, (graph Φ v).Reachable i k ∧ (k : E) = α}
  refine split h hv (D := D) ?_ ⟨i, i, SimpleGraph.Reachable.refl i, rfl⟩ ⟨j, j.2, ?_⟩ ?_ hi
  · rintro _ ⟨k, _, rfl⟩; exact k.2
  · rintro ⟨k, hk, h2⟩
    exact h1 (Subtype.ext h2 ▸ hk)
  · rintro _ ⟨k, hk, rfl⟩ β ⟨hβ, h2⟩
    by_contra h3
    have h4 : (graph Φ v).Adj k ⟨β, hβ⟩ :=
      ⟨fun h5 => h2 ⟨k, hk, congrArg Subtype.val h5⟩, h3⟩
    exact h2 ⟨⟨β, hβ⟩, hk.trans h4.reachable, rfl⟩

/-- The remark: the graph is connected exactly if the system is irreducible. -/
theorem irreducible_iff : Irreducible Φ ↔ (graph Φ v).Preconnected := by
  refine ⟨preconnected h hv, ?_⟩
  rintro h1 ⟨A, B, hA, hB, hAB, h2⟩
  -- both parts contain simple roots
  have key : ∀ A B : Set E, B.Nonempty → Φ = A ∪ B → (∀ α ∈ A, ∀ β ∈ B, ⟪α, β⟫ = 0) →
      ∃ j : simple Φ v, (j : E) ∈ B := by
    intro A B hB hAB h2
    by_contra! h3
    obtain ⟨β, hβ⟩ := hB
    have hβΦ : β ∈ Φ := hAB ▸ Or.inr hβ
    have h4 : ∀ α ∈ simple Φ v, ⟪α, β⟫ = 0 := fun α hα =>
      h2 α ((hAB ▸ simple_subset hα : α ∈ A ∪ B).resolve_right (h3 ⟨α, hα⟩)) β hβ
    have h5 : ⟪β, β⟫ = 0 := by
      have := (finite_simple (v := v) h).fintype
      nth_rw 1 [← sum_repr h hv β]
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_left, h4 i i.2, mul_zero]
    exact (inner_self_pos (h.ne_zero hβΦ)).ne' h5
  obtain ⟨j, hj⟩ := key A B hB hAB h2
  obtain ⟨i, hi⟩ := key B A hA (by rw [hAB, Set.union_comm])
    fun α hα β hβ => by rw [real_inner_comm]; exact h2 β hβ α hα
  -- no chain leads from one part to the other
  have h3 : ∀ k, (graph Φ v).Reachable i k → (k : E) ∈ A := by
    rintro k ⟨p⟩
    clear hj
    induction p with
    | nil => exact hi
    | cons hadj _ ih =>
      apply ih
      rename_i a b c _
      refine (hAB ▸ simple_subset b.2 : (b : E) ∈ A ∪ B).resolve_right fun h4 => ?_
      exact hadj.2 (h2 _ hi _ h4)
  have h4 := h3 j (h1 i j)
  have h5 := h2 j h4 j hj
  exact (inner_self_pos (h.ne_zero (simple_subset j.2))).ne' h5

end Connected

/-- Step 4, part (c). -/
theorem phi_scale (hi : Irreducible Φ) (a : ι ≃ simple Φ v) (a' : ι ≃ simple Φ' v')
    (hc : cartan a = cartan a') :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, ⟪phi h hv h' hv' a a' x, phi h hv h' hv' a a' y⟫ = c * ⟪x, y⟫ := by
  have hp : ∀ i, 0 < ⟪(a i : E), (a i : E)⟫ := fun i =>
    inner_self_pos (h.ne_zero (simple_subset (a i).2))
  have hp' : ∀ i, 0 < ⟪(a' i : E'), (a' i : E')⟫ := fun i =>
    inner_self_pos (h'.ne_zero (simple_subset (a' i).2))
  have hc' : ∀ i j, n (a i : E) (a j : E) = n (a' i : E') (a' j : E') := fun i j =>
    congrFun (congrFun hc i) j
  -- the quotient of the squares is the same at the two ends of an edge
  let q : ι → ℝ := fun i => ⟪(a' i : E'), (a' i : E')⟫ / ⟪(a i : E), (a i : E)⟫
  have hq : ∀ i j, ⟪(a i : E), (a j : E)⟫ ≠ 0 → q i = q j := by
    intro i j h1
    have h2 := n_mul (a i : E) (a j : E)
    have h3 := n_mul (a j : E) (a i : E)
    have h4 := n_mul (a' i : E') (a' j : E')
    have h5 := n_mul (a' j : E') (a' i : E')
    rw [real_inner_comm (a i : E) (a j : E)] at h3
    rw [real_inner_comm (a' i : E') (a' j : E')] at h5
    rw [← hc'] at h4 h5
    have h6 : n (a i : E) (a j : E) ≠ 0 := by
      rw [Ne, n_eq_zero_iff (h.ne_zero (simple_subset (a j).2))]; exact h1
    simp only [q]
    rw [div_eq_div_iff (hp i).ne' (hp j).ne']
    apply mul_left_cancel₀ h6
    linear_combination ⟪(a' i : E'), (a' i : E')⟫ * (h2 - h3)
      - ⟪(a i : E), (a i : E)⟫ * (h4 - h5)
  have hr : ∀ i j, q i = q j := by
    intro i j
    have key : ∀ k l : simple Φ v, (graph Φ v).Reachable k l → q (a.symm k) = q (a.symm l) := by
      rintro k l ⟨p⟩
      induction p with
      | nil => rfl
      | cons hadj _ ih => rw [← ih]; exact hq _ _ (by simpa using hadj.2)
    simpa using key _ _ (preconnected h hv hi (a i) (a j))
  obtain ⟨c, hc0, hcq⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i, q i = c := by
    rcases isEmpty_or_nonempty ι with h1 | ⟨⟨i⟩⟩
    · exact ⟨1, one_pos, fun i => (h1.false i).elim⟩
    · exact ⟨q i, div_pos (hp' i) (hp i), fun j => hr j i⟩
  refine ⟨c, hc0, ?_⟩
  have h1 : ∀ i j, ⟪(a' i : E'), (a' j : E')⟫ = c * ⟪(a i : E), (a j : E)⟫ := by
    intro i j
    have h2 := n_mul (a i : E) (a j : E)
    have h4 := n_mul (a' i : E') (a' j : E')
    have h5 := hcq j
    simp only [q] at h5
    rw [div_eq_iff (hp j).ne'] at h5
    rw [← hc', h5] at h4
    linear_combination (c * h2 - h4) / 2
  have h2 : (innerₛₗ ℝ).compl₁₂ (phi h hv h' hv' a a' : E →ₗ[ℝ] E')
      (phi h hv h' hv' a a' : E →ₗ[ℝ] E') = c • innerₛₗ ℝ (E := E) := by
    apply (numbered h hv a).ext
    intro i
    apply (numbered h hv a).ext
    intro j
    simp only [LinearMap.compl₁₂_apply, numbered_apply, LinearEquiv.coe_toLinearMap, phi_apply]
    exact h1 i j
  intro x y
  exact LinearMap.congr_fun (LinearMap.congr_fun h2 x) y

/-- Certifies grp.root-systems.cartan-matrix.proof: (a), (b), (c) and the remark. In (b) the
linear map is any one with `α_i ↦ α'_i`; it is shown to be bijective. -/
theorem cartan_matrix (h : IsRootSystem Φ) (hv : Regular Φ v) :
    (∀ w, Regular Φ w → ∀ (a : ι ≃ simple Φ v) (b : ι ≃ simple Φ w),
      ∃ σ : Equiv.Perm ι, ∀ i j, cartan b (σ i) (σ j) = cartan a i j) ∧
    (∀ (Φ' : Set E') (v' : E'), IsRootSystem Φ' → Regular Φ' v' →
      ∀ (a : ι ≃ simple Φ v) (a' : ι ≃ simple Φ' v'), cartan a = cartan a' →
      ∃ φ₀ : E →ₗ[ℝ] E', (∀ i, φ₀ (a i) = a' i) ∧
      ∀ φ : E →ₗ[ℝ] E', (∀ i, φ (a i) = a' i) →
        (∃ e : E ≃ₗ[ℝ] E', (e : E →ₗ[ℝ] E') = φ ∧ IsIso Φ Φ' e) ∧
        (Irreducible Φ → ∃ c : ℝ, 0 < c ∧ ∀ x y, ⟪φ x, φ y⟫ = c * ⟪x, y⟫)) ∧
    (Irreducible Φ ↔ ∀ i j : simple Φ v,
      Relation.ReflTransGen (fun k l : simple Φ v => ⟪(k : E), (l : E)⟫ ≠ 0) i j) := by
  refine ⟨fun w hw a b => cartan_choice h hv hw a b, ?_, ?_⟩
  · intro Φ' v' h' hv' a a' hc
    refine ⟨phi h hv h' hv' a a', phi_apply h hv h' hv' a a', fun φ hφ => ?_⟩
    have h1 : (phi h hv h' hv' a a' : E →ₗ[ℝ] E') = φ := by
      apply (numbered h hv a).ext
      intro i; simp [phi_apply, hφ]
    subst h1
    exact ⟨⟨_, rfl, phi_isIso h hv h' hv' a a' hc⟩, fun hi => phi_scale h hv h' hv' hi a a' hc⟩
  · rw [irreducible_iff h hv]
    refine forall₂_congr fun i j => ?_
    rw [SimpleGraph.reachable_iff_reflTransGen]
    constructor
    · intro h1
      induction h1 with
      | refl => exact .refl
      | tail _ h2 ih => exact ih.tail h2.2
    · intro h1
      induction h1 with
      | refl => exact .refl
      | tail _ h2 ih =>
        rename_i b c _
        by_cases h3 : b = c
        · exact h3 ▸ ih
        · exact ih.tail ⟨h3, h2⟩

end Arche.Lessons.RootSystems.CartanMatrix
