import Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Space
import Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Power

open scoped unitInterval
namespace Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Final

/-- Straight-line contraction in a convex region, pulled back by a homeomorphism. -/
private lemma contract {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {K D : Set X} (e : X ≃ₜ V) (U : Set V)
    (ne : K.Nonempty) (cv : Convex ℝ U) (inside : ∀ x ∈ K, e x ∈ U)
    (outside : ∀ x ∈ D, e x ∉ U) :
    ∃ (H : I × K → X) (q : X), Continuous H ∧
      (∀ x, H (0,x) = x.val) ∧ (∀ x, H (1,x) = q) ∧ ∀ t, H t ∉ D := by
  obtain ⟨q,hq⟩ := ne
  let f (t : I × K) := (1-(t.1:ℝ)) • e t.2.val + (t.1:ℝ) • e q
  refine ⟨fun t => e.symm (f t), q, by unfold f; fun_prop,
    fun x => by simp [f], fun x => by simp [f], ?_⟩
  intro t ht
  apply outside _ ht
  rw [Homeomorph.apply_symm_apply]
  exact cv (inside _ t.2.property) (inside _ hq)
    (sub_nonneg.mpr t.1.property.2) t.1.property.1 (by ring)

private def Apart (A B : Power.Circle) :=
  Disjoint A.ring B.ring ∧ ¬ Power.Linked A B

private lemma pair
    (linked : ∀ A B : Power.Circle, Power.Linked A B →
      ¬ ∃ (H : I × ↥A.ring → Power.E) (q : Power.E), Continuous H ∧
        (∀ x, H (0,x) = x.val) ∧ (∀ x, H (1,x) = q) ∧ ∀ t, H t ∉ B.ring)
    {A B : Power.Circle} {K L : Set Flat.Space}
    (e : Flat.Space ≃ₜ Power.E) (ha : e '' K = A.ring) (hb : e '' L = B.ring)
    (ne : K.Nonempty) (m : Flat.Space ≃ₜ Flat.Space) (u v : ℝ) (huv : u ≠ v)
    (left : ∀ x ∈ K, (m x).2 = u) (right : ∀ x ∈ L, (m x).2 = v) :
    Apart A B := by
  let U := {x : Flat.Space | x.2 = u}
  let g := e.symm.trans m
  have hcv : Convex ℝ U := by
    intro x hx y hy a b _ _ hab
    change x.2 = u at hx
    change y.2 = u at hy
    change a * x.2 + b * y.2 = u
    rw [hx,hy,← add_mul,hab,one_mul]
  have hi : ∀ x ∈ A.ring, g x ∈ U := by
    rw [← ha]
    rintro _ ⟨x,hx,rfl⟩
    change (m (e.symm (e x))).2 = _
    rw [Homeomorph.symm_apply_apply]
    exact left _ hx
  have ho : ∀ x ∈ B.ring, g x ∉ U := by
    rw [← hb]
    rintro _ ⟨x,hx,rfl⟩
    change (m (e.symm (e x))).2 ≠ u
    rw [Homeomorph.symm_apply_apply, right _ hx]
    exact huv.symm
  exact ⟨Set.disjoint_left.mpr fun _ hA hB => ho _ hB (hi _ hA),
    fun h => linked _ _ h (contract g U (ha ▸ ne.image e) hcv hi ho)⟩

variable {a b c : ℂ} {d R : ℝ} {f g h : ℂ → ℝ}

private lemma point (x : ℂ) (k : ℂ → ℝ) (hR : 0 < R) :
    (Flat.ringAt x R k).Nonempty := by
  refine ⟨(x+R,k (x+R)),?_,rfl⟩
  change ‖x + (R : ℂ) - x‖ = R
  rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]

/-- Round rings, part (c). Every ordered pair contracts separately,
whereas the first ring cannot contract off the other two together. -/
theorem impossible (hd : 0 < d) (hr : d < Real.sqrt 3 * R)
    (hca : ‖c-a‖ = d) (hcb : ‖c-b‖ = d) (hab : ‖a-b‖ = d)
    (hf : ContinuousOn f (Flat.circle a R)) (hg : ContinuousOn g (Flat.circle b R))
    (hh : ContinuousOn h (Flat.circle c R))
    (fg : Space.Above a b R f g) (gh : Space.Above b c R g h) (ha : Space.Above c a R h f)
    (linked : ∀ A B : Power.Circle, Power.Linked A B →
      ¬ ∃ (H : I × ↥A.ring → Power.E) (q : Power.E), Continuous H ∧
        (∀ x, H (0,x) = x.val) ∧ (∀ x, H (1,x) = q) ∧ ∀ t, H t ∉ B.ring)
    (separate : ∀ A : Fin 3 → Power.Circle,
      (∀ i j, i ≠ j → Disjoint (A i).ring (A j).ring ∧ ¬ Power.Linked (A i) (A j)) →
      ∃ (m : Power.E ≃ₜ Power.E) (U : Fin 3 → Set Power.E), (∀ i, Convex ℝ (U i)) ∧
        (∀ i, ∀ x ∈ (A i).ring, m x ∈ U i) ∧ ∀ i j, i ≠ j → Disjoint (U i) (U j)) :
    ¬ ∃ (e : Flat.Space ≃ₜ Power.E) (A : Fin 3 → Power.Circle),
      e '' Flat.ringAt a R f = (A 0).ring ∧ e '' Flat.ringAt b R g = (A 1).ring ∧
      e '' Flat.ringAt c R h = (A 2).ring := by
  rintro ⟨e,A,e₀,e₁,e₂⟩
  obtain ⟨⟨⟨m,_,ma,mb⟩,_⟩,⟨⟨n,_,nb,nc⟩,obstruct,_⟩,⟨⟨l,_,lc,la⟩,_⟩⟩ :=
    Space.certificate hd hr hca hcb hab hf hg hh fg gh ha
  have hR : 0 < R := pos_of_mul_pos_right (hd.trans hr) (Real.sqrt_nonneg _)
  have ne₀ := point a f hR
  have ne₁ := point b g hR
  have ne₂ := point c h hR
  have pn : (1 : ℝ) ≠ -1 := by norm_num
  have unlinked : ∀ i j, i ≠ j → Apart (A i) (A j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact pair linked e e₀ e₁ ne₀ (m 1) 1 (-1) pn ma mb
    · exact pair linked e e₀ e₂ ne₀ (l 1) (-1) 1 pn.symm la lc
    · exact pair linked e e₁ e₀ ne₁ (m 1) (-1) 1 pn.symm mb ma
    · exact (hij rfl).elim
    · exact pair linked e e₁ e₂ ne₁ (n 1) 1 (-1) pn nb nc
    · exact pair linked e e₂ e₀ ne₂ (l 1) 1 (-1) pn lc la
    · exact pair linked e e₂ e₁ ne₂ (n 1) (-1) 1 pn.symm nc nb
    · exact (hij rfl).elim
  obtain ⟨w,U,cv,hu,disj⟩ := separate A unlinked
  apply obstruct
  apply contract (e.trans w) (U 0) ne₀ (cv 0)
  · intro x hx
    exact hu 0 _ (e₀ ▸ Set.mem_image_of_mem e hx)
  · rintro x (hx|hx) ht
    · exact Set.disjoint_left.mp (disj 0 1 (by decide)) ht
        (hu 1 _ (e₁ ▸ Set.mem_image_of_mem e hx))
    · exact Set.disjoint_left.mp (disj 0 2 (by decide)) ht
        (hu 2 _ (e₂ ▸ Set.mem_image_of_mem e hx))

end Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Final
