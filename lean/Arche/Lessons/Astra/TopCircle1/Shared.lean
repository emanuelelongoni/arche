import Mathlib

namespace Arche.Lessons.Astra.TopCircle1.Shared

private lemma turn (x : ℝ) : ((x+1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

private lemma shift {F : ℝ → ℝ} (hc : Continuous F) (hm : StrictMono F)
    (he : ∀ x y : ℝ, (F x : UnitAddCircle) = (F y : UnitAddCircle) ↔
      (x : UnitAddCircle) = (y : UnitAddCircle)) (x : ℝ) : F (x+1) = F x + 1 := by
  have h := (he (x+1) x).mpr (turn x)
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ)) (x := F (x+1) - F x)).mp
    (by rw [AddCircle.coe_sub, h, sub_self])
  rw [zsmul_eq_mul, mul_one] at hn
  have hn0 : (0:ℝ) < n := hn.symm ▸ sub_pos.mpr (hm (by linarith : x < x+1))
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by
    have : 0 < n := by exact_mod_cast hn0
    omega)
  apply le_antisymm _ (by linarith)
  by_contra! hbig
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Ioo (by linarith : x ≤ x+1) hc.continuousOn
    (show F x + 1 ∈ Set.Ioo (F x) (F (x+1)) from ⟨by linarith, hbig⟩)
  have heq := (he t x).mp (by rw [ht', turn])
  exact ht.1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ))
    (Set.Ioo_subset_Ico_self ht) ⟨le_rfl, by linarith⟩).mp heq)

theorem lift (φ : UnitAddCircle ≃ₜ UnitAddCircle) :
    ∃ H : ℝ ≃ₜ ℝ, (∀ x : ℝ, (H x : UnitAddCircle) = φ (x : UnitAddCircle)) ∧
      ((StrictMono H ∧ ∀ x, H (x+1) = H x + 1) ∨ (StrictAnti H ∧ ∀ x, H (x+1) = H x - 1)) := by
  have cov := AddCircle.isCoveringMap_coe (1:ℝ)
  let p : C(ℝ, UnitAddCircle) := ⟨_, cov.continuous⟩
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (φ (p 0))
  obtain ⟨F, ⟨h0, hf⟩, _⟩ := cov.existsUnique_continuousMap_lifts
    (φ.toContinuousMap.comp p) 0 a ha
  obtain ⟨G, ⟨g0, hg⟩, _⟩ := cov.existsUnique_continuousMap_lifts
    (φ.symm.toContinuousMap.comp p) a 0 (by
      change p 0 = φ.symm (p a)
      rw [show p a = φ (p 0) from ha, φ.symm_apply_apply])
  have f (x : ℝ) : p (F x) = φ (p x) := congrFun hf x
  have g (x : ℝ) : p (G x) = φ.symm (p x) := congrFun hg x
  have gf : G ∘ F = id := cov.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id
    (by funext x; change p (G (F x)) = p x; rw [g, f, φ.symm_apply_apply]) 0
    (by simp [h0,g0])
  have fg : F ∘ G = id := cov.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id
    (by funext x; change p (F (G x)) = p x; rw [f, g, φ.apply_symm_apply]) a
    (by simp [h0,g0])
  let H : ℝ ≃ₜ ℝ := ⟨⟨F,G,fun x => congrFun gf x, fun x => congrFun fg x⟩,
    F.continuous, G.continuous⟩
  have he (x y : ℝ) : p (H x) = p (H y) ↔ p x = p y := by
    change p (F x) = p (F y) ↔ _
    rw [f, f, φ.injective.eq_iff]
  refine ⟨H, f, ?_⟩
  rcases H.continuous.strictMono_of_inj H.injective with h | h
  · exact Or.inl ⟨h, shift H.continuous h he⟩
  · refine Or.inr ⟨h, fun x => ?_⟩
    have e := shift (F := fun t => -H t) H.continuous.neg (fun _ _ h' => neg_lt_neg (h h'))
      (fun a b => by rw [AddCircle.coe_neg, AddCircle.coe_neg, neg_inj]; exact he a b) x
    linarith

end Arche.Lessons.Astra.TopCircle1.Shared
