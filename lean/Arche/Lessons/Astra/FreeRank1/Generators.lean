import Mathlib
namespace Arche.Lessons.Astra.FreeRank1.Generators

open Subgroup Multiplicative Function
variable {G : Type*} [Group G]

def Gen (G : Type*) [Group G] (k : ℕ) :=
  ∃ v : Fin k → G, closure (Set.range v) = ⊤

def Quot (G : Type*) [Group G] (k : ℕ) :=
  ∃ N : Subgroup (FreeGroup (Fin k)), ∃ _ : N.Normal,
    Nonempty (G ≃* (FreeGroup (Fin k) ⧸ N))

lemma epi (k : ℕ) : Gen G k ↔ ∃ f : FreeGroup (Fin k) →* G, Surjective f := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨FreeGroup.lift v, FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hv⟩
  · rintro ⟨f,hf⟩
    obtain ⟨v,rfl⟩ := FreeGroup.lift.surjective f
    exact ⟨v,FreeGroup.lift_surjective_iff_closure_range_eq_top.mp hf⟩

lemma quot (k : ℕ) : (∃ f : FreeGroup (Fin k) →* G, Surjective f) ↔ Quot G k := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f.ker,inferInstance,⟨(QuotientGroup.quotientKerEquivOfSurjective f hf).symm⟩⟩
  · rintro ⟨N,hN,⟨e⟩⟩
    exact ⟨e.symm.toMonoidHom.comp (QuotientGroup.mk' N),
      e.symm.surjective.comp (QuotientGroup.mk'_surjective _)⟩

lemma least [Group.FG G] : IsLeast {k | Gen G k} (Group.rank G) := by
  classical
  obtain ⟨s,hs,h⟩ := Group.rank_spec G
  constructor
  · let e := (Fintype.equivFinOfCardEq (show Fintype.card s = Group.rank G by simpa)).symm
    refine ⟨fun i => (e i).val, ?_⟩
    rw [show (fun i => (e i).val) = Subtype.val ∘ e from rfl, Set.range_comp,
      e.surjective.range_eq, Set.image_univ, Subtype.range_coe]
    exact h
  · rintro k ⟨v,hv⟩
    have le := Group.rank_le (G := G) (S := Finset.univ.image v) (by simpa using hv)
    exact le.trans (by simpa using (Finset.card_image_le (s := Finset.univ) (f := v)))

lemma eqRank (n : ℕ) (bound : ∀ k, Gen (FreeGroup (Fin n)) k → n ≤ k) :
    Group.rank (FreeGroup (Fin n)) = n :=
  le_antisymm (least.2 ⟨FreeGroup.of, FreeGroup.closure_range_of _⟩) (bound _ least.1)

theorem byHoms (n : ℕ) : Group.rank (FreeGroup (Fin n)) = n := by
  apply eqRank
  intro k hk
  obtain ⟨f,hf⟩ := (epi k).mp hk
  let C := Multiplicative (ZMod 2)
  let r : (Fin n → C) → (Fin k → C) := fun v =>
    FreeGroup.lift.symm ((FreeGroup.lift v).comp f)
  have inj : Injective r := by
    intro v w h
    have he := FreeGroup.lift.symm.injective h
    apply FreeGroup.lift.injective
    ext x
    obtain ⟨y,hy⟩ := hf (FreeGroup.of x)
    exact (congrArg (FreeGroup.lift v) hy.symm).trans
      ((DFunLike.congr_fun he y).trans (congrArg (FreeGroup.lift w) hy))
  have b := Fintype.card_le_of_injective r inj
  have two : Fintype.card C = 2 := by change Fintype.card (ZMod 2) = 2; exact ZMod.card _
  simp only [Fintype.card_fun, Fintype.card_fin, two] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b

abbrev E (n : ℕ) := Multiplicative (Fin n → ZMod 2)

lemma onto (n : ℕ) : Gen (E n) n := by
  let v : Fin n → E n := fun i => ofAdd (Pi.single i 1)
  refine ⟨v, eq_top_iff.mpr fun x _ => ?_⟩
  have e : x = ∏ i, ofAdd (Pi.single i (x.toAdd i)) := by
    rw [← ofAdd_sum, Finset.univ_sum_single]
    rfl
  rw [e]
  apply prod_mem
  intro i _
  have : x.toAdd i = 0 ∨ x.toAdd i = 1 := by generalize x.toAdd i = a; revert a; decide
  rcases this with z|o
  · simp [z]
  · rw [o]
    exact subset_closure (Set.mem_range_self (f := v) i)

lemma bound (n k : ℕ) (h : Gen (E n) k) : n ≤ k := by
  obtain ⟨v,hv⟩ := h
  let s : E k →* E n := {
    toFun := fun c => ofAdd (∑ i, c.toAdd i • (v i).toAdd)
    map_one' := by simp
    map_mul' := by intro a b; simp [add_smul, Finset.sum_add_distrib] }
  have top : s.range = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hv, closure_le]
    rintro _ ⟨i,rfl⟩
    refine ⟨ofAdd (Pi.single i 1), ?_⟩
    simp [s, Pi.single_apply, ite_smul, apply_ite ofAdd]
  have b := Fintype.card_le_of_surjective s (MonoidHom.range_eq_top.mp top)
  have sz (i : ℕ) : Fintype.card (E i) = 2 ^ i := by
    rw [Fintype.card_congr (Multiplicative.toAdd : E i ≃ (Fin i → ZMod 2))]
    simp
  rw [sz, sz] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b

theorem byVectors (n : ℕ) :
    Group.rank (FreeGroup (Fin n)) = n ∧
    (∀ G : Type*, ∀ [Group G], (Gen G n ↔ ∃ f : FreeGroup (Fin n) →* G, Surjective f) ∧
      (Gen G n ↔ Quot G n)) ∧
    ∀ G : Type*, ∀ [Group G] [Group.FG G], IsLeast {k | Quot G k} (Group.rank G) := by
  refine ⟨eqRank n ?_, fun _ _ => ⟨epi n,(epi n).trans (quot n)⟩, ?_⟩
  · intro k hk
    obtain ⟨f,hf⟩ := (epi k).mp hk
    obtain ⟨π,hπ⟩ := (epi n).mp (onto n)
    exact bound n k ((epi k).mpr ⟨π.comp f,hπ.comp hf⟩)
  · intro H _ _
    rw [show {k | Quot H k} = {k | Gen H k} from Set.ext fun k => ((epi k).trans (quot k)).symm]
    exact least

end Arche.Lessons.Astra.FreeRank1.Generators
