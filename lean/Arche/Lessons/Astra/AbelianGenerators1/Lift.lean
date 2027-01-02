import Mathlib

namespace Arche.Lessons.Astra.AbelianGenerators1.Lift

open Subgroup

/-- Eliminate the last coordinate, choosing a lift even when the image is zero. -/
theorem lattice (n : ℕ) (K : AddSubgroup (Fin n → ℤ)) :
    ∃ v : Fin n → Fin n → ℤ, (∀ i, v i ∈ K) ∧
      ∀ k ∈ K, ∃ c : Fin n → ℤ, k = ∑ i, c i • v i := by
  induction n with
  | zero =>
    refine ⟨0, fun _ => K.zero_mem, fun k _ => ⟨0, ?_⟩⟩
    exact Subsingleton.elim _ _
  | succ n ih =>
    let π : (Fin (n+1) → ℤ) →+ ℤ :=
      { toFun := fun k => k (Fin.last n)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    obtain ⟨a, ha⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top
      Int.zmultiples_one (K.map π)
    let d : ℤ := a.natAbs
    have hd : AddSubgroup.zmultiples d = K.map π := by
      rw [show d = (a.natAbs : ℤ) from rfl, Int.zmultiples_natAbs]
      simpa using ha
    have hmem : d ∈ K.map π := hd ▸ (Int.mem_zmultiples_iff.mpr (dvd_refl d))
    obtain ⟨w, hw, hwπ⟩ := hmem
    let push : (Fin n → ℤ) →+ (Fin (n+1) → ℤ) :=
      { toFun := fun u => Fin.snoc u (0 : ℤ)
        map_zero' := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        map_add' := by
          intro u v
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
    obtain ⟨v, hv, span⟩ := ih (K.comap push)
    refine ⟨Fin.snoc (push ∘ v) w, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        exact hw
      · simp only [Fin.snoc_castSucc]
        exact hv j
    intro k hk
    have hπ : π k ∈ AddSubgroup.zmultiples d := by
      rw [hd]
      exact ⟨k, hk, rfl⟩
    obtain ⟨q, hq⟩ := AddSubgroup.mem_zmultiples_iff.mp hπ
    let u := k - q • w
    have hu : π u = 0 := by
      rw [show u = k - q • w from rfl, map_sub, map_zsmul, hwπ, hq, sub_self]
    have hpush : push (fun i : Fin n => u i.castSucc) = u := by
      change Fin.snoc (fun i : Fin n => u i.castSucc) (0 : ℤ) = u
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        exact hu.symm
      · rw [Fin.snoc_castSucc]
    obtain ⟨c, hc⟩ := span (fun i => u i.castSucc) (by
      rw [AddSubgroup.mem_comap, hpush]
      exact K.sub_mem hk (K.zsmul_mem hw q))
    refine ⟨Fin.snoc c q, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply,
      ← map_zsmul, ← map_sum, ← hc, hpush]
    exact (sub_add_cancel k (q • w)).symm

variable {G : Type*} [CommGroup G]

/-- Pull back along the integer-power map, then push generators into the subgroup. -/
theorem lift (n : ℕ) (x : Fin n → G) (hx : closure (Set.range x) = ⊤)
    (H : Subgroup G) : ∃ y : Fin n → H, closure (Set.range y) = ⊤ := by
  let φ : (Fin n → ℤ) →+ Additive G :=
    { toFun := fun k => Additive.ofMul (∏ i, x i ^ k i)
      map_zero' := by simp
      map_add' := by
        intro a b
        simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, ofMul_mul] }
  have onto : Function.Surjective φ := by
    intro g
    obtain ⟨k, hk⟩ := exists_of_mem_closure_range x g.toMul (hx ▸ mem_top _)
    exact ⟨k, congrArg Additive.ofMul hk.symm⟩
  let K := H.toAddSubgroup.comap φ
  obtain ⟨v, hv, span⟩ := lattice n K
  let y : Fin n → H := fun i => ⟨(φ (v i)).toMul, hv i⟩
  refine ⟨y, (Subgroup.eq_top_iff' _).mpr ?_⟩
  intro h
  obtain ⟨k, hk⟩ := onto (Additive.ofMul h.val)
  have hK : k ∈ K := by
    change φ k ∈ H.toAddSubgroup
    rw [hk]
    exact h.property
  obtain ⟨c, hc⟩ := span k hK
  have rep : h = ∏ i, y i ^ c i := by
    apply Subtype.ext
    rw [Subgroup.val_finsetProd]
    change (Additive.ofMul h.val).toMul = ∏ i, (φ (v i)).toMul ^ c i
    rw [← hk, hc, map_sum, toMul_sum]
    simp only [map_zsmul, toMul_zsmul]
  rw [rep]
  exact Subgroup.prod_mem _ fun i _ =>
    Subgroup.zpow_mem _ (subset_closure (Set.mem_range_self i)) _

theorem certificate :
    (∀ (n : ℕ) (x : Fin n → G), closure (Set.range x) = ⊤ →
      ∀ H : Subgroup G, ∃ y : Fin n → H, closure (Set.range y) = ⊤) ∧
    (∀ [Group.FG G] (H : Subgroup G), ∃ _fg : Group.FG H, Group.rank H ≤ Group.rank G) := by
  classical
  refine ⟨lift, ?_⟩
  intro fg H
  obtain ⟨s, hs, gen⟩ := Group.rank_spec G
  let e := (Finset.equivFinOfCardEq hs).symm
  let x : Fin (Group.rank G) → G := fun i => e i
  have hx : Set.range x = (s : Set G) := by
    ext g
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hg
      exact ⟨e.symm ⟨g, hg⟩, congrArg Subtype.val (e.apply_symm_apply ⟨g, hg⟩)⟩
  obtain ⟨y, hy⟩ := lift _ x (by rw [hx, gen]) H
  let _ : Group.FG H := Group.fg_iff.mpr ⟨Set.range y, hy, Set.finite_range y⟩
  refine ⟨inferInstance, ?_⟩
  have hgen : closure (↑(Finset.univ.image y) : Set H) = ⊤ := by simpa using hy
  exact (Group.rank_le hgen).trans (Finset.card_image_le.trans_eq (by simp))

end Arche.Lessons.Astra.AbelianGenerators1.Lift
