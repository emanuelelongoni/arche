import Mathlib

namespace Arche.Lessons.Astra.AbelianSmithNormalForm2.Aligned

open Module

variable {F : Type*} [AddCommGroup F] {n k : ℕ}

def Data (H : AddSubgroup F) (h : k ≤ n) (d : Fin k → ℕ) : Prop :=
  (∀ i, 0 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
  ∃ (B : Basis (Fin n) ℤ F) (C : Basis (Fin k) ℤ H),
    ∀ i, (C i).val = (d i : ℤ) • B (Fin.castLE h i)

def Result (n : ℕ) (H : AddSubgroup F) : Prop :=
  ∃ (k : ℕ) (h : k ≤ n) (d : Fin k → ℕ), Data H h d ∧ finrank ℤ H = k ∧
    Nonempty ((F ⧸ H) ≃+ ((i : Fin k) → ZMod (d i)) × (Fin (n-k) → ℤ))

private def tail (h : k ≤ n) (i : Fin (n-k)) : Fin n := ⟨k+i.val,by omega⟩

private lemma split (h : k ≤ n) (j : Fin n) :
    (∃ i : Fin k, j = Fin.castLE h i) ∨ ∃ i : Fin (n-k), j = tail h i := by
  by_cases e : j.val < k
  · exact Or.inl ⟨⟨j.val,e⟩,rfl⟩
  · exact Or.inr ⟨⟨j.val-k,by omega⟩,Fin.ext (by simp [tail]; omega)⟩

variable {H : AddSubgroup F} {h : k ≤ n} {d : Fin k → ℕ}

theorem quotient (w : Data H h d) :
    Nonempty ((F ⧸ H) ≃+ ((i : Fin k) → ZMod (d i)) × (Fin (n-k) → ℤ)) := by
  obtain ⟨_,_,B,C,diag⟩ := w
  let φ : F →+ ((i : Fin k) → ZMod (d i)) × (Fin (n-k) → ℤ) :=
    { toFun := fun x => (fun i => (B.coord (Fin.castLE h i) x : ZMod (d i)),
          fun i => B.coord (tail h i) x)
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp }
  have surj : Function.Surjective φ := by
    rintro ⟨x,y⟩
    choose z hz using fun i => ZMod.intCast_surjective (x i)
    let v : Fin n → ℤ := fun i =>
      if e : i.val < k then z ⟨i.val,e⟩ else y ⟨i.val-k,by omega⟩
    refine ⟨B.equivFun.symm v,Prod.ext ?_ ?_⟩
    · funext i
      change ((B.coord _ (B.equivFun.symm v) : ℤ) : ZMod (d i)) = x i
      rw [Basis.coord_equivFun_symm]
      simp [v,hz]
    · funext i
      change B.coord _ (B.equivFun.symm v) = y i
      rw [Basis.coord_equivFun_symm]
      simp [v,tail]
  let L : H →ₗ[ℤ] F := H.toIntSubmodule.subtype
  have first (i : Fin k) (x : H) :
      B.coord (Fin.castLE h i) x.val = (d i : ℤ) * C.coord i x := by
    have e : (B.coord (Fin.castLE h i)).comp L = (d i : ℤ) • C.coord i := by
      apply C.ext
      intro j
      change B.coord _ (C j).val = _
      rw [diag,map_smul]
      by_cases hj : j = i
      · subst j; simp [Basis.coord_apply]
      · simp [Basis.coord_apply,Ne.symm hj]
    exact DFunLike.congr_fun e x
  have last (i : Fin (n-k)) (x : H) : B.coord (tail h i) x.val = 0 := by
    have e : (B.coord (tail h i)).comp L = 0 := by
      apply C.ext
      intro j
      change B.coord _ (C j).val = _
      rw [diag,map_smul]
      have ne : Fin.castLE h j ≠ tail h i := by
        intro he
        have := congrArg Fin.val he
        simp [tail] at this
        omega
      simp [Basis.coord_apply,Ne.symm ne]
    exact DFunLike.congr_fun e x
  have ker : φ.ker = H := by
    ext x
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro hx
      have div (i : Fin k) : (d i : ℤ) ∣ B.coord (Fin.castLE h i) x :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (congrArg Prod.fst hx) i)
      choose q hq using div
      let y := C.equivFun.symm q
      suffices x = y.val by rw [this]; exact y.property
      apply B.ext_elem
      intro j
      change B.coord j x = B.coord j y.val
      rcases split h j with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · rw [first,hq]; unfold y; rw [Basis.coord_equivFun_symm]
      · rw [last]; exact congrFun (congrArg Prod.snd hx) i
    · intro hx
      refine Prod.ext (funext fun i => ?_) (funext fun i => last i ⟨x,hx⟩)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        ⟨_,first i ⟨x,hx⟩⟩
  rw [← ker]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective φ surj⟩

theorem finish (w : Data H h d) : Result n H := by
  obtain ⟨_,C,_⟩ := w.2.2
  exact ⟨k,h,d,w,(finrank_eq_card_basis C).trans (Fintype.card_fin k),quotient w⟩

end Arche.Lessons.Astra.AbelianSmithNormalForm2.Aligned
