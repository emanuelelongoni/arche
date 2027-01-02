import Mathlib

namespace Arche.Lessons.Astra.AbelianPGroups1.External

lemma external {A : Type*} [CommGroup A] [Finite A] {m p : ℕ} {u : Fin m → A}
    (h : Function.Bijective (fun x : (∀ i, Subgroup.zpowers (u i)) => ∏ i, (x i : A)))
    (e : Fin m → ℕ) (he : ∀ i, orderOf (u i) = p ^ e i) :
    Nonempty (A ≃* (∀ i, Multiplicative (ZMod (p ^ e i)))) ∧ p ^ (∑ i, e i) = Nat.card A := by
  let f : (∀ i, Subgroup.zpowers (u i)) →* A :=
    { toFun := fun x => ∏ i, (x i : A)
      map_one' := by simp
      map_mul' := by intros; simp [Finset.prod_mul_distrib] }
  let g := MulEquiv.ofBijective f h
  have c (i) : Nat.card (Subgroup.zpowers (u i)) = p ^ e i :=
    (Nat.card_zpowers _).trans (he i)
  let l (i) : Subgroup.zpowers (u i) ≃* Multiplicative (ZMod (p ^ e i)) :=
    mulEquivOfCyclicCardEq ((c i).trans (Nat.card_zmod _).symm)
  refine ⟨⟨g.symm.trans (MulEquiv.piCongrRight l)⟩,?_⟩
  rw [← Nat.card_congr g.toEquiv,Nat.card_pi,Finset.prod_congr rfl (fun i _ => c i),
    Finset.prod_pow_eq_pow_sum]

end Arche.Lessons.Astra.AbelianPGroups1.External
