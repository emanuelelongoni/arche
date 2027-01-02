import Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Split

namespace Arche.Lessons.Astra.AbelianPGroups1.Combine
open CommGroup
universe u
variable {A : Type u} [CommGroup A]
open Arche.Lessons.Astra.AbelianPrimaryDecomposition1


private noncomputable def ambient {H : Subgroup A} (x : H) :
    Subgroup.zpowers x ≃ Subgroup.zpowers (x : A) := by
  let f : Subgroup.zpowers x → Subgroup.zpowers (x : A) := fun y =>
    ⟨(y.val : A), by
      obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp y.property
      exact Subgroup.mem_zpowers_iff.mpr ⟨z, by rw [← hz]; simp⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro y z he
    exact Subtype.ext (Subtype.ext (congrArg (fun a : Subgroup.zpowers (x : A) => a.val) he))
  · intro y
    obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp y.property
    refine ⟨⟨x ^ z, Subgroup.mem_zpowers_iff.mpr ⟨z,rfl⟩⟩, Subtype.ext ?_⟩
    simpa [f] using hz

private theorem multiplication {s : Finset ℕ}
    (h : ∀ a : A, ∃ f : ℕ → A, (∀ i ∈ s, f i ∈ primaryComponent A i) ∧
      (∏ i ∈ s, f i) = a ∧ ∀ g : ℕ → A, (∀ i ∈ s, g i ∈ primaryComponent A i) →
        (∏ i ∈ s, g i) = a → ∀ i ∈ s, g i = f i) :
    Function.Bijective (fun x : (∀ i : s, primaryComponent A i.val) => ∏ i, (x i : A)) := by
  classical
  let ext (x : ∀ i : s, primaryComponent A i.val) (p : ℕ) : A :=
    if hp : p ∈ s then x ⟨p,hp⟩ else 1
  have hm (x : ∀ i : s, primaryComponent A i.val) (p) (hp : p ∈ s) :
      ext x p ∈ primaryComponent A p := by
    simp [ext,hp]
  have he (x : ∀ i : s, primaryComponent A i.val) :
      (∏ i ∈ s, ext x i) = ∏ i, (x i : A) := by
    rw [← Finset.prod_attach]
    exact Finset.prod_congr rfl fun i _ => dite_eq_left i.property
  constructor
  · intro x y hxy
    obtain ⟨f,_,_,hu⟩ := h (∏ i, (y i : A))
    funext i
    apply Subtype.ext
    simpa [ext,i.property] using
      (hu _ (hm x) ((he x).trans hxy) i i.property).trans
        (hu _ (hm y) (he y) i i.property).symm
  · intro a
    obtain ⟨f,hf,hp,_⟩ := h a
    exact ⟨fun i => ⟨f i,hf i i.property⟩, (Finset.prod_attach s f).trans hp⟩

theorem combine
    (part : ∀ (B : Type u) [CommGroup B] [Finite B] (p : ℕ), p.Prime → IsPGroup p B →
      ∃ (m : ℕ) (v : Fin m → B), (∀ i, IsPrimePow (orderOf (v i))) ∧
        Function.Bijective (fun x : (∀ i, Subgroup.zpowers (v i)) => ∏ i, (x i : B)))
    (A : Type u) [CommGroup A] [Finite A] :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → A), (∀ i, IsPrimePow (orderOf (v i))) ∧
      Function.Bijective (fun x : (∀ i, Subgroup.zpowers (v i)) => ∏ i, (x i : A)) := by
  classical
  let s := (Nat.card A).primeFactors
  let H (i : s) := primaryComponent A i.val
  obtain ⟨hp,hc⟩ := Split.certificate A s (Nat.card A).factorization
    (fun _ hi => Nat.prime_of_mem_primeFactors hi)
    (Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne')
  choose m v hord hmul using fun i : s =>
    part (H i) i.val (Nat.prime_of_mem_primeFactors i.property) (IsPGroup.of_card (hc i i.property))
  let I := Σ i : s, Fin (m i)
  let w (k : I) : A := v k.1 k.2
  refine ⟨I, inferInstance, w, fun k => ?_, ?_⟩
  · rw [show w k = (v k.1 k.2 : A) from rfl, Subgroup.orderOf_coe]
    exact hord k.1 k.2
  let e := Equiv.piCurry (fun i j => ↥(Subgroup.zpowers (v i j)))
  let d := Equiv.piCongrRight (fun k : I => ambient (v k.1 k.2))
  let f (i : s) (x : ∀ j, Subgroup.zpowers (v i j)) := ∏ j, (x j : H i)
  have hf : Function.Bijective (Pi.map f) := Function.Bijective.piMap hmul
  have full := (multiplication hp).comp (hf.comp e.bijective)
  suffices eq : (fun x : (∀ k, Subgroup.zpowers (w k)) => ∏ k, (x k : A)) ∘ d =
      (fun x : (∀ i, H i) => ∏ i, (x i : A)) ∘ (Pi.map f ∘ e) by
    have hf' := eq.symm ▸ full
    exact (Function.Bijective.of_comp_iff _ d.bijective).mp hf'
  funext x
  simp only [Function.comp_apply]
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  exact (map_prod (H i).subtype (fun j => (x ⟨i,j⟩ : H i)) Finset.univ).symm

end Arche.Lessons.Astra.AbelianPGroups1.Combine
