import Arche.Lessons.Astra.AbelianFreeAbelian1.Coordinates

namespace Arche.Lessons.Astra.AbelianFreeAbelian1.Splitting

open Module Coordinates
variable {ι A F : Type*} [AddCommGroup A] [AddCommGroup F]

theorem lift (b : Basis ι ℤ F) (f : A →+ F) (hf : Function.Surjective f) :
    ∃ s : F →+ A, ∀ y, f (s y) = y := by
  choose a ha using fun i => hf (b i)
  obtain ⟨s,hs,_⟩ := extension b a
  have he : f.comp s = AddMonoidHom.id F := agree b _ _ (by simp [hs,ha])
  exact ⟨s,fun y => DFunLike.congr_fun he y⟩

theorem decompose (f : A →+ F) (s : F →+ A) (hs : ∀ y, f (s y) = y) :
    Function.Injective s ∧ f.ker ⊔ s.range = ⊤ ∧ f.ker ⊓ s.range = ⊥ ∧
    Nonempty (F ≃+ s.range) ∧ ∃ e : f.ker × F ≃+ A, ∀ k y, e (k,y) = k.val + s y := by
  have inj : Function.Injective s := Function.LeftInverse.injective (g := f) hs
  have hk (a : A) : a - s (f a) ∈ f.ker := by rw [AddMonoidHom.mem_ker,map_sub,hs,sub_self]
  refine ⟨inj,top_unique fun x _ => AddSubgroup.mem_sup.mpr
    ⟨_,hk x,_,⟨f x,rfl⟩,sub_add_cancel _ _⟩, le_bot_iff.mp ?_,
    ⟨AddEquiv.ofBijective s.rangeRestrict ⟨fun _ _ h => inj (congrArg Subtype.val h),
      by rintro ⟨_,y,rfl⟩; exact ⟨y,rfl⟩⟩⟩,?_⟩
  · rintro _ ⟨hx,⟨y,rfl⟩⟩
    have hy := (hs y).symm.trans (AddMonoidHom.mem_ker.mp hx)
    rw [hy,map_zero]
    exact AddSubgroup.zero_mem _
  · refine ⟨{
      toFun := fun p => p.1.val + s p.2
      invFun := fun a => (⟨a-s (f a),hk a⟩,f a)
      left_inv := ?_
      right_inv := fun a => sub_add_cancel _ _
      map_add' := ?_ },fun _ _ => rfl⟩
    · rintro ⟨k,y⟩
      simp [map_add,hs,AddMonoidHom.mem_ker.mp k.property]
    · rintro ⟨k,x⟩ ⟨l,y⟩
      simp [map_add,add_add_add_comm]

theorem certificate (A : Type*) [AddCommGroup A] :
    (∀ (ι F : Type*) [AddCommGroup F], Basis ι ℤ F → ∀ f : A →+ F, Function.Surjective f → ∃ s : F →+ A, ∀ y, f (s y) = y) ∧
    (∀ (F : Type*) [AddCommGroup F] (f : A →+ F) (s : F →+ A), (∀ y, f (s y) = y) →
      Function.Injective s ∧ f.ker ⊔ s.range = ⊤ ∧ f.ker ⊓ s.range = ⊥ ∧
      Nonempty (F ≃+ s.range) ∧ ∃ e : f.ker × F ≃+ A, ∀ k y, e (k,y) = k.val + s y) ∧
    (∀ (H : AddSubgroup A) (n : ℕ), Basis (Fin n) ℤ (A ⧸ H) →
      ∃ K : AddSubgroup A, H ⊔ K = ⊤ ∧ H ⊓ K = ⊥ ∧ Nonempty ((A ⧸ H) ≃+ K)) := by
  refine ⟨fun _ _ _ => lift,fun _ _ => decompose,?_⟩
  intro H n v
  obtain ⟨s,hs⟩ := lift v (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)
  obtain ⟨_,h₁,h₂,e,_⟩ := decompose _ s hs
  rw [QuotientAddGroup.ker_mk'] at h₁ h₂
  exact ⟨s.range,h₁,h₂,e⟩

end Arche.Lessons.Astra.AbelianFreeAbelian1.Splitting
