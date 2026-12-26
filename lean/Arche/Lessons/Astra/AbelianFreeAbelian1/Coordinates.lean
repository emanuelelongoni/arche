import Mathlib

namespace Arche.Lessons.Astra.AbelianFreeAbelian1.Coordinates

open Module
variable {ι κ F A F' : Type*} [AddCommGroup F] [AddCommGroup A] [AddCommGroup F']

lemma agree (b : Basis ι ℤ F) (f g : F →+ A) (h : ∀ i, f (b i) = g (b i)) : f = g := by
  have e : f.toIntLinearMap = g.toIntLinearMap := b.ext h
  exact congrArg LinearMap.toAddMonoidHom e

theorem extension (b : Basis ι ℤ F) (φ : ι → A) :
    ∃! f : F →+ A, ∀ i, f (b i) = φ i := by
  let f := (b.constr ℤ φ).toAddMonoidHom
  have hb (i) : f (b i) = φ i := b.constr_basis ℤ φ i
  exact ⟨f,hb,fun g hg => agree b _ _ fun i => (hg i).trans (hb i).symm⟩

theorem certificate (b : Basis ι ℤ F) (φ : ι → A) :
    (∃! f : F →+ A, ∀ i, f (b i) = φ i) ∧
    (∀ f : F →+ A, (∀ i, f (b i) = φ i) → ∀ c : ι →₀ ℤ,
      f (c.sum fun i k => k • b i) = c.sum fun i k => k • φ i) ∧
    (∀ n : ℕ, ∀ v : Basis (Fin n) ℤ F, ∃ e : (Fin n → ℤ) ≃+ F,
      ∀ k, e k = ∑ i, k i • v i) ∧
    (∀ (b' : Basis κ ℤ F') (β : ι ≃ κ), ∃ e : F ≃+ F', ∀ i, e (b i) = b' (β i)) := by
  refine ⟨extension b φ,?_,?_,?_⟩
  · intro f hf c
    simp only [Finsupp.sum,map_sum,map_zsmul,hf]
  · intro n v
    exact ⟨v.equivFun.symm.toAddEquiv,v.equivFun_symm_apply⟩
  · intro b' β
    obtain ⟨f,hf,_⟩ := extension b (fun i => b' (β i))
    obtain ⟨g,hg,_⟩ := extension b' (fun j => b (β.symm j))
    have left : g.comp f = AddMonoidHom.id F := agree b _ _ (by simp [hf,hg])
    have right : f.comp g = AddMonoidHom.id F' := agree b' _ _ (by simp [hf,hg])
    exact ⟨{ f with invFun := g
                    left_inv := fun x => DFunLike.congr_fun left x
                    right_inv := fun x => DFunLike.congr_fun right x },hf⟩

theorem noncommuting (b : Basis ι ℤ F) (i j : ι) (h : i ≠ j)
    (B : Type*) [AddGroup B] (a c : B) (hne : a+c ≠ c+a) :
    ∃ φ : ι → B, ¬ ∃ f : F →+ B, ∀ k, f (b k) = φ k := by
  classical
  refine ⟨fun k => if k = i then a else c,?_⟩
  rintro ⟨f,hf⟩
  have e := congrArg f (add_comm (b i) (b j))
  simp [hf,h.symm,hne] at e

theorem dependent :
    AddSubgroup.closure ({2,3} : Set ℤ) = ⊤ ∧
    ¬ ∃ f : ℤ →+ ℤ, f 2 = 1 ∧ f 3 = 0 := by
  constructor
  · let H := AddSubgroup.closure ({2,3} : Set ℤ)
    have h : (1 : ℤ) ∈ H := by
      rw [show (1 : ℤ) = 3 - 2 by decide]
      exact H.sub_mem (AddSubgroup.subset_closure (by simp)) (AddSubgroup.subset_closure (by simp))
    exact top_unique fun x _ => by simpa using H.zsmul_mem h x
  · rintro ⟨f,h₂,h₃⟩
    have e := map_add f 1 1
    norm_num at e
    omega

end Arche.Lessons.Astra.AbelianFreeAbelian1.Coordinates
