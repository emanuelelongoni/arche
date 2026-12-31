import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle1.Count

theorem gcdCount (m n : ℕ) [NeZero m] :
    Nat.card {x : ZMod m // n • x = 0} = Nat.gcd m n := by
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (G := ZMod m) n
  rw [Nat.card_zmod] at h
  exact h

def evalOne (n m : ℕ) : (ZMod n →+ ZMod m) ≃ {x : ZMod m // n • x = 0} where
  toFun f := ⟨f 1, by rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]⟩
  invFun x := ZMod.lift n ⟨zmultiplesHom (ZMod m) x.val, by simpa using x.property⟩
  left_inv f := by
    ext x
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
    simpa [zsmul_eq_mul] using (map_zsmul f k (1 : ZMod n)).symm
  right_inv x := by
    apply Subtype.ext
    change ZMod.lift n _ 1 = x.val
    rw [← Int.cast_one,ZMod.lift_coe]
    simp

def split (A B D : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] :
    (A × B →+ D) ≃ (A →+ D) × (B →+ D) where
  toFun f := (f.comp (AddMonoidHom.inl A B), f.comp (AddMonoidHom.inr A B))
  invFun p := p.1.coprod p.2
  left_inv f := by
    ext ⟨x,y⟩
    simp
  right_inv p := by
    ext <;> simp

theorem certificate : Nat.card (ZMod 2 × ZMod 3 →+ ZMod 12) = 6 := by
  rw [Nat.card_congr (split _ _ _), Nat.card_prod,Nat.card_congr (evalOne 2 12),
    Nat.card_congr (evalOne 3 12),gcdCount,gcdCount]
  decide

end Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle1.Count
