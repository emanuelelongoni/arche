import Arche.Lessons.Astra.NtPlacesNumbers3.Shared

namespace Arche.Lessons.Astra.NtPlacesNumbers3.Order
noncomputable section
open Arche.Lessons.Astra.NtPlacesNumbers3 Shared

instance : Zero E := ⟨⟨0,0,0⟩⟩
instance : One E := ⟨⟨1,0,0⟩⟩
instance : Add E := ⟨Shared.add⟩
instance : Mul E := ⟨Shared.mul⟩
instance : Neg E := ⟨sc (-1)⟩
instance : NatCast E := ⟨fun n => ⟨n,0,0⟩⟩

lemma zero : (0:E) = ⟨0,0,0⟩ := rfl
lemma one : (1:E) = ⟨1,0,0⟩ := rfl
lemma plus (x y : E) : x+y = Shared.add x y := rfl
lemma times (x y : E) : x*y = Shared.mul x y := rfl
lemma opp (x : E) : -x = sc (-1) x := rfl
lemma nat (n : ℕ) : (n:E) = ⟨n,0,0⟩ := rfl

instance : CommRing E where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by intros; ext <;> simp only [plus,Shared.add] <;> ring
  add_comm := by intros; ext <;> simp only [plus,Shared.add] <;> ring
  zero_add := by intros; ext <;> simp [zero,plus,Shared.add]
  add_zero := by intros; ext <;> simp [zero,plus,Shared.add]
  neg_add_cancel := by intros; ext <;> simp [zero,opp,plus,Shared.add,sc]
  mul_assoc := fun x y z => (asso x y z).symm
  mul_comm := by intros; ext <;> simp only [times,Shared.mul] <;> ring
  mul_one := by intros; ext <;> simp [one,times,Shared.mul]
  one_mul := by intros; ext <;> simp [one,times,Shared.mul]
  zero_mul := by intros; ext <;> simp [zero,times,Shared.mul]
  mul_zero := by intros; ext <;> simp [zero,times,Shared.mul]
  left_distrib := distrib
  right_distrib := by intros; ext <;> simp only [plus,times,Shared.add,Shared.mul] <;> ring
  natCast_zero := rfl
  natCast_succ := by intros; ext <;> simp [one,nat,plus,Shared.add]
  intCast := fun n => ⟨n,0,0⟩
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := by intros; ext <;> simp [opp,nat,sc,Int.negSucc_eq]

lemma nm (x y : E) : N (x*y) = N x * N y := N_mul _ _
lemma negN (x : E) : N (-x) = -N x := by
  change N (sc (-1) x) = _
  rw [N_sc]
  ring

lemma scalar (k : ℤ) (x : E) : k * x = sc k x := by
  change Shared.mul ⟨k,0,0⟩ x = _
  ext <;> simp [Shared.mul,sc]
lemma cofactor (x : E) : x * adj x = (N x:E) := by
  change Shared.mul x (adj x) = ⟨N x,0,0⟩
  ext <;> simp only [Shared.mul,adj,N] <;> ring

def θ : E := ⟨0,1,0⟩

example : θ^3 = 6 := by
  rw [pow_succ,sq]
  change Shared.mul (Shared.mul θ θ) θ = ⟨6,0,0⟩
  ext <;> decide

end
end Arche.Lessons.Astra.NtPlacesNumbers3.Order
