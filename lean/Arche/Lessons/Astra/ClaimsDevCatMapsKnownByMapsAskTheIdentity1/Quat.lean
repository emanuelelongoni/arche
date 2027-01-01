import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Quat
open QuaternionGroup

abbrev Q := QuaternionGroup 2
abbrev Z := ZMod (2 * 2)
variable {G : Type} [Group G]

def eval (u v : G) : Q → G
  | a i => u ^ i.val
  | xa i => v * u ^ i.val

lemma add (u : G) (hu : u^4 = 1) (i j : Z) :
    u^(i+j).val = u^i.val * u^j.val := by
  have h (n : ℕ) : u^(n%4) = u^n := by
    calc
      _ = u^(n%4) * (u^4)^(n/4) := by simp [hu]
      _ = u^n := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  rw [ZMod.val_add,← pow_add]
  exact h _

def extend (u v : G) (hu : u^4 = 1) (hv : v^2 = u^2) (ht : v*u = u⁻¹*v) : Q →* G where
  toFun := eval u v
  map_one' := by rw [one_def]; simp [eval]
  map_mul' := by
    have neg (i : Z) : u^(-i).val = (u^i.val)⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv,← add u hu]
      simp
    have cross (i : Z) : u^i.val * v = v * (u^i.val)⁻¹ := by
      have t : SemiconjBy v u u⁻¹ := ht
      simpa [inv_pow,neg] using (t.pow_right (-i).val).symm
    rintro (i | i) (j | j) <;> simp only [a_mul_a,a_mul_xa,xa_mul_a,xa_mul_xa,eval]
    · exact add u hu i j
    · rw [sub_eq_add_neg,add_comm,add u hu,neg,← mul_assoc,← cross,mul_assoc]
    · rw [add u hu,mul_assoc]
    · rw [show ((2:ℕ):Z) + j - i = ((2:ℕ):Z) + (-i+j) by abel,add u hu,add u hu,neg]
      change u^2 * _ = _
      rw [← hv,sq, mul_assoc v _ (v * _),← mul_assoc (u^i.val) v,cross, mul_assoc v v, mul_assoc]

lemma count (G : Type) [Group G] :
    Nat.card (Q →* G) = Nat.card {p : G × G //
      p.1^4 = 1 ∧ p.2^2 = p.1^2 ∧ p.2*p.1 = p.1⁻¹*p.2} := by
  apply Nat.card_congr
  refine {
    toFun := fun f => ⟨(f (a 1),f (xa 0)),?_,?_,?_⟩
    invFun := fun p => extend _ _ p.property.1 p.property.2.1 p.property.2.2
    left_inv := ?_
    right_inv := ?_ }
  · change f (a 1)^4 = 1
    rw [← map_pow,show (a 1 : Q)^4 = 1 by decide,map_one]
  · change f (xa 0)^2 = f (a 1)^2
    rw [← map_pow,← map_pow,show (xa 0 : Q)^2 = (a 1 : Q)^2 by decide]
  · change f (xa 0)*f (a 1) = (f (a 1))⁻¹*f (xa 0)
    rw [← map_inv,← map_mul,← map_mul,show (xa 0 : Q) * a 1 = (a 1)⁻¹ * xa 0 by decide]
  · intro f
    apply MonoidHom.ext
    rintro (i | i)
    · change f (a 1)^i.val = f (a i)
      rw [← map_pow,a_one_pow,ZMod.natCast_zmod_val]
    · change f (xa 0) * f (a 1)^i.val = f (xa i)
      rw [← map_pow,a_one_pow,ZMod.natCast_zmod_val,← map_mul,xa_mul_a,zero_add]
  · intro p
    apply Subtype.ext
    change (p.val.1 ^ (1:Z).val,p.val.2 * p.val.1 ^ (0:Z).val) = p.val
    simp [show (1:Z).val = 1 by decide]

end Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Quat
