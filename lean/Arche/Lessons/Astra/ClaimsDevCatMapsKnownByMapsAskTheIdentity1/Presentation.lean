import Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Shared

namespace Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Presentation

open Shared

variable {G : Type} [Group G]

private lemma wrap (a : G) (ha : a^4 = 1) (i j : ZMod 4) :
    a ^ (i+j).val = a ^ i.val * a ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  generalize i.val + j.val = k
  calc
    _ = a ^ (k % 4) * (a^4)^(k/4) := by rw [ha,one_pow,mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

private lemma flip (a b : G) (ha : a^4 = 1) (c : b*a*b⁻¹ = a⁻¹) (j : ℕ) (k : ZMod 4) :
    b^j * a^k.val = a^(((-1:ZMod 4)^j)*k).val * b^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    let u := (-1:ZMod 4)^j * k
    have hu : a^(-u).val = (a^u.val)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← wrap a ha]
      simp
    have hc : MulAut.conj b a = a⁻¹ := c
    have mv : b * a^u.val = a^(-u).val * b := by
      have z := map_pow (MulAut.conj b) a u.val
      rw [hc, MulAut.conj_apply, inv_pow, ← hu] at z
      exact mul_inv_eq_iff_eq_mul.mp z
    rw [pow_succ' b, mul_assoc, ih, ← mul_assoc, pow_succ' (-1:ZMod 4), mul_assoc (-1:ZMod 4),
      neg_one_mul, mv, mul_assoc]

lemma unique (G : Type) [Group G] (a b : G) (n : Nat.card G = 16)
    (ha : a^4 = 1) (hb : b^4 = 1) (c : b*a*b⁻¹ = a⁻¹)
    (gen : Subgroup.closure ({a,b} : Set G) = ⊤) : Nonempty (Shared.Q ≃* G) := by
  let f : Q →* G :=
    { toFun := fun x => a^x.i.val * b^x.j.val
      map_one' := by change a^0 * b^0 = 1; simp
      map_mul' := by
        intro x y
        change a^(x.i + sign x.j*y.i).val * b^(x.j + y.j).val = _
        rw [wrap a ha,wrap b hb]
        dsimp only [sign]
        rw [mul_assoc, ← mul_assoc (a^_) (b^_) (b^_), ← flip a b ha c]
        simp only [mul_assoc] }
  have ran : f.range = ⊤ := by
    apply top_unique
    rw [← gen, Subgroup.closure_le]
    rintro z (h|h) <;> subst z
    · exact ⟨r,by change a^1 * b^0 = a; simp⟩
    · exact ⟨s,by change a^0 * b^1 = b; simp⟩
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨MonoidHom.range_eq_top.mp ran, presentation.1.trans n.symm⟩)⟩

end Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Presentation
