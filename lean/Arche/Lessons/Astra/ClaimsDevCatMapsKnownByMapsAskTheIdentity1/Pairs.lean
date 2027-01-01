import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Pairs

private abbrev C := Multiplicative (ZMod 4)
private def x : C × C := (Multiplicative.ofAdd 1, 1)
private def y : C × C := (1, Multiplicative.ofAdd 1)

private lemma decomp : ∀ z : C × C, x ^ z.1.toAdd.val * y ^ z.2.toAdd.val = z := by
  decide +kernel

private lemma power {G : Type} [Group G] (a : G) (ha : a^4 = 1) (i j : C) :
    a ^ (i*j).toAdd.val = a ^ i.toAdd.val * a ^ j.toAdd.val := by
  change a ^ (i.toAdd + j.toAdd).val = _
  rw [ZMod.val_add, ← pow_add]
  generalize i.toAdd.val + j.toAdd.val = n
  calc
    _ = a ^ (n % 4) * (a^4)^(n/4) := by rw [ha,one_pow,mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

theorem count (G : Type) [Group G] (g : ∀ x : G, x^4 = 1) :
    Nat.card ((Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) →* G) =
    Nat.card {p : G × G // p.1*p.2 = p.2*p.1} := by
  let build (p : {p : G × G // p.1*p.2 = p.2*p.1}) : C × C →* G :=
    { toFun := fun z => p.val.1 ^ z.1.toAdd.val * p.val.2 ^ z.2.toAdd.val
      map_one' := by simp
      map_mul' := by
        intro z w
        change p.val.1 ^ (z.1*w.1).toAdd.val * p.val.2 ^ (z.2*w.2).toAdd.val = _
        have hc : Commute p.val.1 p.val.2 := p.property
        rw [power _ (g _),power _ (g _)]
        simp only [mul_assoc]
        rw [(hc.pow_pow _ _).left_comm] }
  refine Nat.card_congr
    { toFun := fun f => ⟨(f x,f y),by rw [← map_mul, mul_comm x y, map_mul]⟩
      invFun := build
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    ext z
    change f x ^ z.1.toAdd.val * f y ^ z.2.toAdd.val = f z
    rw [← map_pow, ← map_pow, ← map_mul,decomp]
  · intro p
    apply Subtype.ext
    change (p.val.1 ^ 1 * p.val.2 ^ 0, p.val.1 ^ 0 * p.val.2 ^ 1) = p.val
    simp

end Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Pairs
