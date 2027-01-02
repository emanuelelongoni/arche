import Arche.Lessons.Next.N1Factoring.XItself
import Mathlib.Data.Nat.Factorization.PrimePow

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets1.Powers

open Polynomial Arche.Lessons.Next.N1Factoring.XItself

private lemma obstruction {k m : ℕ} (hk : 1 < k) (hm : 1 < m) (cop : k.Coprime m) :
    ¬ Irreducible (X : (ZMod (k * m))[X]) := by
  let : Fact (1 < k) := ⟨hk⟩
  let : Fact (1 < m) := ⟨hm⟩
  let φ := ZMod.chineseRemainder cop
  obtain ⟨e, he⟩ := φ.surjective (1, 0)
  have idem : e * e = e := by
    apply φ.injective
    rw [map_mul, he]
    ext <;> simp
  intro h
  rcases idempotents_of h e idem with rfl | rfl <;> simp at he
  · exact zero_ne_one (α := ZMod k) (congrArg Prod.fst he)
  · exact one_ne_zero (α := ZMod m) (congrArg Prod.snd he)

theorem m5 (n : ℕ) (hn : 2 ≤ n) : Irreducible (X : (ZMod n)[X]) ↔ IsPrimePow n := by
  constructor
  · intro h
    have hn0 : n ≠ 0 := by omega
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    refine (exists_ordCompl_eq_one_iff_isPrimePow (by omega)).mpr ⟨p, hp, ?_⟩
    by_contra hm
    have hm' : 1 < ordCompl[p] n := by
      have := Nat.ordCompl_pos p hn0
      omega
    have hk : 1 < ordProj[p] n := hp.one_lt.trans_le
      (Nat.le_of_dvd (Nat.ordProj_pos n p) (Nat.dvd_ordProj_of_dvd hn0 hp (Nat.minFac_dvd n)))
    apply obstruction hk hm' ((Nat.coprime_ordCompl hp hn0).pow_left _)
    rwa [Nat.ordProj_mul_ordCompl_eq_self]
  · intro h
    let : NeZero n := ⟨by omega⟩
    let : Fact (1 < n) := ⟨hn⟩
    apply irreducible_of
    intro e he
    by_cases hz : e.val = 0
    · left
      simpa [hz] using (ZMod.natCast_zmod_val e).symm
    have hpos : 1 ≤ e.val := by omega
    have cop : e.val.Coprime (e.val - 1) := (Nat.coprime_self_sub_right hpos).mpr (by simp)
    have eq : ((e.val - 1 : ℕ) : ZMod n) = e - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val]
    have hd : n ∣ e.val * (e.val - 1) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, eq,
        mul_sub, he, mul_one, sub_self]
    rcases (cop.isPrimePow_dvd_mul h).mp hd with d | d
    · left
      rwa [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at d
    · right
      rwa [← ZMod.natCast_eq_zero_iff, eq, sub_eq_zero] at d

end Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets1.Powers
