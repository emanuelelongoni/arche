import Mathlib

namespace Arche.Lessons.Astra.ProductsGrpProducts1.Projection

open Multiplicative

theorem projection {G : Type*} [Group G] (a b : G) (n m : ℕ) (t : ℤ)
    (_hn : 0 < n) (hm : 0 < m)
    (form : ∀ x : G, ∃ i j : ℤ, x = a ^ i * b ^ j)
    (uniq : ∀ i j k l : ℤ, a ^ i * b ^ j = a ^ k * b ^ l →
      (i : ZMod n) = k ∧ (j : ZMod m) = l)
    (mul : ∀ (i : ℤ) (j : ℕ) (k l : ℤ), a ^ i * b ^ j * (a ^ k * b ^ l) =
      a ^ (i + t^j*k) * b ^ ((j:ℤ)+l)) (hb : orderOf b = m) :
    let u := Int.gcd n (t-1)
    ∃ F : G →* Multiplicative (ZMod u) × Multiplicative (ZMod m),
      Function.Surjective F ∧ ∀ i j : ℤ, F (a ^ i * b ^ j) =
        (ofAdd (i : ZMod u), ofAdd (j : ZMod m)) := by
  intro u
  have du : u ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left n (t-1))
  have ht : (t : ZMod u) = 1 := by
    have h := (CharP.intCast_eq_zero_iff (ZMod u) u (t-1)).mpr (Int.gcd_dvd_right n (t-1))
    simpa [sub_eq_zero] using h
  choose I J rep using form
  let f := fun x : G => (ofAdd (I x : ZMod u), ofAdd (J x : ZMod m))
  have coord (i j : ℤ) : f (a ^ i * b ^ j) = (ofAdd (i : ZMod u), ofAdd (j : ZMod m)) := by
    obtain ⟨hi, hj⟩ := uniq _ _ i j (rep (a ^ i * b ^ j)).symm
    refine Prod.ext (congrArg ofAdd ?_) (congrArg ofAdd hj)
    simpa only [map_intCast] using congrArg (ZMod.castHom du (ZMod u)) hi
  have prod (x y : G) : f (x * y) = f x * f y := by
    let j := (J x % (orderOf b : ℤ)).toNat
    have pos : (orderOf b : ℤ) ≠ 0 := by rw [hb]; omega
    have bj : b ^ (j : ℤ) = b ^ J x := by
      rw [show (j : ℤ) = J x % (orderOf b : ℤ) from
        Int.toNat_of_nonneg (Int.emod_nonneg _ pos), zpow_mod_orderOf]
    rw [rep x, rep y, ← bj, coord, coord, zpow_natCast, mul, coord]
    simp [ht, ofAdd_add]
  let F : G →* Multiplicative (ZMod u) × Multiplicative (ZMod m) :=
    MonoidHom.mk' f prod
  refine ⟨F, ?_, coord⟩
  rintro ⟨x, y⟩
  obtain ⟨i, hi⟩ := ZMod.intCast_surjective x.toAdd
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective y.toAdd
  exact ⟨a ^ i * b ^ j, (coord i j).trans (by rw [hi, hj]; rfl)⟩

end Arche.Lessons.Astra.ProductsGrpProducts1.Projection
