import Arche.Lessons.Next.N9Scalars.Watts
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue2.Clocks
open Arche.Lessons.Next.N9Scalars.Watts

universe w
variable (F : Construction.{0,w} ℤ) (hc : F.KeepsCokernels) (e : F.obj ℤ ≃+ ZMod 12)

lemma sends (n : ℕ) (x : F.obj ℤ) :
    F.map (n • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) x = n • x := by
  have h : F.map (0 : ℤ →ₗ[ℤ] ℤ) = 0 := by
    have H := F.map_add (0 : ℤ →ₗ[ℤ] ℤ) 0
    rw [zero_add] at H
    exact (add_eq_left.mp H.symm)
  induction n with
  | zero => simp [h]
  | succ n ih => rw [succ_nsmul, F.map_add, AddMonoidHom.add_apply, F.map_id,
      AddMonoidHom.id_apply, ih, succ_nsmul]

include hc e in
lemma clock (n : ℕ) : Nat.card (F.obj (ZMod n)) = Nat.gcd 12 n := by
  let f := n • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
  let g := (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap
  have hex : Function.Exact f g := by
    intro x
    change (x : ZMod n) = 0 ↔ ∃ y : ℤ, n • y = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [nsmul_eq_mul, dvd_def, eq_comm]
  obtain ⟨he, hs⟩ := hc ℤ ℤ (ZMod n) f g hex ZMod.intCast_surjective
  let p := (F.map g).comp e.symm.toAddMonoidHom
  have hp : Function.Surjective p := hs.comp e.symm.surjective
  have hk : p.ker = AddSubgroup.zmultiples (n : ZMod 12) := by
    ext z
    change F.map g (e.symm z) = 0 ↔ _
    rw [he, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨k,hk⟩ := ZMod.intCast_surjective (e x)
      refine ⟨k, ?_⟩
      have hsx := congrArg e hx
      rw [show F.map f x = n • x from sends F n x, map_nsmul, e.apply_symm_apply] at hsx
      rw [zsmul_eq_mul, hk, mul_comm, ← nsmul_eq_mul, hsx]
    · rintro ⟨k,rfl⟩
      refine ⟨e.symm (k : ZMod 12), ?_⟩
      rw [show F.map f _ = _ from sends F n (e.symm (k : ZMod 12)), ← map_nsmul,
        nsmul_eq_mul, mul_comm, zsmul_eq_mul]
  have H := AddSubgroup.card_ker_mul_card_of_surjective hp
  rw [hk, Nat.card_zmultiples, ZMod.addOrderOf_coe n (by decide), (show Nat.card (ZMod 12) = Fintype.card (ZMod 12) from Nat.card_eq_fintype_card),
    ZMod.card] at H
  apply Nat.eq_of_mul_eq_mul_left (n := 12 / Nat.gcd 12 n)
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at H
    contradiction
  · exact H.trans (Nat.div_mul_cancel (Nat.gcd_dvd_left 12 n)).symm

include hc in
lemma pair (M N : Type) [AddCommGroup M] [AddCommGroup N] :
    Nat.card (F.obj (M × N)) = Nat.card (F.obj M) * Nat.card (F.obj N) := by
  let i := LinearMap.inl ℤ M N
  let q := LinearMap.snd ℤ M N
  let r := LinearMap.fst ℤ M N
  have hi : Function.LeftInverse (F.map r) (F.map i) := by
    intro x
    rw [← AddMonoidHom.comp_apply, ← F.map_comp,
      show r.comp i = LinearMap.id by rfl, F.map_id, AddMonoidHom.id_apply]
  have h : Function.Exact i q := by
    rintro ⟨x,y⟩
    change y = 0 ↔ ∃ z : M, (z, (0:N)) = (x,y)
    simp [eq_comm]
  obtain ⟨he, hs⟩ := hc M (M × N) N i q h (fun y => ⟨(0,y),rfl⟩)
  have hk : (F.map q).ker = (F.map i).range := by
    ext x
    exact he x
  rw [← AddSubgroup.card_ker_mul_card_of_surjective hs, hk,
    Nat.card_congr (Equiv.ofInjective (F.map i) hi.injective)]
  rfl

include hc e in
theorem certificate :
    Nat.card (F.obj (ZMod 10)) = 2 ∧
    Nat.card (F.obj (ZMod 8)) = 4 ∧
    Nat.card (F.obj (ZMod 25)) = 1 ∧
    Nat.card (F.obj (ℤ × ZMod 2)) = 24 := by
  rw [pair F hc, Nat.card_congr e.toEquiv, (show Nat.card (ZMod 12) = Fintype.card (ZMod 12) from Nat.card_eq_fintype_card), ZMod.card,
    clock F hc e, clock F hc e, clock F hc e, clock F hc e]
  decide

end Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue2.Clocks
