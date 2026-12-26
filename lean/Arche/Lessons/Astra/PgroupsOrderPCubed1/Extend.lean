import Arche.Lessons.Astra.PgroupsOrderPCubed1.Shared
import Mathlib
import Arche.Lessons.PGroups.CyclicMaximalSubgroup
import Arche.Lessons.PGroups.HeisenbergRecognition
import Arche.Lessons.PGroups.PSquaredByPRecognition
import Arche.Lessons.PGroups.MaximalSubgroupsHaveIndexP

namespace Arche.Lessons.Astra.PgroupsOrderPCubed1.Extend

open Arche.Lessons.PGroups Subgroup
open scoped commutatorElement
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]

open CyclicIndexNormalForm CyclicIndexModels CyclicMaximalSubgroup

private lemma plane {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V] [Nontrivial V]
    (sz : Nat.card V = p ^ 2) (f : Module.End (ZMod p) V) (iter : ∀ x : V, f^[p] x = x) (v : V) :
    f (f v - v) = f v - v := by
  have fp : f ^ p = 1 := by
    ext x
    rw [pow_apply_eq_iterate]
    exact iter x
  let : CharP (Module.End (ZMod p) V) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (Module.End (ZMod p) V)).injective p
  have nil : (f - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_right _), fp, one_pow, sub_self]
  let := Fintype.ofFinite V
  have dim : Module.finrank (ZMod p) V = 2 := by
    have h := Module.card_eq_pow_finrank (K := ZMod p) (V := V)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, show Nat.card V = p ^ 2 from sz] at h
    exact Nat.pow_right_injective hp.out.two_le h.symm
  have hk := Module.End.ker_pow_le_ker_pow_finrank (f - 1) p
  rw [dim, nil] at hk
  have hz : ((f - 1) ^ (2 : ℕ) : Module.End (ZMod p) V) v = 0 :=
    hk (show v ∈ LinearMap.ker (0 : Module.End (ZMod p) V) by simp)
  rw [pow_two, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hz
  exact hz

private lemma shear {M : Type*} [CommGroup M] [Finite M] (sz : Nat.card M = p ^ 2)
    (exp : ∀ x : M, x ^ p = 1) (A : MulAut M) (ap : A ^ p = 1) (v : M) :
    A (A v * v⁻¹) = A v * v⁻¹ := by
  have eh : ∀ x : Additive M, p • x = 0 := fun x => congrArg Additive.ofMul (exp x.toMul)
  let _ : Module (ZMod p) (Additive M) := AddCommGroup.zmodModule eh
  have : Nontrivial M := by
    by_contra! h
    have : Nat.card M = 1 := Nat.card_eq_one_iff_unique.mpr ⟨h, inferInstance⟩
    exact (one_lt_pow₀ hp.out.one_lt (by decide : (2 : ℕ) ≠ 0)).ne (this.symm.trans sz)
  let f : Module.End (ZMod p) (Additive M) :=
    (MonoidHom.toAdditive A.toMonoidHom).toZModLinearMap p
  have fp (x : Additive M) : f^[p] x = x := by
    have eval (n : ℕ) : f^[n] x = Additive.ofMul ((A ^ n) x.toMul) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Function.iterate_succ_apply', ih]; rfl
    rw [eval, ap]
    rfl
  have hz := plane (V := Additive M) sz f fp (Additive.ofMul v)
  change A (A v / v) = A v / v at hz
  simpa [div_eq_mul_inv] using hz

private lemma cyclicCase (odd : p ≠ 2) (card : Nat.card G = p ^ 3)
    (nab : ¬ ∀ a b : G, a * b = b * a) {N : Subgroup G} (cy : IsCyclic N) (idx : N.index = p) :
    Nonempty (G ≃* PSquaredByPRecognition.Model p) := by
  obtain ⟨x, b, r, s, h⟩ := exists_pair (by decide : 1 ≤ 3) card cy idx
  obtain ⟨j, h1⟩ := odd_normalise odd (le_refl 3) card nab h
  obtain ⟨t, ht⟩ : (p : ℤ) ∣ j * s := by
    have d := Int.modEq_zero_iff_dvd.1 (admissible h1).2
    rw [add_sub_cancel_left, mul_comm, ← step_eq (p : ℤ) (by decide : 2 ≤ 3)] at d
    exact Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)) d
  let y := x ^ (-t) * b ^ j
  have data : IsPair p 3 x y (1 + (p : ℤ) ^ (3 - 2)) 0 := by
    refine congr_data (shift h1 (-t)) rfl ?_
    have := ((geom_odd (hp.out.odd_of_ne_two odd) (le_refl 3)).mul_left (-t)).add_right (j * s)
    refine this.trans ?_
    rw [ht, show -t * (p : ℤ) + p * t = 0 by ring]
  have oy : orderOf y = p := orderOf_eq_prime (by simpa using data.pow)
    (fun e => data.out (by rw [e]; exact (zpowers x).one_mem))
  have act : y * x * y⁻¹ = x ^ (1 + p) := by
    rw [← zpow_natCast, Nat.cast_add, Nat.cast_one]
    simpa using data.act
  obtain ⟨e, _⟩ := (PSquaredByPRecognition.recognition card (show orderOf x = p ^ 2 from data.order)
    oy act).2.2
  exact ⟨e⟩

theorem alternatives (odd : p ≠ 2) (card : Nat.card G = p ^ 3)
    (nab : ¬ ∀ a b : G, a * b = b * a) :
    Nonempty (G ≃* HeisenbergRecognition.Heis p) ∨
    Nonempty (G ≃* PSquaredByPRecognition.Model p) := by
  have : Finite G := Nat.finite_of_card_ne_zero (pos_card card).ne'
  have : Nontrivial G := by
    by_contra! h
    exact nab fun _ _ => Subsingleton.elim _ _
  have mx := MaximalSubgroupsHaveIndexP.normaliser_of_a_maximal_subgroup (IsPGroup.of_card card)
  by_cases cy : ∃ N : Subgroup G, IsCoatom N ∧ IsCyclic N
  · obtain ⟨N, hn, hcy⟩ := cy
    exact Or.inr (cyclicCase odd card nab hcy ((mx.2.1 N).mp hn))
  left
  have sz (N : Subgroup G) (hn : IsCoatom N) : Nat.card N = p ^ 2 := by
    have h := N.card_mul_index
    rw [(mx.2.1 N).mp hn, card, show p ^ 3 = p ^ 2 * p from pow_succ _ _] at h
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos h
  have each (u : G) : ∃ N : Subgroup G, IsCoatom N ∧ u ∈ N := by
    have proper : zpowers u ≠ ⊤ := by
      intro eq
      have : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨u, eq⟩
      exact nab (IsCyclic.isMulCommutative (α := G)).is_comm.comm
    obtain ⟨N, hn, hu⟩ := MaximalSubgroupsHaveIndexP.exists_maximal proper
    exact ⟨N, hn, hu (mem_zpowers u)⟩
  have exp (u : G) : u ^ p = 1 := by
    obtain ⟨N, hn, hu⟩ := each u
    let v : N := ⟨u, hu⟩
    have dvd : orderOf v ∣ p ^ 2 := (sz N hn) ▸ orderOf_dvd_natCard v
    obtain ⟨k, le, hk⟩ := (Nat.dvd_prime_pow hp.out).mp dvd
    have nk : k ≠ 2 := fun e => cy ⟨N, hn, isCyclic_of_orderOf_eq_card v (by rw [hk, e, sz N hn])⟩
    have hv : v ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp (by
      rw [hk]
      simpa using pow_dvd_pow p (by omega : k ≤ 1))
    exact congrArg Subtype.val hv
  push Not at nab
  obtain ⟨y, u, ne⟩ := nab
  obtain ⟨N, hn, hu⟩ := each u
  have : N.Normal := (mx.2.2 N hn).choose
  let comm : CommGroup N := { (inferInstance : Group N) with
    mul_comm := (IsPGroup.isMulCommutative_of_card_eq_prime_sq (sz N hn)).is_comm.comm }
  let A : MulAut N := MulAut.conjNormal y
  have ap : A ^ p = 1 := by unfold A; rw [← map_pow, exp, map_one]
  let v : N := ⟨u, hu⟩
  let w := A v * v⁻¹
  have eq : w.val = ⁅y, u⁆ := rfl
  have nz : w.val ≠ 1 := fun h => ne (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h))
  have aw : A w = w := shear (sz N hn) (fun x => Subtype.ext (exp x.val)) A ap v
  have cx : w.val * y = y * w.val := (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val aw)).symm
  have cu : w.val * u = u * w.val := congrArg Subtype.val (mul_comm w v)
  obtain ⟨e, _⟩ := (HeisenbergRecognition.normal_form card eq nz cx cu (exp y) (exp u)
    (exp w.val)).2.2.2
  exact ⟨e⟩

theorem certificate (odd : p ≠ 2) (card : Nat.card G = p ^ 3)
    (nab : ¬ ∀ a b : G, a * b = b * a) : Shared.OddResult p G :=
  Shared.separate odd (alternatives odd card nab)


end
end Arche.Lessons.Astra.PgroupsOrderPCubed1.Extend
