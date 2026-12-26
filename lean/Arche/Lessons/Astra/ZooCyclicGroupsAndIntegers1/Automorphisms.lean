import Mathlib
import Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.Rows

namespace Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.Automorphisms

variable {n : ℕ} [NeZero n]

def μ (n : ℕ) (k : ℤ) : ZMod n →+ ZMod n where
  toFun x := k * x
  map_zero' := mul_zero _
  map_add' := mul_add _

lemma formula (k : ℤ) (x : ZMod n) : ((μ n k x).val : ℤ) = k * x.val % n := by
  rw [← ZMod.val_intCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rfl

lemma by_one (f : ZMod n →+ ZMod n) (x : ZMod n) : f x = f 1 * x := by
  have hx : x.val • (1 : ZMod n) = x := by rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  calc
    f x = f (x.val • (1 : ZMod n)) := congrArg f hx.symm
    _ = f 1 * x := by rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]

lemma unique (f : ZMod n →+ ZMod n) :
    ∃! k : ℕ, k < n ∧ f = μ n k := by
  refine ⟨(f 1).val, ⟨(f 1).val_lt,?_⟩, ?_⟩
  · ext x
    rw [by_one f]
    change _ = ((↑(f 1).val : ℤ) : ZMod n) * x
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  · rintro k ⟨hk,rfl⟩
    change k = (((k : ℤ) : ZMod n) * 1).val
    rw [mul_one,Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hk]

lemma range (k : ℤ) : (μ n k).range = AddSubgroup.zmultiples (k : ZMod n) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨(y.val : ℤ),?_⟩
    change (y.val : ℤ) • (k : ZMod n) = (k : ZMod n) * y
    rw [natCast_zsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]
  · rintro ⟨a,rfl⟩
    refine ⟨a,?_⟩
    change (k : ZMod n) * a = a • (k : ZMod n)
    rw [zsmul_eq_mul,mul_comm]

lemma criterion (k : ℤ) : Function.Bijective (μ n k) ↔ Int.gcd k n = 1 := by
  rw [← Finite.surjective_iff_bijective, ← AddMonoidHom.range_eq_top, range,
    ← Int.isCoprime_iff_gcd_eq_one, isCoprime_comm, ← ZMod.isUnit_intCast_iff_isCoprime]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (show (1 : ZMod n) ∈ AddSubgroup.zmultiples (k : ZMod n) by rw [h]; trivial)
    rw [zsmul_eq_mul] at ha
    exact ⟨⟨k,a,(mul_comm ..).trans ha,ha⟩,rfl⟩
  · rintro ⟨u,hu⟩
    apply top_unique
    intro x _
    obtain ⟨a,ha⟩ := ZMod.intCast_surjective ((↑(u⁻¹) : ZMod n) * x)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨a,?_⟩
    rw [zsmul_eq_mul,ha,← hu,mul_comm,← mul_assoc,Units.mul_inv,one_mul]

def action (u : (ZMod n)ˣ) : AddAut (ZMod n) where
  toFun x := u * x
  invFun x := ↑(u⁻¹) * x
  left_inv x := by dsimp; rw [← mul_assoc,Units.inv_mul,one_mul]
  right_inv x := by dsimp; rw [← mul_assoc,Units.mul_inv,one_mul]
  map_add' := mul_add _

noncomputable def iso (n : ℕ) [NeZero n] : (ZMod n)ˣ ≃* Multiplicative (AddAut (ZMod n)) := by
  have hb : Function.Bijective (action (n := n)) := by
    constructor
    · intro u v h
      apply Units.ext
      have e := DFunLike.congr_fun h 1
      change (u : ZMod n) * 1 = (v : ZMod n) * 1 at e
      simpa using e
    · intro f
      have eq (x : ZMod n) : f x = f 1 * x := by_one f.toAddMonoidHom x
      obtain ⟨x,hx⟩ := f.surjective 1
      rw [eq] at hx
      exact ⟨⟨f 1,x,hx,(mul_comm ..).trans hx⟩,AddEquiv.ext fun a => (eq a).symm⟩
  exact { (Equiv.ofBijective action hb).trans Multiplicative.ofAdd with
    map_mul' := fun u v => AddEquiv.ext fun x => mul_assoc (u : ZMod n) v x }

abbrev Aut (n : ℕ) := Multiplicative (AddAut (ZMod n))

theorem certificate :
    (∀ n : ℕ, ∀ [NeZero n],
      (∀ (k : ℤ) (x : ZMod n), ((μ n k x).val : ℤ) = k * x.val % n) ∧
      (∀ f : ZMod n →+ ZMod n, (∃! k : ℕ, k < n ∧ f = μ n k) ∧ f = μ n (f 1).val) ∧
      (∀ k : ℤ, Function.Bijective (μ n k) ↔ Int.gcd k n = 1) ∧
      (Set.range (fun u : (ZMod n)ˣ => u.val.val) = {k : ℕ | k < n ∧ k.Coprime n}) ∧
      (∀ u v : (ZMod n)ˣ, (u*v).val.val = (u.val.val * v.val.val) % n) ∧
      (∃ e : (ZMod n)ˣ ≃* Aut n,
        (∀ u x, (e u).toAdd x = μ n u.val.val x) ∧
        (∀ u v x, (e (u*v)).toAdd x = (e u).toAdd ((e v).toAdd x)) ∧
        ∀ (G : Type) [Group G] (f : (ZMod n)ˣ ≃* G), ∃ g : Aut n ≃* G, ∀ u, g (e u) = f u) ∧
      Nat.card (Aut n) = n.totient) ∧ Rows.Data := by
  refine ⟨fun n _ => ⟨formula,fun f => ⟨unique f,?_⟩,criterion,?_,fun u v => ?_,
    ⟨iso n,?_,?_,?_⟩,?_⟩,Rows.rows⟩
  · ext x
    rw [by_one f]
    change _ = ((↑(f 1).val : ℤ) : ZMod n) * x
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  · ext k
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime u⟩
    · rintro ⟨hk,hc⟩
      exact ⟨ZMod.unitOfCoprime k hc,by dsimp only; rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.mod_eq_of_lt hk]⟩
  · rw [Units.val_mul,ZMod.val_mul]
  · intro u x
    change u.val * x = ((u.val.val : ℤ) : ZMod n) * x
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  · intro u v x
    rw [map_mul]
    rfl
  · intro G _ f
    exact ⟨(iso n).symm.trans f,fun u => by simp⟩
  · exact (Nat.card_congr (iso n).symm.toEquiv).trans (Rows.size n)

end Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.Automorphisms
