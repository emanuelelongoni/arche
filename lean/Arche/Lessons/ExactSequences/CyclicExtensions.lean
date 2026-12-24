import Mathlib

namespace Arche.Lessons.ExactSequences.CyclicExtensions

open Function
open LinearMap
variable (A : Type*) [AddCommGroup A]

-- Use multiplication by m as the inclusion of K, in the coordinate m ↦ 1.
abbrev times (m : ℕ) := (m : ℤ) • (LinearMap.id : A →ₗ[ℤ] A)
abbrev restrictMap (m : ℕ) := (m : ℤ) • (LinearMap.id :
  (ℤ →ₗ[ℤ] A) →ₗ[ℤ] (ℤ →ₗ[ℤ] A))

/-- mod.exact.eg-extensions. Evaluation at the generator of the relation module. -/
theorem formula (m : ℕ) (hm : 1 ≤ m) :
    Injective (times ℤ m) ∧ Exact (times ℤ m) (Int.castRingHom (ZMod m)) ∧
    Surjective (Int.castRingHom (ZMod m)) ∧
    (∀ v : ℤ →ₗ[ℤ] A, restrictMap A m v = v.comp (times ℤ m)) ∧
    (∀ u : ℤ →ₗ[ℤ] A, u ∈ (restrictMap A m).range ↔ u 1 ∈ (times A m).range) ∧
    Nonempty (((ℤ →ₗ[ℤ] A) ⧸ (restrictMap A m).range) ≃ₗ[ℤ] A ⧸ (times A m).range) := by
  have inj : Injective (times ℤ m) := by
    intro x y h
    exact mul_left_cancel₀ (show (m : ℤ) ≠ 0 by omega) h
  have ex : Exact (times ℤ m) (Int.castRingHom (ZMod m)) := by
    intro x
    change (x : ZMod m) = 0 ↔ ∃ z : ℤ, (m : ℤ) * z = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact exists_congr fun _ => eq_comm
  refine ⟨inj,ex,ZMod.intCast_surjective,?_,?_⟩
  · intro v
    exact LinearMap.ext fun x => (v.map_smul (m : ℤ) x).symm
  let e := ringLmapEquivSelf ℤ ℤ A
  have criterion (u : ℤ →ₗ[ℤ] A) :
      u ∈ (restrictMap A m).range ↔ u 1 ∈ (times A m).range := by
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v 1,rfl⟩
    · rintro ⟨a,h⟩
      refine ⟨e.symm a,e.injective ?_⟩
      change e ((m : ℤ) • e.symm a) = _
      rw [map_smul,e.apply_symm_apply]
      exact h
  let q := (times A m).range.mkQ.comp e.toLinearMap
  have ker : (restrictMap A m).range = q.ker := by
    ext u
    exact (criterion u).trans (Submodule.Quotient.mk_eq_zero _).symm
  exact ⟨criterion,⟨(Submodule.quotEquivOfEq _ _ ker).trans
    (q.quotKerEquivOfSurjective ((times A m).range.mkQ_surjective.comp e.surjective))⟩⟩

variable {p : ℕ} [Fact p.Prime] {E : Type*} [AddCommGroup E]

/-- mod.exact.eg-extensions. The parameter survives changes of lift, and
any lift with nonzero parameter generates the middle group. -/
theorem primeCase (i : ZMod p →ₗ[ℤ] E) (q : E →ₗ[ℤ] ZMod p)
    (hi : Injective i) (ex : Exact i q) (sq : Surjective q) :
    (times (ZMod p) p).range = ⊥ ∧ Nat.card (ZMod p) = p ∧
    (∃ y : E, q y = 1) ∧
    ∀ y : E, q y = 1 → ∃ a : ZMod p, i a = p • y ∧
      (∀ z, q z = 1 → p • z = i a) ∧
      (a = 0 → Nonempty (E ≃ₗ[ℤ] ZMod p × ZMod p)) ∧
      (a ≠ 0 → addOrderOf y = p^2 ∧ ∀ z : E, ∃ n : ℤ, n • y = z) := by
  have kill (a : ZMod p) : p • a = 0 := by simp [nsmul_eq_mul]
  have zero : times (ZMod p) p = 0 := LinearMap.ext fun x => by
    change (p : ℤ) • x = 0
    simp
  refine ⟨by rw [zero,range_zero],by simp [Nat.card_eq_fintype_card,ZMod.card],sq 1,?_⟩
  intro y hy
  obtain ⟨a,ha⟩ := (ex (p • y)).mp (by rw [map_nsmul,kill])
  refine ⟨a,ha,?_,?_,?_⟩
  · intro z hz
    obtain ⟨b,hb⟩ := (ex (z-y)).mp (by rw [map_sub,hz,hy,sub_self])
    rw [ha,← sub_eq_zero,← smul_sub,← hb,← map_nsmul,kill,map_zero]
  · intro h
    have py : p • y = 0 := by rw [← ha,h,map_zero]
    let t := toSpanSingleton ℤ E y
    let π := (Int.castRingHom (ZMod p)).toAddMonoidHom.toIntLinearMap
    have s : Surjective π := ZMod.intCast_surjective
    have k : π.ker ≤ t.ker := by
      intro n hn
      obtain ⟨r,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hn
      change ((p : ℤ) * r) • y = 0
      rw [mul_comm,mul_smul,natCast_zsmul,py,smul_zero]
    let l := liftOfSurjective s ⟨t,k⟩
    have sec : q.comp l = LinearMap.id := by
      apply LinearMap.ext
      intro x
      obtain ⟨n,rfl⟩ := s x
      change q (liftOfSurjective s ⟨t,k⟩ (π n)) = (n : ZMod p)
      rw [equivOfSurjective_apply s k]
      change q (n • y) = _
      rw [map_zsmul,hy,zsmul_eq_mul,mul_one]
    exact ⟨(ex.splitSurjectiveEquiv hi ⟨l,sec⟩).val⟩
  · intro h
    constructor
    · apply addOrderOf_eq_prime_pow (n := 1)
      · rw [pow_one,← ha]
        exact (map_ne_zero_iff i hi).mpr h
      · rw [pow_succ,pow_one,mul_smul,← ha,← map_nsmul,kill,map_zero]
    intro z
    obtain ⟨n,hn⟩ := ZMod.intCast_surjective (q z)
    obtain ⟨b,hb⟩ := (ex (z - n • y)).mp (by rw [map_sub,map_zsmul,hy,zsmul_eq_mul,mul_one,hn,sub_self])
    obtain ⟨r,hr⟩ := ZMod.intCast_surjective (b / a)
    have rb : r • a = b := by rw [zsmul_eq_mul,hr,div_mul_cancel₀ _ h]
    refine ⟨r * p + n,?_⟩
    rw [add_smul,mul_smul,natCast_zsmul,← ha,← map_zsmul,rb,hb,sub_add_cancel]

/-- mod.exact.eg-extensions. Count the quotient and identify each nonzero
middle group with the same cyclic group, preserving the chosen generator. -/
theorem countAndIdentify (i : ZMod p →ₗ[ℤ] E) (q : E →ₗ[ℤ] ZMod p)
    (hi : Injective i) (ex : Exact i q) (sq : Surjective q) :
    Nat.card ((ℤ →ₗ[ℤ] ZMod p) ⧸ (restrictMap (ZMod p) p).range) = p ∧
    ∀ y : E, q y = 1 → p • y ≠ 0 →
      ∃ e : ZMod (p^2) ≃+ E, e 1 = y := by
  obtain ⟨zero,card,_,cases⟩ := primeCase i q hi ex sq
  obtain ⟨_,_,_,_,_,⟨iso⟩⟩ := formula (ZMod p) p (Fact.out : p.Prime).pos
  constructor
  · exact (Nat.card_congr (iso.trans (Submodule.quotEquivOfEqBot _ zero)).toEquiv).trans card
  intro y hy nz
  obtain ⟨a,ha,_,_,nonzero⟩ := cases y hy
  obtain ⟨ord,gen⟩ := nonzero (fun h => nz (by rw [← ha,h,map_zero]))
  have allmem (z : E) : z ∈ AddSubgroup.zmultiples y :=
    AddSubgroup.mem_zmultiples_iff.mpr (gen z)
  have size := Nat.card_zmultiples y
  rw [show AddSubgroup.zmultiples y = ⊤ from eq_top_iff.mpr (fun z _ => allmem z),
    ord] at size
  have cardE : Nat.card E = p^2 := by simpa using size
  exact ⟨zmodAddEquivOfGenerator allmem cardE,zmodAddEquivOfGenerator_apply_one _ _⟩
end Arche.Lessons.ExactSequences.CyclicExtensions
