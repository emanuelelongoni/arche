import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Census
import Mathlib
namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Search
open Subgroup
variable {G : Type*} [Group G] [Finite G]
def rule {N : Type*} [Group N] {p : ℕ} (φ : MulAut N) (z : N)
    (a b : N × Fin p) : N × Fin p :=
  (a.1 * (φ ^ a.2.val) b.1 * (if p ≤ a.2.val + b.2.val then z else 1),
    ⟨(a.2.val + b.2.val) % p,Nat.mod_lt _ (Nat.zero_lt_of_lt a.2.isLt)⟩)

theorem reconstruct (M : Subgroup G) [M.Normal] (x : G)
    (ord : orderOf (QuotientGroup.mk' M x) = M.index) :
    ∃ (φ : MulAut M) (z : M) (e : M × Fin M.index ≃ G),
      φ z = z ∧ φ ^ M.index = MulAut.conj z ∧
      ∀ a b, e (rule φ z a b) = e a * e b := by
  let q := QuotientGroup.mk' M
  have hx : x ^ M.index ∈ M := by
    rw [← QuotientGroup.eq_one_iff]
    change q (x ^ M.index) = 1
    rw [map_pow,← ord]
    exact pow_orderOf_eq_one _
  let z : M := ⟨_, hx⟩
  let φ : MulAut M := MulAut.conjNormal x
  let f : M × Fin M.index → G := fun a => a.1.val * x ^ a.2.val
  have coset (a : M × Fin M.index) : q (f a) = q x ^ a.2.val := by simp [f,q]
  have inj : Function.Injective f := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    have h := congrArg q eq
    rw [coset,coset] at h
    have t : i = j := Fin.ext (pow_injOn_Iio_orderOf
      (show i.val < orderOf (q x) by rw [show orderOf (q x) = _ from ord];exact i.isLt)
      (show j.val < orderOf (q x) by rw [show orderOf (q x) = _ from ord];exact j.isLt) h)
    subst j
    exact Prod.ext (Subtype.ext (mul_right_cancel eq)) rfl
  have size : Nat.card (M × Fin M.index) = Nat.card G := by
    rw [Nat.card_prod,Nat.card_fin,card_mul_index]
  let v := (Finite.equivFinOfCardEq size).trans (Finite.equivFin G).symm
  refine ⟨φ,z,Equiv.ofBijective f ⟨inj,inj.surjective_of_finite v⟩,?_,?_,?_⟩
  · apply Subtype.ext
    change x * x ^ M.index * x⁻¹ = x ^ M.index
    rw [(Commute.self_pow x M.index).eq,mul_inv_cancel_right]
  · rw [show φ = MulAut.conjNormal x from rfl,← map_pow]
    exact MulAut.conjNormal_val (h := z)
  · rintro ⟨a,i⟩ ⟨b,j⟩
    have carry : ((if M.index ≤ i.val+j.val then z else 1 : M) : G) *
        x ^ ((i.val+j.val) % M.index) = x ^ (i.val+j.val) := by
      split
      · rw [Nat.mod_eq_sub_mod (by assumption),Nat.mod_eq_of_lt (by omega)]
        change x ^ M.index * _ = _
        rw [← pow_add,Nat.add_sub_of_le (by assumption)]
      · rw [Nat.mod_eq_of_lt (by omega),coe_one,one_mul]
    change ((a * (φ ^ i.val) b * (if M.index ≤ i.val+j.val then z else 1) : M) : G) *
      x ^ ((i.val+j.val) % M.index) = a.val * x ^ i.val * (b.val * x ^ j.val)
    rw [coe_mul,mul_assoc,carry,coe_mul,show φ = MulAut.conjNormal x from rfl,← map_pow,
      MulAut.conjNormal_apply,pow_add]
    group

theorem search (h1 : 1 < Nat.card G) (h60 : Nat.card G < 60) :
    ∃ (M : Subgroup G) (_ : M.Normal), M.index.Prime ∧
      ∃ (φ : MulAut M) (z : M) (e : M × Fin M.index ≃ G),
        φ z = z ∧ φ ^ M.index = MulAut.conj z ∧
        ∀ a b, e (rule φ z a b) = e a * e b := by
  obtain ⟨M,n,hp,x,_,ord⟩ := Census.prime_index h1 h60
  exact ⟨M,n,hp,reconstruct M x ord⟩
end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Search
