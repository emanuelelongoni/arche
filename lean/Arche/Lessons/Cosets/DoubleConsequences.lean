import Arche.Lessons.Cosets.DoubleCosetFibres

namespace Arche.Lessons.Cosets.DoubleConsequences
open DoubleCosetFibres Subgroup
open scoped Pointwise
variable {G : Type*} [Group G] (H K : Subgroup G) (g : G)

theorem overlapEq : overlap H K g = H ⊓ K.map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [Subgroup.mem_inf, Subgroup.mem_map_equiv]
  rfl

theorem conjugateCard :
    Nat.card (K.map (MulAut.conj g).toMonoidHom) = Nat.card K :=
  Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj g) K).symm.toEquiv

theorem divides [Finite H] [Finite K] :
    Nat.lcm (Nat.card H) (Nat.card K) ∣ Nat.card (Set.range (productMap H K g)) ∧
    Nat.card (Set.range (productMap H K g)) ∣ Nat.card H * Nat.card K := by
  let I := overlap H K g
  have hi : I ≤ H := inf_le_left
  have : Finite I := Finite.of_injective (Subgroup.inclusion hi) (Subgroup.inclusion_injective _)
  have pos : 0 < Nat.card I := Nat.card_pos
  have dh := Subgroup.card_dvd_of_le hi
  have dk : Nat.card I ∣ Nat.card K := by
    rw [← conjugateCard K g]
    exact Subgroup.card_dvd_of_le (by unfold I; rw [overlapEq]; exact inf_le_right)
  have eq := (finiteSize H K g).1
  refine ⟨Nat.lcm_dvd ?_ ?_, ⟨_,eq⟩⟩
  · obtain ⟨n,hn⟩ := dk
    refine ⟨n, Nat.eq_of_mul_eq_mul_right pos ?_⟩
    rw [← eq, hn]
    ring
  · obtain ⟨n,hn⟩ := dh
    refine ⟨n, Nat.eq_of_mul_eq_mul_right pos ?_⟩
    rw [← eq, hn]
    ring

theorem coprime [Finite H] [Finite K] (hc : Nat.Coprime (Nat.card H) (Nat.card K)) :
    overlap H K g = ⊥ ∧ Function.Bijective (Set.rangeFactorization (productMap H K g)) ∧
    Nat.card (Set.range (productMap H K g)) = Nat.card H * Nat.card K := by
  have trivial : overlap H K g = ⊥ := by
    rw [overlapEq]
    apply Disjoint.eq_bot
    apply Subgroup.disjoint_of_coprime_natCard
    rwa [conjugateCard]
  refine ⟨trivial, ⟨?_, Set.rangeFactorization_surjective⟩, ?_⟩
  · intro p q eq
    obtain ⟨x,⟨hx,h,k⟩,_⟩ := (fibreCharacterisation g p q).mp (congrArg Subtype.val eq)
    rw [trivial, Subgroup.mem_bot] at hx
    subst x
    exact Prod.ext (Subtype.ext (by simpa using h.symm)) (Subtype.ext (by simpa using k.symm))
  · simpa [trivial] using (finiteSize H K g).2

def double : Set G := Set.range (productMap H K g)
theorem left [H.Normal] :
    (↑(H ⊔ K) : Set G) = (H : Set G) * (K : Set G) ∧
    double H K g = (fun z => g * z) '' ((H : Set G) * (K : Set G)) ∧
    Cardinal.mk (double H K g) = Cardinal.mk ((H : Set G) * (K : Set G)) := by
  have eq : double H K g = (fun z => g * z) '' ((H : Set G) * (K : Set G)) := by
    ext x
    constructor
    · rintro ⟨⟨h,k⟩,rfl⟩
      refine ⟨_, Set.mem_mul.mpr ⟨_, Subgroup.Normal.conj_mem h.val h.property g⁻¹,
        k.val,k.property,rfl⟩, ?_⟩
      change g * (g⁻¹ * h.val * (g⁻¹)⁻¹ * k.val) = h.val * g * k.val
      group
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨h,hh,k,hk,rfl⟩ := Set.mem_mul.mp hy
      refine ⟨(⟨_,Subgroup.Normal.conj_mem h hh g⟩,⟨k,hk⟩), ?_⟩
      change (g*h*g⁻¹) * g * k = g * (h*k)
      group
  refine ⟨normal_mul H K, eq, ?_⟩
  rw [eq]
  exact Cardinal.mk_congr (Equiv.Set.image _ _ (mul_right_injective g)).symm

theorem right [K.Normal] :
    (↑(H ⊔ K) : Set G) = (H : Set G) * (K : Set G) ∧
    double H K g = (fun z => z * g) '' ((H : Set G) * (K : Set G)) ∧
    Cardinal.mk (double H K g) = Cardinal.mk ((H : Set G) * (K : Set G)) := by
  have eq : double H K g = (fun z => z * g) '' ((H : Set G) * (K : Set G)) := by
    ext x
    constructor
    · rintro ⟨⟨h,k⟩,rfl⟩
      refine ⟨_, Set.mem_mul.mpr ⟨h.val,h.property,_, Subgroup.Normal.conj_mem k.val k.property g,
        rfl⟩, ?_⟩
      change h.val * (g * k.val * g⁻¹) * g = h.val * g * k.val
      group
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨h,hh,k,hk,rfl⟩ := Set.mem_mul.mp hy
      refine ⟨(⟨h,hh⟩,⟨_,Subgroup.Normal.conj_mem k hk g⁻¹⟩), ?_⟩
      change h * g * (g⁻¹*k*(g⁻¹)⁻¹) = h*k*g
      group
  refine ⟨mul_normal H K, eq, ?_⟩
  rw [eq]
  exact Cardinal.mk_congr (Equiv.Set.image _ _ (mul_left_injective g)).symm

end Arche.Lessons.Cosets.DoubleConsequences
