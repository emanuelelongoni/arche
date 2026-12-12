import Mathlib
import Arche.Lessons.Homomorphisms.Homomorphisms
import Arche.Lessons.Linear.SolidModels
import Arche.Lessons.Zoo.IcosahedronAction

namespace Arche.Lessons.Zoo.IcosahedronRotations
open Matrix MulAction Arche.Lessons.Linear RotationGroupsOfSolids
open scoped Pointwise
attribute [local instance] RotationGroupsOfSolids.action
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
local notation "V" => (Fin 3 → ℝ)
local notation "G" => (Rot ico)
local notation "φ" => Real.goldenRatio
attribute [local instance] vectorAction
attribute [local instance] cellAction

attribute [local instance] tripleAction

-- faithful
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Normality transports an element of the kernel to every cell stabiliser of the same kind. -/
theorem spread {K : Subgroup G} [K.Normal] {n : ℕ} (hn : n = 2 ∨ n = 3)
    {k : G} (hk : k ∈ K) (ord : orderOf k = n)
    (source : ∃ s ∈ cells n, k ∈ stabilizer G s) {t : Set V} (ht : t ∈ cells n) :
    stabilizer G t ≤ K := by
  obtain ⟨s,hs,fix⟩ := source
  obtain ⟨g,eg⟩ := (facesAndEdges hn hs).1.ge ht
  change g • s = t at eg
  let l := g*k*g⁻¹
  have kl : l ∈ K := (inferInstance : K.Normal).conj_mem k hk g
  have ol : orderOf l = n :=
    (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective k).trans ord
  have ne : l ≠ 1 := by
    intro e
    rw [e,orderOf_one] at ol
    omega
  have hl : l ∈ stabilizer G t := by
    change (g*k*g⁻¹) • t = t
    rw [← eg,mul_smul,inv_smul_smul,mul_smul,show k • s = s from fix]
  have size := (facesAndEdges hn ht).2.1
  let H := stabilizer G t
  have sz : (H : Set G).ncard = n := size
  rcases hn with rfl|rfl
  · have eq : ({l,1} : Set G) = H := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · rintro _ (rfl|rfl)
        · exact hl
        · exact H.one_mem
      · rw [sz,Set.ncard_eq_two.mpr ⟨_,_,ne,rfl⟩]
    intro x hx
    rcases eq.ge hx with rfl|rfl
    · exact kl
    · exact K.one_mem
  · have diff : l ≠ l⁻¹ := by
      intro e
      have pow : l^2 = 1 := by rw [pow_two,← mul_inv_cancel l]; exact congrArg (l * ·) e
      have d := orderOf_dvd_iff_pow_eq_one.mpr pow
      rw [ol] at d
      exact absurd d (by decide)
    have eq : ({l,l⁻¹,1} : Set G) = H := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · rintro _ (rfl|rfl|rfl)
        · exact hl
        · exact H.inv_mem hl
        · exact H.one_mem
      · rw [sz,Set.ncard_eq_three.mpr ⟨_,_,_,diff,ne,inv_ne_one.mpr ne,rfl⟩]
    intro x hx
    rcases eq.ge hx with rfl|rfl|rfl
    · exact kl
    · exact K.inv_mem kl
    · exact K.one_mem

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The order bounds clash with normality in each case of the census. -/
theorem faithful (ρ : G →* Equiv.Perm (Fin 5))
    (h : ∀ g i, g • (numbering i).val = (numbering (ρ g i)).val) : Function.Injective ρ := by
  let K := ρ.ker
  have small : K ≤ stabilizer G T := by
    intro k hk
    obtain ⟨i,hi⟩ := numbering.surjective ⟨T,firstTriple⟩
    have e := h k i
    rw [show ρ k = 1 from hk,Equiv.Perm.one_apply,hi] at e
    exact e
  have size : Nat.card K ≤ 12 := (Subgroup.card_le_of_le small).trans twelve.le
  have dvd (k : G) (hk : k ∈ K) : orderOf k ∣ 12 := twelve ▸ divides (small hk)
  have normal : K.Normal := inferInstance
  have bound {n : ℕ} (sub : {g : G | orderOf g = n} ⊆ (K : Set G) \ {1}) :
      {g : G | orderOf g = n}.ncard + 1 ≤ Nat.card K :=
    (Nat.add_le_add_right (Set.ncard_le_ncard sub (Set.toFinite _)) 1).trans_eq
      (Set.ncard_sdiff_singleton_add_one (show (1:G) ∈ (K : Set G) from K.one_mem) (Set.toFinite _))
  apply (Arche.Lessons.Homomorphisms.homInjectiveIffTrivialKernelByCollision ρ).mpr
  refine le_antisymm ?_ bot_le
  intro k hk
  apply Subgroup.mem_bot.mpr
  by_contra ne
  have cases : orderOf k = 5 ∨ orderOf k = 2 ∨ orderOf k = 3 :=
    (C1 ne).imp_right Or.symm
  rcases cases with ord|ord|ord
  · have d := dvd k hk
    rw [ord] at d
    exact absurd d (by decide)
  · have all : {g : G | orderOf g = 2} ⊆ (K : Set G) \ {1} := by
      intro x hx
      obtain ⟨t,ht,fix⟩ := C2 hx
      exact ⟨spread (Or.inl rfl) (show k ∈ K from hk) ord (C2 ord) ht fix,
        (rotates.mp (byOrder.2.2.le hx)).1⟩
    have large : 16 ≤ Nat.card K := by
      have l := bound all
      rw [byOrder.2.2,totals.2.2] at l
      exact l
    omega
  · have all : {g : G | orderOf g = 3} ⊆ (K : Set G) \ {1} := by
      intro x hx
      obtain ⟨t,ht,fix⟩ := C3 hx
      exact ⟨spread (Or.inr rfl) (show k ∈ K from hk) ord (C3 ord) ht fix,
        (rotates.mp (byOrder.2.1.le hx)).1⟩
    have large : 21 ≤ Nat.card K := by
      have l := bound all
      rw [byOrder.2.1,totals.2.1] at l
      exact l
    omega


