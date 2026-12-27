import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Subgroups
import Mathlib
namespace Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2.Count
open DihedralGroup
open Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Subgroups

variable {n : ℕ} [NeZero n]
abbrev S (n : ℕ) := Subgroup (DihedralGroup n)
def refl (A : S n) := ∃ i, sr i ∈ A

omit [NeZero n] in
lemma split (A : S n) : ¬ refl A ↔ A ≤ R n 1 := by
  constructor
  · rintro h (i|i) hi
    · exact rot i
    · exact (h ⟨i,hi⟩).elim
  · rintro h ⟨i,hi⟩
    exact no_sr n 1 i (h hi)

lemma rotations : Nat.card {A : S n // A ≤ R n 1} = n.divisors.card := by
  let F : ↥n.divisors → {A : S n // A ≤ R n 1} :=
    fun d => ⟨R n d, (split _).mp (fun ⟨i,h⟩ => no_sr _ _ i h)⟩
  have c : Nat.card ↥n.divisors = n.divisors.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← c]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective F ⟨fun d e h => Subtype.ext (R_eq
    (Nat.mem_divisors.mp d.property).1 (Nat.mem_divisors.mp e.property).1 (congrArg Subtype.val h)), ?_⟩
  rintro ⟨A,hA⟩
  obtain ⟨d,hd,he⟩ := rotation_part A
  exact ⟨⟨d,Nat.mem_divisors.mpr ⟨hd,NeZero.ne n⟩⟩, Subtype.ext (he.symm.trans (inf_eq_left.mpr hA))⟩

lemma mirrors : Nat.card {A : S n // refl A} = ∑ d ∈ n.divisors, d := by
  let F : (Σ d : ↥n.divisors, Fin d.val) → {A : S n // refl A} :=
    fun ⟨d,k⟩ => ⟨H n d k.val, k.val, sr_self n d k.val⟩
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨⟨d,hd⟩,k⟩ ⟨⟨e,he⟩,l⟩ eq
      obtain ⟨rfl,h⟩ := distinct (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp he).1
        k.isLt l.isLt (congrArg Subtype.val eq)
      cases Fin.ext h
      rfl
    · rintro ⟨A,i,hi⟩
      obtain ⟨d,hd,rfl|⟨k,hk,rfl⟩⟩ := classify A
      · exact (no_sr n d i hi).elim
      · exact ⟨⟨⟨d,Nat.mem_divisors.mpr ⟨hd,NeZero.ne n⟩⟩,⟨k,hk⟩⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_attach n.divisors id

lemma fixedOrder {d : ℕ} (hd : d ∣ n) :
    Nat.card {A : S n // refl A ∧ Nat.card A = 2*(n/d)} = d := by
  let F : Fin d → {A : S n // refl A ∧ Nat.card A = 2*(n/d)} :=
    fun k => ⟨H n d k.val, ⟨k.val,sr_self n d k.val⟩, card_H hd _⟩
  have bij : Function.Bijective F := by
    constructor
    · intro k l e
      exact Fin.ext (distinct hd hd k.isLt l.isLt (congrArg Subtype.val e)).2
    · rintro ⟨A,hA⟩
      have h := ((by_order (Nat.div_dvd_of_dvd hd) A).2).mp hA
      rw [Nat.div_div_self hd (NeZero.ne n)] at h
      obtain ⟨k,hk,rfl⟩ := h
      exact ⟨⟨k,hk⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_fin]

theorem certificate (n : ℕ) [NeZero n] :
    Nat.card (S n) = n.divisors.card + ∑ d ∈ n.divisors, d ∧
    Nat.card {A : S n // A ≤ R n 1} = n.divisors.card ∧
    Nat.card {A : S n // refl A} = ∑ d ∈ n.divisors, d ∧
    ∀ d, d ∣ n → Nat.card {A : S n // refl A ∧ Nat.card A = 2*(n/d)} = d := by
  classical
  refine ⟨?_,rotations,mirrors,fun _ => fixedOrder⟩
  have h : Nat.card {A : S n // ¬refl A} = n.divisors.card := by
    simp_rw [split]
    exact rotations
  rw [← Nat.card_congr (Equiv.sumCompl (refl (n := n))), Nat.card_sum, h, mirrors, add_comm]

end Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2.Count
