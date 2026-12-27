import Arche.Lessons.Astra.AbelianDivisible1.Prufer
import Mathlib
import Arche.Lessons.GroupSeries.Defs
open Arche.Lessons.GroupSeries.Defs
namespace Arche.Lessons.Astra.SeriesChainConditions1.Independent

abbrev MaxAll (G : Type*) [Group G] := MaxOn G (fun _ => True)
abbrev MinAll (G : Type*) [Group G] := MinOn G (fun _ => True)

lemma integers : MaxAll (Multiplicative ℤ) := by
  intro H _ h
  let K := fun i => Subgroup.toAddSubgroup' (H i)
  have rep (i : ℕ) : ∃ n : ℕ, AddSubgroup.zmultiples (n : ℤ) = K i := by
    obtain ⟨a,ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq (K i)).mp inferInstance
    exact ⟨a.natAbs,(Int.zmultiples_natAbs _).trans ha⟩
  choose n hn using rep
  have div {i j : ℕ} (hij : i ≤ j) : n j ∣ n i := by
    rw [← Int.natCast_dvd_natCast,← Int.zmultiples_le_zmultiples_iff,hn,hn]
    exact Subgroup.toAddSubgroup'.monotone (h hij)
  have eq {i j} (he : n i = n j) : H i = H j :=
    Subgroup.toAddSubgroup'.injective ((hn i).symm.trans (he ▸ hn j))
  by_cases all : ∀ i, n i = 0
  · exact ⟨0,fun i _ => eq ((all i).trans (all 0).symm)⟩
  push Not at all
  obtain ⟨k,hk⟩ := all
  let S := {m | ∃ i ≥ k, n i = m}
  obtain ⟨j,hj,hmin⟩ := Nat.sInf_mem (show S.Nonempty from ⟨n k,k,le_rfl,rfl⟩)
  have pos : 0 < n j := Nat.pos_of_dvd_of_pos (div hj) (Nat.pos_of_ne_zero hk)
  exact ⟨j,fun i hi => eq (le_antisymm (Nat.le_of_dvd pos (div hi))
    (hmin ▸ Nat.sInf_le (s := S) ⟨i,hj.trans hi,rfl⟩))⟩

lemma torsion {G : Type*} [Group G] (h : MinAll G) (x : G) : IsOfFinOrder x := by
  by_contra bad
  let L := fun k : ℕ => Subgroup.zpowers (x ^ ((2:ℤ)^k))
  have desc : Antitone L := by
    apply antitone_nat_of_succ_le
    intro k
    apply Subgroup.zpowers_le.mpr
    exact Subgroup.mem_zpowers_iff.mpr ⟨2,by rw [← zpow_mul,pow_succ]⟩
  obtain ⟨k,hk⟩ := h L (fun _ => trivial) desc
  have hm : x ^ ((2:ℤ)^k) ∈ L (k+1) := by rw [hk _ k.le_succ]; exact Subgroup.mem_zpowers _
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp hm
  rw [← zpow_mul] at hj
  have he := injective_zpow_iff_not_isOfFinOrder.mpr bad hj
  change (2:ℤ)^(k+1)*j = 2^k at he
  rw [pow_succ,mul_assoc] at he
  have he' : (2:ℤ)*j = 1 := mul_left_cancel₀ (by norm_num : (2:ℤ)^k ≠ 0)
    (he.trans (mul_one _).symm)
  omega

lemma intNotMin : ¬ MinAll (Multiplicative ℤ) := by
  intro h
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp (torsion h (Multiplicative.ofAdd (1:ℤ)))
  have := congrArg Multiplicative.toAdd e
  simp at this
  omega

open Arche.Lessons.Astra.AbelianDivisible1.Prufer

lemma layers (p : ℕ) (hp : p.Prime) :
    MinAll (Multiplicative (P p)) ∧ ¬ MaxAll (Multiplicative (P p)) := by
  constructor
  · intro H _ h
    let K := fun i => Subgroup.toAddSubgroup' (H i)
    have desc : Antitone K := fun _ _ hij => Subgroup.toAddSubgroup'.monotone (h hij)
    by_cases all : ∀ i, K i = ⊤
    · exact ⟨0,fun i _ => Subgroup.toAddSubgroup'.injective ((all i).trans (all 0).symm)⟩
    push Not at all
    obtain ⟨k,hk⟩ := all
    obtain ⟨m,hm⟩ := proper p hp _ hk
    let S := {n | ∃ i, K i = L p hp n}
    obtain ⟨j,hj⟩ := Nat.sInf_mem (show S.Nonempty from ⟨m,k,hm⟩)
    refine ⟨j,fun i hi => Subgroup.toAddSubgroup'.injective (le_antisymm (desc hi) ?_)⟩
    have ne : K i ≠ ⊤ := by
      intro e
      have top : L p hp (sInf S) = ⊤ := hj ▸ top_unique (e ▸ desc hi)
      exact ((strict p hp) (Nat.lt_succ_self (sInf S))).not_ge (by rw [top]; exact le_top)
    obtain ⟨n,hn⟩ := proper p hp _ ne
    change K j ≤ K i
    rw [hj,hn]
    exact (strict p hp).monotone (Nat.sInf_le (s := S) ⟨i,hn⟩)
  · intro h
    have asc := AddSubgroup.toSubgroup.strictMono.comp (strict p hp)
    obtain ⟨i,hi⟩ := h _ (fun _ => trivial) asc.monotone
    exact (asc i.lt_succ_self).ne (hi _ i.le_succ).symm

abbrev D := ℕ →₀ ZMod 2

private def supported (s : Set ℕ) : AddSubgroup D where
  carrier := {x | ∀ j, j ∉ s → x j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy j hj => by simp [hx j hj,hy j hj]
  neg_mem' := fun {x} hx j hj => by simp [hx j hj]

private lemma grow : StrictMono supported := by
  intro s t h
  obtain ⟨k,ht,hs⟩ := Set.exists_of_ssubset h
  refine lt_of_le_not_ge (fun x hx j hj => hx j fun hjs => hj (h.le hjs)) ?_
  intro ge
  have mem : Finsupp.single k (1 : ZMod 2) ∈ supported t :=
    fun j hj => Finsupp.single_eq_of_ne (fun e => hj (e.symm ▸ ht))
  have bad := ge mem k hs
  simp at bad

lemma counter :
    (∀ x : Multiplicative D, x ≠ 1 → orderOf x = 2) ∧
    ¬ MaxAll (Multiplicative D) ∧ ¬ MinAll (Multiplicative D) := by
  refine ⟨fun x hx => orderOf_eq_prime ?_ hx,?_,?_⟩
  · apply Multiplicative.toAdd.injective
    rw [toAdd_pow,toAdd_one]
    ext i
    simp [nsmul_eq_mul,show (2 : ZMod 2) = 0 by decide]
  · intro h
    have asc : StrictMono (fun i : ℕ => AddSubgroup.toSubgroup (supported (Set.Iio i))) :=
      fun i j hij => AddSubgroup.toSubgroup.strictMono (grow
        ⟨Set.Iio_subset_Iio hij.le,fun h => (lt_irrefl i) (h (show i ∈ Set.Iio j from hij))⟩)
    obtain ⟨i,hi⟩ := h _ (fun _ => trivial) asc.monotone
    exact (asc i.lt_succ_self).ne (hi _ i.le_succ).symm
  · intro h
    have desc : StrictAnti (fun i : ℕ => AddSubgroup.toSubgroup (supported (Set.Ici i))) :=
      fun _ _ hij => AddSubgroup.toSubgroup.strictMono (grow (Set.Ici_ssubset_Ici.mpr hij))
    obtain ⟨i,hi⟩ := h _ (fun _ => trivial) desc.antitone
    exact (desc i.lt_succ_self).ne (hi _ i.le_succ)

theorem independent :
    (MaxAll (Multiplicative ℤ) ∧ ¬ MinAll (Multiplicative ℤ)) ∧
    (∀ p : ℕ, p.Prime → MinAll (Multiplicative (P p)) ∧ ¬ MaxAll (Multiplicative (P p))) ∧
    (∀ (G : Type*) [Group G], MinAll G → ∀ x : G, IsOfFinOrder x) ∧
    ((∀ x : Multiplicative D, x ≠ 1 → orderOf x = 2) ∧
      ¬ MaxAll (Multiplicative D) ∧ ¬ MinAll (Multiplicative D)) :=
  ⟨⟨integers,intNotMin⟩,layers,fun _ _ => torsion,counter⟩

end Arche.Lessons.Astra.SeriesChainConditions1.Independent
