import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-!
# Subgroups of finite index, and groups with finitely many subgroups

Certificates for three proofs of the order cluster: subgroups of finite index form an up-set and a
sublattice and contain a normal subgroup of finite index, the index of that core divides `n!`, and a
group with finitely many subgroups is finite.

`Subgroup.index` is `0` exactly when there are infinitely many cosets, so `H.index ≠ 0` says that `H`
has finite index. The conjugate `g H g⁻¹` is written `MulAut.conj g • H`.
-/

namespace Arche.Lessons.GroupProofs.Order.FiniteIndexSubgroups

open Subgroup
open scoped Pointwise Nat

variable {G : Type*} [Group G]

/-- The core of `H`: the intersection of all its conjugates. -/
def core (H : Subgroup G) : Subgroup G := ⨅ g : G, MulAut.conj g • H

theorem mem_core (H : Subgroup G) (x : G) : x ∈ core H ↔ ∀ g : G, g⁻¹ * x * g ∈ H := by
  unfold core
  rw [Subgroup.mem_iInf]
  refine forall_congr' fun g => ?_
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
  simp [MulAut.smul_def]

theorem core_le (H : Subgroup G) : core H ≤ H := by
  intro x hx
  simpa using (mem_core H x).mp hx 1

/-- Conjugation by `k` permutes the conjugates of `H`, so it keeps their intersection. -/
theorem core_normal (H : Subgroup G) : (core H).Normal := by
  refine ⟨fun x hx k => (mem_core H _).mpr fun g => ?_⟩
  have := (mem_core H x).mp hx (k⁻¹ * g)
  simpa [mul_assoc] using this

/-- Statement 1: the tower law. -/
theorem index_of_larger {H K : Subgroup G} (h : H ≤ K) (hH : H.index ≠ 0) :
    K.index ≠ 0 ∧ K.index ∣ H.index := by
  have tower := Subgroup.relIndex_mul_index h
  refine ⟨fun h0 => hH ?_, ⟨_, by rw [← tower, mul_comm]⟩⟩
  rw [← tower, h0, mul_zero]

/-- The normaliser of `H`, as the stabiliser of `H` under conjugation. -/
def stab (H : Subgroup G) : Subgroup G := (MulAction.stabilizer (MulAut G) H).comap MulAut.conj

theorem mem_stab (H : Subgroup G) (g : G) : g ∈ stab H ↔ MulAut.conj g • H = H := Iff.rfl

theorem le_stab (H : Subgroup G) : H ≤ stab H := fun _ hx =>
  (mem_stab H _).mpr (Subgroup.conj_smul_eq_self_of_mem hx)

/-- The set of conjugates of `H`. -/
def conjugates (H : Subgroup G) : Set (Subgroup G) := Set.range fun g : G => MulAut.conj g • H

/-- The conjugate `g H g⁻¹` depends only on the coset `g N`, so there are at most `[G : N]`
conjugates. -/
theorem conjugates_finite (H : Subgroup G) (hH : H.index ≠ 0) :
    (conjugates H).Finite ∧ (conjugates H).ncard ≤ H.index := by
  obtain ⟨hN, hdvd⟩ := index_of_larger (le_stab H) hH
  have : Finite (G ⧸ stab H) := Nat.finite_of_card_ne_zero hN
  let quot : G ⧸ stab H → Subgroup G := fun q => MulAut.conj q.out • H
  have hr : conjugates H = Set.range quot := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g, rfl⟩
      refine ⟨(g : G ⧸ stab H), ?_⟩
      obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (stab H) g
      change MulAut.conj (Quotient.out (g : G ⧸ stab H)) • H = MulAut.conj g • H
      rw [hm, map_mul, mul_smul, (mem_stab H _).mp m.2]
    · rintro _ ⟨q, rfl⟩
      exact ⟨q.out, rfl⟩
  rw [hr]
  refine ⟨Set.finite_range quot, le_trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero hH) hdvd)⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ]
  exact le_rfl

theorem index_conj (H : Subgroup G) (g : G) : (MulAut.conj g • H).index = H.index :=
  Subgroup.index_map_equiv H (MulAut.conj g)

/-- Statement 2 applied once for each further subgroup. -/
theorem index_inf_family {n : ℕ} (hn : n ≠ 0) (S : Finset (Subgroup G))
    (hS : ∀ K ∈ S, K.index = n) : (S.inf id).index ≠ 0 ∧ (S.inf id).index ≤ n ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert K S hK ih =>
    obtain ⟨h0, hle⟩ := ih fun L hL => hS L (Finset.mem_insert_of_mem hL)
    have hKn := hS K (Finset.mem_insert_self K S)
    rw [Finset.inf_insert, Finset.card_insert_of_notMem hK, pow_succ, mul_comm]
    refine ⟨Subgroup.index_inf_ne_zero (by simpa [hKn] using hn) h0, ?_⟩
    refine (Subgroup.index_inf_le).trans ?_
    simp only [id, hKn]
    exact Nat.mul_le_mul_left n hle

/-- `grp.order.finite-index-sublattice.proof-intersect-the-finitely-many-conjugates`.
The tower law gives the up-set and the divisibility, Poincaré's bound the intersections. For the core,
the stabiliser of `H` contains `H`, so `H` has `m ≤ [G : H]` conjugates; each has the index of `H`,
and Poincaré's bound applied to them one after another bounds the index of the core by
`[G : H] ^ m`. -/
theorem finite_index_sublattice :
    IsUpperSet {H : Subgroup G | H.index ≠ 0} ∧
    (⊤ : Subgroup G).index ≠ 0 ∧
    (∀ H K : Subgroup G, H.index ≠ 0 → K.index ≠ 0 → (H ⊓ K).index ≠ 0 ∧ (H ⊔ K).index ≠ 0) ∧
    (∀ H K : Subgroup G, H ≤ K → H.index ≠ 0 → K.index ∣ H.index) ∧
    (∀ H K : Subgroup G, H.index ≠ 0 → K.index ≠ 0 → (H ⊓ K).index ≤ H.index * K.index) ∧
    (∀ H : Subgroup G, H.index ≠ 0 →
      (core H).Normal ∧ core H ≤ H ∧ (core H).index ≠ 0 ∧ H.index ∣ (core H).index ∧
      (conjugates H).Finite ∧ (conjugates H).ncard ≤ H.index ∧
      (core H).index ≤ H.index ^ (conjugates H).ncard) := by
  refine ⟨fun H K h hH => (index_of_larger h hH).1, by simp, fun H K hH hK =>
    ⟨Subgroup.index_inf_ne_zero hH hK, (index_of_larger le_sup_left hH).1⟩,
    fun H K h hH => (index_of_larger h hH).2, fun H K _ _ => Subgroup.index_inf_le, ?_⟩
  intro H hH
  obtain ⟨hfin, hcard⟩ := conjugates_finite H hH
  have hcore : core H = hfin.toFinset.inf id := by
    apply le_antisymm
    · apply Finset.le_inf
      intro K hK
      obtain ⟨g, rfl⟩ := hfin.mem_toFinset.mp hK
      exact iInf_le _ g
    · refine le_iInf fun g => ?_
      exact Finset.inf_le (f := id) (hfin.mem_toFinset.mpr ⟨g, rfl⟩)
  obtain ⟨h0, hle⟩ := index_inf_family hH hfin.toFinset (by
    intro K hK
    obtain ⟨g, rfl⟩ := hfin.mem_toFinset.mp hK
    exact index_conj H g)
  rw [← hcore] at h0 hle
  rw [← Set.ncard_eq_toFinset_card _ hfin] at hle
  exact ⟨core_normal H, core_le H, h0, (index_of_larger (core_le H) h0).2, hfin, hcard, hle⟩

/-- For an action on a finite set, the kernel has index dividing the factorial of the size. -/
theorem index_ker_dvd_factorial (Ω : Type*) [Finite Ω] [MulAction G Ω] :
    (MulAction.toPermHom G Ω).ker.index ∣ (Nat.card Ω)! := by
  rw [Subgroup.index_ker, ← Nat.card_perm]
  exact Subgroup.card_subgroup_dvd_card _

/-- `g` fixes `xH` exactly when `x⁻¹ g x ∈ H`, so the kernel on the left cosets is the core. -/
theorem ker_eq_core (H : Subgroup G) : (MulAction.toPermHom G (G ⧸ H)).ker = core H := by
  ext g
  rw [mem_core, MonoidHom.mem_ker]
  constructor
  · intro h x
    have hx : g • (x : G ⧸ H) = x := by
      have := congrArg (fun σ : Equiv.Perm (G ⧸ H) => σ (x : G ⧸ H)) h
      simpa using this
    have := QuotientGroup.eq.mp (hx.symm.trans (MulAction.Quotient.smul_coe H g x))
    simpa [mul_assoc] using this
  · intro h
    ext q
    induction q using QuotientGroup.induction_on with
    | H x =>
      change g • (x : G ⧸ H) = x
      rw [MulAction.Quotient.smul_coe]
      refine (QuotientGroup.eq.mpr ?_).symm
      simpa [mul_assoc] using h x

/-- `grp.order.finite-index-sublattice.proof-kernel-of-the-action-on-cosets`.
The core is computed to be the kernel of the action of `G` on the `n` left cosets of `H`; its index is
the order of the image, a subgroup of a group of order `n!`. The tower law gives the divisor `n`. -/
theorem core_index_divides_factorial (H : Subgroup G) (n : ℕ) (hn : n ≠ 0) (hH : H.index = n) :
    (core H).Normal ∧ core H ≤ H ∧ (core H).index ≠ 0 ∧ n ∣ (core H).index ∧
      (core H).index ∣ n ! := by
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by change H.index ≠ 0; rwa [hH])
  have hle : core H ≤ H := core_le H
  have hfac : (core H).index ∣ n ! := by
    rw [← ker_eq_core, ← hH]
    exact index_ker_dvd_factorial (G ⧸ H)
  have h0 : (core H).index ≠ 0 := fun h => n.factorial_ne_zero (by simpa [h] using hfac)
  refine ⟨?_, hle, h0, hH ▸ (index_of_larger hle h0).2, hfac⟩
  rw [← ker_eq_core]
  exact MonoidHom.normal_ker _

/-- `grp.order.finitely-many-subgroups.proof-finite-union-of-finite-cyclic-subgroups`.
An element `g` of infinite order would make `m ↦ ⟨g ^ m⟩`, for `m ≥ 1`, an injection of an infinite set
into the set of subgroups. So all cyclic subgroups are finite, and `G` is the union of the finitely
many of them. -/
theorem finite_of_finitely_many_subgroups :
    (Finite (Subgroup G) → Finite G) ∧ (Finite G ↔ Finite (Subgroup G)) := by
  have key : Finite (Subgroup G) → Finite G := by
    intro hfin
    have order : ∀ g : G, IsOfFinOrder g := by
      intro g
      by_contra hg
      have hinj := injective_zpow_iff_not_isOfFinOrder.mpr hg
      have step : ∀ m m' : ℕ, m < m' →
          zpowers (g ^ (m + 1)) ≠ zpowers (g ^ (m' + 1)) := by
        intro m m' hlt he
        have hmem : g ^ (m + 1) ∈ zpowers (g ^ (m' + 1)) := he ▸ mem_zpowers _
        obtain ⟨t, ht⟩ := mem_zpowers_iff.mp hmem
        have ht' : g ^ (((m' : ℤ) + 1) * t) = g ^ ((m : ℤ) + 1) := by
          rw [zpow_mul]
          exact_mod_cast ht
        have e : ((m' : ℤ) + 1) * t = (m : ℤ) + 1 := hinj ht'
        have hd : ((m' : ℤ) + 1) ∣ (m : ℤ) + 1 := ⟨t, e.symm⟩
        have := Int.le_of_dvd (by omega) hd
        omega
      have : Function.Injective fun m : ℕ => zpowers (g ^ (m + 1)) := by
        intro m m' he
        rcases lt_trichotomy m m' with h | h | h
        · exact absurd he (step m m' h)
        · exact h
        · exact absurd he.symm (step m' m h)
      exact not_finite_iff_infinite.mpr (Infinite.of_injective _ this) hfin
    have union : (Set.univ : Set G) =
        ⋃₀ (Set.range fun g : G => ((zpowers g : Subgroup G) : Set G)) := by
      refine (Set.eq_univ_of_forall fun g => ?_).symm
      exact ⟨_, ⟨g, rfl⟩, mem_zpowers g⟩
    have few : (Set.range fun g : G => ((zpowers g : Subgroup G) : Set G)).Finite := by
      refine (Set.finite_range fun K : Subgroup G => (K : Set G)).subset ?_
      rintro _ ⟨g, rfl⟩
      exact ⟨zpowers g, rfl⟩
    rw [← Set.finite_univ_iff, union]
    refine few.sUnion ?_
    rintro _ ⟨g, rfl⟩
    exact finite_zpowers.mpr (order g)
  refine ⟨key, fun h => ?_, key⟩
  exact Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective

end Arche.Lessons.GroupProofs.Order.FiniteIndexSubgroups
