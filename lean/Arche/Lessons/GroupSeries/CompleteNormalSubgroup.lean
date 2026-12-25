import Arche.Lessons.GroupSeries.Defs
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

/-!
A normal subgroup `N` with trivial centre, all of whose automorphisms are inner, is a direct factor
with complement `C_G(N)`. Two proofs: each element is corrected by an element of `N`, and the
projection onto `N` is built.
-/

namespace Arche.Lessons.GroupSeries.CompleteNormalSubgroup

open Arche.Lessons.GroupSeries.Defs

variable {G : Type*} [Group G] {N : Subgroup G}

/-- Two elements of `N` that act on `N` in the same way are equal, when `Z(N) = 1`. -/
theorem eq_of_conj_eq (hZ : Subgroup.center N = ⊥) {n n' : N}
    (h : MulAut.conj n = MulAut.conj n') : n = n' := by
  have hc : n'⁻¹ * n ∈ Subgroup.center N := Subgroup.mem_center_iff.2 fun x => by
    have hx : n * x * n⁻¹ = n' * x * n'⁻¹ := by
      simpa only [MulAut.conj_apply] using DFunLike.congr_fun h x
    calc x * (n'⁻¹ * n) = n'⁻¹ * (n' * x * n'⁻¹) * n := by group
      _ = n'⁻¹ * (n * x * n⁻¹) * n := by rw [hx]
      _ = n'⁻¹ * n * x := by group
  rw [hZ, Subgroup.mem_bot] at hc
  exact (inv_mul_eq_one.1 hc).symm

/-- `C_G(N)` is the kernel of the action of `G` on `N` by conjugation. -/
theorem ker_conjNormal [N.Normal] :
    (MulAut.conjNormal : G →* MulAut N).ker = Subgroup.centralizer (N : Set G) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
  constructor
  · intro h x hx
    have := congrArg Subtype.val (DFunLike.congr_fun h (⟨x, hx⟩ : N))
    rw [MulAut.conjNormal_apply] at this
    exact (mul_inv_eq_iff_eq_mul.1 this).symm
  · intro h
    refine MulEquiv.ext fun x => Subtype.ext ?_
    rw [MulAut.conjNormal_apply]
    exact mul_inv_eq_iff_eq_mul.2 (h x x.2).symm

/-- grp.series.complete-normal-subgroup-is-a-direct-factor.proof-every-conjugation-is-inner-on-n -/
theorem direct_factor_by_correction (hN : N.Normal) (hZ : Subgroup.center N = ⊥)
    (hI : ∀ φ : MulAut N, ∃ n : N, ∀ x, φ x = n * x * n⁻¹) :
    IsDirectProduct N (Subgroup.centralizer (N : Set G)) ∧
      ∀ K : Subgroup G, IsDirectProduct N K → K = Subgroup.centralizer (N : Set G) := by
  have hC : (Subgroup.centralizer (N : Set G)).Normal := ker_conjNormal (N := N) ▸ inferInstance
  have hinf : N ⊓ Subgroup.centralizer (N : Set G) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun x ⟨hx, hx'⟩ => ?_
    have : (⟨x, hx⟩ : N) ∈ Subgroup.center N := Subgroup.mem_center_iff.2 fun y =>
      Subtype.ext (Subgroup.mem_centralizer_iff.1 hx' y y.2)
    rw [hZ, Subgroup.mem_bot] at this
    exact congrArg Subtype.val this
  refine ⟨⟨hN, hC, ?_, hinf⟩, fun K hK => ?_⟩
  · refine (Subgroup.eq_top_iff' _).2 fun g => ?_
    obtain ⟨n, hn⟩ := hI (MulAut.conjNormal g)
    have hc : (n : G)⁻¹ * g ∈ Subgroup.centralizer (N : Set G) :=
      Subgroup.mem_centralizer_iff.2 fun x hx => by
        have h := congrArg Subtype.val (hn ⟨x, hx⟩)
        rw [MulAut.conjNormal_apply] at h
        have h' : g * x * g⁻¹ = n * x * (n : G)⁻¹ := h
        calc x * ((n : G)⁻¹ * g) = (n : G)⁻¹ * (n * x * (n : G)⁻¹) * g := by group
          _ = (n : G)⁻¹ * (g * x * g⁻¹) * g := by rw [h']
          _ = (n : G)⁻¹ * g * x := by group
    rw [← mul_inv_cancel_left (n : G) g]
    exact mul_mem (Subgroup.mem_sup_left n.2) (Subgroup.mem_sup_right hc)
  · obtain ⟨-, hKn, hs, hi⟩ := hK
    -- elements of `K` commute with elements of `N`
    have hle : K ≤ Subgroup.centralizer (N : Set G) := fun k hk =>
      Subgroup.mem_centralizer_iff.2 fun x hx =>
        Subgroup.commute_of_normal_of_disjoint N K hN hKn (disjoint_iff.2 hi) x k hx hk
    -- Dedekind: `C = K(N ∩ C) = K`
    refine le_antisymm hle fun c hc => ?_
    obtain ⟨n, hn, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (hs ▸ Subgroup.mem_top c)
    have h1 : n ∈ N ⊓ Subgroup.centralizer (N : Set G) :=
      ⟨hn, (Subgroup.mul_mem_cancel_right _ (hle hk)).1 hc⟩
    rw [hinf, Subgroup.mem_bot] at h1
    rwa [h1, one_mul]

/-- grp.series.complete-normal-subgroup-is-a-direct-factor.proof-build-the-retraction. The second
part records the construction: a homomorphism onto `N` that fixes `N` and has kernel `C_G(N)`. -/
theorem direct_factor_by_retraction (hN : N.Normal) (hZ : Subgroup.center N = ⊥)
    (hI : ∀ φ : MulAut N, ∃ n : N, ∀ x, φ x = n * x * n⁻¹) :
    IsDirectProduct N (Subgroup.centralizer (N : Set G)) ∧
      ∃ ρ : G →* N, (∀ n : N, ρ n = n) ∧ (∀ (g : G) (x : N), g * x * g⁻¹ = ρ g * x * (ρ g : G)⁻¹) ∧
        ρ.ker = Subgroup.centralizer (N : Set G) := by
  have hI' (g : G) : ∃ n : N, MulAut.conjNormal g = MulAut.conj n :=
    (hI (MulAut.conjNormal g)).imp fun n h => MulEquiv.ext h
  choose r hr using hI'
  -- the rule is a homomorphism, by uniqueness
  let ρ : G →* N := MonoidHom.mk' r fun g h => eq_of_conj_eq hZ (by
    rw [← hr, map_mul, map_mul, hr, hr])
  have hfix (n : N) : ρ n = n := eq_of_conj_eq hZ ((hr n).symm.trans
    (MulEquiv.ext fun x => Subtype.ext (MulAut.conjNormal_apply _ _)))
  have hker : ρ.ker = Subgroup.centralizer (N : Set G) := by
    rw [← ker_conjNormal]
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hr]
    exact ⟨fun h => by rw [show r g = 1 from h, map_one],
      fun h => eq_of_conj_eq hZ (h.trans (map_one _).symm)⟩
  refine ⟨?_, ρ, hfix, fun g x => ?_, hker⟩
  · -- a retraction onto a normal subgroup splits off its kernel
    rw [← hker]
    refine ⟨hN, inferInstance, (Subgroup.eq_top_iff' _).2 fun g => ?_,
      (Subgroup.eq_bot_iff_forall _).2 fun x ⟨hx, hx'⟩ => ?_⟩
    · rw [← mul_inv_cancel_left (ρ g : G) g]
      refine mul_mem (Subgroup.mem_sup_left (ρ g).2) (Subgroup.mem_sup_right ?_)
      rw [MonoidHom.mem_ker, map_mul, map_inv, hfix, inv_mul_cancel]
    · exact congrArg Subtype.val ((hfix ⟨x, hx⟩).symm.trans hx')
  · have := congrArg Subtype.val (DFunLike.congr_fun (hr g) x)
    rwa [MulAut.conjNormal_apply] at this

end Arche.Lessons.GroupSeries.CompleteNormalSubgroup
