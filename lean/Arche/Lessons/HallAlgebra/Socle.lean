import Arche.Lessons.HallAlgebra.Types
import Arche.Lessons.HallAlgebra.Flags
import Mathlib.Algebra.Module.ZMod

/-!
# Subgroups in the socle

Step 3 of the proof on Hall polynomials: the number `G^κ_{(1ʳ) μ}(p)` is a polynomial in `p`.
-/

namespace Arche.Lessons.HallAlgebra.Socle

open Shared Types Module TauCeti TauCeti.FinAbPGroupClass

section
variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M]

/-- The space `M[p]`. -/
abbrev Soc (p : ℕ) (M : Type) [AddCommGroup M] := tor p M 1

noncomputable instance : Module (ZMod p) (Soc p M) :=
  AddCommGroup.zmodModule fun x => Subtype.ext (by
    have h : p ^ 1 • (x : M) = 0 := x.2
    rwa [pow_one] at h)

/-- The subgroup `pⁱM`. -/
def mulPow (p : ℕ) (M : Type) [AddCommGroup M] (i : ℕ) : AddSubgroup M :=
  (nsmulAddMonoidHom (p ^ i) : M →+ M).range

/-- The subspace `S_{i+1} = M[p] ∩ pⁱM`. -/
noncomputable def flag (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] (i : ℕ) :
    Submodule (ZMod p) (Soc p M) :=
  AddSubgroup.toZModSubmodule p ((mulPow p M i).addSubgroupOf (tor p M 1))

theorem mem_flag {i : ℕ} {x : Soc p M} : x ∈ flag p M i ↔ ∃ y : M, p ^ i • y = x := Iff.rfl

theorem flag_zero : flag p M 0 = ⊤ :=
  Submodule.eq_top_iff'.2 fun x => mem_flag.2 ⟨x, by simp⟩

theorem flag_anti : Antitone (flag p M) := fun i j h x hx => by
  obtain ⟨y, hy⟩ := mem_flag.1 hx
  exact mem_flag.2 ⟨p ^ (j - i) • y, by rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' h, hy]⟩

variable [Finite M] (hM : IsAddPGroup p M)

theorem card_submodule (L : Submodule (ZMod p) (Soc p M)) :
    Nat.card L = p ^ finrank (ZMod p) L := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

include hM

/-- `dim S_{i+1} = κ'_{i+1}`: multiplication by `pⁱ` maps `M[pⁱ⁺¹]` onto `M[p] ∩ pⁱM` with the
kernel `M[pⁱ]`. -/
theorem finrank_flag (i : ℕ) : finrank (ZMod p) (flag p M i) = c (ty p M) i := by
  let f : tor p M (i + 1) →+ Soc p M :=
    { toFun := fun x => ⟨p ^ i • (x : M), by
        rw [mem_tor, ← mul_smul, ← pow_add, add_comm]; exact x.2⟩
      map_zero' := Subtype.ext (smul_zero _)
      map_add' := fun x y => Subtype.ext (smul_add _ _ _) }
  have hr : Nat.card f.range = Nat.card (flag p M i) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    rw [mem_flag]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
    · rintro ⟨y, hy⟩
      refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
      rw [mem_tor, add_comm, pow_add, mul_smul, hy]
      exact x.2
  have hk : Nat.card f.ker = Nat.card (tor p M i) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
        invFun := fun x => ⟨⟨x.1, by
          rw [mem_tor, pow_succ', mul_smul, show p ^ i • (x : M) = 0 from x.2, smul_zero]⟩,
          Subtype.ext x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h := AddSubgroup.card_ker_mul_card_range f
  rw [hr, hk, card_tor hM, card_tor hM, card_submodule, ← pow_add, S_succ] at h
  exact Nat.add_left_cancel (Nat.pow_right_injective hp.out.two_le h)

/-- `|pⁱ(M/N)| = |pⁱM| / |N ∩ pⁱM|`, where `N` is a subspace of `M[p]`, for the exponents of `p`. -/
theorem quotient_formula (L : Submodule (ZMod p) (Soc p M)) (i : ℕ) :
    (ty p M).1 - S (ty p M) i =
      ((ty p (M ⧸ L.toAddSubgroup.map (tor p M 1).subtype)).1 -
        S (ty p (M ⧸ L.toAddSubgroup.map (tor p M 1).subtype)) i) +
        finrank (ZMod p) ↥(L ⊓ flag p M i) := by
  let N : AddSubgroup M := L.toAddSubgroup.map (tor p M 1).subtype
  change _ = ((ty p (M ⧸ N)).1 - S (ty p (M ⧸ N)) i) + _
  let f : mulPow p M i →+ M ⧸ N := (QuotientAddGroup.mk' N).comp (mulPow p M i).subtype
  have hr : f.range = mulPow p (M ⧸ N) i := by
    ext x
    constructor
    · rintro ⟨⟨_, y, rfl⟩, rfl⟩
      exact ⟨(y : M ⧸ N), (QuotientAddGroup.mk_nsmul N y (p ^ i)).symm⟩
    · rintro ⟨y, rfl⟩
      induction y using QuotientAddGroup.induction_on with | H y => ?_
      exact ⟨⟨_, y, rfl⟩, QuotientAddGroup.mk_nsmul N y (p ^ i)⟩
  have hk : Nat.card f.ker = p ^ finrank (ZMod p) ↥(L ⊓ flag p M i) := by
    rw [← card_submodule]
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨⟨x.1.1, mem_flag.1 x.2.2⟩,
      (QuotientAddGroup.eq_zero_iff _).2 ⟨x.1, x.2.1, rfl⟩⟩) ⟨fun x y h => ?_, fun x => ?_⟩)
    · exact Subtype.ext (Subtype.ext (congrArg (fun z => (z.1.1 : M)) h))
    · obtain ⟨y, hy, hyx⟩ := (QuotientAddGroup.eq_zero_iff (x.1.1 : M)).1 x.2
      have hyx' : (y : M) = x.1.1 := hyx
      refine ⟨⟨y, hy, mem_flag.2 ?_⟩, Subtype.ext (Subtype.ext hyx')⟩
      rw [hyx']; exact x.1.2
  have h := AddSubgroup.card_ker_mul_card_range f
  rw [hr, hk] at h
  have h1 := card_range hM i
  have h2 := card_range (pquot hM N) i
  change Nat.card (mulPow p M i) * _ = _ at h1
  change Nat.card (mulPow p (M ⧸ N) i) * _ = _ at h2
  have h3 := S_le (ty p M) i
  have h4 := S_le (ty p (M ⧸ N)) i
  have e1 : Nat.card (mulPow p M i) = p ^ ((ty p M).1 - S (ty p M) i) := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos (S (ty p M) i)) ?_
    rw [h1, ← pow_add, Nat.sub_add_cancel h3]
  have e2 : Nat.card (mulPow p (M ⧸ N) i) = p ^ ((ty p (M ⧸ N)).1 - S (ty p (M ⧸ N)) i) := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos (S (ty p (M ⧸ N)) i)) ?_
    rw [h2, ← pow_add, Nat.sub_add_cancel h4]
  rw [e1, e2, ← pow_add] at h
  rw [← Nat.pow_right_injective hp.out.two_le h, add_comm]

/-- The quotient `M / N` has the type `μ` and `N` has the type `(1ʳ)` exactly if the numbers
`d_i = dim (N ∩ S_i)` form one particular sequence, which does not depend on `p`. -/
theorem type_iff (L : Submodule (ZMod p) (Soc p M)) (r : ℕ) (μ : Par) :
    (ty p (L.toAddSubgroup.map (tor p M 1).subtype) = elem r ∧
      ty p (M ⧸ L.toAddSubgroup.map (tor p M 1).subtype) = μ) ↔
    (ty p M).1 = μ.1 + r ∧ ∀ i, (ty p M).1 - S (ty p M) i =
      (μ.1 - S μ i) + finrank (ZMod p) ↥(L ⊓ flag p M i) := by
  have hq := quotient_formula hM L
  have hN : Nat.card (L.toAddSubgroup.map (tor p M 1).subtype) = p ^ finrank (ZMod p) L := by
    rw [← card_submodule]
    exact (Nat.card_congr (L.toAddSubgroup.equivMapOfInjective _
      (AddSubgroup.subtype_injective _)).toEquiv).symm
  have h0 := hq 0
  rw [S_zero, S_zero, flag_zero, inf_top_eq, Nat.sub_zero, Nat.sub_zero] at h0
  have hel : ty p (L.toAddSubgroup.map (tor p M 1).subtype) = elem r ↔ finrank (ZMod p) L = r := by
    rw [ty_eq_elem_iff (psub hM _), hN]
    constructor
    · exact fun h => Nat.pow_right_injective hp.out.two_le h.2
    · rintro rfl
      refine ⟨?_, rfl⟩
      rintro ⟨_, y, _, rfl⟩
      have h : p ^ 1 • (y : M) = 0 := y.2
      rw [pow_one] at h
      exact Subtype.ext h
  rw [hel]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h2] at hq h0
    exact ⟨by rw [h0, h1], hq⟩
  · rintro ⟨h1, h2⟩
    have h3 := h2 0
    rw [S_zero, S_zero, flag_zero, inf_top_eq, Nat.sub_zero, Nat.sub_zero] at h3
    refine ⟨by omega, S_inj fun i => ?_⟩
    have h4 := hq i
    have h5 := h2 i
    have h6 := S_le μ i
    have h7 := S_le (ty p (M ⧸ L.toAddSubgroup.map (tor p M 1).subtype)) i
    omega

end

/-- Step 3. For all partitions `κ, μ` and all `r` there is a polynomial `f` with integer
coefficients such that `G^κ_{(1ʳ) μ}(p) = f(p)` for all `p`. -/
theorem socle_polynomial (κ μ : Par) (r : ℕ) : ∃ f : Polynomial ℤ, ∀ (p : ℕ) [Fact p.Prime],
    (hallNumber p κ (elem r) μ : ℤ) = f.eval (p : ℤ) := by
  obtain ⟨f, hf⟩ := Flags.flag_polynomial κ.1 (c κ)
    fun i => (κ.1 - S κ i) - (μ.1 - S μ i)
  by_cases h : κ.1 = μ.1 + r ∧ ∀ i, μ.1 - S μ i ≤ κ.1 - S κ i
  · refine ⟨f, fun p _ => ?_⟩
    have hM := pgroup_toGroup (p := p) κ
    have hs := finrank_flag hM
    rw [ty_toGroup] at hs
    have hbot : flag p (toGroup p κ) κ.1 = ⊥ :=
      Submodule.finrank_eq_zero.1 ((hs _).trans (c_top κ le_rfl))
    rw [← hf p (Soc p (toGroup p κ)) (flag p (toGroup p κ)) flag_zero flag_anti hbot hs]
    congr 1
    symm
    refine Nat.card_congr (Equiv.ofBijective
      (fun L => ⟨L.1.toAddSubgroup.map (tor p (toGroup p κ) 1).subtype, ?_⟩)
      ⟨fun L L' hL => ?_, fun N => ?_⟩)
    · rw [← ty_eq_iff (psub hM _), ← ty_eq_iff (pquot hM _), type_iff hM, ty_toGroup]
      refine ⟨h.1, fun i => ?_⟩
      rw [L.2 i, Nat.add_sub_cancel' (h.2 i)]
    · have h1 := AddSubgroup.map_injective (AddSubgroup.subtype_injective _)
        (congrArg Subtype.val hL)
      exact Subtype.ext (Submodule.toAddSubgroup_injective h1)
    · obtain ⟨N, hN⟩ := N
      have hN' := hN
      rw [← ty_eq_iff (psub hM _), ← ty_eq_iff (pquot hM _)] at hN'
      -- `N` is a subspace of `M[p]`
      have hle : N ≤ tor p (toGroup p κ) 1 := fun x hx => by
        have := ((ty_eq_elem_iff (psub hM N) r).1 hN'.1).1 ⟨x, hx⟩
        rw [mem_tor, pow_one]
        exact congrArg Subtype.val this
      let L := AddSubgroup.toZModSubmodule p (N.addSubgroupOf (tor p (toGroup p κ) 1))
      have hL : L.toAddSubgroup.map (tor p (toGroup p κ) 1).subtype = N :=
        AddSubgroup.map_addSubgroupOf_eq_of_le hle
      refine ⟨⟨L, fun i => ?_⟩, Subtype.ext hL⟩
      rw [← hL, type_iff hM, ty_toGroup] at hN'
      rw [hN'.2 i, Nat.add_sub_cancel_left]
  · -- the numbers do not satisfy the conditions, and there is no such subgroup
    refine ⟨0, fun p _ => ?_⟩
    have hM := pgroup_toGroup (p := p) κ
    rw [Polynomial.eval_zero, Nat.cast_eq_zero]
    refine @Nat.card_of_isEmpty _ ⟨fun N => h ?_⟩
    obtain ⟨N, hN⟩ := N
    rw [← ty_eq_iff (psub hM _), ← ty_eq_iff (pquot hM _)] at hN
    have hle : N ≤ tor p (toGroup p κ) 1 := fun x hx => by
      have := ((ty_eq_elem_iff (psub hM N) r).1 hN.1).1 ⟨x, hx⟩
      rw [mem_tor, pow_one]
      exact congrArg Subtype.val this
    let L := AddSubgroup.toZModSubmodule p (N.addSubgroupOf (tor p (toGroup p κ) 1))
    have hL : L.toAddSubgroup.map (tor p (toGroup p κ) 1).subtype = N :=
      AddSubgroup.map_addSubgroupOf_eq_of_le hle
    rw [← hL, type_iff hM, ty_toGroup] at hN
    exact ⟨hN.1, fun i => by rw [hN.2 i]; exact Nat.le_add_right _ _⟩

end Arche.Lessons.HallAlgebra.Socle
