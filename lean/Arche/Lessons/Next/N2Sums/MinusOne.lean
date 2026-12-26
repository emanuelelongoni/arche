import Arche.Lessons.HallAlgebra.Algebra
import Arche.Lessons.HallAlgebra.Socle

/-!
# A Hall polynomial with a negative coefficient

The number of subgroups `N` of `ℤ/p³ ⊕ ℤ/p² ⊕ ℤ/p` such that `N` and the quotient are both
isomorphic to `ℤ/p² ⊕ ℤ/p` is `2p² + p - 1`. It is calculated in Hall's algebra.
-/

namespace Arche.Lessons.Next.N2Sums.MinusOne

open HallAlgebra HallAlgebra.Shared HallAlgebra.Types HallAlgebra.Socle HallAlgebra.Algebra
open Module TauCeti TauCeti.FinAbPGroupClass
open scoped Classical

attribute [local instance 2000] Fintype.ofFinite

variable {p : ℕ} [hp : Fact p.Prime]

/-- The partition with the given parts. -/
def pt (m : Multiset ℕ) (h : ∀ {i}, i ∈ m → 0 < i := by decide) : Par := ⟨m.sum, ⟨m, h, rfl⟩⟩

abbrev P2 : Par := pt {2}
abbrev P21 : Par := pt {2, 1}
abbrev P22 : Par := pt {2, 2}
abbrev P31 : Par := pt {3, 1}
abbrev P211 : Par := pt {2, 1, 1}
abbrev P321 : Par := pt {3, 2, 1}

theorem S2 (i : ℕ) : S P2 i = min i 2 := by
  change (Multiset.map (min i) {2}).sum = _
  simp
theorem S21 (i : ℕ) : S P21 i = min i 2 + min i 1 := by
  change (Multiset.map (min i) {2, 1}).sum = _
  simp
theorem S22 (i : ℕ) : S P22 i = min i 2 + min i 2 := by
  change (Multiset.map (min i) {2, 2}).sum = _
  simp
theorem S31 (i : ℕ) : S P31 i = min i 3 + min i 1 := by
  change (Multiset.map (min i) {3, 1}).sum = _
  simp
theorem S211 (i : ℕ) : S P211 i = min i 2 + (min i 1 + min i 1) := by
  change (Multiset.map (min i) {2, 1, 1}).sum = _
  simp
theorem S321 (i : ℕ) : S P321 i = min i 3 + (min i 2 + min i 1) := by
  change (Multiset.map (min i) {3, 2, 1}).sum = _
  simp
theorem D2 (i : ℕ) : P2.1 - S P2 i = 2 - (min i 2) := by rw [S2]; rfl
theorem D21 (i : ℕ) : P21.1 - S P21 i = 3 - (min i 2 + min i 1) := by rw [S21]; rfl
theorem D22 (i : ℕ) : P22.1 - S P22 i = 4 - (min i 2 + min i 2) := by rw [S22]; rfl
theorem D31 (i : ℕ) : P31.1 - S P31 i = 4 - (min i 3 + min i 1) := by rw [S31]; rfl
theorem D211 (i : ℕ) : P211.1 - S P211 i = 4 - (min i 2 + (min i 1 + min i 1)) := by rw [S211]; rfl
theorem D321 (i : ℕ) : P321.1 - S P321 i = 6 - (min i 3 + (min i 2 + min i 1)) := by rw [S321]; rfl
theorem Del (r i : ℕ) : (elem r).1 - S (elem r) i = r - r * min i 1 := by rw [S_elem]; rfl

section General

/-- The elements killed by `p` in the group of type `κ`. -/
abbrev V (p : ℕ) (κ : Par) := Soc p (toGroup p κ)

/-- `S_{i+1}`, the elements killed by `p` in `pⁱM`. -/
noncomputable abbrev F (p : ℕ) [Fact p.Prime] (κ : Par) (i : ℕ) : Submodule (ZMod p) (V p κ) :=
  flag p (toGroup p κ) i

/-- The type of the quotient of the group of type `κ` by a subspace `L` of the elements killed by
`p`. -/
noncomputable def qt {κ : Par} (L : Submodule (ZMod p) (V p κ)) : Par :=
  ty p (toGroup p κ ⧸ L.toAddSubgroup.map (tor p (toGroup p κ) 1).subtype)

theorem dimF (κ : Par) (i : ℕ) : finrank (ZMod p) (F p κ i) = S κ (i + 1) - S κ i := by
  have h := finrank_flag (pgroup_toGroup (p := p) κ) i
  rw [ty_toGroup] at h
  rw [h, S_succ, Nat.add_sub_cancel_left]

theorem dimV (κ : Par) : finrank (ZMod p) (V p κ) = S κ 1 := by
  have h := dimF (p := p) κ 0
  rw [S_zero, F, flag_zero, finrank_top] at h
  exact h

theorem type_iff' {κ : Par} (L : Submodule (ZMod p) (V p κ)) {r : ℕ} (hL : finrank (ZMod p) L = r)
    (μ : Par) : qt L = μ ↔ κ.1 = μ.1 + r ∧
      ∀ i, κ.1 - S κ i = (μ.1 - S μ i) + finrank (ZMod p) ↥(L ⊓ F p κ i) := by
  have hM := pgroup_toGroup (p := p) κ
  have h := type_iff hM L r μ
  rw [ty_toGroup] at h
  rw [← h]
  refine (and_iff_right ((ty_eq_elem_iff (psub hM _) r).2 ⟨?_, ?_⟩)).symm
  · rintro ⟨_, y, _, rfl⟩
    have h : p ^ 1 • (y : toGroup p κ) = 0 := y.2
    rw [pow_one] at h
    exact Subtype.ext h
  · rw [← hL, ← card_submodule]
    exact (Nat.card_congr (L.toAddSubgroup.equivMapOfInjective _
      (AddSubgroup.subtype_injective _)).toEquiv).symm

/-- In a product `e_r x` one chooses first a subspace of dimension `r` of the elements killed by
`p`, and goes on in the quotient. -/
theorem coeff_e_mul (κ : Par) (r : ℕ) (x : H p) : coeff p κ (u p (elem r) * x) =
    ∑ L : Submodule (ZMod p) (V p κ),
      if finrank (ZMod p) L = r then coeff p (qt L) x else 0 := by
  have hM := pgroup_toGroup (p := p) κ
  have h := coeff_u_mul hM (elem r) x
  rw [ty_toGroup] at h
  rw [mul_eq, h, ← Finset.sum_filter, ← Finset.sum_filter]
  have key (L : Submodule (ZMod p) (V p κ)) :
      ty p (L.toAddSubgroup.map (tor p (toGroup p κ) 1).subtype) = elem r ↔
        finrank (ZMod p) L = r := by
    have hc : Nat.card (L.toAddSubgroup.map (tor p (toGroup p κ) 1).subtype) =
        p ^ finrank (ZMod p) L := by
      rw [← card_submodule]
      exact (Nat.card_congr (L.toAddSubgroup.equivMapOfInjective _
        (AddSubgroup.subtype_injective _)).toEquiv).symm
    rw [ty_eq_elem_iff (psub hM _), hc]
    refine ⟨fun h => Nat.pow_right_injective hp.out.two_le h.2, ?_⟩
    rintro rfl
    refine ⟨?_, rfl⟩
    rintro ⟨_, y, _, rfl⟩
    have h : p ^ 1 • (y : toGroup p κ) = 0 := y.2
    rw [pow_one] at h
    exact Subtype.ext h
  refine (Finset.sum_bij
    (fun L _ => L.toAddSubgroup.map (tor p (toGroup p κ) 1).subtype) (fun L hL => ?_)
    (fun L _ L' _ h => Submodule.toAddSubgroup_injective
      (AddSubgroup.map_injective (AddSubgroup.subtype_injective _) h)) (fun N hN => ?_)
    fun _ _ => rfl).symm
  · rw [Finset.mem_filter] at hL ⊢
    exact ⟨Finset.mem_univ _, (key L).2 hL.2⟩
  · have hN := (Finset.mem_filter.1 hN).2
    have hle : N ≤ tor p (toGroup p κ) 1 := fun x hx => by
      have := ((ty_eq_elem_iff (psub hM N) r).1 hN).1 ⟨x, hx⟩
      rw [mem_tor, pow_one]
      exact congrArg Subtype.val this
    let L := AddSubgroup.toZModSubmodule p (N.addSubgroupOf (tor p (toGroup p κ) 1))
    have hL : L.toAddSubgroup.map (tor p (toGroup p κ) 1).subtype = N :=
      AddSubgroup.map_addSubgroupOf_eq_of_le hle
    refine ⟨L, Finset.mem_filter.2 ⟨Finset.mem_univ _, (key L).1 ?_⟩, hL⟩
    rw [hL]; exact hN

/-- If `r` is the dimension of the whole space, there is one choice. -/
theorem coeff_top {κ μ : Par} {r : ℕ} (hr : S κ 1 = r) (size : κ.1 = μ.1 + r)
    (h : ∀ i, κ.1 - S κ i = (μ.1 - S μ i) + (S κ (i + 1) - S κ i)) (x : H p) :
    coeff p κ (u p (elem r) * x) = coeff p μ x := by
  have top : finrank (ZMod p) (⊤ : Submodule (ZMod p) (V p κ)) = r := by
    rw [finrank_top, dimV, hr]
  rw [coeff_e_mul, Finset.sum_eq_single ⊤]
  · rw [ite_eq_left top, (type_iff' ⊤ top μ).2 ⟨size, fun i => by rw [top_inf_eq, dimF, h i]⟩]
  · intro L _ hL
    refine ite_eq_right fun e => hL ?_
    exact Submodule.eq_top_of_finrank_eq (by rw [e, dimV, hr])
  · simp

theorem sum_boole_card {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    ∑ i, (if P i then (1 : ℤ) else 0) = Nat.card {i // P i} := by
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem lines (κ : Par) (k : ℕ) :
    Nat.card {L : Submodule (ZMod p) (V p κ) // finrank (ZMod p) L = k} =
      gaussianBinomial p (S κ 1) k := by
  rw [card_submodule_finrank_eq_gaussianBinomial, ZMod.card, dimV]

end General

omit hp in
theorem g21 : gaussianBinomial p 2 1 = p + 1 := by
  simp [gaussianBinomial_succ_succ, gaussianBinomial_zero_right, add_comm]

omit hp in
theorem g31 : gaussianBinomial p 3 1 = p ^ 2 + p + 1 := by
  simp [gaussianBinomial_succ_succ, gaussianBinomial_zero_right]
  ring

/-! ### The product `e₁e₂` -/

/-- A partition of `3` with the given beginning is `(1,1,1)` or `(2,1)`. -/
theorem size_three {κ : Par} (h3 : κ.1 = 3) (h1 : 2 ≤ S κ 1) : κ = elem 3 ∨ κ = P21 := by
  have a0 := S_zero κ
  have hle := S_le κ
  have hmono (i) : S κ i ≤ S κ (i + 1) := by rw [S_succ]; exact Nat.le_add_right _ _
  have hge (i) : S κ 1 ≤ S κ (i + 1) := monotone_nat_of_le_succ hmono (by omega)
  have htop (i) (hi : 3 ≤ i) : S κ i = 3 := by rw [S_top κ (h3 ▸ hi), h3]
  by_cases h : S κ 1 = 3
  · refine Or.inl (S_inj fun i => ?_)
    rw [S_elem]
    rcases i with _ | i
    · simpa using a0
    · have := hge i; have := hle (i + 1); omega
  · have b1 : S κ 1 = 2 := by have := hle 1; omega
    have c1 := S_succ κ 1
    have c2 := S_succ κ 2
    have anti := c_anti κ (show 1 ≤ 2 by norm_num)
    have t3 := htop 3 le_rfl
    norm_num at c1 c2
    have l2 := hle 2
    refine Or.inr (S_inj fun i => ?_)
    rw [S21]
    rcases i with _ | _ | _ | i
    · simpa using a0
    · simpa using b1
    · norm_num; omega
    · rw [htop _ (by omega)]; omega

/-- `e₁e₂ = u_{(2,1)} + (p²+p+1) e₃`. -/
theorem e1e2 : u p (elem 1) * u p (elem 2) =
    u p P21 + ((p : ℤ) ^ 2 + p + 1) • u p (elem 3) := by
  have ne : P21 ≠ elem 3 := fun h => by
    have := S21 1; rw [h, S_elem] at this; norm_num at this
  refine H_ext fun κ => ?_
  rw [map_add, map_zsmul, coeff_u, coeff_u]
  by_cases a : κ = elem 3
  · subst a
    rw [ite_eq_right ne.symm, ite_eq_left rfl, coeff_e_mul]
    have q (L : Submodule (ZMod p) (V p (elem 3))) (hL : finrank (ZMod p) L = 1) :
        qt L = elem 2 := by
      refine (type_iff' L hL _).2 ⟨rfl, fun i => ?_⟩
      rcases i with _ | i
      · rw [F, flag_zero, inf_top_eq, hL, Del, Del]; rfl
      · have z : F p (elem 3) (i + 1) = ⊥ :=
          Submodule.finrank_eq_zero.1 (by rw [dimF, S_elem, S_elem]; omega)
        rw [z, inf_bot_eq, finrank_bot, Del, Del]; omega
    have e : ∀ L : Submodule (ZMod p) (V p (elem 3)),
        (if finrank (ZMod p) L = 1 then coeff p (qt L) (u p (elem 2)) else 0) =
          if finrank (ZMod p) L = 1 then 1 else 0 := by
      intro L
      split_ifs with hL
      · rw [q L hL, coeff_u, ite_eq_left rfl]
      · rfl
    rw [Finset.sum_congr rfl fun L _ => e L, sum_boole_card, lines, S_elem]
    norm_num [g31]
  by_cases b : κ = P21
  · subst b
    rw [ite_eq_left rfl, ite_eq_right a, coeff_e_mul]
    have d1 : finrank (ZMod p) (F p P21 1) = 1 := by rw [dimF, S21, S21]; rfl
    rw [Finset.sum_eq_single (F p P21 1)]
    · rw [ite_eq_left d1, (type_iff' _ d1 (elem 2)).2 ⟨rfl, fun i => ?_⟩, coeff_u, ite_eq_left rfl]
      · simp
      · rcases i with _ | _ | i
        · rw [F, F, flag_zero, inf_top_eq, d1, D21, Del]; rfl
        · rw [zero_add, inf_idem, d1, D21, Del]; rfl
        · have z : F p P21 (i + 1 + 1) = ⊥ :=
            Submodule.finrank_eq_zero.1 (by rw [dimF, S21, S21]; omega)
          rw [z, inf_bot_eq, finrank_bot, D21, Del]; omega
    · intro L _ hL
      split_ifs with h1
      · rw [coeff_u, ite_eq_right]
        intro h2
        have h3 := ((type_iff' L h1 _).1 h2).2 1
        rw [D21, Del] at h3
        norm_num at h3
        have h4 : L ⊓ F p P21 1 = L :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h1, ← h3])
        have h5 : L ⊓ F p P21 1 = F p P21 1 :=
          Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [d1, ← h3])
        exact hL (h4.symm.trans h5)
      · rfl
    · simp
  · rw [ite_eq_right b, ite_eq_right a, coeff_e_mul, smul_zero, add_zero]
    refine Finset.sum_eq_zero fun L _ => ?_
    split_ifs with h1
    · rw [coeff_u, ite_eq_right]
      intro h2
      obtain ⟨h3, h4⟩ := (type_iff' L h1 _).1 h2
      have h5 := h4 1
      have h6 : finrank (ZMod p) ↥(L ⊓ F p κ 1) ≤ 1 := h1 ▸ Submodule.finrank_mono inf_le_left
      change κ.1 = 2 + 1 at h3
      rw [Del] at h5
      rcases size_three (κ := κ) (by omega) (by omega) with h | h
      exacts [a h, b h]
    · rfl

/-- The square of `u_{(2,1)}`. -/
theorem square : u p P21 * u p P21 =
    u p (elem 2) * (u p (elem 2) * (u p (elem 1) * u p (elem 1))) -
      (2 * ((p : ℤ) ^ 2 + p + 1)) • (u p (elem 3) * (u p (elem 2) * u p (elem 1))) +
      (((p : ℤ) ^ 2 + p + 1) ^ 2) • (u p (elem 3) * u p (elem 3)) := by
  have h : u p P21 = u p (elem 1) * u p (elem 2) - ((p : ℤ) ^ 2 + p + 1) • u p (elem 3) := by
    rw [e1e2, add_sub_cancel_right]
  rw [h]
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-! ### The last two products -/

/-- A chain with steps of the orders `p³, p³` would give `p²M = 0`. -/
theorem last_product : coeff p P321 (u p (elem 3) * u p (elem 3)) = 0 := by
  have hM := pgroup_toGroup (p := p) P321
  have h := coeff_u_mul hM (elem 3) (u p (elem 3))
  rw [ty_toGroup] at h
  rw [mul_eq, h]
  refine Finset.sum_eq_zero fun N _ => ?_
  split_ifs with h1
  · rw [coeff_u, ite_eq_right]
    intro h2
    have k1 := ((ty_eq_elem_iff (psub hM N) 3).1 h1).1
    have k2 := ((ty_eq_elem_iff (pquot hM N) 3).1 h2).1
    have k (x : toGroup p P321) : p ^ 2 • x = 0 := by
      have hx : p • x ∈ N := (QuotientAddGroup.eq_zero_iff _).1
        ((QuotientAddGroup.mk_nsmul N x p).trans (k2 x))
      rw [pow_two, mul_smul]
      exact congrArg Subtype.val (k1 ⟨_, hx⟩)
    have t : tor p (toGroup p P321) 2 = ⊤ := (AddSubgroup.eq_top_iff' _).2 k
    have c := card_tor hM 2
    rw [t, AddSubgroup.card_top, card_toGroup, ty_toGroup, S321] at c
    have := Nat.pow_right_injective hp.out.two_le c
    change 6 = _ at this
    norm_num at this
  · rfl

omit hp in
theorem coeff_e1 : coeff p (elem 1) (u p (elem 1)) = 1 := by rw [coeff_u, ite_eq_left rfl]

/-- In a chain with steps of the orders `p³, p², p` all members are determined. -/
theorem middle_product : coeff p P321 (u p (elem 3) * (u p (elem 2) * u p (elem 1))) = 1 := by
  rw [coeff_top (μ := P21) (by rw [S321]; rfl) rfl fun i => by
      rw [D321, S321, S321, D21]; omega,
    coeff_top (μ := elem 1) (by rw [S21]; rfl) rfl fun i => by
      rw [D21, S21, S21, Del]; omega, coeff_e1]

/-! ### The first product -/

/-- The last two steps can be made in `p + 1` ways in the type `(1,1)`. -/
theorem steps_11 : coeff p (elem 2) (u p (elem 1) * u p (elem 1)) = p + 1 := by
  have e : ∀ L : Submodule (ZMod p) (V p (elem 2)),
      (if finrank (ZMod p) L = 1 then coeff p (qt L) (u p (elem 1)) else 0) =
        if finrank (ZMod p) L = 1 then 1 else 0 := by
    intro L
    split_ifs with hL
    · rw [(type_iff' L hL (elem 1)).2 ⟨rfl, fun i => ?_⟩, coeff_e1]
      rcases i with _ | i
      · rw [F, flag_zero, inf_top_eq, hL, Del, Del]; rfl
      · have z : F p (elem 2) (i + 1) = ⊥ :=
          Submodule.finrank_eq_zero.1 (by rw [dimF, S_elem, S_elem]; omega)
        rw [z, inf_bot_eq, finrank_bot, Del, Del]; omega
    · rfl
  rw [coeff_e_mul, Finset.sum_congr rfl fun L _ => e L, sum_boole_card, lines, S_elem]
  norm_num [g21]

/-- The last two steps can be made in one way in the type `(2)`. -/
theorem steps_2 : coeff p P2 (u p (elem 1) * u p (elem 1)) = 1 := by
  rw [coeff_top (μ := elem 1) (by rw [S2]; rfl) rfl fun i => by
    rw [D2, S2, S2, Del]; omega, coeff_e1]

/-- In the type `(2,2)` there is one plane, with the quotient `(1,1)`. -/
theorem steps_22 (x : H p) : coeff p P22 (u p (elem 2) * x) = coeff p (elem 2) x :=
  coeff_top (by rw [S22]; rfl) rfl (fun i => by rw [D22, S22, S22, Del]; omega) x

/-- In the type `(3,1)` there is one plane, with the quotient `(2)`. -/
theorem steps_31 (x : H p) : coeff p P31 (u p (elem 2) * x) = coeff p P2 x :=
  coeff_top (by rw [S31]; rfl) rfl (fun i => by rw [D31, S31, S31, D2]; omega) x

/-- In the type `(2,1,1)` there are `p + 1` planes with the quotient `(1,1)`, those that contain
the line `S₂`, and `p²` with the quotient `(2)`. -/
theorem steps_211 (x : H p) : coeff p P211 (u p (elem 2) * x) =
    (p + 1) * coeff p (elem 2) x + p ^ 2 * coeff p P2 x := by
  let T := F p P211 1
  have dT : finrank (ZMod p) T = 1 := by rw [dimF, S211, S211]; rfl
  have dV : finrank (ZMod p) (V p P211) = 3 := by rw [dimV, S211]; rfl
  have z (i) : F p P211 (i + 1 + 1) = ⊥ :=
    Submodule.finrank_eq_zero.1 (by rw [dimF, S211, S211]; omega)
  have e : ∀ L : Submodule (ZMod p) (V p P211),
      (if finrank (ZMod p) L = 2 then coeff p (qt L) x else 0) =
        (if T ≤ L ∧ finrank (ZMod p) L = finrank (ZMod p) T + 1 then 1 else 0) *
            coeff p (elem 2) x +
          (if L ⊓ T = ⊥ ∧ finrank (ZMod p) L = 2 then 1 else 0) * coeff p P2 x := by
    intro L
    by_cases hL : finrank (ZMod p) L = 2
    · by_cases hT : T ≤ L
      · have h1 : L ⊓ T = T := inf_eq_right.2 hT
        have h2 : ¬ L ⊓ T = ⊥ := fun h => by
          rw [h1] at h; rw [h, finrank_bot] at dT; omega
        rw [ite_eq_left hL, ite_eq_left ⟨hT, by rw [hL, dT]⟩, ite_eq_right fun h => h2 h.1,
          (type_iff' L hL (elem 2)).2 ⟨rfl, fun i => ?_⟩]
        · ring
        · rcases i with _ | _ | i
          · rw [F, flag_zero, inf_top_eq, hL, D211, Del]; rfl
          · change _ = _ + finrank (ZMod p) ↥(L ⊓ T)
            rw [h1, dT, D211, Del]; rfl
          · rw [z, inf_bot_eq, finrank_bot, D211, Del]; omega
      · have h1 : L ⊓ T = ⊥ := by
          have h2 := Submodule.finrank_mono (inf_le_right : L ⊓ T ≤ T)
          refine Submodule.finrank_eq_zero.1 (Nat.le_zero.1 (Nat.le_of_lt_succ ?_))
          refine lt_of_le_of_ne (h2.trans dT.le) fun h => hT ?_
          rw [← Submodule.eq_of_le_of_finrank_eq (inf_le_right : L ⊓ T ≤ T) (h.trans dT.symm)]
          exact inf_le_left
        rw [ite_eq_left hL, ite_eq_right fun h => hT h.1, ite_eq_left ⟨h1, hL⟩,
          (type_iff' L hL P2).2 ⟨rfl, fun i => ?_⟩]
        · ring
        · rcases i with _ | _ | i
          · rw [F, flag_zero, inf_top_eq, hL, D211, D2]; rfl
          · change _ = _ + finrank (ZMod p) ↥(L ⊓ T)
            rw [h1, finrank_bot, D211, D2]; rfl
          · rw [z, inf_bot_eq, finrank_bot, D211, D2]; omega
    · rw [ite_eq_right hL, ite_eq_right fun h => hL (by rw [h.2, dT]), ite_eq_right fun h => hL h.2]
      ring
  rw [coeff_e_mul, Finset.sum_congr rfl fun L _ => e L, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, sum_boole_card, sum_boole_card,
    card_submodule_le_finrank_eq_gaussianBinomial, Flags.card_disjoint, ZMod.card, dT, dV]
  norm_num [g21, gaussianBinomial_self]

/-- The planes `L` in the group of type `(3,2,1)`: one is `S₂`, `p` of them meet `S₂` in the line
`S₃`, and `p²` in another line. The quotients have the types `(2,1,1)`, `(2,2)` and `(3,1)`. -/
theorem steps_321 (x : H p) : coeff p P321 (u p (elem 2) * x) =
    coeff p P211 x + p * coeff p P22 x + p ^ 2 * coeff p P31 x := by
  let T := F p P321 1
  let R := F p P321 2
  have dT : finrank (ZMod p) T = 2 := by rw [dimF, S321, S321]; rfl
  have dR : finrank (ZMod p) R = 1 := by rw [dimF, S321, S321]; rfl
  have dV : finrank (ZMod p) (V p P321) = 3 := by rw [dimV, S321]; rfl
  have RT : R ≤ T := flag_anti (by norm_num)
  have z (i) : F p P321 (i + 1 + 1 + 1) = ⊥ :=
    Submodule.finrank_eq_zero.1 (by rw [dimF, S321, S321]; omega)
  -- the type of the quotient follows from the dimensions of the intersections
  have q (L : Submodule (ZMod p) (V p P321)) (hL : finrank (ZMod p) L = 2) (μ : Par)
      (h0 : μ.1 = 4) (h1 : 3 = 4 - S μ 1 + finrank (ZMod p) ↥(L ⊓ T))
      (h2 : 1 = 4 - S μ 2 + finrank (ZMod p) ↥(L ⊓ R)) (h3 : ∀ i, S μ (i + 1 + 1 + 1) = 4) :
      qt L = μ := by
    refine (type_iff' L hL μ).2 ⟨by rw [h0]; rfl, fun i => ?_⟩
    rcases i with _ | _ | _ | i
    · rw [F, flag_zero, inf_top_eq, hL, D321, S_zero, h0]; rfl
    · rw [D321, h0]; exact h1
    · rw [D321, h0]; exact h2
    · rw [z, inf_bot_eq, finrank_bot, h3, D321, h0]; omega
  -- a plane meets the plane `S₂` in a line at least
  have meet (L : Submodule (ZMod p) (V p P321)) (hL : finrank (ZMod p) L = 2) :
      1 ≤ finrank (ZMod p) ↥(L ⊓ T) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq L T
    have h2 := Submodule.finrank_le (L ⊔ T)
    omega
  have e : ∀ L : Submodule (ZMod p) (V p P321),
      (if finrank (ZMod p) L = 2 then coeff p (qt L) x else 0) =
        (if L = T then 1 else 0) * coeff p P211 x +
        (if L ⊓ T = R ∧ finrank (ZMod p) L = finrank (ZMod p) R + 1 then 1 else 0) *
            coeff p P22 x +
          (if L ⊓ R = ⊥ ∧ finrank (ZMod p) L = 2 then 1 else 0) * coeff p P31 x := by
    intro L
    by_cases hL : finrank (ZMod p) L = 2
    · rw [ite_eq_left hL]
      by_cases h1 : L = T
      · have h2 : ¬ L ⊓ T = R := fun h => by
          rw [h1, inf_idem] at h; rw [h, dR] at dT; omega
        have h3 : L ⊓ R = R := by rw [h1]; exact inf_eq_right.2 RT
        have h4 : ¬ L ⊓ R = ⊥ := fun h => by
          rw [h3] at h; rw [h, finrank_bot] at dR; omega
        rw [ite_eq_left h1, ite_eq_right fun h => h2 h.1, ite_eq_right fun h => h4 h.1,
          q L hL P211 rfl (by rw [h1, inf_idem, dT, S211]; rfl) (by rw [h3, dR, S211]; rfl)
            fun i => by rw [S211]; omega]
        ring
      have d1 : finrank (ZMod p) ↥(L ⊓ T) = 1 := by
        refine le_antisymm (Nat.le_of_lt_succ (lt_of_le_of_ne ?_ fun h => h1 ?_)) (meet L hL)
        · exact (Submodule.finrank_mono inf_le_right).trans dT.le
        · exact (Submodule.eq_of_le_of_finrank_eq inf_le_left (h.trans hL.symm)).symm.trans
            (Submodule.eq_of_le_of_finrank_eq inf_le_right (h.trans dT.symm))
      by_cases h2 : L ⊓ T = R
      · have h3 : L ⊓ R = R := inf_eq_right.2 (h2 ▸ inf_le_left)
        have h4 : ¬ L ⊓ R = ⊥ := fun h => by
          rw [h3] at h; rw [h, finrank_bot] at dR; omega
        rw [ite_eq_right h1, ite_eq_left ⟨h2, by rw [hL, dR]⟩, ite_eq_right fun h => h4 h.1,
          q L hL P22 rfl (by rw [d1, S22]; rfl) (by rw [h3, dR, S22]; rfl)
            fun i => by rw [S22]; omega]
        ring
      · have h4 : L ⊓ R = ⊥ := by
          refine Submodule.finrank_eq_zero.1 (Nat.le_zero.1 (Nat.le_of_lt_succ ?_))
          refine lt_of_le_of_ne ((Submodule.finrank_mono inf_le_right).trans dR.le) fun h => h2 ?_
          have h5 : L ⊓ R = R := Submodule.eq_of_le_of_finrank_eq inf_le_right (h.trans dR.symm)
          exact (Submodule.eq_of_le_of_finrank_eq (le_inf (h5 ▸ inf_le_left) RT)
            (dR.trans d1.symm)).symm
        rw [ite_eq_right h1, ite_eq_right fun h => h2 h.1, ite_eq_left ⟨h4, hL⟩,
          q L hL P31 rfl (by rw [d1, S31]; rfl) (by rw [h4, finrank_bot, S31]; rfl)
            fun i => by rw [S31]; omega]
        ring
    · rw [ite_eq_right hL, ite_eq_right fun h => hL (by rw [h, dT]),
        ite_eq_right fun h => hL (by rw [h.2, dR]), ite_eq_right fun h => hL h.2]
      ring
  rw [coeff_e_mul, Finset.sum_congr rfl fun L _ => e L, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, sum_boole_card,
    sum_boole_card, sum_boole_card, Flags.card_extend T R RT, Flags.card_disjoint, dT, dR, dV,
    Nat.card_unique]
  norm_num [gaussianBinomial_self]

/-- `[λ] e₁²e₂² = ((p+1)² + p²) + p(p+1) + p² = 4p² + 3p + 1`. -/
theorem first_product :
    coeff p P321 (u p (elem 2) * (u p (elem 2) * (u p (elem 1) * u p (elem 1)))) =
      4 * p ^ 2 + 3 * p + 1 := by
  rw [steps_321, steps_211, steps_22, steps_31, steps_11, steps_2]
  ring

/-- The Hall number, calculated in Hall's algebra. -/
theorem hall_number : (hallNumber p P321 P21 P21 : ℤ) = 2 * p ^ 2 + p - 1 := by
  rw [← ((hallAlgebra p).1 P21 P21).2 P321, square, map_add, map_sub, map_zsmul, map_zsmul,
    first_product, middle_product, last_product]
  simp only [smul_eq_mul]
  ring

/-! ### The groups written as direct sums -/

theorem group_21 (p : ℕ) : Nonempty (toGroup p P21 ≃+ ZMod (p ^ 2) × ZMod p) := by
  have h : ∀ l : List ℕ, l = [2, 1] →
      Nonempty (((i : Fin l.length) → ZMod (p ^ l[i])) ≃+ ZMod (p ^ 2) × ZMod (p ^ 1)) := by
    rintro _ rfl
    exact ⟨{ toFun := fun f => (f 0, f 1)
             invFun := fun a => Fin.cons a.1 (Fin.cons a.2 finZeroElim)
             left_inv := fun f => by ext i; fin_cases i <;> rfl
             right_inv := fun _ => rfl
             map_add' := fun _ _ => rfl }⟩
  have s : P21.2.parts.sort (· ≥ ·) = [2, 1] := by
    change (([2, 1] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = _
    rw [Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by decide)
  have := h _ s
  rwa [pow_one] at this

theorem group_321 (p : ℕ) :
    Nonempty (toGroup p P321 ≃+ ZMod (p ^ 3) × ZMod (p ^ 2) × ZMod p) := by
  have h : ∀ l : List ℕ, l = [3, 2, 1] →
      Nonempty (((i : Fin l.length) → ZMod (p ^ l[i])) ≃+
        ZMod (p ^ 3) × ZMod (p ^ 2) × ZMod (p ^ 1)) := by
    rintro _ rfl
    exact ⟨{ toFun := fun f => (f 0, f 1, f 2)
             invFun := fun a => Fin.cons a.1 (Fin.cons a.2.1 (Fin.cons a.2.2 finZeroElim))
             left_inv := fun f => by ext i; fin_cases i <;> rfl
             right_inv := fun _ => rfl
             map_add' := fun _ _ => rfl }⟩
  have s : P321.2.parts.sort (· ≥ ·) = [3, 2, 1] := by
    change (([3, 2, 1] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = _
    rw [Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by decide)
  have := h _ s
  rwa [pow_one] at this

/-- The number of subgroups `N` of `ℤ/p³ ⊕ ℤ/p² ⊕ ℤ/p` such that `N` and the quotient are both
isomorphic to `ℤ/p² ⊕ ℤ/p`. -/
noncomputable def count (p : ℕ) : ℕ :=
  Nat.card {N : AddSubgroup (ZMod (p ^ 3) × ZMod (p ^ 2) × ZMod p) //
    Nonempty (N ≃+ ZMod (p ^ 2) × ZMod p) ∧
    Nonempty ((ZMod (p ^ 3) × ZMod (p ^ 2) × ZMod p) ⧸ N ≃+ ZMod (p ^ 2) × ZMod p)}

theorem count_eq (p : ℕ) : count p = hallNumber p P321 P21 P21 := by
  obtain ⟨e⟩ := group_321 p
  obtain ⟨f⟩ := group_21 p
  refine (Nat.card_congr (Equiv.subtypeEquiv e.mapAddSubgroup.toEquiv fun N => ?_)).symm
  have a : N ≃+ e.mapAddSubgroup N := e.addSubgroupMap N
  have b : (toGroup p P321 ⧸ N) ≃+
      (ZMod (p ^ 3) × ZMod (p ^ 2) × ZMod p) ⧸ e.mapAddSubgroup N :=
    QuotientAddGroup.congr _ _ e rfl
  exact and_congr ⟨fun ⟨g⟩ => ⟨(a.symm.trans g).trans f⟩, fun ⟨g⟩ => ⟨(a.trans g).trans f.symm⟩⟩
    ⟨fun ⟨g⟩ => ⟨(b.symm.trans g).trans f⟩, fun ⟨g⟩ => ⟨(b.trans g).trans f.symm⟩⟩

/-- Certificate for `grp.sums.eg-minus-one`. For every prime number `p` the number of subgroups `N`
of `M = ℤ/p³ ⊕ ℤ/p² ⊕ ℤ/p` such that `N` and `M/N` are both isomorphic to `ℤ/p² ⊕ ℤ/p` is
`2p² + p - 1`; for `p = 2, 3, 5` this is `9`, `20`, `54`. -/
theorem minus_one :
    (∀ (p : ℕ) [Fact p.Prime], (count p : ℤ) = 2 * p ^ 2 + p - 1) ∧
      count 2 = 9 ∧ count 3 = 20 ∧ count 5 = 54 := by
  have h (p : ℕ) [Fact p.Prime] : (count p : ℤ) = 2 * p ^ 2 + p - 1 := by
    rw [count_eq, hall_number]
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨h, ?_, ?_, ?_⟩
  · have := h 2; norm_num at this; exact_mod_cast this
  · have := h 3; norm_num at this; exact_mod_cast this
  · have := h 5; norm_num at this; exact_mod_cast this

end Arche.Lessons.Next.N2Sums.MinusOne
