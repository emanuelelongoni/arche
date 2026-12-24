import Arche.Lessons.LocalClassFields.Existence
import Arche.Lessons.LocalFields.UnitsMixed

/-!
# Cyclic cubic extensions of the `p`-adic numbers

Certificate for `x.nt.lcf.cubic-extensions.solution`.
-/

universe u

namespace Arche.Lessons.LocalClassFields.CubicExtensions

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Extension
  Arche.Lessons.LocalFields.Unramified Arche.Lessons.LocalFields.Hensel
  Arche.Lessons.LocalFields.Norm Arche.Lessons.LocalFields.Totally
  Arche.Lessons.LocalFields.Shared
  Module Polynomial Reciprocity LubinTateNorms Existence

variable (p : ℕ) [hp : Fact p.Prime]

/-- `v_p(3) = 0` for `p ≠ 3`. -/
theorem val_three (h3 : p ≠ 3) : vp p (3 : ℚ_[p]) = 0 := by
  have hn : ((3 : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast (three_ne_zero : (3 : ℚ_[p]) ≠ 0)
  have h := vp_apply hn
  rw [Padic.valuation_natCast, multiplicity_eq_zero_of_not_dvd fun hd =>
    h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 hd)] at h
  exact_mod_cast h

/-! ### Step 1: subgroups of index `3` are open -/

/-- Every element of `1 + p^3 ℤ_p` is a cube. -/
theorem exists_cube (x : 𝒪 (vp p)) (hx : x - 1 ∈ 𝔭 (vp p) ^ 3) : ∃ y : 𝒪 (vp p), y ^ 3 = x := by
  have hv := isLocalField_padic (p := p)
  by_cases h3 : p = 3
  · subst h3
    have h3m : (3 : 𝒪 (vp 3)) ∈ 𝔭 (vp 3) := (vp_p (p := 3)).ge
    -- `x = 1 + 27 c`
    obtain ⟨c, hc⟩ : ∃ c : 𝒪 (vp 3), x = 1 + 27 * c := by
      have h1 := hv.mem_𝔭_pow.1 hx
      have h2 := (vp_p (p := 3)).le_iff.1 h1
      refine ⟨⟨_, h2⟩, Subtype.ext ?_⟩
      change (x : ℚ_[3]) = 1 + 27 * (((3 : ℕ) : ℚ_[3]) ^ (-((3 : ℕ) : ℤ)) * ((x : ℚ_[3]) - 1))
      rw [zpow_neg, zpow_natCast]
      have : ((3 : ℕ) : ℚ_[3]) ^ 3 = 27 := by norm_num
      rw [this, ← mul_assoc, mul_inv_cancel₀ (by norm_num)]
      ring
    let f : (𝒪 (vp 3))[X] := X + C 9 * X ^ 2 + C 27 * X ^ 3 - C c
    have hf (y : 𝒪 (vp 3)) : f.eval y = y + 9 * y ^ 2 + 27 * y ^ 3 - c := by simp [f]
    have hf' : f.derivative.eval c = 1 + 3 * (6 * c + 27 * c ^ 2) := by
      simp [f]; ring
    obtain ⟨y, hy, -⟩ := exists_root hv (f := f) (a := c) (by
      rw [hf, show c + 9 * c ^ 2 + 27 * c ^ 3 - c = 3 * (3 * c ^ 2 + 9 * c ^ 3) by ring]
      exact Ideal.mul_mem_right _ _ h3m) (by
      rw [hf']
      intro h
      have h1 := (𝔭 (vp 3)).sub_mem h (Ideal.mul_mem_right (6 * c + 27 * c ^ 2) _ h3m)
      rw [add_sub_cancel_right] at h1
      exact (isUnit_iff_not_mem (vp 3)).1 isUnit_one h1)
    rw [hf] at hy
    exact ⟨1 + 9 * y, by rw [hc]; linear_combination 27 * hy⟩
  · let f : (𝒪 (vp p))[X] := X ^ 3 - C x
    obtain ⟨y, hy, -⟩ := exists_root hv (f := f) (a := 1) (by
      have : f.eval 1 = -(x - 1) := by simp [f]
      rw [this]
      exact (𝔭 (vp p)).neg_mem (Ideal.pow_le_self (by norm_num) hx)) (by
      have : f.derivative.eval 1 = 3 := by simp [f]; norm_num
      rw [this, not_mem_𝔭]
      exact val_three p h3)
    exact ⟨y, sub_eq_zero.1 (by simpa [f] using hy)⟩

theorem isOpen_of_index {H : Subgroup ℚ_[p]ˣ} (hH : H.index = 3) : IsOpenSub (vp p) H := by
  refine ⟨3, by norm_num, fun u hu => ?_⟩
  obtain ⟨y, hy⟩ := exists_cube p u hu
  have hyu : IsUnit y := (isUnit_pow_iff (by norm_num : (3 : ℕ) ≠ 0)).1 (hy ▸ u.isUnit)
  have h : toK u = toK hyu.unit ^ 3 := Units.ext (congrArg Subtype.val hy).symm
  rw [h, ← hH]
  exact H.pow_index_mem _

variable (Ω : Type u) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra.IsAlgebraic ℚ_[p] Ω] [IsAlgClosed Ω]

/-- The Galois extensions of degree `3` in `Ω`. -/
def Cub : Set (IntermediateField ℚ_[p] Ω) := {L | IsGalois ℚ_[p] L ∧ finrank ℚ_[p] L = 3}

variable {p Ω} in
omit [Algebra.IsAlgebraic ℚ_[p] Ω] [IsAlgClosed Ω] in
/-- A group of order `3` is commutative. -/
theorem abFin_of_cub {L : IntermediateField ℚ_[p] Ω} (hL : L ∈ Cub p Ω) : AbFin L := by
  obtain ⟨hg, hd⟩ := hL
  have hfin : FiniteDimensional ℚ_[p] L := FiniteDimensional.of_finrank_pos (by omega)
  have hc : Nat.card (L ≃ₐ[ℚ_[p]] L) = 3 := (IsGalois.card_aut_eq_finrank _ _).trans hd
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := isCyclic_of_prime_card hc
  let _ := IsCyclic.commGroup (α := L ≃ₐ[ℚ_[p]] L)
  exact ⟨hfin, hg, fun a b => mul_comm a b⟩

/-- **Step 1.** The Galois extensions of degree `3` correspond to the subgroups of index `3`. -/
theorem step_one : (Cub p Ω).ncard = {H : Subgroup ℚ_[p]ˣ | H.index = 3}.ncard := by
  have hv := isLocalField_padic (p := p)
  have hB := (existence (Ω := Ω) hv).1
  refine Set.ncard_congr (fun L _ => (normHom ℚ_[p] L).range) (fun L hL => ?_)
    (fun L M hL hM h => hB.injOn (abFin_of_cub hL) (abFin_of_cub hM) h) fun H hH => ?_
  · exact (index_eq hv (abFin_of_cub hL)).trans hL.2
  · obtain ⟨L, hL, rfl⟩ := hB.surjOn
      ⟨isOpen_of_index p hH, by rw [show H.index = 3 from hH]; norm_num⟩
    exact ⟨L, ⟨hL.gal, (index_eq hv hL).symm.trans hH⟩, rfl⟩

/-! ### Step 2: classes modulo cubes -/

/-- The group `C` of the cubes. -/
noncomputable abbrev Cubes : Subgroup ℚ_[p]ˣ := (powMonoidHom 3 : ℚ_[p]ˣ →* ℚ_[p]ˣ).range

/-- The number of the classes modulo cubes is `3 r p^{v(3)}`. -/
theorem index_cubes : ∃ w : ℕ, vp p (3 : ℚ_[p]) = ((w : ℤ) : WithTop ℤ) ∧
    (Cubes p).index = 3 * Nat.card {x : ℚ_[p] // x ^ 3 = 1} * p ^ w := by
  have hv := isLocalField_padic (p := p)
  have : Fact (resChar (vp p)).Prime := ⟨hv.prime_resChar⟩
  obtain ⟨w, hw, h⟩ := (LocalFields.UnitsMixed.unitsMixed hv).2 3 (by norm_num)
  rw [resCard_padic] at h
  exact ⟨w, hw, h⟩

/-- A cube root of unity other than `1` is a root of `X² + X + 1`. -/
theorem root_quad {x : ℚ_[p]} (h : x ^ 3 = 1) (h1 : x ≠ 1) : x ^ 2 + x + 1 = 0 := by
  have : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)

theorem card_eq_one (h : ∀ x : ℚ_[p], x ^ 3 = 1 → x = 1) :
    Nat.card {x : ℚ_[p] // x ^ 3 = 1} = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => Subtype.ext ((h _ x.2).trans (h _ y.2).symm)⟩,
    ⟨⟨1, one_pow 3⟩⟩⟩

/-- For `p = 3`: `Y² + 3Y + 3` is an Eisenstein polynomial, so it has no root in `ℚ_3`. -/
theorem roots_three (x : ℚ_[3]) (h : x ^ 3 = 1) : x = 1 := by
  by_contra h1
  have hv := isLocalField_padic (p := 3)
  have h2 := root_quad 3 h h1
  let g : ℚ_[3][X] := X ^ 2 + C 3 * X + C 3
  have hd : g.natDegree = 2 := by unfold g; compute_degree!
  have v3 : vp 3 (3 : ℚ_[3]) = ((1 : ℤ) : WithTop ℤ) := vp_p (p := 3)
  have c0 : g.coeff 0 = 3 := by simp [g]
  have c1 : g.coeff 1 = 3 := by simp [g, coeff_X_pow]
  have hE : IsEisenstein (vp 3) g := by
    refine ⟨by unfold g; monicity!, by omega, fun i hi => ?_, by rw [c0, v3]⟩
    rw [hd] at hi
    interval_cases i
    · rw [c0, v3]
    · rw [c1, v3]
  obtain ⟨-, -, -, h3, -⟩ := of_eisenstein hv hE (α := x - 1) (by
    simp only [g, map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    linear_combination h2)
  rw [hd, IntermediateField.adjoin_simple_eq_bot_iff.2
    (IntermediateField.mem_bot.2 ⟨x - 1, rfl⟩ : x - 1 ∈ (⊥ : IntermediateField ℚ_[3] ℚ_[3])),
    IntermediateField.finrank_bot] at h3
  omega

/-- For `p ≡ 2` modulo `3`: a root of unity of order `3` would have a class of order `3`. -/
theorem roots_two (h : p % 3 = 2) (x : ℚ_[p]) (hx : x ^ 3 = 1) : x = 1 := by
  by_contra h1
  have hv := isLocalField_padic (p := p)
  have h2 := root_quad p hx h1
  have hx0 : vp p x = 0 := val_eq_zero_of_pow (v := vp p) (by norm_num) hx
  let y : 𝒪 (vp p) := ⟨x, hx0.ge⟩
  have hy : y ^ 3 = 1 := Subtype.ext hx
  have hc : red (vp p) y ^ 3 = 1 := by rw [← map_pow, hy, map_one]
  -- the class is `1`, since `3` does not divide `p - 1`
  have hc0 : red (vp p) y ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num)] at hc; exact zero_ne_one hc
  have hq : red (vp p) y ^ (p - 1) = 1 := by
    have := pow_resCard hv (red (vp p) y)
    rw [resCard_padic] at this
    refine mul_right_cancel₀ hc0 ?_
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, this, one_mul]
  have hc1 : red (vp p) y = 1 := by
    have hg : Nat.gcd 3 (p - 1) = 1 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
    have := orderOf_dvd_iff_pow_eq_one.2 hc
    have h4 := Nat.dvd_gcd this (orderOf_dvd_iff_pow_eq_one.2 hq)
    rw [hg, Nat.dvd_one, orderOf_eq_one_iff] at h4
    exact h4
  -- so `3 = x² + x + 1 = 0` in the residue field
  have h5 : red (vp p) (3 : 𝒪 (vp p)) = 0 := by
    have h6 : y ^ 2 + y + 1 = 0 := Subtype.ext h2
    have h7 := congrArg (red (vp p)) h6
    rw [map_add, map_add, map_pow, hc1, map_one, map_zero] at h7
    rw [map_ofNat, ← h7]; norm_num
  exact (not_mem_𝔭 (vp p)).2 (val_three p (by rintro rfl; omega)) ((red_eq_zero (vp p)).1 h5)

/-- For `p ≡ 1` modulo `3` there are three cube roots of unity. -/
theorem roots_one (h : p % 3 = 1) : Nat.card {x : ℚ_[p] // x ^ 3 = 1} = 3 := by
  have hv := isLocalField_padic (p := p)
  have hp1 := hp.out.one_lt
  have hcyc := isCyclic_mu hv
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := mu (vp p))
  have ho : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, card_mu hv, resCard_padic]
  obtain ⟨k, hk⟩ : 3 ∣ p - 1 := by omega
  have h1 : IsPrimitiveRoot g (p - 1) := ho ▸ IsPrimitiveRoot.orderOf g
  have h2 := h1.map_of_injective (f := (mu (vp p)).subtype) Subtype.val_injective
  have h3 := h2.map_of_injective (f := Units.coeHom ℚ_[p]) Units.val_injective
  have h4 := h3.pow (by omega) (show p - 1 = k * 3 by omega)
  refine Eq.trans ?_ h4.card_nthRootsFinset
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [mem_nthRootsFinset])

theorem step_two : (Cubes p).index = if p % 3 = 2 then 3 else 9 := by
  obtain ⟨w, hw, h⟩ := index_cubes p
  by_cases h3 : p = 3
  · subst h3
    have h1 := hw.symm.trans (vp_p (p := 3))
    have h2 : w = 1 := by exact_mod_cast h1
    rw [h, card_eq_one 3 roots_three, h2]; norm_num
  · have h1 := hw.symm.trans (val_three p h3)
    have h2 : w = 0 := by exact_mod_cast h1
    have h4 : p % 3 ≠ 0 := fun h0 =>
      h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).1 (Nat.dvd_of_mod_eq_zero h0)).symm
    rw [h, h2]
    by_cases h5 : p % 3 = 2
    · rw [card_eq_one p (roots_two p h5), ite_eq_left h5]; norm_num
    · rw [roots_one p (by omega), ite_eq_right h5]; norm_num

/-! ### Step 3: the count -/

/-- In a group in which every element has the order `1` or `l`, for a prime `l`, the elements other
than `1` are distributed over the subgroups of order `l`, with `l - 1` in each. -/
theorem card_subgroups {l : ℕ} (hl : l.Prime) {Q : Type*} [CommGroup Q] [Finite Q]
    (hQ : ∀ x : Q, x ^ l = 1) :
    Nat.card Q = (l - 1) * {S : Subgroup Q | Nat.card S = l}.ncard + 1 := by
  classical
  have ho {x : Q} (hx : x ≠ 1) : Nat.card (Subgroup.zpowers x) = l := by
    rw [Nat.card_zpowers]
    exact ((Nat.dvd_prime hl).1 (orderOf_dvd_of_pow_eq_one (hQ x))).resolve_left
      fun h => hx (orderOf_eq_one_iff.1 h)
  let T := {S : Subgroup Q | Nat.card S = l}
  let e : {x : Q // x ≠ 1} ≃ Σ S : T, {y : S.1 // y ≠ 1} :=
    { toFun x := ⟨⟨Subgroup.zpowers x.1, ho x.2⟩, ⟨x.1, Subgroup.mem_zpowers _⟩,
        fun h => x.2 (congrArg Subtype.val h)⟩
      invFun y := ⟨y.2.1, fun h => y.2.2 (Subtype.ext h)⟩
      left_inv x := rfl
      right_inv := by
        rintro ⟨⟨S, hS⟩, ⟨y, hy⟩, hy1⟩
        have hy2 : y ≠ 1 := fun h => hy1 (Subtype.ext h)
        have h1 : Subgroup.zpowers y = S := by
          refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hy) ?_
          rw [ho hy2]; exact (show Nat.card S = l from hS).le
        subst h1
        rfl }
  have hcompl (G : Type _) [Group G] [Finite G] : Nat.card G = Nat.card {x : G // x ≠ 1} + 1 := by
    have h := Set.ncard_add_ncard_compl ({1} : Set G)
    rw [Set.ncard_singleton] at h
    rw [← h, add_comm]; rfl
  have h1 : Nat.card {x : Q // x ≠ 1} = (l - 1) * T.ncard := by
    let _ := Fintype.ofFinite T
    rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl (g := fun _ => l - 1) fun S _ => by
      have h2 := hcompl S.1
      rw [show Nat.card S.1 = l from S.2] at h2
      omega]
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, mul_comm]
  rw [hcompl Q, h1]

/-- The subgroups of index `l` in `G` are those of index `l` in `G / C`, where `C` is the group of the
`l`-th powers. -/
theorem index_quot (l : ℕ) (G : Type*) [CommGroup G] : {H : Subgroup G | H.index = l}.ncard =
    {S : Subgroup (G ⧸ (powMonoidHom l : G →* G).range) | S.index = l}.ncard := by
  set C := (powMonoidHom l : G →* G).range
  have hs := QuotientGroup.mk'_surjective C
  refine (Set.ncard_congr (fun S _ => S.comap (QuotientGroup.mk' C)) (fun S hS => ?_)
    (fun S S' _ _ h => Subgroup.comap_injective hs h) fun H hH => ?_).symm
  · exact (Subgroup.index_comap_of_surjective S hs).trans hS
  · have hle : C ≤ H := by
      rintro _ ⟨x, rfl⟩
      have := H.pow_index_mem x
      rwa [show H.index = l from hH] at this
    have h1 : (H.map (QuotientGroup.mk' C)).comap (QuotientGroup.mk' C) = H := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hle]
    refine ⟨H.map (QuotientGroup.mk' _), ?_, h1⟩
    rw [Set.mem_ofPred_eq, ← Subgroup.index_comap_of_surjective _ hs, h1]; exact hH

/-- **`x.nt.lcf.cubic-extensions.solution`.** In an algebraic closure `Ω` of `ℚ_p` there is one Galois
extension of degree `3` if `p ≡ 2` modulo `3`, and there are four if `p = 3` or `p ≡ 1` modulo `3`.
Exactly one of them is unramified. -/
theorem cubicExtensions :
    ({L : IntermediateField ℚ_[p] Ω | IsGalois ℚ_[p] L ∧ finrank ℚ_[p] L = 3}.ncard =
      if p % 3 = 2 then 1 else 4) ∧
    ∃! L : IntermediateField ℚ_[p] Ω, (IsGalois ℚ_[p] L ∧ finrank ℚ_[p] L = 3) ∧
      ∃ _ : FiniteDimensional ℚ_[p] L, IsUnramified L (isLocalField_padic (p := p)) := by
  have hv := isLocalField_padic (p := p)
  constructor
  · refine (step_one p Ω).trans ((index_quot 3 ℚ_[p]ˣ).trans ?_)
    have h2 : Nat.card (ℚ_[p]ˣ ⧸ Cubes p) = if p % 3 = 2 then 3 else 9 := step_two p
    have hfin : Finite (ℚ_[p]ˣ ⧸ Cubes p) := Nat.finite_of_card_ne_zero (by
      rw [h2]; split_ifs <;> norm_num)
    split_ifs with h3
    · rw [ite_eq_left h3] at h2
      have : {S : Subgroup (ℚ_[p]ˣ ⧸ Cubes p) | S.index = 3} = {⊥} := by
        ext S
        rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← Subgroup.card_eq_one]
        have := S.index_mul_card
        rw [h2] at this
        constructor
        · intro h; rw [h] at this; omega
        · intro h; rw [h] at this; omega
      rw [this, Set.ncard_singleton]
    · rw [ite_eq_right h3] at h2
      have h4 : {S : Subgroup (ℚ_[p]ˣ ⧸ Cubes p) | S.index = 3} =
          {S : Subgroup (ℚ_[p]ˣ ⧸ Cubes p) | Nat.card S = 3} := by
        ext S
        have := S.index_mul_card
        rw [h2] at this
        constructor
        · intro h; rw [Set.mem_ofPred_eq] at h ⊢; rw [h] at this; omega
        · intro h; rw [Set.mem_ofPred_eq] at h ⊢; rw [h] at this; omega
      have h5 := card_subgroups Nat.prime_three (Q := ℚ_[p]ˣ ⧸ Cubes p) fun x => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
        exact (QuotientGroup.eq_one_iff _).2 ⟨x, rfl⟩
      rw [h4]; omega
  · have : IsAlgClosure ℚ_[p] Ω := ⟨inferInstance, inferInstance⟩
    obtain ⟨h1, -, -, hg, -⟩ := (LocalFields.Unramified.unramified hv Ω).1 3 (by norm_num)
    obtain ⟨hf, hd, hu⟩ := (h1 _).1 rfl
    exact ⟨unramExt Ω (vp p) 3, ⟨⟨hg, hd⟩, hf, hu⟩, fun L hL =>
      (h1 L).2 ⟨hL.2.choose, hL.1.2, hL.2.choose_spec⟩⟩

end Arche.Lessons.LocalClassFields.CubicExtensions
