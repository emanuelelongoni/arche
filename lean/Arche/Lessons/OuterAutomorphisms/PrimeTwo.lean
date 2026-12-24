import Arche.Lessons.OuterAutomorphisms.ModuleGenerator
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The prime two

Step 5 of the proof of Gaschütz's theorem. Either `A` is a four-group and the group is dihedral of
order 8, or `A` is cyclic, and then the inversion of `A` contradicts `A^X = N_X(A)`.
-/

namespace Arche.Lessons.OuterAutomorphisms.PrimeTwo

open Shared ModuleGenerator LieRings.VanishingShared Finset Multiplicative

/-- The automorphism `r ↦ r`, `s ↦ rs` of the dihedral group of order 8 has the order 4 and is not
inner, because the conjugates of `s` are `s` and `r²s`. -/
theorem dihedral : ¬ AllInner 2 (DihedralGroup 4) := by
  let f : DihedralGroup 4 → DihedralGroup 4
    | .r i => .r i
    | .sr i => .sr (i - 1)
  let g : DihedralGroup 4 → DihedralGroup 4
    | .r i => .r i
    | .sr i => .sr (i + 1)
  let α : MulAut (DihedralGroup 4) :=
    { toFun := f
      invFun := g
      left_inv := by decide
      right_inv := by decide
      map_mul' := by decide }
  intro h
  obtain ⟨x, hx⟩ := h α ⟨2, MulEquiv.ext (by
    change ∀ x, f (f (f (f x))) = x
    decide)⟩
  have h1 : DihedralGroup.r 1 * DihedralGroup.sr 0 = x * DihedralGroup.sr 0 * x⁻¹ :=
    (hx (.sr 0)).symm.trans rfl |>.symm
  have h2 : ∀ x : DihedralGroup 4, x * .sr 0 * x⁻¹ = .sr 0 ∨ x * .sr 0 * x⁻¹ = .r 2 * .sr 0 := by
    decide
  rcases h2 x with h3 | h3 <;> rw [h3] at h1 <;> exact absurd h1 (by decide)

/-- A group of order 8 with elements `ρ` of order 4 and `s ∉ ⟨ρ⟩` of order 2 with `sρs = ρ⁻¹` is
dihedral. -/
theorem dihedral_iso {P : Type*} [Group P] [Finite P] (hP : Nat.card P = 8) (ρ s : P)
    (hρ : orderOf ρ = 4) (hs : s * s = 1) (hsρ : s * ρ * s = ρ⁻¹)
    (hn : s ∉ Subgroup.zpowers ρ) : Nonempty (DihedralGroup 4 ≃* P) := by
  let t (i : ZMod 4) : P := ρ ^ i.val
  have ht (n : ℕ) : t n = ρ ^ n := by
    change ρ ^ (n : ZMod 4).val = _
    rw [ZMod.val_natCast, ← hρ, pow_mod_orderOf]
  have hta (i j : ZMod 4) : t (i + j) = t i * t j := by
    rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, ← Nat.cast_add, ht, ht, ht, pow_add]
  have h0 : t 0 = 1 := by simpa using ht 0
  have htn (i : ZMod 4) : t (-i) = (t i)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hta, neg_add_cancel, h0])
  have hts (i : ZMod 4) : t i * s = s * t (-i) := by
    have h1 : s * ρ = ρ⁻¹ * s := by rw [← hsρ, mul_assoc, hs, mul_one]
    have h2 (n : ℕ) : s * ρ ^ n = (ρ ^ n)⁻¹ * s := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, ih, mul_assoc, h1, ← mul_assoc, ← mul_inv_rev, ← pow_succ',
          ← pow_succ]
    have h3 := h2 (-i).val
    change s * t (-i) = (t (-i))⁻¹ * s at h3
    rw [h3, htn, inv_inv]
  let F : DihedralGroup 4 →* P :=
    { toFun := fun x => match x with
        | .r i => t i
        | .sr i => s * t i
      map_one' := h0
      map_mul' := fun x y => by
        rcases x with i | i <;> rcases y with j | j
        · exact hta i j
        · change s * t (j - i) = t i * (s * t j)
          rw [← mul_assoc, hts, mul_assoc, ← hta, neg_add_eq_sub]
        · change s * t (i + j) = s * t i * t j
          rw [hta, mul_assoc]
        · change t (j - i) = s * t i * (s * t j)
          rw [mul_assoc, ← mul_assoc (t i), hts, ← mul_assoc, ← mul_assoc, hs, one_mul, ← hta,
            neg_add_eq_sub] }
  have hF : Function.Injective F := (injective_iff_map_eq_one F).2 fun x hx => by
    rcases x with i | i
    · have h1 : ρ ^ i.val = 1 := hx
      have h2 := orderOf_dvd_of_pow_eq_one h1
      rw [hρ] at h2
      have h3 : i.val = 0 := Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt i)
      rw [(ZMod.val_eq_zero i).1 h3]; rfl
    · have h1 : s * ρ ^ i.val = 1 := hx
      exact absurd (by rw [eq_inv_of_mul_eq_one_left h1]
                       exact inv_mem (pow_mem (Subgroup.mem_zpowers ρ) _)) hn
  exact ⟨MulEquiv.ofBijective F ((Nat.bijective_iff_injective_and_card F).2
    ⟨hF, by rw [DihedralGroup.nat_card, hP]⟩)⟩

variable {Q A : Type*} [Group Q] [AddCommGroup A] [DistribMulAction Q A]
  [Finite Q] [Finite A] [Nontrivial Q] (hQ : IsPGroup 2 Q)
  (hA : ∃ n, Nat.card A = 2 ^ n) (h1 : Van1 Q A) (hf : ∀ q : Q, (∀ a : A, q • a = a) → q = 1)
  (hr : Realised 2 Q A)
include hQ hA h1 hf hr

/-- Step 5. -/
theorem step5 : ¬ AllInner 2 (Semi Q A) := by
  obtain ⟨hi, x, hx, ho, -, h2c, hfix⟩ := step3 hQ hA h1 hf hr
  have hnorm {x : Q} (hx : x ∈ Subgroup.center Q) (ho : orderOf x = 2) (b : A) :
      x • b = b ↔ ∃ u, u + x • u = b := by
    rw [fixed_iff hQ hA h1 hx ho]
    simp [sum_range_succ]
  obtain ⟨a, ha⟩ : ∃ a, a ∉ rad 2 Q A := by
    by_contra! h
    rw [(AddSubgroup.eq_top_iff' _).2 h, AddSubgroup.index_top] at hi
    exact absurd hi (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c, c = x • a - a := ⟨_, rfl⟩
  have hxa : x • a = a + c := by rw [hc]; abel
  have hc0 : c ≠ 0 := fun h => ha ((hfix a).1 (by rw [hxa, h, add_zero]))
  have hcc : c + c = 0 := by rw [← two_nsmul, hc, h2c]
  have hcR : c ∈ rad 2 Q A := hc ▸ sub_mem_rad x a
  have hxc : x • c = c := (hfix c).2 hcR
  -- `R = ℤb` with `b = 2a + c`
  obtain ⟨b, hb⟩ : ∃ b, b = a + a + c := ⟨_, rfl⟩
  have hbR : b ∈ rad 2 Q A := (hfix b).1 ((hnorm hx ho b).2 ⟨a, by rw [hb, hxa]; abel⟩)
  have hAn : ∃ n, ∀ a : A, 2 ^ n • a = 0 := by
    obtain ⟨n, hn⟩ := hA
    exact ⟨n, fun a => by rw [← hn]; exact card_nsmul_eq_zero'⟩
  have hR : rad 2 Q A = AddSubgroup.zmultiples b := by
    refine le_antisymm (nakayama hAn _ _ fun r hr => ?_) (AddSubgroup.zmultiples_le_of_mem hbR)
    obtain ⟨u, rfl⟩ := (hnorm hx ho r).1 ((hfix r).2 hr)
    obtain ⟨k, s, hs, rfl⟩ := exists_zsmul_add hi ha u
    refine ⟨k • b, ⟨k, rfl⟩, s, hs, ?_⟩
    rw [smul_add, (hfix s).2 hs, smul_comm x k, hxa, hb]
    simp only [smul_add, two_nsmul]; abel
  -- `A = ℤa + ℤc`
  have hgen (u : A) : ∃ k m : ℤ, u = k • a + m • c := by
    obtain ⟨k, s, hs, rfl⟩ := exists_zsmul_add hi ha u
    rw [hR] at hs
    obtain ⟨m, rfl⟩ := hs
    refine ⟨k + m + m, m, ?_⟩
    change k • a + m • b = _
    rw [hb, smul_add, smul_add, add_smul, add_smul]; abel
  have hmc (m : ℤ) : m • c = 0 ∨ m • c = c := by
    rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
    · left; rw [mul_comm, mul_smul, two_smul, hcc, smul_zero]
    · right; rw [add_smul, mul_comm, mul_smul, two_smul, hcc, smul_zero, zero_add, one_smul]
  have ha0 : a ≠ 0 := fun h => ha (h ▸ zero_mem _)
  have hx1 : x ≠ 1 := fun h => by simp [h] at ho
  by_cases hca : c ∈ AddSubgroup.zmultiples a
  · -- `A` is cyclic; the inversion of `A` belongs to `Q`
    intro _
    have hcyc (u : A) : u ∈ AddSubgroup.zmultiples a := by
      obtain ⟨k, m, rfl⟩ := hgen u
      exact add_mem ⟨k, rfl⟩ (zsmul_mem hca m)
    obtain ⟨y, hy, hya⟩ := hr (AddEquiv.neg A) (fun q u => (smul_neg q u).symm)
      ⟨1, fun u => neg_neg u⟩
    replace hya : ∀ u : A, y • u = -u := hya
    have hoy : orderOf y = 2 := by
      refine orderOf_eq_prime (hf _ fun u => by rw [pow_two, mul_smul, hya, hya, neg_neg])
        fun h => ?_
      -- otherwise `|A| = 2`, and `Q` acts trivially
      have haa : a + a = 0 := by
        have := hya a
        rw [h, one_smul] at this
        nth_rw 1 [this]; exact neg_add_cancel a
      obtain ⟨k, hk⟩ := hca
      have hk' : k • a = c := hk
      have hca' : c = a := by
        rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
        · rw [mul_comm, mul_smul, two_smul, haa, smul_zero] at hk'
          exact absurd hk'.symm hc0
        · rw [add_smul, mul_comm, mul_smul, two_smul, haa, smul_zero, zero_add, one_smul] at hk'
          exact hk'.symm
      exact ha (hca' ▸ hcR)
    obtain ⟨u, hu⟩ := (hnorm hy hoy c).1 (by rw [hya]; exact neg_eq_of_add_eq_zero_left hcc)
    rw [hya, add_neg_cancel] at hu
    exact hc0 hu.symm
  · -- `A` is a four-group
    have hind : (AddSubgroup.zmultiples a).index = 2 := by
      refine AddSubgroup.index_eq_two_iff.2 ⟨c, fun u => ?_⟩
      obtain ⟨k, m, rfl⟩ := hgen u
      have hka : k • a ∈ AddSubgroup.zmultiples a := ⟨k, rfl⟩
      rw [add_assoc, AddSubgroup.add_mem_cancel_left _ hka, AddSubgroup.add_mem_cancel_left _ hka]
      rcases hmc m with h | h <;> rw [h]
      · rw [zero_add]; exact Or.inr ⟨zero_mem _, hca⟩
      · rw [hcc]; exact Or.inl ⟨zero_mem _, hca⟩
    have hcA : addOrderOf a * 2 = Nat.card A := by
      rw [← Nat.card_zmultiples, ← hind, AddSubgroup.card_mul_index]
    have hcR' : addOrderOf b = addOrderOf a := by
      have := (rad 2 Q A).card_mul_index
      rw [hi, ← hcA, hR, Nat.card_zmultiples] at this
      exact Nat.eq_of_mul_eq_mul_right two_pos this
    have hoa : addOrderOf a = 2 := by
      obtain ⟨n, hn⟩ := hAn
      obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (addOrderOf_dvd_of_nsmul_eq_zero (hn a))
      rcases m with - | - | m
      · exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 (hm.trans (pow_zero 2))) ha0
      · simpa using hm
      · exfalso
        have h3 : 2 ^ (m + 1) • b = 0 := by
          rw [hb, smul_add, ← two_nsmul, smul_smul, ← pow_succ, ← hm, addOrderOf_nsmul_eq_zero,
            pow_succ, mul_smul, two_nsmul, hcc, smul_zero, zero_add]
        have h4 := Nat.le_of_dvd (by positivity) (addOrderOf_dvd_of_nsmul_eq_zero h3)
        rw [hcR', hm] at h4
        exact absurd h4 (not_le.2 (Nat.pow_lt_pow_right one_lt_two (by omega)))
    have haa : a + a = 0 := by rw [← two_nsmul, ← hoa, addOrderOf_nsmul_eq_zero]
    -- `|Q| = 2`
    have hRc (r : A) (hr : r ∈ rad 2 Q A) : r = 0 ∨ r = c := by
      rw [hR] at hr
      obtain ⟨k, rfl⟩ := hr
      change k • b = 0 ∨ k • b = c
      rw [hb, haa, zero_add]
      exact hmc k
    have hQc (q : Q) : q • c = c := by
      rcases hRc (q • c) (by
        have := add_mem (sub_mem_rad (p := 2) q c) hcR
        rwa [sub_add_cancel] at this) with h | h
      · exact absurd ((smul_eq_zero_iff_eq q).1 h) hc0
      · exact h
    have hmove (q : Q) (h : q • a = a) : q = 1 := hf q fun u => by
      obtain ⟨k, m, rfl⟩ := hgen u
      rw [smul_add, smul_comm q k, smul_comm q m, h, hQc]
    have hcQ : Nat.card Q = 2 := by
      refine le_antisymm ((card_le (p := 2) hmove).trans_eq ?_) Finite.one_lt_card
      rw [hR, Nat.card_zmultiples, hcR', hoa]
    -- the group is dihedral
    intro hG
    have hP : Nat.card (Semi Q A) = 8 := by
      rw [SemidirectProduct.card, hcQ, show Nat.card (Multiplicative A) = Nat.card A from rfl,
        ← hcA, hoa]
    have : Finite (Semi Q A) := Nat.finite_of_card_ne_zero (by rw [hP]; norm_num)
    have hxx : x * x = 1 := by rw [← pow_two, ← ho, pow_orderOf_eq_one]
    let ρ : Semi Q A := ⟨ofAdd a, x⟩
    have hρ2 : ρ ^ 2 = ⟨ofAdd c, 1⟩ := by
      rw [pow_two]
      refine SemidirectProduct.ext (congrArg ofAdd ?_) hxx
      change a + x • a = c
      rw [hxa, ← add_assoc, haa, zero_add]
    have hρ4 : ρ ^ 2 ^ 2 = 1 := by
      rw [pow_two 2, pow_mul, hρ2, pow_two]
      refine SemidirectProduct.ext (congrArg ofAdd ?_) (one_mul 1)
      change c + (1 : Q) • c = 0
      rw [one_smul, hcc]
    have hoρ : orderOf ρ = 4 := by
      refine orderOf_eq_prime_pow (p := 2) (n := 1) (fun h => ?_) hρ4
      rw [pow_one, hρ2] at h
      exact hc0 (congrArg toAdd (congrArg SemidirectProduct.left h))
    obtain ⟨e⟩ := dihedral_iso hP ρ (SemidirectProduct.inl (ofAdd a)) hoρ
      (by rw [← map_mul, ← ofAdd_add, haa, ofAdd_zero, map_one])
      (eq_inv_of_mul_eq_one_left (SemidirectProduct.ext (congrArg ofAdd (by
        change (a + (1 : Q) • a + ((1 : Q) * x) • a) + ((1 : Q) * x * 1) • a = 0
        rw [one_mul, mul_one, one_smul, haa, zero_add, hxa]
        calc a + c + (a + c) = (a + a) + (c + c) := by abel
          _ = 0 := by rw [haa, hcc, add_zero])) (by
        change (1 : Q) * x * 1 * x = 1
        rw [one_mul, mul_one, hxx])))
      (fun h => by
        rw [← mem_powers_iff_mem_zpowers] at h
        obtain ⟨n, hn⟩ := h
        have hn' : ρ ^ n = SemidirectProduct.inl (ofAdd a) := hn
        have h3 : x ^ n = 1 := by
          have := congrArg (SemidirectProduct.rightHom) hn'
          rwa [map_pow, SemidirectProduct.rightHom_inl] at this
        obtain ⟨m, rfl⟩ := ho ▸ orderOf_dvd_of_pow_eq_one h3
        have h4 (m : ℕ) : (⟨ofAdd c, 1⟩ : Semi Q A) ^ m = SemidirectProduct.inl (ofAdd (m • c)) :=
          (map_pow (SemidirectProduct.inl : _ →* Semi Q A) (ofAdd c) m).symm
        rw [pow_mul, hρ2, h4] at hn'
        have h5 : m • c = a := ofAdd.injective (SemidirectProduct.inl_injective hn')
        exact ha (h5 ▸ nsmul_mem hcR m))
    exact dihedral (hG.transfer e.symm)

end Arche.Lessons.OuterAutomorphisms.PrimeTwo
