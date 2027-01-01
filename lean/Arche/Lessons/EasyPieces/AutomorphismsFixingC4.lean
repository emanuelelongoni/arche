import Mathlib

/-! Certificate of `x.grp.products.homs-and-automorphisms-of-products.03.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.AutomorphismsFixingC4

abbrev G26 := ZMod 4 × ZMod 2

/-- The additive homomorphism `C₂ → C₄` sending `1` to `2`. -/
noncomputable def shift : ZMod 2 →+ ZMod 4 :=
  ZMod.lift 2 ⟨zmultiplesHom (ZMod 4) (2 : ZMod 4), by decide⟩

/-- The non-identity fixed automorphism `ψ(s, t) = (s + 2t, t)`. -/
noncomputable def psi : G26 ≃+ G26 where
  toFun p := (p.1 + shift p.2, p.2)
  invFun p := (p.1 - shift p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by
    ext
    · simp [add_assoc, add_comm, add_left_comm]
    · rfl

/-- The subgroup `1 × C₂ = {0} × C₂` of `C₄ × C₂`. -/
def c2Subgroup : AddSubgroup G26 :=
  (⊥ : AddSubgroup (ZMod 4)).prod ⊤

private lemma zmod2_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  have hlt : t.val < 2 := ZMod.val_lt t
  have hcast : (t.val : ZMod 2) = t := ZMod.natCast_zmod_val t
  interval_cases h : t.val
  · left; simpa using hcast.symm
  · right; simpa using hcast.symm

private lemma zmod4_cases (s : ZMod 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
  have hlt : s.val < 4 := ZMod.val_lt s
  have hcast : (s.val : ZMod 4) = s := ZMod.natCast_zmod_val s
  interval_cases h : s.val
  · left; simpa using hcast.symm
  · right; left; simpa using hcast.symm
  · right; right; left; simpa using hcast.symm
  · right; right; right; simpa using hcast.symm

private lemma zmod4_two_ne_zero : (2 : ZMod 4) ≠ (0 : ZMod 4) := by decide

private lemma c4c2_21_ne_01 :
    ((2 : ZMod 4), (1 : ZMod 2)) ≠ ((0 : ZMod 4), (1 : ZMod 2)) := by decide

private lemma c4c2_01_ne_zero :
    ((0 : ZMod 4), (1 : ZMod 2)) ≠ (0 : G26) := by decide

private lemma c4c2_two_nsmul_01 :
    (2 : ℕ) • ((0 : ZMod 4), (1 : ZMod 2)) = (0 : G26) := by decide

private lemma c4c2_01_ne_20 :
    ((0 : ZMod 4), (1 : ZMod 2)) ≠ ((2 : ZMod 4), (0 : ZMod 2)) := by decide

private lemma order_two_set : ∀ x : G26,
    (x ≠ 0 ∧ (2 : ℕ) • x = 0) ↔
      x = ((2 : ZMod 4), (0 : ZMod 2)) ∨
      x = ((0 : ZMod 4), (1 : ZMod 2)) ∨
      x = ((2 : ZMod 4), (1 : ZMod 2)) := by
  intro x
  rcases x with ⟨s, t⟩
  rcases zmod4_cases s with rfl | rfl | rfl | rfl <;>
    rcases zmod2_cases t with rfl | rfl <;>
    decide

theorem main :
    -- The elements of order 2 in `C4 × C2` are exactly these three.
    (∀ x : G26,
      addOrderOf x = 2 ↔
        x = ((2 : ZMod 4), (0 : ZMod 2)) ∨
        x = ((0 : ZMod 4), (1 : ZMod 2)) ∨
        x = ((2 : ZMod 4), (1 : ZMod 2))) ∧
    -- The central homomorphism `f : C2 → C4` has `f(1) = 2`.
    shift (1 : ZMod 2) = (2 : ZMod 4) ∧
    -- Formula for `ψ`.
    (∀ s t, psi (s, t) = (s + shift t, t)) ∧
    -- `ψ` fixes `C4 × 1` pointwise and sends `(0,1)` to `(2,1)`.
    (∀ s : ZMod 4, psi (s, (0 : ZMod 2)) = (s, (0 : ZMod 2))) ∧
    psi ((0 : ZMod 4), (1 : ZMod 2)) = ((2 : ZMod 4), (1 : ZMod 2)) ∧
    -- The two automorphisms are distinct.
    psi ≠ AddEquiv.refl G26 ∧
    -- Exactly the identity and `ψ` fix `C4 × 1` pointwise.
    (∀ φ : G26 ≃+ G26,
      (∀ s : ZMod 4, φ (s, (0 : ZMod 2)) = (s, (0 : ZMod 2))) ↔
        φ = AddEquiv.refl G26 ∨ φ = psi) ∧
    -- `ψ` carries `1 × C2` onto `{(0,0), (2,1)}`.
    (∀ x : G26,
      x ∈ c2Subgroup.map (psi : G26 →+ G26) ↔
        x = ((0 : ZMod 4), (0 : ZMod 2)) ∨
        x = ((2 : ZMod 4), (1 : ZMod 2))) ∧
    -- That subgroup is different from `1 × C2`.
    c2Subgroup.map (psi : G26 →+ G26) ≠ c2Subgroup ∧
    -- Among fixed automorphisms, only `ψ` moves `1 × C2`.
    (∀ φ : G26 ≃+ G26,
      (∀ s : ZMod 4, φ (s, (0 : ZMod 2)) = (s, (0 : ZMod 2))) →
        (φ = psi ↔
          c2Subgroup.map (φ : G26 →+ G26) ≠ c2Subgroup)) := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hord2 : ∀ x : G26,
      addOrderOf x = 2 ↔ x ≠ 0 ∧ (2 : ℕ) • x = 0 := by
    intro x
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · intro hx0
        have h1 : addOrderOf x = 1 := by
          rw [hx0]
          simp
        omega
      · simpa [hx] using addOrderOf_nsmul_eq_zero x
    · rintro ⟨hne, h2⟩
      exact addOrderOf_eq_prime h2 hne
  have hOrder : ∀ x : G26,
      addOrderOf x = 2 ↔
        x = ((2 : ZMod 4), (0 : ZMod 2)) ∨
        x = ((0 : ZMod 4), (1 : ZMod 2)) ∨
        x = ((2 : ZMod 4), (1 : ZMod 2)) := by
    intro x
    exact (hord2 x).trans (order_two_set x)
  have hs1 : shift (1 : ZMod 2) = (2 : ZMod 4) := by
    change ZMod.lift 2 ⟨zmultiplesHom (ZMod 4) (2 : ZMod 4), by decide⟩
      ((1 : ℤ) : ZMod 2) = (2 : ZMod 4)
    rw [ZMod.lift_coe]
    simp [zmultiplesHom_apply]
  have hs0 : shift (0 : ZMod 2) = (0 : ZMod 4) := map_zero shift
  have hpsi_formula : ∀ s t, psi (s, t) = (s + shift t, t) := by
    intro s t
    rfl
  have hpsi_fix : ∀ s : ZMod 4,
      psi (s, (0 : ZMod 2)) = (s, (0 : ZMod 2)) := by
    intro s
    simp [psi]
  have hpsi_01 : psi ((0 : ZMod 4), (1 : ZMod 2)) =
      ((2 : ZMod 4), (1 : ZMod 2)) := by
    simp [psi, hs1]
  have hpsi_ne_refl : psi ≠ AddEquiv.refl G26 := by
    intro h
    have h01 := congrArg
      (fun φ : G26 ≃+ G26 => φ ((0 : ZMod 4), (1 : ZMod 2))) h
    rw [hpsi_01] at h01
    simp only [AddEquiv.refl_apply] at h01
    exact c4c2_21_ne_01 h01
  have hfix_iff : ∀ φ : G26 ≃+ G26,
      (∀ s : ZMod 4, φ (s, (0 : ZMod 2)) = (s, (0 : ZMod 2))) ↔
        φ = AddEquiv.refl G26 ∨ φ = psi := by
    intro φ
    constructor
    · intro hφ
      let b : G26 := ((0 : ZMod 4), (1 : ZMod 2))
      have hb_ne : b ≠ 0 := c4c2_01_ne_zero
      have h2b : (2 : ℕ) • b = 0 := c4c2_two_nsmul_01
      have hφb_ord : addOrderOf (φ b) = 2 := by
        rw [hord2]
        constructor
        · intro hzero
          apply hb_ne
          exact φ.injective (by simpa using hzero)
        · have h := congrArg φ h2b
          rw [map_nsmul, map_zero] at h
          exact h
      rcases (hOrder (φ b)).mp hφb_ord with h2a | hb | h2b1
      · exfalso
        have hb_eq : b = ((2 : ZMod 4), (0 : ZMod 2)) := by
          apply φ.injective
          rw [h2a]
          exact (hφ (2 : ZMod 4)).symm
        have hcontr : ((0 : ZMod 4), (1 : ZMod 2)) =
            ((2 : ZMod 4), (0 : ZMod 2)) := by
          simpa [b] using hb_eq
        exact c4c2_01_ne_20 hcontr
      · left
        apply AddEquiv.ext
        rintro ⟨s, t⟩
        rcases zmod2_cases t with rfl | rfl
        · simpa using hφ s
        · calc
            φ (s, (1 : ZMod 2)) =
                φ ((s, (0 : ZMod 2)) + ((0 : ZMod 4), (1 : ZMod 2))) := by simp
            _ = φ (s, (0 : ZMod 2)) + φ ((0 : ZMod 4), (1 : ZMod 2)) := by
              rw [map_add]
            _ = (s, (0 : ZMod 2)) + b := by rw [hφ s, hb]
            _ = (s, (1 : ZMod 2)) := by simp [b]
      · right
        apply AddEquiv.ext
        rintro ⟨s, t⟩
        rcases zmod2_cases t with rfl | rfl
        · rw [hφ s]
          simp [psi]
        · calc
            φ (s, (1 : ZMod 2)) =
                φ ((s, (0 : ZMod 2)) + ((0 : ZMod 4), (1 : ZMod 2))) := by simp
            _ = φ (s, (0 : ZMod 2)) + φ ((0 : ZMod 4), (1 : ZMod 2)) := by
              rw [map_add]
            _ = (s, (0 : ZMod 2)) + ((2 : ZMod 4), (1 : ZMod 2)) := by
              rw [hφ s, h2b1]
            _ = psi (s, (1 : ZMod 2)) := by simp [psi, hs1]
    · intro h
      rcases h with hrefl | hpsi
      · rw [hrefl]
        intro s
        rfl
      · rw [hpsi]
        exact hpsi_fix
  have hmemb : ∀ x : G26, x ∈ c2Subgroup ↔ x.1 = 0 := by
    intro x
    rw [c2Subgroup]
    change x.1 ∈ (⊥ : AddSubgroup (ZMod 4)) ∧
      x.2 ∈ (⊤ : AddSubgroup (ZMod 2)) ↔ x.1 = 0
    simp
  have himage : ∀ x : G26,
      x ∈ c2Subgroup.map (psi : G26 →+ G26) ↔
        x = ((0 : ZMod 4), (0 : ZMod 2)) ∨
        x = ((2 : ZMod 4), (1 : ZMod 2)) := by
    intro x
    rw [AddSubgroup.mem_map]
    simp_rw [hmemb]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases y with ⟨y1, y2⟩
      dsimp at hy
      subst y1
      rcases zmod2_cases y2 with rfl | rfl <;> simp [psi, hs0, hs1]
    · rintro (rfl | rfl)
      · exact ⟨((0 : ZMod 4), (0 : ZMod 2)), rfl, by simp [psi]⟩
      · exact ⟨((0 : ZMod 4), (1 : ZMod 2)), rfl, by simp [psi, hs1]⟩
  have hne : c2Subgroup.map (psi : G26 →+ G26) ≠ c2Subgroup := by
    intro hEq
    have hmem : ((2 : ZMod 4), (1 : ZMod 2)) ∈ c2Subgroup := by
      rw [← hEq]
      exact (himage _).mpr (Or.inr rfl)
    have hzero := (hmemb _).mp hmem
    exact zmod4_two_ne_zero hzero
  refine ⟨hOrder, hs1, hpsi_formula, hpsi_fix, hpsi_01, hpsi_ne_refl,
    hfix_iff, himage, hne, ?_⟩
  intro φ hφ
  constructor
  · intro hφpsi
    rw [hφpsi]
    exact hne
  · intro hdiff
    rcases (hfix_iff φ).mp hφ with hrefl | hpsi
    · exfalso
      apply hdiff
      rw [hrefl]
      simp
    · exact hpsi

end Arche.Lessons.EasyPieces.AutomorphismsFixingC4
