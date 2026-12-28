import Mathlib
import Arche.Lessons.Sol.L8.B26
import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Shared
import Arche.Lessons.Homomorphisms.Automorphisms

/-!
Certificates for five solutions and witnesses that were left out of earlier batches:
inner automorphisms of dihedral groups, the faulty argument about normal subgroups, relations that hold
up to the centre, the normaliser of the unitriangular group, and an automorphism of `Q_8` of order 3.
-/

namespace Arche.Lessons.Sol.L8.B87

open DihedralGroup QuaternionGroup Subgroup

local notation "Q" => QuaternionGroup 2

/-! ### Inner automorphisms of `D_n` -/

theorem ker_conj (G : Type*) [Group G] : (MulAut.conj : G →* MulAut G).ker = center G := by
  ext g
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · intro h x
    have := DFunLike.congr_fun h x
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
    exact this.symm
  · intro h
    ext x
    rw [MulAut.conj_apply, MulAut.one_apply, ← h x, mul_inv_cancel_right]

theorem card_inn_mul (G : Type*) [Group G] [Finite G] :
    Nat.card (MulAut.conj : G →* MulAut G).range * Nat.card (center G) = Nat.card G := by
  rw [← ker_conj G, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange
    (MulAut.conj : G →* MulAut G)).toEquiv]
  exact (card_eq_card_quotient_mul_card_subgroup _).symm

theorem card_aut_two : Nat.card (MulAut (DihedralGroup 2)) = 6 := by
  have e : MulAut (DihedralGroup 2) ≃ {σ : Equiv.Perm (DihedralGroup 2) // σ 1 = 1} :=
    { toFun := fun f => ⟨f.toEquiv, map_one f⟩
      invFun := fun σ => IsKleinFour.mulEquiv σ.1 σ.2
      left_inv := fun f => by ext x; rfl
      right_inv := fun σ => by ext x; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

theorem card_center_dihedral (n : ℕ) [NeZero n] :
    (n ≤ 2 → Nat.card (center (DihedralGroup n)) = 2 * n) ∧
    (3 ≤ n → Odd n → Nat.card (center (DihedralGroup n)) = 1) ∧
    (4 ≤ n → Even n → Nat.card (center (DihedralGroup n)) = 2) := by
  have c := Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Shared.centre (n := n)
  refine ⟨fun h => ?_, fun h3 ho => ?_, fun h4 he => ?_⟩
  · rw [(c.2.2.1 h).2, card_top, DihedralGroup.nat_card]
  · have : center (DihedralGroup n) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rcases (c.2.2.2.1 h3 x).mp hx with h | ⟨he, _⟩
      · exact h
      · exact absurd he (Nat.not_even_iff_odd.mpr ho)
    rw [this, card_bot]
  · have h3 : 3 ≤ n := by omega
    have e : (center (DihedralGroup n) : Set (DihedralGroup n)) = {1, r ((n / 2 : ℕ) : ZMod n)} := by
      ext x
      rw [SetLike.mem_coe, c.2.2.2.1 h3 x]
      simp [he]
    have ne : (1 : DihedralGroup n) ≠ r ((n / 2 : ℕ) : ZMod n) := by
      intro h
      rw [DihedralGroup.one_def, r.injEq, eq_comm, ZMod.natCast_eq_zero_iff] at h
      have := Nat.le_of_dvd (by omega) h
      omega
    show Nat.card (center (DihedralGroup n) : Set (DihedralGroup n)) = 2
    rw [Nat.card_coe_set_eq, e, Set.ncard_pair ne]

theorem odd_totient_two (n : ℕ) (ho : Odd n) (h3 : 3 ≤ n) (h : n.totient = 2) : n = 3 := by
  have hc : Nat.Coprime 2 n := Nat.coprime_two_left.mpr ho
  have m := Nat.ModEq.pow_totient hc
  rw [h] at m
  have d : n ∣ 3 := by
    have := (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 2 ^ 2)).mp m.symm
    simpa using this
  have := Nat.le_of_dvd (by norm_num) d
  omega

/-- `x.grp.zoo.dihedral-subgroups-and-centre.12.solution` -/
theorem inner_automorphisms_dihedral :
    (∀ n : ℕ, [NeZero n] →
      let Inn := (MulAut.conj : DihedralGroup n →* MulAut (DihedralGroup n)).range
      Nonempty (DihedralGroup n ⧸ center (DihedralGroup n) ≃* Inn) ∧
      (n ≤ 2 → Nat.card Inn = 1) ∧
      (3 ≤ n → Odd n → Nat.card Inn = 2 * n) ∧
      (4 ≤ n → Even n → Nat.card Inn = n) ∧
      (Inn = ⊤ ↔ n = 1 ∨ n = 3)) ∧
    Nat.card (MulAut (DihedralGroup 2)) = 6 ∧
    (∀ n : ℕ, 3 ≤ n → ∀ j : ZMod n,
      MulAut.conj (r j : DihedralGroup n) (r 1) = r 1 ∧
      MulAut.conj (r j : DihedralGroup n) (sr 0) = sr (-(2 * j)) ∧
      MulAut.conj (sr j : DihedralGroup n) (r 1) = (r 1)⁻¹ ∧
      MulAut.conj (sr j : DihedralGroup n) (sr 0) = sr (2 * j)) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ f : MulAut (DihedralGroup n),
      f ∈ (MulAut.conj : DihedralGroup n →* MulAut (DihedralGroup n)).range ↔
        (f (r 1) = r 1 ∨ f (r 1) = r (-1)) ∧
        ∃ b ∈ AddSubgroup.zmultiples (2 : ZMod n), f (sr 0) = sr b) ∧
    (∀ n : ℕ, [NeZero n] →
      (Odd n → AddSubgroup.zmultiples (2 : ZMod n) = ⊤) ∧
      (Even n → Nat.card (AddSubgroup.zmultiples (2 : ZMod n)) = n / 2 ∧
        ∀ b : ZMod n, b ∈ AddSubgroup.zmultiples (2 : ZMod n) ↔ Even b.val)) := by
  have gens : ∀ n : ℕ, ∀ f g : MulAut (DihedralGroup n), f (r 1) = g (r 1) →
      f (sr 0) = g (sr 0) → f = g := by
    intro n f g h1 h2
    have hr : ∀ i : ZMod n, f (r i) = g (r i) := by
      intro i
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
      rw [← r_one_zpow, map_zpow, map_zpow, h1]
    ext x
    cases x with
    | r i => exact hr i
    | sr i =>
      have : (sr i : DihedralGroup n) = sr 0 * r i := by rw [sr_mul_r, zero_add]
      rw [this, map_mul, map_mul, h2, hr]
  have conjs : ∀ n : ℕ, ∀ j : ZMod n,
      MulAut.conj (r j : DihedralGroup n) (r 1) = r 1 ∧
      MulAut.conj (r j : DihedralGroup n) (sr 0) = sr (-(2 * j)) ∧
      MulAut.conj (sr j : DihedralGroup n) (r 1) = (r 1)⁻¹ ∧
      MulAut.conj (sr j : DihedralGroup n) (sr 0) = sr (2 * j) := by
    intro n j
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [MulAut.conj_apply, inv_r, inv_sr, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr,
        r.injEq, sr.injEq] <;> ring
  refine ⟨?_, card_aut_two, fun n _ j => conjs n j, ?_, ?_⟩
  · intro n _ Inn
    have hn : n ≠ 0 := NeZero.ne n
    have key : Nat.card Inn * Nat.card (center (DihedralGroup n)) = 2 * n := by
      rw [card_inn_mul, DihedralGroup.nat_card]
    have c := card_center_dihedral n
    have small : n ≤ 2 → Nat.card Inn = 1 := by
      intro h
      rw [c.1 h] at key
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * n) (by rw [key, one_mul])
    have odd : 3 ≤ n → Odd n → Nat.card Inn = 2 * n := by
      intro h ho
      rwa [c.2.1 h ho, mul_one] at key
    have even : 4 ≤ n → Even n → Nat.card Inn = n := by
      intro h he
      rw [c.2.2 h he] at key
      omega
    have top : Inn = ⊤ ↔ Nat.card Inn = Nat.card (MulAut (DihedralGroup n)) := by
      constructor
      · intro h; rw [h, card_top]
      · intro h; exact eq_top_of_card_eq _ h
    refine ⟨⟨(QuotientGroup.quotientMulEquivOfEq (ker_conj _).symm).trans
      (QuotientGroup.quotientKerEquivRange _)⟩, small, odd, even, ?_⟩
    rw [top]
    have aut : 3 ≤ n → Nat.card (MulAut (DihedralGroup n)) = n * n.totient := fun h =>
      Arche.Lessons.Homomorphisms.Automorphisms.dihedralAutomorphismOrder h
    rcases lt_or_ge n 3 with h | h
    · rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
      · have : Nat.card (MulAut (DihedralGroup 1)) = 1 := by
          have : Subsingleton (MulAut (DihedralGroup 1)) := by
            refine ⟨fun f g => ?_⟩
            have h1 : (r 1 : DihedralGroup 1) = 1 := by decide
            refine gens 1 f g (by rw [h1, map_one, map_one]) ?_
            have key : ∀ f : MulAut (DihedralGroup 1), f (sr 0) = sr 0 := by
              intro f
              have two : ∀ x : DihedralGroup 1, x ≠ 1 → x = sr 0 := by decide
              refine two _ (fun hc => ?_)
              have : (sr 0 : DihedralGroup 1) = 1 := f.injective (by rw [hc, map_one])
              exact absurd this (by decide)
            rw [key f, key g]
          exact Nat.card_of_subsingleton 1
        rw [small (by omega), this]
        simp
      · rw [small le_rfl, card_aut_two]
        simp
    · rw [aut h]
      have tp : 0 < n.totient := Nat.totient_pos.mpr (by omega)
      rcases Nat.even_or_odd n with he | ho
      · have h4 : 4 ≤ n := by
          obtain ⟨k, hk⟩ := he
          omega
        rw [even h4 he]
        constructor
        · intro e
          have : n.totient = 1 :=
            (Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by rw [mul_one]; exact e)).symm
          rcases Nat.totient_eq_one_iff.mp this with h | h <;> omega
        · rintro (rfl | rfl)
          · omega
          · exact absurd he (by decide)
      · rw [odd h ho]
        constructor
        · intro e
          have : n.totient = 2 :=
            (Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by rw [mul_comm n 2]; exact e)).symm
          exact Or.inr (odd_totient_two n ho h this)
        · rintro (rfl | rfl)
          · omega
          · decide
  · intro n _ f
    constructor
    · rintro ⟨g, rfl⟩
      cases g with
      | r j =>
        refine ⟨Or.inl (conjs n j).1, _, ?_, (conjs n j).2.1⟩
        refine neg_mem (AddSubgroup.mem_zmultiples_iff.mpr ⟨j.cast, ?_⟩)
        rw [zsmul_eq_mul, ZMod.intCast_zmod_cast, mul_comm]
      | sr j =>
        refine ⟨Or.inr (by rw [(conjs n j).2.2.1, inv_r]), _, ?_, (conjs n j).2.2.2⟩
        refine AddSubgroup.mem_zmultiples_iff.mpr ⟨j.cast, ?_⟩
        rw [zsmul_eq_mul, ZMod.intCast_zmod_cast, mul_comm]
    · rintro ⟨h1, b, hb, h2⟩
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
      rw [zsmul_eq_mul] at h2
      rcases h1 with h1 | h1
      · refine ⟨r (-(k : ZMod n)), gens n _ _ ?_ ?_⟩
        · rw [(conjs n _).1, h1]
        · rw [(conjs n _).2.1, h2, sr.injEq]
          ring
      · refine ⟨sr (k : ZMod n), gens n _ _ ?_ ?_⟩
        · rw [(conjs n _).2.2.1, h1, inv_r]
        · rw [(conjs n _).2.2.2, h2, sr.injEq, mul_comm]
  · intro n _
    refine ⟨fun ho => ?_, fun he => ?_⟩
    · have u : IsUnit (2 : ZMod n) := by
        have := (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr ho)).isUnit
        simpa using this
      rw [eq_top_iff]
      intro b _
      obtain ⟨v, hv⟩ := u.exists_left_inv
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(b * v).cast, ?_⟩
      rw [zsmul_eq_mul, ZMod.intCast_zmod_cast, mul_assoc, hv, mul_one]
    · have h2 : 2 ∣ n := even_iff_two_dvd.mp he
      constructor
      · have e : ((2 : ℕ) : ZMod n) = 2 := Nat.cast_ofNat
        rw [Nat.card_zmultiples, ← e, ZMod.addOrderOf_coe 2 (NeZero.ne n),
          Nat.gcd_eq_right h2]
      · intro b
        constructor
        · intro hb
          obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
          have : ((b.val : ℤ) : ZMod n) = ((2 * k : ℤ) : ZMod n) := by
            rw [Int.cast_natCast, ZMod.natCast_zmod_val, ← hk, zsmul_eq_mul]
            push_cast; ring
          rw [ZMod.intCast_eq_intCast_iff] at this
          have m2 := this.of_dvd (Int.natCast_dvd_natCast.mpr h2)
          rw [Nat.even_iff]
          unfold Int.ModEq at m2
          omega
        · rintro ⟨k, hk⟩
          refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
          rw [zsmul_eq_mul, Int.cast_natCast]
          conv_rhs => rw [← ZMod.natCast_zmod_val b, hk]
          push_cast; ring

/-! ### The faulty argument that a group with all subgroups normal is abelian -/

/-- `x.grp.zoo.quaternion-group.06.solution` -/
theorem wrong_step_five :
    (∀ (C : Type*) [Group C] [Finite C] [IsCyclic C],
      Nat.card {x : C // orderOf x = Nat.card C} = (Nat.card C).totient ∧
      (3 ≤ Nat.card C → 1 < (Nat.card C).totient)) ∧
    (∀ (G : Type*) [Group G] (x : G),
      zpowers x⁻¹ = zpowers x ∧
      ∀ m : ℕ, m.Coprime (orderOf x) → zpowers (x ^ m) = zpowers x) ∧
    (∀ (G : Type*) [Group G] [Finite G], (∀ x : G, (zpowers x).Normal) → ∀ x y : G,
      y * x * y⁻¹ ∈ zpowers x ∧ orderOf (y * x * y⁻¹) = orderOf x ∧
      zpowers (y * x * y⁻¹) = zpowers x ∧ (y * x * y⁻¹ = x → y * x = x * y)) ∧
    ((∀ x : Q, (zpowers x).Normal) ∧
      (xa 0 : Q) * a 1 * (xa 0)⁻¹ = (a 1)⁻¹ ∧
      (a 1 : Q)⁻¹ = a 2 * a 1 ∧
      zpowers ((a 1 : Q)⁻¹) = zpowers (a 1) ∧ (a 1 : Q)⁻¹ ≠ a 1 ∧
      (xa 0 : Q) * a 1 ≠ a 1 * xa 0) ∧
    (∀ (G : Type*) [Group G] [Finite G] (x : G),
      (∀ z : G, zpowers z = zpowers x → z = x) ↔ orderOf x = 1 ∨ orderOf x = 2) ∧
    (∀ (G : Type*) [Group G], (∀ x : G, x ^ 2 = 1) → ∀ x y : G, x * y = y * x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C _ _ _
    have : Fintype C := Fintype.ofFinite C
    classical
    refine ⟨?_, fun h => ?_⟩
    · rw [Nat.card_eq_fintype_card (α := {x : C // orderOf x = Nat.card C}), Fintype.card_subtype]
      rw [Nat.card_eq_fintype_card]
      exact IsCyclic.card_orderOf_eq_totient dvd_rfl
    · have h0 : 0 < (Nat.card C).totient := Nat.totient_pos.mpr (by omega)
      have h1 : (Nat.card C).totient ≠ 1 := fun e => by
        rcases Nat.totient_eq_one_iff.mp e with e | e <;> omega
      omega
  · intro G _ x
    refine ⟨zpowers_inv, fun m hm => ?_⟩
    refine le_antisymm (zpowers_le.mpr (npow_mem_zpowers x m)) (zpowers_le.mpr ?_)
    obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hm
    exact mem_zpowers_iff.mpr ⟨k, by rw [zpow_natCast]; exact hk⟩
  · intro G _ _ h x y
    have m : y * x * y⁻¹ ∈ zpowers x := (h x).conj_mem x (mem_zpowers x) y
    have o : orderOf (y * x * y⁻¹) = orderOf x := by
      have := (MulAut.conj y).orderOf_eq x
      rwa [MulAut.conj_apply] at this
    refine ⟨m, o, ?_, fun e => mul_inv_eq_iff_eq_mul.mp e⟩
    refine eq_of_le_of_card_ge (zpowers_le.mpr m) ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, o]
  · refine ⟨fun x => Arche.Lessons.Sol.L8.B26.normal_Q _, by decide, by decide, zpowers_inv,
      by decide, by decide⟩
  · intro G _ _ x
    constructor
    · intro h
      have : x⁻¹ = x := h _ zpowers_inv
      have sq : x ^ 2 = 1 := by
        rw [pow_two]
        nth_rewrite 1 [← this]
        exact inv_mul_cancel x
      have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one sq)
      have := orderOf_pos x
      omega
    · intro h z hz
      have zm : z ∈ zpowers x := hz ▸ mem_zpowers z
      have sq : x ^ 2 = 1 := by
        apply orderOf_dvd_iff_pow_eq_one.mp
        rcases h with h | h <;> rw [h]; exact one_dvd _
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp zm
      rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
      · have z1 : z = 1 := by
          rw [← hk, hj, ← two_mul, zpow_mul, zpow_ofNat, sq, one_zpow]
        have : x ∈ zpowers z := hz ▸ mem_zpowers x
        rw [z1, zpowers_one_eq_bot, mem_bot] at this
        rw [z1, this]
      · rw [← hk, hj, zpow_add, zpow_mul, zpow_ofNat, sq, one_zpow, one_mul, zpow_one]
  · intro G _ h x y
    have i : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_right (by rw [← pow_two, h])
    calc x * y = (x * y)⁻¹ := (i _).symm
      _ = y * x := by rw [mul_inv_rev, i, i]

/-! ### Relations that hold only up to the centre -/

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

def va : V4 := Multiplicative.ofAdd (1, 0)
def vb : V4 := Multiplicative.ofAdd (0, 1)

def R1 : Set (FreeGroup (Fin 1)) := {FreeGroup.of 0 ^ 2}

def R2 : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 2, (FreeGroup.of 0 * FreeGroup.of 1) ^ 2}

theorem c2_pres : Nonempty (PresentedGroup R1 ≃* Multiplicative (ZMod 2)) := by
  have rel : ∀ s ∈ R1, FreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ZMod 2)) s = 1 := by
    intro s hs
    rw [R1, Set.mem_singleton_iff] at hs
    subst hs
    rw [map_pow, FreeGroup.lift_apply_of]
    decide
  let f := PresentedGroup.toGroup rel
  let A : PresentedGroup R1 := PresentedGroup.of 0
  have A2 : A * A = 1 := by
    rw [← pow_two]
    exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  have all : ∀ g : PresentedGroup R1, g = 1 ∨ g = A := by
    intro g
    have hg : g ∈ closure (Set.range (PresentedGroup.of (rels := R1))) := by
      rw [PresentedGroup.closure_range_of]; trivial
    induction hg using closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [Subsingleton.elim i 0]
      exact Or.inr rfl
    | one => exact Or.inl rfl
    | mul x y _ _ hx hy =>
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [A2]
    | inv x _ hx =>
      rcases hx with rfl | rfl
      · exact Or.inl inv_one
      · exact Or.inr (inv_eq_of_mul_eq_one_right A2)
  have fA : f A = Multiplicative.ofAdd 1 := PresentedGroup.toGroup.of rel
  refine ⟨MulEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro g hg
    rcases all g with rfl | rfl
    · rfl
    · rw [fA] at hg
      exact absurd hg (by decide)
  · intro y
    have : y = 1 ∨ y = Multiplicative.ofAdd 1 := by revert y; decide
    rcases this with rfl | rfl
    exacts [⟨1, map_one f⟩, ⟨A, fA⟩]

theorem v4_pres : ∃ e : PresentedGroup R2 ≃* V4,
    e (PresentedGroup.of 0) = va ∧ e (PresentedGroup.of 1) = vb := by
  have rel : ∀ s ∈ R2, FreeGroup.lift ![va, vb] s = 1 := by
    intro s hs
    simp only [R2, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl <;>
      simp only [map_pow, map_mul, FreeGroup.lift_apply_of] <;> decide
  let f := PresentedGroup.toGroup rel
  let A : PresentedGroup R2 := PresentedGroup.of 0
  let B : PresentedGroup R2 := PresentedGroup.of 1
  have A2 : A * A = 1 := by
    rw [← pow_two]
    exact PresentedGroup.one_of_mem (by simp [R2])
  have B2 : B * B = 1 := by
    rw [← pow_two]
    exact PresentedGroup.one_of_mem (by simp [R2])
  have AB2 : (A * B) * (A * B) = 1 := by
    rw [← pow_two]
    exact PresentedGroup.one_of_mem (rels := R2) (x := (FreeGroup.of 0 * FreeGroup.of 1) ^ 2)
      (by simp [R2])
  have Ai : A⁻¹ = A := inv_eq_of_mul_eq_one_right A2
  have Bi : B⁻¹ = B := inv_eq_of_mul_eq_one_right B2
  have BA : B * A = A * B := by
    have := inv_eq_of_mul_eq_one_right AB2
    rwa [mul_inv_rev, Ai, Bi] at this
  have c1 : ∀ z : PresentedGroup R2, A * (A * z) = z := fun z => by rw [← mul_assoc, A2, one_mul]
  have c2 : ∀ z : PresentedGroup R2, B * (A * z) = A * (B * z) := fun z => by
    rw [← mul_assoc, BA, mul_assoc]
  have all : ∀ g : PresentedGroup R2, g = 1 ∨ g = A ∨ g = B ∨ g = A * B := by
    intro g
    have hg : g ∈ closure (Set.range (PresentedGroup.of (rels := R2))) := by
      rw [PresentedGroup.closure_range_of]; trivial
    induction hg using closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    | one => exact Or.inl rfl
    | mul x y _ _ hx hy =>
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        simp only [one_mul, mul_one, mul_assoc, A2, B2, BA, c1, c2, true_or, or_true]
    | inv x _ hx =>
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl inv_one
      · exact Or.inr (Or.inl Ai)
      · exact Or.inr (Or.inr (Or.inl Bi))
      · exact Or.inr (Or.inr (Or.inr (by rw [mul_inv_rev, Ai, Bi, BA])))
  have fA : f A = va := PresentedGroup.toGroup.of rel
  have fB : f B = vb := PresentedGroup.toGroup.of rel
  refine ⟨MulEquiv.ofBijective f ⟨?_, ?_⟩, fA, fB⟩
  · rw [injective_iff_map_eq_one]
    intro g hg
    rcases all g with rfl | rfl | rfl | rfl
    · rfl
    · rw [fA] at hg; exact absurd hg (by decide)
    · rw [fB] at hg; exact absurd hg (by decide)
    · rw [map_mul, fA, fB] at hg; exact absurd hg (by decide)
  · intro y
    have : y = 1 ∨ y = va ∨ y = vb ∨ y = va * vb := by revert y; decide
    rcases this with rfl | rfl | rfl | rfl
    exacts [⟨1, map_one f⟩, ⟨A, fA⟩, ⟨B, fB⟩, ⟨A * B, by rw [map_mul, fA, fB]⟩]

/-- `tech.define-on-generators-and-check-relations.false-relations-up-to-the-centre.witness` -/
theorem relations_up_to_centre :
    (¬ ∀ (X : Type) (R : Set (FreeGroup X)) (H : Type) [Group H] (h : X → H),
      (∀ s ∈ R, FreeGroup.lift h s ∈ center H) →
      ∃ f : PresentedGroup R →* H, ∀ x, f (PresentedGroup.of x) = h x) ∧
    (Nonempty (PresentedGroup R1 ≃* Multiplicative (ZMod 2)) ∧
      let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
      zpowers g = ⊤ ∧ g ^ 2 ∈ center (Multiplicative (ZMod 4)) ∧ g ^ 2 ≠ 1 ∧
      ¬ ∃ f : PresentedGroup R1 →* Multiplicative (ZMod 4), f (PresentedGroup.of 0) = g) ∧
    (Nonempty (PresentedGroup R2 ≃* V4) ∧
      (a 1 : Q) ^ 2 = a 2 ∧ (xa 0 : Q) ^ 2 = a 2 ∧ ((a 1 : Q) * xa 0) ^ 2 = a 2 ∧
      (a 2 : Q) ∈ center Q ∧ (a 2 : Q) ≠ 1 ∧
      (¬ ∃ f : PresentedGroup R2 →* Q,
        f (PresentedGroup.of 0) = a 1 ∧ f (PresentedGroup.of 1) = xa 0) ∧
      (∀ x : Q, x ^ 2 = 1 ↔ x = 1 ∨ x = a 2) ∧
      (∀ (f : V4 →* Q) (v : V4), f v = 1 ∨ f v = a 2) ∧
      Nat.card (V4 →* Q) = 4) ∧
    (∀ (X : Type) (R : Set (FreeGroup X)) (H : Type) [Group H] (Z : Subgroup H) [Z.Normal]
      (h : X → H), Z ≤ center H → (∀ s ∈ R, FreeGroup.lift h s ∈ Z) →
      ∃ f : PresentedGroup R →* H ⧸ Z, ∀ x, f (PresentedGroup.of x) = QuotientGroup.mk (h x)) ∧
    (∀ [(zpowers (a 2 : Q)).Normal],
      ∃ e : PresentedGroup R2 ≃* Q ⧸ zpowers (a 2 : Q),
        e (PresentedGroup.of 0) = QuotientGroup.mk (a 1) ∧
        e (PresentedGroup.of 1) = QuotientGroup.mk (xa 0)) := by
  have sq : ∀ x : Q, x ^ 2 = 1 ↔ x = 1 ∨ x = a 2 := by decide
  have cen : (a 2 : Q) ∈ center Q := (Arche.Lessons.Sol.L8.B26.center_Q _).mpr (Or.inr rfl)
  have none1 : ¬ ∃ f : PresentedGroup R1 →* Multiplicative (ZMod 4),
      f (PresentedGroup.of 0) = Multiplicative.ofAdd 1 := by
    rintro ⟨f, hf⟩
    have : (PresentedGroup.of 0 : PresentedGroup R1) ^ 2 = 1 :=
      PresentedGroup.one_of_mem (Set.mem_singleton _)
    have := congrArg f this
    rw [map_pow, map_one, hf] at this
    exact absurd this (by decide)
  have val : ∀ (f : V4 →* Q) (v : V4), f v = 1 ∨ f v = a 2 := by
    intro f v
    rw [← sq, ← map_pow]
    have : v ^ 2 = 1 := by revert v; decide
    rw [this, map_one]
  have step : ∀ (X : Type) (R : Set (FreeGroup X)) (H : Type) [Group H] (Z : Subgroup H) [Z.Normal]
      (h : X → H), Z ≤ center H → (∀ s ∈ R, FreeGroup.lift h s ∈ Z) →
      ∃ f : PresentedGroup R →* H ⧸ Z, ∀ x, f (PresentedGroup.of x) = QuotientGroup.mk (h x) := by
    intro X R H _ Z _ h _ hr
    have rel : ∀ s ∈ R, FreeGroup.lift (fun x => (QuotientGroup.mk (h x) : H ⧸ Z)) s = 1 := by
      intro s hs
      have e : FreeGroup.lift (fun x => (QuotientGroup.mk (h x) : H ⧸ Z)) =
          (QuotientGroup.mk' Z).comp (FreeGroup.lift h) := by
        ext x; simp
      rw [e, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hr s hs
    exact ⟨PresentedGroup.toGroup rel, fun x => PresentedGroup.toGroup.of rel⟩
  have card4 : Nat.card (V4 →* Q) = 4 := by
    let S := {x : Q // x = 1 ∨ x = a 2}
    have mul : ∀ s t : Q, (s = 1 ∨ s = a 2) → (t = 1 ∨ t = a 2) → ∀ u v : V4,
        s ^ (Multiplicative.toAdd (u * v)).1.val * t ^ (Multiplicative.toAdd (u * v)).2.val =
          (s ^ (Multiplicative.toAdd u).1.val * t ^ (Multiplicative.toAdd u).2.val) * (s ^ (Multiplicative.toAdd v).1.val * t ^ (Multiplicative.toAdd v).2.val) := by
      rintro s t (rfl | rfl) (rfl | rfl) <;> decide
    let mk : S × S → (V4 →* Q) := fun p =>
      MonoidHom.mk' (fun u => p.1.1 ^ (Multiplicative.toAdd u).1.val * p.2.1 ^ (Multiplicative.toAdd u).2.val)
        (mul p.1.1 p.2.1 p.1.2 p.2.2)
    have e : (V4 →* Q) ≃ S × S :=
      { toFun := fun f => (⟨f va, val f va⟩, ⟨f vb, val f vb⟩)
        invFun := mk
        left_inv := fun f => by
          have hu : ∀ w : V4,
              w = va ^ (Multiplicative.toAdd w).1.val * vb ^ (Multiplicative.toAdd w).2.val := by
            decide
          refine MonoidHom.ext fun u : V4 => ?_
          conv_rhs => rw [hu u, map_mul, map_pow, map_pow]
          rfl
        right_inv := fun p => by
          obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := p
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
          · show s ^ 1 * t ^ 0 = s
            simp
          · show s ^ 0 * t ^ 1 = t
            simp }
    rw [Nat.card_congr e, Nat.card_prod]
    have : Nat.card S = 2 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [this]
  obtain ⟨e2, e2a, e2b⟩ := v4_pres
  refine ⟨?_, ⟨c2_pres, ?_, ?_, by decide, none1⟩,
    ⟨⟨e2⟩, by decide, by decide, by decide, cen, by decide, ?_, sq, val, card4⟩, step, ?_⟩
  · intro h
    refine none1 ?_
    obtain ⟨f, hf⟩ := h (Fin 1) R1 (Multiplicative (ZMod 4))
      (fun _ => Multiplicative.ofAdd 1) (fun s _ => by
        rw [CommGroup.center_eq_top]; trivial)
    exact ⟨f, hf 0⟩
  · rw [eq_top_iff]
    intro x _
    have h : ∀ y : Multiplicative (ZMod 4),
        Multiplicative.ofAdd (1 : ZMod 4) ^ (Multiplicative.toAdd y).val = y := by decide
    exact mem_zpowers_iff.mpr ⟨((Multiplicative.toAdd x).val : ℤ), by rw [zpow_natCast]; exact h x⟩
  · rw [CommGroup.center_eq_top]; trivial
  · rintro ⟨f, hf, -⟩
    have := val (f.comp e2.symm.toMonoidHom) va
    have e : e2.symm va = PresentedGroup.of 0 := by rw [← e2a, e2.symm_apply_apply]
    rw [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, e, hf] at this
    exact absurd this (by decide)
  · intro _
    have le : zpowers (a 2 : Q) ≤ center Q := zpowers_le.mpr cen
    have m2 : (a 2 : Q) ∈ zpowers (a 2 : Q) := mem_zpowers _
    obtain ⟨f, hf⟩ := step (Fin 2) R2 Q (zpowers (a 2 : Q)) ![a 1, xa 0] le (fun s hs => by
      simp only [R2, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl <;>
        simp only [map_pow, map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
          Matrix.cons_val_one]
      · rw [show (a 1 : Q) ^ 2 = a 2 by decide]; exact m2
      · rw [show (xa 0 : Q) ^ 2 = a 2 by decide]; exact m2
      · rw [show ((a 1 : Q) * xa 0) ^ 2 = a 2 by decide]; exact m2)
    have surj : Function.Surjective f := by
      intro y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      have gen : ∀ x : Q, ∃ i j : Fin 4, x = a 1 ^ (i : ℕ) * xa 0 ^ (j : ℕ) := by decide
      obtain ⟨i, j, rfl⟩ := gen x
      refine ⟨PresentedGroup.of 0 ^ (i : ℕ) * PresentedGroup.of 1 ^ (j : ℕ), ?_⟩
      rw [map_mul, map_pow, map_pow, hf, hf]
      rfl
    have cz : Nat.card (zpowers (a 2 : Q)) = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    have cq : Nat.card (Q ⧸ zpowers (a 2 : Q)) = 4 := by
      have h := card_eq_card_quotient_mul_card_subgroup (zpowers (a 2 : Q))
      have h8 : Nat.card Q = 8 := by
        rw [Nat.card_eq_fintype_card]; rfl
      rw [h8, cz] at h
      omega
    have cp : Nat.card (PresentedGroup R2) = 4 := by
      rw [Nat.card_congr e2.toEquiv, Nat.card_eq_fintype_card]; rfl
    have : Finite (PresentedGroup R2) := Finite.of_equiv _ e2.symm.toEquiv
    refine ⟨MulEquiv.ofBijective f ?_, hf 0, hf 1⟩
    rw [Nat.bijective_iff_surjective_and_card]
    exact ⟨surj, by rw [cp, cq]⟩

/-! ### The normaliser of the unitriangular group in `GL_2(F_p)` -/

section Normaliser

open Matrix

variable (p : ℕ) [Fact p.Prime]

abbrev G2 := GL (Fin 2) (ZMod p)

def Bs : Subgroup (G2 p) where
  carrier := {g | g.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_setOf_eq] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, hg, hh]
  inv_mem' {g} hg := by
    simp only [Set.mem_setOf_eq] at *
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp [hg]

def Us : Subgroup (G2 p) where
  carrier := {g | g.val 0 0 = 1 ∧ g.val 1 0 = 0 ∧ g.val 1 1 = 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    obtain ⟨a, b, c⟩ := hg
    obtain ⟨d, e, f⟩ := hh
    refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, e, f]
  inv_mem' {g} hg := by
    obtain ⟨a, b, c⟩ := hg
    have d : g.val.det = 1 := by rw [det_fin_two, a, b, c]; ring
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [Matrix.coe_units_inv, Matrix.inv_def, d, Matrix.adjugate_fin_two] <;> simp [a, b, c]

def Ls : Subgroup (G2 p) where
  carrier := {g | g.val 0 0 = 1 ∧ g.val 0 1 = 0 ∧ g.val 1 1 = 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    obtain ⟨a, b, c⟩ := hg
    obtain ⟨d, e, f⟩ := hh
    refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, e, f]
  inv_mem' {g} hg := by
    obtain ⟨a, b, c⟩ := hg
    have d : g.val.det = 1 := by rw [det_fin_two, a, b, c]; ring
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [Matrix.coe_units_inv, Matrix.inv_def, d, Matrix.adjugate_fin_two] <;> simp [a, b, c]

def mkG (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : M.det ≠ 0) : G2 p :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero M h

@[simp] theorem mkG_val (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : M.det ≠ 0) :
    (mkG p M h).val = M := rfl

def uu (b : ZMod p) : G2 p := mkG p !![1, b; 0, 1] (by rw [det_fin_two_of]; simp)
def ll (b : ZMod p) : G2 p := mkG p !![1, 0; b, 1] (by rw [det_fin_two_of]; simp)

theorem uu_mem (b : ZMod p) : uu p b ∈ Us p := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [uu]

theorem ll_mem (b : ZMod p) : ll p b ∈ Ls p := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ll]

theorem cardU : Nat.card (Us p) = p := by
  have e : ZMod p ≃ Us p := by
    refine Equiv.ofBijective (fun b => ⟨uu p b, uu_mem p b⟩) ⟨fun b c h => ?_, fun g => ?_⟩
    · have := congrArg (fun z : Us p => z.1.val 0 1) h
      simpa [uu] using this
    · obtain ⟨g, a, b, c⟩ := g
      refine ⟨g.val 0 1, Subtype.ext (Units.ext ?_)⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [uu, a, b, c]
  rw [← Nat.card_congr e, Nat.card_zmod]

theorem cardL : Nat.card (Ls p) = p := by
  have e : ZMod p ≃ Ls p := by
    refine Equiv.ofBijective (fun b => ⟨ll p b, ll_mem p b⟩) ⟨fun b c h => ?_, fun g => ?_⟩
    · have := congrArg (fun z : Ls p => z.1.val 1 0) h
      simpa [ll] using this
    · obtain ⟨g, a, b, c⟩ := g
      refine ⟨g.val 1 0, Subtype.ext (Units.ext ?_)⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ll, a, b, c]
  rw [← Nat.card_congr e, Nat.card_zmod]

theorem cardB : Nat.card (Bs p) = p * (p - 1) ^ 2 := by
  have hd : ∀ (x y : (ZMod p)ˣ) (b : ZMod p), (!![(x : ZMod p), b; 0, y]).det ≠ 0 := by
    intro x y b
    rw [det_fin_two_of]
    simp
  have e : (ZMod p)ˣ × (ZMod p)ˣ × ZMod p ≃ Bs p := by
    refine Equiv.ofBijective (fun t => ⟨mkG p _ (hd t.1 t.2.1 t.2.2), by
      show (!![(t.1 : ZMod p), t.2.2; 0, t.2.1]) 1 0 = 0
      simp⟩) ⟨?_, ?_⟩
    · rintro ⟨x, y, b⟩ ⟨x', y', b'⟩ h
      have h' := congrArg (fun z : Bs p => z.1.val) h
      simp only [mkG_val] at h'
      have h1 := congrFun (congrFun h' 0) 0
      have h2 := congrFun (congrFun h' 1) 1
      have h3 := congrFun (congrFun h' 0) 1
      simp at h1 h2 h3
      obtain rfl := Units.ext h1
      obtain rfl := Units.ext h2
      subst h3
      rfl
    · rintro ⟨g, hg⟩
      have hg' : g.val 1 0 = 0 := hg
      have d : g.val.det ≠ 0 := by
        have := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
        exact this.ne_zero
      rw [det_fin_two, hg', mul_zero, sub_zero] at d
      refine ⟨(Units.mk0 _ (left_ne_zero_of_mul d), Units.mk0 _ (right_ne_zero_of_mul d),
        g.val 0 1), Subtype.ext (Units.ext ?_)⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hg']
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card, ZMod.card_units]
  ring

theorem cardG : Nat.card (G2 p) = (p ^ 2 - 1) * (p ^ 2 - p) ∧
    (p ^ 2 - 1) * (p ^ 2 - p) = p * (p - 1) ^ 2 * (p + 1) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  refine ⟨?_, ?_⟩
  · rw [Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]
    simp
  · have h2 : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
    have h1 : 1 ≤ p ^ 2 := le_trans hp h2
    zify [h1, h2, hp]
    ring

theorem U_le_B : Us p ≤ Bs p := fun _ h => h.2.1

theorem B_le_norm : Bs p ≤ normalizer (Us p : Set (G2 p)) := by
  have key : ∀ b ∈ Bs p, ∀ u ∈ Us p, b * u * b⁻¹ ∈ Us p := by
    intro b hb u ⟨u00, u10, u11⟩
    have hb' : b.val 1 0 = 0 := hb
    have d : b.val.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp b.isUnit).ne_zero
    have d' : b.val 0 0 * b.val 1 1 ≠ 0 := by
      rwa [det_fin_two, hb', mul_zero, sub_zero] at d
    have h0 := left_ne_zero_of_mul d'
    have h1 := right_ne_zero_of_mul d'
    have c : b * u = uu p (b.val 0 0 * u.val 0 1 / b.val 1 1) * b := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [uu, Matrix.mul_apply, Fin.sum_univ_two, hb', u00, u10, u11]
      field_simp
      ring
    rw [c, mul_inv_cancel_right]
    exact uu_mem p _
  intro b hb
  rw [mem_normalizer_iff]
  intro u
  refine ⟨key b hb u, fun h => ?_⟩
  have := key b⁻¹ (inv_mem hb) _ h
  rwa [inv_inv, show b⁻¹ * (b * u * b⁻¹) * b = u by group] at this

/-- The direct route: a matrix that normalises `U` is upper triangular. -/
theorem norm_le_B : normalizer (Us p : Set (G2 p)) ≤ Bs p := by
  intro g hg
  have h := (mem_normalizer_iff'' (H := Us p)).mp hg (uu p 1) |>.mp (uu_mem p 1)
  set w := g⁻¹ * uu p 1 * g with hw
  have e : uu p 1 * g = g * w := by rw [hw]; group
  have e' := congrArg (fun z : G2 p => z.val 0 0) e
  obtain ⟨w00, w10, -⟩ := h
  simp [uu, Matrix.mul_apply, Fin.sum_univ_two, w00, w10] at e'
  exact e'

theorem norm_eq_B : normalizer (Us p : Set (G2 p)) = Bs p :=
  le_antisymm (norm_le_B p) (B_le_norm p)

theorem pfac : (p * (p - 1) ^ 2 * (p + 1)).factorization p = 1 := by
  have hp : p.Prime := Fact.out
  have h1 : 1 < p := hp.one_lt
  have a : ¬ p ∣ p - 1 := fun h => by
    have := Nat.le_of_dvd (by omega) h; omega
  have b : ¬ p ∣ p + 1 := fun h => by
    have := (Nat.dvd_add_right (dvd_refl p)).mp h
    have := Nat.le_of_dvd one_pos this; omega
  have a0 : p - 1 ≠ 0 := by omega
  rw [Nat.factorization_mul (mul_ne_zero hp.ne_zero (pow_ne_zero _ a0)) (by omega),
    Nat.factorization_mul hp.ne_zero (pow_ne_zero _ a0), Nat.factorization_pow]
  simp [hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd a,
    Nat.factorization_eq_zero_of_not_dvd b]

/-- `x.tech.compare-sizes-to-force-equality.13.solution` -/
theorem normaliser_of_unitriangular :
    -- (d)
    (Nat.card (G2 p) = (p ^ 2 - 1) * (p ^ 2 - p) ∧
      (p ^ 2 - 1) * (p ^ 2 - p) = p * (p - 1) ^ 2 * (p + 1) ∧
      Nat.card (Bs p) = p * (p - 1) ^ 2 ∧ (Bs p).index = p + 1) ∧
    -- (f)
    (((Us p).subgroupOf (Bs p)).Normal ∧ Bs p ≤ normalizer (Us p : Set (G2 p))) ∧
    -- (i)
    (Nat.card (Us p) = p ∧ (Nat.card (G2 p)).factorization p = 1 ∧
      (∃ P : Sylow p (G2 p), (P : Subgroup (G2 p)) = Us p) ∧
      Nat.card (Sylow p (G2 p)) = (normalizer (Us p : Set (G2 p))).index) ∧
    -- (a)
    (normalizer (Us p : Set (G2 p))).index ∣ p + 1 ∧
    -- (g)
    (Nat.card (Sylow p (G2 p)) ≡ 1 [MOD p] ∧
      ∀ d, d ∣ p + 1 → d ≡ 1 [MOD p] → d = 1 ∨ d = p + 1) ∧
    -- (b)
    (Ls p ≠ Us p ∧ Nat.card (Ls p) = p ∧ Nat.card (Sylow p (G2 p)) ≠ 1 ∧
      Nat.card (Sylow p (G2 p)) = p + 1) ∧
    -- (e)
    ((normalizer (Us p : Set (G2 p))).index = (Bs p).index ∧
      Nat.card (normalizer (Us p : Set (G2 p))) = Nat.card (Bs p) ∧
      normalizer (Us p : Set (G2 p)) = Bs p) ∧
    -- (c) is true but bounds the centraliser only
    (centralizer (Us p : Set (G2 p)) ≤ Bs p ∧
      centralizer (Us p : Set (G2 p)) ≤ normalizer (Us p : Set (G2 p))) ∧
    -- (h)
    ((3 ≤ p → ∃ g : G2 p, g.val = !![1, 0; 0, -1] ∧ (∀ b : ZMod p, g * uu p b * g⁻¹ = uu p (-b)) ∧
        g ∈ normalizer (Us p : Set (G2 p)) ∧ g ∉ centralizer (Us p : Set (G2 p)) ∧
        normalizer (Us p : Set (G2 p)) ≠ centralizer (Us p : Set (G2 p))) ∧
      (∀ x ∈ Us p, ∀ y ∈ Us p, x * y = y * x) ∧
      (p = 2 → Bs p = Us p ∧
        normalizer (Us p : Set (G2 p)) = centralizer (Us p : Set (G2 p)))) ∧
    -- the direct route
    ((∀ v : Fin 2 → ZMod p, (∀ u ∈ Us p, u.val.mulVec v = v) ↔ v 1 = 0) ∧
      normalizer (Us p : Set (G2 p)) ≤ Bs p) := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 < p := hp.one_lt
  obtain ⟨g1, g2⟩ := cardG p
  have hB := cardB p
  have hBpos : 0 < p * (p - 1) ^ 2 :=
    Nat.mul_pos hp.pos (pow_pos (by omega) _)
  have idx : (Bs p).index = p + 1 := by
    have := (Bs p).card_mul_index
    rw [hB, g1, g2] at this
    exact Nat.eq_of_mul_eq_mul_left hBpos this
  have fac : (Nat.card (G2 p)).factorization p = 1 := by rw [g1, g2, pfac]
  have hU : Nat.card (Us p) = p ^ (Nat.card (G2 p)).factorization p := by
    rw [fac, pow_one, cardU]
  let P : Sylow p (G2 p) := Sylow.ofCard (Us p) hU
  have hL : Nat.card (Ls p) = p ^ (Nat.card (G2 p)).factorization p := by
    rw [fac, pow_one, cardL]
  let P' : Sylow p (G2 p) := Sylow.ofCard (Ls p) hL
  have PU : (P : Subgroup (G2 p)) = Us p := Sylow.coe_ofCard _ _
  have np : Nat.card (Sylow p (G2 p)) = (normalizer (Us p : Set (G2 p))).index :=
    P.card_eq_index_normalizer.trans
      (congrArg (fun S : Subgroup (G2 p) => (normalizer (S : Set (G2 p))).index) PU)
  have dvd : (normalizer (Us p : Set (G2 p))).index ∣ p + 1 := idx ▸ index_dvd_of_le (B_le_norm p)
  have modp : Nat.card (Sylow p (G2 p)) ≡ 1 [MOD p] := card_sylow_modEq_one p (G2 p)
  have divs : ∀ d, d ∣ p + 1 → d ≡ 1 [MOD p] → d = 1 ∨ d = p + 1 := by
    intro d hd hm
    have dpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have dle : d ≤ p + 1 := Nat.le_of_dvd (by omega) hd
    have := (Nat.modEq_iff_dvd' (show 1 ≤ d by omega)).mp hm.symm
    rcases Nat.eq_zero_or_pos (d - 1) with h | h
    · omega
    · have := Nat.le_of_dvd h this
      omega
  have LU : Ls p ≠ Us p := by
    intro h
    have := (h ▸ ll_mem p 1 : ll p 1 ∈ Us p).2.1
    simp [ll] at this
  have n1 : Nat.card (Sylow p (G2 p)) ≠ 1 := by
    intro h
    have : Subsingleton (Sylow p (G2 p)) := (Nat.card_eq_one_iff_unique.mp h).1
    exact LU (congrArg (fun Z : Sylow p (G2 p) => (Z : Subgroup (G2 p))) (Subsingleton.elim P' P))
  have npe : Nat.card (Sylow p (G2 p)) = p + 1 :=
    (divs _ (np ▸ dvd) modp).resolve_left n1
  have cenB : centralizer (Us p : Set (G2 p)) ≤ Bs p := by
    intro g hg
    have h := mem_centralizer_iff.mp hg (uu p 1) (uu_mem p 1)
    have e := congrArg (fun z : G2 p => z.val 0 0) h
    simp [uu, Matrix.mul_apply, Fin.sum_univ_two] at e
    exact e
  have cenN : centralizer (Us p : Set (G2 p)) ≤ normalizer (Us p : Set (G2 p)) :=
    cenB.trans (B_le_norm p)
  have ab : ∀ x ∈ Us p, ∀ y ∈ Us p, x * y = y * x := by
    intro x hx y hy
    obtain ⟨x00, x10, x11⟩ := hx
    obtain ⟨y00, y10, y11⟩ := hy
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, x00, x10, x11, y00, y10, y11]
    ring
  refine ⟨⟨g1, g2, hB, idx⟩, ⟨?_, B_le_norm p⟩, ⟨cardU p, fac, ⟨P, PU⟩, np⟩, dvd, ⟨modp, divs⟩,
    ⟨LU, cardL p, n1, npe⟩, ⟨?_, ?_, norm_eq_B p⟩, ⟨cenB, cenN⟩, ⟨?_, ab, ?_⟩, ⟨?_, norm_le_B p⟩⟩
  · exact (normal_subgroupOf_iff_le_normalizer (U_le_B p)).mpr (B_le_norm p)
  · rw [norm_eq_B]
  · rw [norm_eq_B]
  · intro h3
    have two : (2 : ZMod p) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd two_pos this
      omega
    let g : G2 p := mkG p !![1, 0; 0, -1] (by rw [det_fin_two_of]; simp)
    have conj : ∀ b : ZMod p, g * uu p b * g⁻¹ = uu p (-b) := by
      intro b
      rw [mul_inv_eq_iff_eq_mul]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [g, uu, Matrix.mul_apply, Fin.sum_univ_two]
    have gB : g ∈ Bs p := by
      show g.val 1 0 = 0
      simp [g]
    have gc : g ∉ centralizer (Us p : Set (G2 p)) := by
      intro h
      have h' := mem_centralizer_iff.mp h (uu p 1) (uu_mem p 1)
      have e := congrArg (fun z : G2 p => z.val 0 1) h'
      simp [g, uu, Matrix.mul_apply, Fin.sum_univ_two] at e
      apply two
      linear_combination -e
    exact ⟨g, rfl, conj, B_le_norm p gB, gc, fun h => gc (h ▸ B_le_norm p gB)⟩
  · intro h2
    have eq : Bs p = Us p := by
      refine (eq_of_le_of_card_ge (U_le_B p) ?_).symm
      rw [hB, cardU]
      subst h2
      norm_num
    refine ⟨eq, le_antisymm ?_ cenN⟩
    rw [norm_eq_B, eq]
    intro x hx
    exact mem_centralizer_iff.mpr (fun y hy => ab y hy x hx)
  · intro v
    constructor
    · intro h
      have := congrFun (h _ (uu_mem p 1)) 0
      simpa [uu, mulVec, dotProduct, Fin.sum_univ_two] using this
    · rintro h u ⟨a, b, c⟩
      ext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, a, b, c, h]

end Normaliser

/-! ### The order of the lines (part of the same answer) -/

/-- The five lines before (b) and (e), numbered d = 0, f = 1, i = 2, a = 3, g = 4. A line order is
admissible when d is before i, i before g, and d and f before a. -/
def Admissible (l : List (Fin 5)) : Prop :=
  l.idxOf 0 < l.idxOf 2 ∧ l.idxOf 2 < l.idxOf 4 ∧ l.idxOf 0 < l.idxOf 3 ∧ l.idxOf 1 < l.idxOf 3

instance : DecidablePred Admissible := fun _ => by unfold Admissible; infer_instance

/-- `x.tech.compare-sizes-to-force-equality.13.solution` (the count of correct orders) -/
theorem nine_orders :
    let orders : Finset (List (Fin 5)) :=
      {[0, 1, 2, 3, 4], [0, 1, 2, 4, 3], [0, 1, 3, 2, 4], [0, 2, 1, 3, 4], [0, 2, 1, 4, 3],
       [0, 2, 4, 1, 3], [1, 0, 2, 3, 4], [1, 0, 2, 4, 3], [1, 0, 3, 2, 4]}
    orders.card = 9 ∧
    ∀ l : List (Fin 5), l.Perm [0, 1, 2, 3, 4] → (Admissible l ↔ l ∈ orders) := by
  intro orders
  refine ⟨by decide, fun l hl => ?_⟩
  have h : ∀ l ∈ ([0, 1, 2, 3, 4] : List (Fin 5)).permutations', Admissible l ↔ l ∈ orders := by
    decide +kernel
  exact h l (List.mem_permutations'.mpr hl)

/-! ### An automorphism of `Q_8` of order three -/

/-- `x.tech.define-on-generators-and-check-relations.11.solution` -/
theorem automorphism_of_order_three :
    let a' : Q := a 1
    let b : Q := xa 0
    let c : Q := a' * b
    -- the presentation data
    (a' ^ 4 = 1 ∧ a' ^ 2 = b ^ 2 ∧ b * a' * b⁻¹ = a'⁻¹) ∧
    -- C
    (b * a' = a'⁻¹ * b ∧ a' * b * a' = b) ∧
    -- G and E
    (b ^ 4 = 1 ∧ b ^ 2 = c ^ 2 ∧ c * b * c⁻¹ = b⁻¹) ∧
    -- F, A, I, D
    (∃ φ : MulAut Q, φ a' = b ∧ φ b = c ∧ a' = c * b⁻¹ ∧
      (φ ^ 2) a' = c ∧ (φ ^ 3) a' = a' ∧ (φ ^ 2) b = a' ∧ (φ ^ 3) b = b ∧
      φ ^ 3 = 1 ∧ φ ≠ 1 ∧ φ ^ 2 ≠ 1 ∧ orderOf φ = 3) ∧
    (∀ ψ χ : Q →* Q, ψ a' = χ a' → ψ b = χ b → ψ = χ) ∧
    -- why B does not belong
    (orderOf a' = 4 ∧ orderOf b = 4 ∧ orderOf c = 4 ∧ orderOf b⁻¹ = 4 ∧
      (¬ ∃ ψ : Q →* Q, ψ a' = b ∧ ψ b = b⁻¹) ∧ b ^ 2 ≠ 1) ∧
    -- why H does not belong
    (∀ [(zpowers (a 2 : Q)).Normal],
      (QuotientGroup.mk' (zpowers (a 2 : Q))) a' ≠ (QuotientGroup.mk' (zpowers (a 2 : Q))) b ∧
      Nat.card (QuotientGroup.mk' (zpowers (a 2 : Q))).ker = 2) := by
  intro a' b c
  have good : Arche.Lessons.Sol.L8.B26.Good b c := by
    unfold Arche.Lessons.Sol.L8.B26.Good
    refine ⟨by decide, by decide⟩
  set φ := Arche.Lessons.Sol.L8.B26.aut b c good with hφ
  have pa : φ a' = b := (Arche.Lessons.Sol.L8.B26.vals b c good) |> fun _ => by
    rw [hφ, Arche.Lessons.Sol.L8.B26.aut_apply]; decide
  have pb : φ b = c := by rw [hφ, Arche.Lessons.Sol.L8.B26.aut_apply]; decide
  have pc : φ c = a' := by
    show φ (a' * b) = a'
    rw [map_mul, pa, pb]; decide
  have s2 : ∀ x, (φ ^ 2) x = φ (φ x) := fun x => by rw [pow_two, MulAut.mul_apply]
  have s3 : ∀ x, (φ ^ 3) x = φ (φ (φ x)) := fun x => by
    rw [pow_succ, MulAut.mul_apply, s2]
  have h3 : φ ^ 3 = 1 := by
    apply Arche.Lessons.Sol.L8.B26.aut_ext
    · show (φ ^ 3) a' = a'
      rw [s3, pa, pb, pc]
    · show (φ ^ 3) b = b
      rw [s3, pb, pc, pa]
  have n1 : φ ≠ 1 := fun h => by
    have : φ a' = a' := by rw [h]; rfl
    rw [pa] at this
    exact absurd this (by decide)
  have n2 : φ ^ 2 ≠ 1 := fun h => by
    have : (φ ^ 2) a' = a' := by rw [h]; rfl
    rw [s2, pa, pb] at this
    exact absurd this (by decide)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have o : ∀ x : Q, x ^ 4 = 1 → x ^ 2 ≠ 1 → orderOf x = 4 := fun x h4 h2 =>
    orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
  refine ⟨by decide, by decide, by decide,
    ⟨φ, pa, pb, by decide, ?_, ?_, ?_, ?_, h3, n1, n2, orderOf_eq_prime h3 n1⟩, ?_,
    ⟨o _ (by decide) (by decide), o _ (by decide) (by decide), o _ (by decide) (by decide),
      o _ (by decide) (by decide), ?_, by decide⟩, ?_⟩
  · rw [s2, pa, pb]
  · rw [s3, pa, pb, pc]
  · rw [s2, pb, pc]
  · rw [s3, pb, pc, pa]
  · intro ψ χ h1 h2
    have g1 : ∀ i : ZMod (2 * 2), (QuaternionGroup.a i : Q) = a' ^ i.val := by decide
    have g2 : ∀ i : ZMod (2 * 2), (xa i : Q) = b * a' ^ i.val := by decide
    ext x
    cases x with
    | a i => rw [g1 i, map_pow, map_pow, h1]
    | xa i => rw [g2 i, map_mul, map_mul, map_pow, map_pow, h1, h2]
  · rintro ⟨ψ, h1, h2⟩
    have r : b * a' * b⁻¹ = a'⁻¹ := by decide
    have := congrArg ψ r
    rw [map_mul, map_mul, map_inv, map_inv, h1, h2] at this
    exact absurd this (by decide)
  · intro _
    constructor
    · intro h
      have h' := QuotientGroup.eq.mp h
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h'
      have sq : (a 2 : Q) ^ (2 : ℤ) = 1 := by decide
      have : a'⁻¹ * b = 1 ∨ a'⁻¹ * b = a 2 := by
        rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
        · left; rw [← hk, hj, ← two_mul, zpow_mul, sq, one_zpow]
        · right; rw [← hk, hj, zpow_add, zpow_mul, sq, one_zpow, one_mul, zpow_one]
      revert this
      decide
    · rw [QuotientGroup.ker_mk', Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)

end Arche.Lessons.Sol.L8.B87
