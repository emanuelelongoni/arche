import Mathlib

/-!
Certificates for the worked solutions of the exercises of the lesson on counting fixed points
modulo a prime.
-/

namespace Arche.Lessons.Sol.L8.B62

open MulAction

set_option maxRecDepth 20000

/-! ### Exercise 4: necklaces -/

/-- A colouring of six positions with two colours. -/
def Col := ZMod 6 → Bool

instance : Fintype Col := inferInstanceAs (Fintype (ZMod 6 → Bool))
instance : DecidableEq Col := inferInstanceAs (DecidableEq (ZMod 6 → Bool))

/-- Rotation of colourings. -/
instance : AddAction (ZMod 6) Col where
  vadd k c := fun i => c (i - k)
  zero_vadd c := by
    funext i; show c (i - 0) = c i; rw [sub_zero]
  add_vadd a b c := by
    funext i; show c (i - (a + b)) = c (i - a - b); rw [sub_sub]

instance (k : ZMod 6) : DecidablePred (fun c : Col => k +ᵥ c = c) := fun _ =>
  inferInstanceAs (Decidable (_ = _))

theorem card_col : Fintype.card Col = 64 := by decide

theorem fixed_counts : ∀ k : Fin 6,
    (Finset.univ.filter (fun c : Col => ((k.val : ℕ) : ZMod 6) +ᵥ c = c)).card
      = 2 ^ Nat.gcd k.val 6 := by decide

theorem cycle_counts : ∀ k : Fin 6,
    (Finset.univ.image (fun i : ZMod 6 =>
      Finset.univ.image (fun n : Fin 6 => i + n.val • ((k.val : ℕ) : ZMod 6)))).card
      = Nat.gcd k.val 6 := by decide

theorem constant_on_cycles : ∀ (k : Fin 6) (c : Col),
    ((k.val : ℕ) : ZMod 6) +ᵥ c = c ↔ ∀ (i : ZMod 6) (n : Fin 6), c (i + n.val • ((k.val : ℕ) : ZMod 6)) = c i := by
  decide

theorem gcd_sum : ∑ k : Fin 6, 2 ^ Nat.gcd k.val 6 = 84 := by decide

def orbitSize (c : Col) : ℕ := (Finset.univ.image (fun k : ZMod 6 => k +ᵥ c)).card

theorem sizes_occur :
    orbitSize (fun _ => true) = 1 ∧
    orbitSize (![true, false, true, false, true, false] : Fin 6 → Bool) = 2 ∧
    orbitSize (![true, true, false, true, true, false] : Fin 6 → Bool) = 3 ∧
    orbitSize (![true, false, false, false, false, false] : Fin 6 → Bool) = 6 := by decide

theorem orbit_count : Nat.card (Quotient (AddAction.orbitRel (ZMod 6) Col)) = 14 := by
  classical
  have h := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (ZMod 6) Col
  have hf : ∀ k : ZMod 6, Fintype.card (AddAction.fixedBy Col k)
      = (Finset.univ.filter (fun c : Col => k +ᵥ c = c)).card := by
    intro k
    apply Fintype.card_of_subtype
    intro c; simp [AddAction.mem_fixedBy]
  simp only [hf] at h
  have hs : ∑ k : ZMod 6, (Finset.univ.filter (fun c : Col => k +ᵥ c = c)).card = 84 := by
    decide
  rw [hs, ZMod.card] at h
  rw [Nat.card_eq_fintype_card]
  omega

/-- `x.tech.count-fixed-points-mod-p.04.solution` -/
theorem sol04 :
    Nat.card (ZMod 6) = 6 ∧ Fintype.card Col = 64 ∧
    (∀ (k : Fin 6) (c : Col), ((k.val : ℕ) : ZMod 6) +ᵥ c = c ↔
      ∀ (i : ZMod 6) (n : Fin 6), c (i + n.val • ((k.val : ℕ) : ZMod 6)) = c i) ∧
    (∀ k : Fin 6, (Finset.univ.image (fun i : ZMod 6 =>
      Finset.univ.image (fun n : Fin 6 => i + n.val • ((k.val : ℕ) : ZMod 6)))).card = Nat.gcd k.val 6) ∧
    (∀ k : Fin 6, (Finset.univ.filter (fun c : Col => ((k.val : ℕ) : ZMod 6) +ᵥ c = c)).card
      = 2 ^ Nat.gcd k.val 6) ∧
    (∑ k : Fin 6, 2 ^ Nat.gcd k.val 6 = 84) ∧
    Nat.card (Quotient (AddAction.orbitRel (ZMod 6) Col)) = 14 ∧
    (orbitSize (fun _ => true) = 1 ∧
      orbitSize (![true, false, true, false, true, false] : Fin 6 → Bool) = 2 ∧
      orbitSize (![true, true, false, true, true, false] : Fin 6 → Bool) = 3 ∧
      orbitSize (![true, false, false, false, false, false] : Fin 6 → Bool) = 6) :=
  ⟨by simp, card_col, constant_on_cycles, cycle_counts, fixed_counts, gcd_sum, orbit_count,
    sizes_occur⟩

/-! ### Exercise 5 -/

def a5 : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 1 2
def b5 : Equiv.Perm (Fin 6) := Equiv.swap 3 4 * Equiv.swap 4 5

def S5 : Finset (Equiv.Perm (Fin 6)) :=
  Finset.univ.image (fun ij : Fin 3 × Fin 3 => a5 ^ ij.1.val * b5 ^ ij.2.val)

theorem S5_card : S5.card = 9 := by decide
theorem S5_one : (1 : Equiv.Perm (Fin 6)) ∈ S5 := by decide
theorem S5_mul : ∀ x ∈ S5, ∀ y ∈ S5, x * y ∈ S5 := by decide
theorem S5_inv : ∀ x ∈ S5, x⁻¹ ∈ S5 := by decide
theorem S5_a : a5 ∈ S5 := by decide
theorem S5_b : b5 ∈ S5 := by decide
theorem ab_comm : a5 * b5 = b5 * a5 := by decide
theorem a5_cycle : a5 0 = 1 ∧ a5 1 = 2 ∧ a5 2 = 0 ∧ a5 3 = 3 ∧ a5 4 = 4 ∧ a5 5 = 5 := by decide
theorem b5_cycle : b5 0 = 0 ∧ b5 1 = 1 ∧ b5 2 = 2 ∧ b5 3 = 4 ∧ b5 4 = 5 ∧ b5 5 = 3 := by decide
theorem S5_orbits : ∀ x : Fin 6, S5.image (fun h => h x)
    = if x.val < 3 then {0, 1, 2} else {3, 4, 5} := by decide
theorem S5_nofix : ∀ x : Fin 6, a5 x ≠ x ∨ b5 x ≠ x := by decide

/-- `x.tech.count-fixed-points-mod-p.05.solution` -/
theorem sol05 :
    (∀ H : Subgroup (Equiv.Perm (Fin 9)), Nat.card H = 16 →
      Odd (Nat.card (fixedPoints H (Fin 9))) ∧ ∃ x : Fin 9, ∀ h ∈ H, h x = x) ∧
    (¬ ∀ H : Subgroup (Equiv.Perm (Fin 6)), Nat.card H = 9 → ∃ x : Fin 6, ∀ h ∈ H, h x = x) ∧
    (a5 * b5 = b5 * a5 ∧
      (Subgroup.closure {a5, b5} : Set (Equiv.Perm (Fin 6))) = S5 ∧
      Nat.card (Subgroup.closure {a5, b5}) = 9 ∧
      (∀ x : Fin 6, S5.image (fun h => h x) = if x.val < 3 then {0, 1, 2} else {3, 4, 5})) := by
  have hcl : (Subgroup.closure {a5, b5} : Set (Equiv.Perm (Fin 6))) = S5 := by
    apply Set.Subset.antisymm
    · let K : Subgroup (Equiv.Perm (Fin 6)) :=
        { carrier := S5
          one_mem' := S5_one
          mul_mem' := fun hx hy => S5_mul _ hx _ hy
          inv_mem' := fun hx => S5_inv _ hx }
      have : Subgroup.closure {a5, b5} ≤ K := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact S5_a
        · exact S5_b
      exact this
    · intro x hx
      obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
        (pow_mem (Subgroup.subset_closure (by simp)) _)
  have h9 : Nat.card (Subgroup.closure {a5, b5}) = 9 := by
    have : Nat.card (Subgroup.closure {a5, b5})
        = Nat.card (S5 : Set (Equiv.Perm (Fin 6))) := by
      rw [← hcl]; rfl
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, S5_card]
  refine ⟨?_, ?_, ab_comm, hcl, h9, S5_orbits⟩
  · intro H hH
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hp : IsPGroup 2 H := IsPGroup.of_card (n := 4) (by rw [hH]; norm_num)
    have hm := hp.card_modEq_card_fixedPoints (Fin 9)
    rw [Nat.card_fin] at hm
    have hodd : Odd (Nat.card (fixedPoints H (Fin 9))) := by
      rw [Nat.odd_iff]
      unfold Nat.ModEq at hm
      omega
    refine ⟨hodd, ?_⟩
    have : Nonempty (fixedPoints H (Fin 9)) := (Nat.card_pos_iff.1 hodd.pos).1
    obtain ⟨⟨x, hx⟩⟩ := this
    exact ⟨x, fun h hh => hx ⟨h, hh⟩⟩
  · intro hall
    obtain ⟨x, hx⟩ := hall _ h9
    rcases S5_nofix x with h | h
    · exact h (hx _ (Subgroup.subset_closure (by simp)))
    · exact h (hx _ (Subgroup.subset_closure (by simp)))

/-! ### Exercise 6 -/

theorem two_values (n : ℕ) : (n ∣ 3 ∧ n % 2 = 1) ↔ n = 1 ∨ n = 3 := by
  constructor
  · rintro ⟨h, h'⟩
    have := Nat.le_of_dvd (by norm_num) h
    interval_cases n <;> omega
  · rintro (rfl | rfl) <;> decide

theorem three_values (n : ℕ) : (n ∣ 16 ∧ n % 3 = 1) ↔ n = 1 ∨ n = 4 ∨ n = 16 := by
  constructor
  · rintro ⟨h, h'⟩
    have := Nat.le_of_dvd (by norm_num) h
    interval_cases n <;> omega
  · rintro (rfl | rfl | rfl) <;> decide

theorem sylow_count (G : Type*) [Group G] [Finite G] (p m a : ℕ) [Fact p.Prime]
    (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) :
    Nat.card (Sylow p G) ∣ m ∧ Nat.card (Sylow p G) % p = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have hP : Nat.card P = p ^ a := by
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0,
      add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hm, add_zero]
  have hidx : (P : Subgroup G).index = m := by
    have := (P : Subgroup G).card_mul_index
    rw [hP, hG] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) this
  refine ⟨hidx ▸ P.card_dvd_index, ?_⟩
  have := card_sylow_modEq_one p G
  unfold Nat.ModEq at this
  rw [this, Nat.mod_eq_of_lt hp.one_lt]

/-- `x.tech.count-fixed-points-mod-p.06.solution` -/
theorem sol06 :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 48 →
      (Nat.card (Sylow 2 G) ∣ 3 ∧ Nat.card (Sylow 2 G) % 2 = 1) ∧
      (Nat.card (Sylow 3 G) ∣ 16 ∧ Nat.card (Sylow 3 G) % 3 = 1) ∧
      (Nat.card (Sylow 2 G) = 1 ∨ Nat.card (Sylow 2 G) = 3) ∧
      (Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 ∨ Nat.card (Sylow 3 G) = 16)) ∧
    (∀ n : ℕ, (n ∣ 3 ∧ n % 2 = 1) ↔ n = 1 ∨ n = 3) ∧
    (∀ n : ℕ, (n ∣ 16 ∧ n % 3 = 1) ↔ n = 1 ∨ n = 4 ∨ n = 16) := by
  refine ⟨?_, two_values, three_values⟩
  intro G _ _ hG
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 := sylow_count G 2 3 4 (by rw [hG]; norm_num) (by norm_num)
  have h3 := sylow_count G 3 16 1 (by rw [hG]; norm_num) (by norm_num)
  exact ⟨h2, h3, (two_values _).1 h2, (three_values _).1 h3⟩

/-! ### Exercise 7 -/

theorem steps (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = p ^ 2) :
    p ∣ Nat.card (N ⊓ Subgroup.center G : Subgroup G) ∧
    p ≤ Nat.card (N ⊓ Subgroup.center G : Subgroup G) ∧
    ((Subgroup.center G).subgroupOf N).Normal ∧
    IsCyclic (N ⧸ (Subgroup.center G).subgroupOf N) ∧
    (∀ x y : N, x * y = y * x) := by
  have hp : p.Prime := Fact.out
  have hC : IsPGroup p (ConjAct G) := hG.of_equiv ConjAct.toConjAct
  have hm := hC.card_modEq_card_fixedPoints N
  let e : fixedPoints (ConjAct G) N ≃ (N ⊓ Subgroup.center G : Subgroup G) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, by
        refine Subgroup.mem_center_iff.2 fun g => ?_
        have := congrArg Subtype.val (x.2 (ConjAct.toConjAct g))
        rw [ConjAct.Subgroup.val_conj_smul, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct] at this
        exact mul_inv_eq_iff_eq_mul.1 this⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, fun g => by
        apply Subtype.ext
        rw [ConjAct.Subgroup.val_conj_smul, ConjAct.smul_def, mul_inv_eq_iff_eq_mul]
        exact Subgroup.mem_center_iff.1 x.2.2 _⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, hN] at hm
  have hdvd : p ∣ Nat.card (N ⊓ Subgroup.center G : Subgroup G) := by
    have h0 : p ^ 2 ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).2 (dvd_pow_self p two_ne_zero)
    exact (Nat.modEq_zero_iff_dvd).1 (hm.symm.trans h0)
  have hle : p ≤ Nat.card (N ⊓ Subgroup.center G : Subgroup G) :=
    Nat.le_of_dvd Nat.card_pos hdvd
  set K := (Subgroup.center G).subgroupOf N with hK
  have hKN : K.Normal := inferInstance
  have hKcard : Nat.card K = Nat.card (N ⊓ Subgroup.center G : Subgroup G) := by
    rw [hK, ← Subgroup.inf_subgroupOf_left]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  have hidx : K.index ∣ p := by
    have h := K.card_mul_index
    rw [hN, hKcard] at h
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, mul_assoc, pow_two] at h
    have := Nat.eq_of_mul_eq_mul_left hp.pos h
    exact ⟨c, by rw [mul_comm]; exact this.symm⟩
  have hcyc : IsCyclic (N ⧸ K) := by
    rcases (Nat.dvd_prime hp).1 hidx with h | h
    · have : Subsingleton (N ⧸ K) := (Nat.card_eq_one_iff_unique.1 h).1
      infer_instance
    · exact isCyclic_of_prime_card (p := p) h
  refine ⟨hdvd, hle, hKN, hcyc, ?_⟩
  have hker : (QuotientGroup.mk' K).ker ≤ Subgroup.center N := by
    rw [QuotientGroup.ker_mk']
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    exact Subtype.ext (Subgroup.mem_center_iff.1 (Subgroup.mem_subgroupOf.1 hx) y.1)
  exact fun x y => ((QuotientGroup.mk' K).isMulCommutative_of_isCyclic_of_ker_le_center hker).is_comm.comm x y

open DihedralGroup in
theorem d4_witness :
    let N : Subgroup (DihedralGroup 4) := Subgroup.zpowers (r 1)
    IsPGroup 2 (DihedralGroup 4) ∧ Nat.card N = 2 ^ 2 ∧ N.index = 2 ∧ N.Normal ∧
    (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) ∧
    sr 0 * r 1 * (sr 0 : DihedralGroup 4)⁻¹ = (r 1)⁻¹ ∧ (r 1 : DihedralGroup 4)⁻¹ ≠ r 1 ∧
    r 1 ∉ Subgroup.center (DihedralGroup 4) ∧
    (N ⊓ Subgroup.center (DihedralGroup 4) : Set (DihedralGroup 4)) = {1, r 2} ∧
    Nat.card (N ⊓ Subgroup.center (DihedralGroup 4) : Subgroup (DihedralGroup 4)) = 2 := by
  intro N
  have h8 : Nat.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.nat_card]
  have hN : Nat.card N = 4 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have hidx : N.index = 2 := by
    have := N.card_mul_index
    rw [hN, h8] at this
    omega
  have hconj : sr 0 * r 1 * (sr 0 : DihedralGroup 4)⁻¹ = (r 1)⁻¹ := by decide
  have hne : (r 1 : DihedralGroup 4)⁻¹ ≠ r 1 := by decide
  have hnc : r 1 ∉ Subgroup.center (DihedralGroup 4) := by
    rw [Subgroup.mem_center_iff]
    intro h
    exact absurd (h (sr 0)) (by decide)
  have hmem : ∀ x : DihedralGroup 4, x ∈ N ↔ x = 1 ∨ x = r 1 ∨ x = r 2 ∨ x = r 3 := by
    intro x
    constructor
    · intro hx
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      rw [r_one_zpow]
      have : ∀ i : ZMod 4, (r i : DihedralGroup 4) = 1 ∨ (r i : DihedralGroup 4) = r 1 ∨
          (r i : DihedralGroup 4) = r 2 ∨ (r i : DihedralGroup 4) = r 3 := by decide
      exact this _
    · have h1 : r 1 ∈ N := Subgroup.mem_zpowers _
      have e2 : (r 2 : DihedralGroup 4) = r 1 ^ 2 := by decide
      have e3 : (r 3 : DihedralGroup 4) = r 1 ^ 3 := by decide
      rintro (rfl | rfl | rfl | rfl)
      · exact one_mem _
      · exact h1
      · rw [e2]; exact pow_mem h1 _
      · rw [e3]; exact pow_mem h1 _
  have hZ : (N ⊓ Subgroup.center (DihedralGroup 4) : Set (DihedralGroup 4)) = {1, r 2} := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, hmem, Set.mem_insert_iff,
      Set.mem_singleton_iff, Subgroup.mem_center_iff]
    revert x
    decide
  refine ⟨IsPGroup.of_card (n := 3) (by rw [h8]; norm_num), hN, hidx,
    Subgroup.normal_of_index_eq_two hidx, ?_, hconj, hne, hnc, hZ, ?_⟩
  · intro x hx y hy
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    rw [← zpow_add, ← zpow_add, add_comm]
  · have : Nat.card (N ⊓ Subgroup.center (DihedralGroup 4) : Subgroup (DihedralGroup 4))
        = Nat.card ({1, r 2} : Set (DihedralGroup 4)) := by
      rw [← hZ]; rfl
    rw [this, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]

/-- `x.tech.count-fixed-points-mod-p.07.solution` -/
theorem sol07 :
    (∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G], IsPGroup p G →
      ∀ (N : Subgroup G) [N.Normal], Nat.card N = p ^ 2 →
        p ∣ Nat.card (N ⊓ Subgroup.center G : Subgroup G) ∧
        p ≤ Nat.card (N ⊓ Subgroup.center G : Subgroup G) ∧
        ((Subgroup.center G).subgroupOf N).Normal ∧
        IsCyclic (N ⧸ (Subgroup.center G).subgroupOf N) ∧
        (∀ x y : N, x * y = y * x)) ∧
    (¬ ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G], IsPGroup p G →
      ∀ (N : Subgroup G) [N.Normal], Nat.card N = p ^ 2 → N ≤ Subgroup.center G) ∧
    (let N : Subgroup (DihedralGroup 4) := Subgroup.zpowers (.r 1);
      IsPGroup 2 (DihedralGroup 4) ∧ Nat.card N = 2 ^ 2 ∧ N.index = 2 ∧ N.Normal ∧
      (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) ∧
      .sr 0 * .r 1 * (.sr 0 : DihedralGroup 4)⁻¹ = (.r 1)⁻¹ ∧
      (.r 1 : DihedralGroup 4)⁻¹ ≠ .r 1 ∧
      .r 1 ∉ Subgroup.center (DihedralGroup 4) ∧
      (N ⊓ Subgroup.center (DihedralGroup 4) : Set (DihedralGroup 4)) = {1, .r 2} ∧
      Nat.card (N ⊓ Subgroup.center (DihedralGroup 4) : Subgroup (DihedralGroup 4)) = 2) := by
  refine ⟨fun p _ G _ _ hG N _ hN => steps p G hG N hN, ?_, d4_witness⟩
  intro h
  obtain ⟨hp, hc, -, hn, -, -, -, hnc, -⟩ := d4_witness
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hn
  exact hnc (h 2 (DihedralGroup 4) hp _ hc (Subgroup.mem_zpowers _))

/-! ### Exercise 8 -/

abbrev C12 := Multiplicative (ZMod 12)
abbrev X5 := ZMod 2 ⊕ ZMod 3

def f2 : ZMod 12 →+* ZMod 2 := ZMod.castHom (by norm_num) _
def f3 : ZMod 12 →+* ZMod 3 := ZMod.castHom (by norm_num) _

@[reducible] def act12 : MulAction C12 X5 where
  smul k x := Sum.map (· + f2 k.toAdd) (· + f3 k.toAdd) x
  one_smul x := by
    show Sum.map (· + f2 0) (· + f3 0) x = x
    cases x <;> simp
  mul_smul a b x := by
    show Sum.map (· + f2 (a.toAdd + b.toAdd)) (· + f3 (a.toAdd + b.toAdd)) x
      = Sum.map (· + f2 a.toAdd) (· + f3 a.toAdd)
          (Sum.map (· + f2 b.toAdd) (· + f3 b.toAdd) x)
    cases x <;> simp [map_add, add_comm, add_left_comm]

theorem one_moves : ∀ x : X5,
    Sum.map (· + f2 1) (· + f3 1) x ≠ x := by decide

theorem squares_A4 :
    (Finset.univ.image (fun g : alternatingGroup (Fin 4) => g ^ 2)).card = 9 := by decide

theorem no_six (H : Subgroup (alternatingGroup (Fin 4))) : H.index ≠ 2 := by
  classical
  intro h
  have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have h6 : Nat.card H = 6 := by
    have := H.card_mul_index
    rw [h, h12] at this
    omega
  have hsub : Finset.univ.image (fun g : alternatingGroup (Fin 4) => g ^ 2)
      ⊆ (H : Set (alternatingGroup (Fin 4))).toFinset := by
    intro x hx
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Set.mem_toFinset]
    exact Subgroup.sq_mem_of_index_two h g
  have := Finset.card_le_card hsub
  rw [squares_A4, ← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq] at this
  change 9 ≤ Nat.card H at this
  omega

theorem orbit_dvd (G α : Type*) [Group G] [MulAction G α] (x : α) :
    Nat.card (orbit G x) ∣ Nat.card G := by
  rw [Nat.card_coe_set_eq, ← index_stabilizer]
  exact Subgroup.index_dvd_card _

theorem fixed_of_orbit_one (G α : Type*) [Group G] [MulAction G α] [Finite α] (x : α)
    (h : (orbit G x).ncard = 1) : ∀ g : G, g • x = x := by
  intro g
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.1 h
  have h1 : g • x ∈ orbit G x := mem_orbit x g
  have h2 : x ∈ orbit G x := mem_orbit_self x
  rw [hy] at h1 h2
  rw [Set.mem_singleton_iff.1 h1, Set.mem_singleton_iff.1 h2]

theorem a4_orbit_ne_two (α : Type*) [MulAction (alternatingGroup (Fin 4)) α] (x : α) :
    (orbit (alternatingGroup (Fin 4)) x).ncard ≠ 2 := by
  rw [← index_stabilizer]
  exact no_six _

theorem a4_fixed (α : Type*) [MulAction (alternatingGroup (Fin 4)) α] (hα : Nat.card α = 5) :
    ∃ x : α, ∀ g : alternatingGroup (Fin 4), g • x = x := by
  have : Finite α := Nat.finite_of_card_ne_zero (by omega)
  by_contra hc
  have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have big : ∀ x : α, 3 ≤ (orbit (alternatingGroup (Fin 4)) x).ncard := by
    intro x
    have h0 : (orbit (alternatingGroup (Fin 4)) x).ncard ≠ 0 :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨x, mem_orbit_self x⟩ |>.ne'
    have h1 : (orbit (alternatingGroup (Fin 4)) x).ncard ≠ 1 := fun h =>
      hc ⟨x, fixed_of_orbit_one _ _ x h⟩
    have h2 := a4_orbit_ne_two α x
    omega
  have : Nonempty α := (Nat.card_pos_iff.1 (by omega : 0 < Nat.card α)).1
  obtain ⟨x⟩ := this
  have hx5 : (orbit (alternatingGroup (Fin 4)) x).ncard ≠ 5 := by
    intro h
    have := orbit_dvd (alternatingGroup (Fin 4)) α x
    rw [Nat.card_coe_set_eq, h, h12] at this
    norm_num at this
  have hle : (orbit (alternatingGroup (Fin 4)) x).ncard ≤ 5 := hα ▸ Set.ncard_le_card _
  have hcomp := Set.ncard_add_ncard_compl (orbit (alternatingGroup (Fin 4)) x)
  rw [hα] at hcomp
  obtain ⟨y, hy⟩ : (orbit (alternatingGroup (Fin 4)) x)ᶜ.Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).1 (by omega)
  have hsub : orbit (alternatingGroup (Fin 4)) y ⊆ (orbit (alternatingGroup (Fin 4)) x)ᶜ := by
    intro z hz hz'
    apply hy
    rw [← orbit_eq_iff.2 hz', orbit_eq_iff.2 hz]
    exact mem_orbit_self y
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  have := big x
  have := big y
  omega

theorem b_fixed (G α : Type*) [Group G] [MulAction G α] (hG : Nat.card G = 20)
    (hα : Nat.card α = 3) :
    (∀ x : α, (orbit G x).ncard = 1 ∨ (orbit G x).ncard = 2) ∧
    (∃ x : α, ∀ g : G, g • x = x) ∧
    Nat.card (toPermHom G α).range ∣ 2 ∧
    (∃ x : α, ∀ h : (toPermHom G α).range, h • x = x) := by
  have : Finite α := Nat.finite_of_card_ne_zero (by omega)
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have sizes : ∀ x : α, (orbit G x).ncard = 1 ∨ (orbit G x).ncard = 2 := by
    intro x
    have h0 : 0 < (orbit G x).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨x, mem_orbit_self x⟩
    have hle : (orbit G x).ncard ≤ 3 := hα ▸ Set.ncard_le_card _
    have hd := orbit_dvd G α x
    rw [Nat.card_coe_set_eq, hG] at hd
    have h3 : (orbit G x).ncard ≠ 3 := fun h => by
      rw [h] at hd; norm_num at hd
    omega
  have himg : Nat.card (toPermHom G α).range ∣ 2 := by
    have h1 : Nat.card (toPermHom G α).range ∣ 20 := hG ▸ Subgroup.card_range_dvd _
    have h2 : Nat.card (toPermHom G α).range ∣ 6 := by
      have := Subgroup.card_subgroup_dvd_card (toPermHom G α).range
      rwa [Nat.card_perm, hα] at this
    have := Nat.dvd_gcd h1 h2
    simpa using this
  have hfix : ∃ x : α, ∀ h : (toPermHom G α).range, h • x = x := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hp : IsPGroup 2 (toPermHom G α).range := by
      rcases (Nat.dvd_prime Nat.prime_two).1 himg with h | h
      · exact IsPGroup.of_card (n := 0) (by rw [h]; rfl)
      · exact IsPGroup.of_card (n := 1) (by rw [h]; rfl)
    obtain ⟨x, hx⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card α (by rw [hα]; norm_num)
    exact ⟨x, hx⟩
  refine ⟨sizes, ?_, himg, hfix⟩
  obtain ⟨x, hx⟩ := hfix
  exact ⟨x, fun g => hx ⟨toPermHom G α g, g, rfl⟩⟩

/-- `x.tech.count-fixed-points-mod-p.08.solution` -/
theorem sol08 :
    (let := act12;
      Nat.card C12 = 12 ∧ Nat.card X5 = 5 ∧
      (∀ x : X5, (Multiplicative.ofAdd (1 : ZMod 12) : C12) • x ≠ x) ∧
      (¬ ∃ x : X5, ∀ g : C12, g • x = x) ∧
      toPermHom C12 X5 (.ofAdd 1) = Equiv.swap (.inl 0) (.inl 1) *
        (Equiv.swap (.inr 0) (.inr 1) * Equiv.swap (.inr 1) (.inr 2)) ∧
      (toPermHom C12 X5).range = Subgroup.zpowers (toPermHom C12 X5 (.ofAdd 1)) ∧
      Nat.card (toPermHom C12 X5).range = 6) ∧
    (∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H ≠ 6) ∧
    (∀ (α : Type*) [MulAction (alternatingGroup (Fin 4)) α], Nat.card α = 5 →
      ∃ x : α, ∀ g : alternatingGroup (Fin 4), g • x = x) ∧
    (∀ (G α : Type*) [Group G] [MulAction G α], Nat.card G = 20 → Nat.card α = 3 →
      (∀ x : α, (orbit G x).ncard = 1 ∨ (orbit G x).ncard = 2) ∧
      (∃ x : α, ∀ g : G, g • x = x) ∧
      Nat.card (toPermHom G α).range ∣ 2 ∧
      (∃ x : α, ∀ h : (toPermHom G α).range, h • x = x)) := by
  refine ⟨?_, ?_, fun α _ h => a4_fixed α h, fun G α _ _ h1 h2 => b_fixed G α h1 h2⟩
  · let := act12
    have hmove : ∀ x : X5, (Multiplicative.ofAdd (1 : ZMod 12) : C12) • x ≠ x := one_moves
    have hperm : toPermHom C12 X5 (.ofAdd 1) = Equiv.swap (.inl 0) (.inl 1) *
        (Equiv.swap (.inr 0) (.inr 1) * Equiv.swap (.inr 1) (.inr 2)) := by
      apply Equiv.ext
      show ∀ x : X5, Sum.map (· + f2 1) (· + f3 1) x = (Equiv.swap (.inl 0) (.inl 1) *
        (Equiv.swap (.inr 0) (.inr 1) * Equiv.swap (.inr 1) (.inr 2)) : Equiv.Perm X5) x
      decide
    have hrange : (toPermHom C12 X5).range
        = Subgroup.zpowers (toPermHom C12 X5 (.ofAdd 1)) := by
      rw [← MonoidHom.map_zpowers]
      have : Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 12)) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        refine Subgroup.mem_zpowers_iff.2 ⟨(x.toAdd.val : ℤ), ?_⟩
        apply Multiplicative.toAdd.injective
        simp
      rw [this, MonoidHom.range_eq_map]
    refine ⟨by simp, by simp, hmove, ?_, hperm, hrange, ?_⟩
    · rintro ⟨x, hx⟩
      exact hmove x (hx _)
    · rw [hrange, Nat.card_zpowers, hperm, orderOf_eq_iff (by norm_num)]
      refine ⟨by decide, fun m hm hm0 => ?_⟩
      interval_cases m <;> decide
  · intro H h
    apply no_six H
    have := H.card_mul_index
    rw [h, nat_card_alternatingGroup, Nat.card_fin] at this
    have e : Nat.factorial 4 / 2 = 12 := rfl
    omega

/-! ### Exercise 9 -/

/-- `x.tech.count-fixed-points-mod-p.09.solution` -/
theorem sol09 (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    (H : Subgroup G) (hH : ¬ p ∣ H.index) :
    ¬ p ∣ Nat.card (fixedPoints P (G ⧸ H)) ∧
    ∃ g : G, (P : Subgroup G).map (MulAut.conj g⁻¹).toMonoidHom ≤ H ∧
      ∃ Q : Sylow p H, (Q : Subgroup H)
        = ((P : Subgroup G).map (MulAut.conj g⁻¹).toMonoidHom).subgroupOf H := by
  have hp : p.Prime := Fact.out
  have hm := P.isPGroup.card_modEq_card_fixedPoints (G ⧸ H)
  have hfix : ¬ p ∣ Nat.card (fixedPoints P (G ⧸ H)) := by
    intro h
    apply hH
    rw [Subgroup.index]
    exact (Nat.modEq_zero_iff_dvd).1 (hm.trans ((Nat.modEq_zero_iff_dvd).2 h))
  refine ⟨hfix, ?_⟩
  have hne : Nonempty (fixedPoints P (G ⧸ H)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hfix (by rw [Nat.card_of_isEmpty]; exact dvd_zero p)
  obtain ⟨⟨q, hq⟩⟩ := hne
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  set R := (P : Subgroup G).map (MulAut.conj g⁻¹).toMonoidHom with hR
  have hRH : R ≤ H := by
    rintro y ⟨x, hx, rfl⟩
    have h1 : ((x * g : G) : G ⧸ H) = (g : G ⧸ H) := hq ⟨x, hx⟩
    have h2 := QuotientGroup.eq.1 h1.symm
    have e : (MulAut.conj g⁻¹).toMonoidHom x = g⁻¹ * (x * g) := by
      simp [mul_assoc]
    rw [e]; exact h2
  have hRcard : Nat.card R = Nat.card P :=
    Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective
  have hSc : Nat.card (R.subgroupOf H) = Nat.card R :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRH).toEquiv
  have hS : IsPGroup p (R.subgroupOf H) := by
    have : IsPGroup p R := P.isPGroup.map _
    exact this.of_equiv (Subgroup.subgroupOfEquivOfLe hRH).symm
  have hidx : ¬ p ∣ (R.subgroupOf H).index := by
    intro h
    apply P.not_dvd_index
    have h1 := (R.subgroupOf H).card_mul_index
    have h2 := H.card_mul_index
    have h3 := (P : Subgroup G).card_mul_index
    rw [hSc, hRcard] at h1
    rw [← h1, ← h3, mul_assoc] at h2
    have := Nat.eq_of_mul_eq_mul_left Nat.card_pos h2
    rw [← this]
    exact Dvd.dvd.mul_right h _
  exact ⟨g, hRH, hS.toSylow hidx, rfl⟩

/-! ### Exercise 10 -/

/-- `x.tech.count-fixed-points-mod-p.10.solution` -/
theorem sol10 (G : Type*) [Group G] [Finite G] (p : ℕ) (hp : p.Prime) (N : Subgroup G)
    [N.Normal] (hN : ¬ p ∣ N.index) (Q : Subgroup G) (a : ℕ) (hQ : Nat.card Q = p ^ a) :
    Nat.card (Q.map (QuotientGroup.mk' N)) = 1 ∧ Q ≤ N := by
  have h1 : Nat.card (Q.map (QuotientGroup.mk' N)) ∣ N.index :=
    Subgroup.card_subgroup_dvd_card _
  have h2 : Nat.card (Q.map (QuotientGroup.mk' N)) ∣ p ^ a := hQ ▸ Subgroup.card_map_dvd _ _
  have h3 : Nat.card (Q.map (QuotientGroup.mk' N)) = 1 := by
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 h2
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using hk
    · exact absurd ((dvd_pow_self p hk0.ne').trans (hk ▸ h1)) hN
  refine ⟨h3, ?_⟩
  have h4 := Subgroup.eq_bot_of_card_eq _ h3
  rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h4
  exact h4

/-! ### Exercise 11 -/

open scoped Pointwise in
theorem normal_count (p n k : ℕ) [Fact p.Prime] (G : Type*) [Group G] (hG : Nat.card G = p ^ n)
    (h : Nat.card {K : Subgroup G // Nat.card K = p ^ k} ≡ 1 [MOD p]) :
    Nat.card {K : Subgroup G // K.Normal ∧ Nat.card K = p ^ k} ≡ 1 [MOD p] := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
  have hC : IsPGroup p (ConjAct G) :=
    (IsPGroup.of_card hG).of_equiv ConjAct.toConjAct
  let S : SubMulAction (ConjAct G) (Subgroup G) :=
    { carrier := {K | Nat.card K = p ^ k}
      smul_mem' := fun g K hK => by
        show Nat.card (g • K : Subgroup G) = p ^ k
        rw [← Nat.card_congr (Subgroup.equivSMul g K).toEquiv]
        exact hK }
  have : Finite (Subgroup G) := Finite.of_injective (fun K => (K : Set G)) SetLike.coe_injective
  have hm := hC.card_modEq_card_fixedPoints S
  have key : ∀ K : Subgroup G, (∀ g : ConjAct G, g • K = K) ↔ K.Normal := by
    intro K
    constructor
    · intro hK
      constructor
      intro x hx g
      have : ConjAct.toConjAct g • x ∈ ConjAct.toConjAct g • K :=
        Subgroup.smul_mem_pointwise_smul _ _ _ hx
      rwa [hK] at this
    · intro hK g
      exact @Subgroup.Normal.conj_smul_eq_self G _ (ConjAct.ofConjAct g) K hK
  let e : fixedPoints (ConjAct G) S ≃ {K : Subgroup G // K.Normal ∧ Nat.card K = p ^ k} :=
    { toFun := fun x => ⟨x.1.1, (key _).1 (fun g => congrArg Subtype.val (x.2 g)), x.1.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.2⟩, fun g => Subtype.ext ((key _).2 y.2.1 g)⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  have e2 : Nat.card S = Nat.card {K : Subgroup G // Nat.card K = p ^ k} := rfl
  rw [Nat.card_congr e, e2] at hm
  exact hm.symm.trans h

abbrev D4 := DihedralGroup 4

def Good (S : Finset D4) (m : ℕ) : Prop :=
  1 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ S.card = m

instance (S : Finset D4) (m : ℕ) : Decidable (Good S m) := by unfold Good; infer_instance

theorem d4_c2 : (Finset.univ.filter (fun S : Finset D4 => Good S 2)).card = 5 := by decide
theorem d4_c4 : (Finset.univ.filter (fun S : Finset D4 => Good S 4)).card = 3 := by decide
theorem d4_n2 : Finset.univ.filter (fun S : Finset D4 =>
    Good S 2 ∧ ∀ g : D4, ∀ x ∈ S, g * x * g⁻¹ ∈ S) = {{1, .r 2}} := by decide
theorem d4_n4 : ∀ S : Finset D4, Good S 4 → ∀ g : D4, ∀ x ∈ S, g * x * g⁻¹ ∈ S := by decide

noncomputable def subEquiv (m : ℕ) : {K : Subgroup D4 // Nat.card K = m} ≃ {S : Finset D4 // Good S m} := by
  classical
  have mem : ∀ (K : Subgroup D4) (x : D4), x ∈ (K : Set D4).toFinset ↔ x ∈ K := by simp
  have card : ∀ K : Subgroup D4, (K : Set D4).toFinset.card = Nat.card K := fun K => by
    rw [← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq]; rfl
  refine
    { toFun := fun K => ⟨(K.1 : Set D4).toFinset, (mem _ _).2 (one_mem _),
        fun x hx y hy => (mem _ _).2 (mul_mem ((mem _ _).1 hx) ((mem _ _).1 hy)),
        (card _).trans K.2⟩
      invFun := fun S => ⟨
        { carrier := S.1
          one_mem' := S.2.1
          mul_mem' := fun hx hy => S.2.2.1 _ hx _ hy
          inv_mem' := fun {x} hx => by
            have h : ∀ j : ℕ, x ^ (j + 1) ∈ S.1 := by
              intro j
              induction j with
              | zero => simpa using hx
              | succ j ih => rw [pow_succ]; exact S.2.2.1 _ ih _ hx
            have h8 : ∀ y : D4, y⁻¹ = y ^ 3 := by decide
            rw [h8]; exact h 2 }, ?_⟩
      left_inv := fun K => ?_
      right_inv := fun S => ?_ }
  · rw [← card]
    refine (congrArg Finset.card ?_).trans S.2.2.2
    ext y; simp
  · apply Subtype.ext
    ext y
    simp
  · apply Subtype.ext
    ext y
    simp

theorem d4_example :
    Nat.card {K : Subgroup D4 // Nat.card K = 2} = 5 ∧
    (∀ K : Subgroup D4, (K.Normal ∧ Nat.card K = 2) ↔ K = Subgroup.zpowers (.r 2)) ∧
    Nat.card {K : Subgroup D4 // Nat.card K = 4} = 3 ∧
    (∀ K : Subgroup D4, Nat.card K = 4 → K.Normal) := by
  classical
  have cnt : ∀ m, Nat.card {K : Subgroup D4 // Nat.card K = m}
      = (Finset.univ.filter (fun S : Finset D4 => Good S m)).card := by
    intro m
    rw [Nat.card_congr (subEquiv m), Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h4 : ∀ K : Subgroup D4, Nat.card K = 4 → K.Normal := by
    intro K hK
    apply Subgroup.normal_of_index_eq_two
    have := K.card_mul_index
    rw [hK, DihedralGroup.nat_card] at this
    omega
  refine ⟨by rw [cnt, d4_c2], ?_, by rw [cnt, d4_c4], h4⟩
  have hz : Nat.card (Subgroup.zpowers (.r 2 : D4)) = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have hzn : (Subgroup.zpowers (.r 2 : D4)).Normal := by
    constructor
    intro x hx g
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    have hc : ∀ g : D4, g * .r 2 * g⁻¹ = .r 2 := by decide
    rw [← conj_zpow, hc]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  have only : ∀ K : Subgroup D4, K.Normal → Nat.card K = 2 →
      (K : Set D4).toFinset = {1, .r 2} := by
    intro K hn hK
    have : (K : Set D4).toFinset ∈ Finset.univ.filter (fun S : Finset D4 =>
        Good S 2 ∧ ∀ g : D4, ∀ x ∈ S, g * x * g⁻¹ ∈ S) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨by simp, fun x hx y hy => ?_, ?_⟩, fun g x hx => ?_⟩
      · simp only [Set.mem_toFinset, SetLike.mem_coe] at hx hy ⊢; exact mul_mem hx hy
      · rw [← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq]; exact hK
      · simp only [Set.mem_toFinset, SetLike.mem_coe] at hx ⊢; exact hn.conj_mem x hx g
    rwa [d4_n2, Finset.mem_singleton] at this
  intro K
  constructor
  · rintro ⟨hn, hK⟩
    apply SetLike.coe_injective
    have := (only K hn hK).trans (only _ hzn hz).symm
    exact Set.toFinset_inj.1 this
  · rintro rfl
    exact ⟨hzn, hz⟩

/-- `x.tech.count-fixed-points-mod-p.11.solution` -/
theorem sol11 :
    (∀ (p n k : ℕ) [Fact p.Prime] (G : Type*) [Group G], Nat.card G = p ^ n → k ≤ n →
      Nat.card {K : Subgroup G // Nat.card K = p ^ k} ≡ 1 [MOD p] →
      Nat.card {K : Subgroup G // K.Normal ∧ Nat.card K = p ^ k} ≡ 1 [MOD p]) ∧
    (Nat.card {K : Subgroup D4 // Nat.card K = 2} = 5 ∧
      (∀ K : Subgroup D4, (K.Normal ∧ Nat.card K = 2) ↔ K = Subgroup.zpowers (.r 2)) ∧
      Nat.card {K : Subgroup D4 // Nat.card K = 4} = 3 ∧
      (∀ K : Subgroup D4, Nat.card K = 4 → K.Normal)) :=
  ⟨fun p n k _ G _ hG _ h => normal_count p n k G hG h, d4_example⟩

end Arche.Lessons.Sol.L8.B62
