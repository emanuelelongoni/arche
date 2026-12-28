import Mathlib

/-!
# Worked solutions: Schur's theorem (centre of finite index), exercises 8 to 15
-/

namespace Arche.Lessons.Sol.L5.B20

open Subgroup Equiv
open scoped commutatorElement

universe u

/-! ### Common facts -/

section Common

variable {G : Type*} [Group G]

/-- The commutator depends only on the cosets modulo the centre. -/
lemma comm_mul_center (a b w w' : G) (hw : w ∈ center G) (hw' : w' ∈ center G) :
    ⁅a * w, b * w'⁆ = ⁅a, b⁆ := by
  have h1 : ∀ x : G, x * w = w * x := fun x => mem_center_iff.mp hw x
  have h2 : ∀ x : G, x * w' = w' * x := fun x => mem_center_iff.mp hw' x
  have k1 : ⁅a * w, b * w'⁆ = ⁅a, b * w'⁆ := by
    have e : a * w * (b * w') * (a * w)⁻¹ = a * (b * w') * a⁻¹ := by
      rw [mul_assoc a w, ← h1 (b * w')]; group
    rw [commutatorElement_def, commutatorElement_def, e]
  have k2 : ⁅a, b * w'⁆ = ⁅a, b⁆ := by
    have e : a * (b * w') * a⁻¹ = (a * b * a⁻¹) * w' := by
      rw [show a * (b * w') * a⁻¹ = a * b * (w' * a⁻¹) by group, ← h2 a⁻¹]; group
    rw [commutatorElement_def, commutatorElement_def, e]; group
  rw [k1, k2]

/-- Every element of `G'` has order dividing the index of the centre. -/
lemma pow_index_center [FiniteIndex (center G)] (g : G) (hg : g ∈ commutator G) :
    g ^ (center G).index = 1 := by
  have := Group.Abelianization.commutator_le_ker (MonoidHom.transferCenterPow G) hg
  simpa only [MonoidHom.mem_ker, Subtype.ext_iff] using! this

end Common

/-- Schur's theorem, from Mathlib. -/
lemma finite_commutator {G : Type*} [Group G] [FiniteIndex (center G)] : Finite (commutator G) := by
  let f : (G ⧸ center G) × (G ⧸ center G) → G := fun p => ⁅p.1.out, p.2.out⁆
  have hsub : commutatorSet G ⊆ Set.range f := by
    rintro g ⟨a, b, rfl⟩
    refine ⟨(QuotientGroup.mk a, QuotientGroup.mk b), ?_⟩
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (center G) a
    obtain ⟨w', hw'⟩ := QuotientGroup.mk_out_eq_mul (center G) b
    simp only [f]
    rw [hw, hw']
    exact comm_mul_center a b w w' w.2 w'.2
  have : Finite (commutatorSet G) := ((Set.finite_range f).subset hsub).to_subtype
  infer_instance

/-! ### Exercise 8: the flawed argument -/

lemma card_le_of_abelian_generated {A : Type*} [CommGroup A] (q n : ℕ) (hn : 0 < n)
    (d : Fin q → A) (hgen : closure (Set.range d) = ⊤) (hd : ∀ j, d j ^ n = 1) :
    Finite A ∧ Nat.card A ≤ n ^ q := by
  let f : (Fin q → Fin n) → A := fun e => ∏ j, d j ^ (e j : ℕ)
  have hsurj : Function.Surjective f := by
    intro a
    have ha : a ∈ closure (Set.range d) := by rw [hgen]; trivial
    obtain ⟨c, hc⟩ := (mem_closure_range_iff_of_fintype).mp ha
    have hpos : (0 : ℤ) < n := by exact_mod_cast hn
    refine ⟨fun j => ⟨(c j % (n : ℤ)).toNat, ?_⟩, ?_⟩
    · have h1 := Int.emod_lt_of_pos (c j) hpos
      have h2 := Int.emod_nonneg (c j) hpos.ne'
      omega
    · rw [hc]
      apply Finset.prod_congr rfl
      intro j _
      have h2 := Int.emod_nonneg (c j) hpos.ne'
      change d j ^ (c j % (n : ℤ)).toNat = d j ^ c j
      rw [← zpow_natCast, Int.toNat_of_nonneg h2]
      conv_rhs => rw [← Int.emod_add_mul_ediv (c j) n]
      rw [zpow_add, zpow_mul, zpow_natCast, hd, one_zpow, mul_one]
  refine ⟨Finite.of_surjective f hsurj, ?_⟩
  have := Nat.card_le_card_of_surjective f hsurj
  simpa using this

/-- `x.grp.extensions.schur-centre-finite-index.08.solution`. Steps 1, 2, 3, 5 hold, step 4 is false
in the infinite dihedral group, and it holds for abelian groups, which repairs the argument. -/
theorem sol08 :
    (∀ (G : Type u) [Group G] [FiniteIndex (center G)],
      (∀ a b w w' : G, w ∈ center G → w' ∈ center G → ⁅a * w, b * w'⁆ = ⁅a, b⁆) ∧
      (commutatorSet G).Finite ∧ Nat.card (commutatorSet G) ≤ (center G).index ^ 2 ∧
      closure (commutatorSet G) = commutator G ∧
      (∀ g ∈ commutator G, g ^ (center G).index = 1) ∧
      Finite (commutator G) ∧
      ((center G).subgroupOf (commutator G)).FiniteIndex ∧
      Group.FG ((center G).subgroupOf (commutator G))) ∧
    (orderOf (DihedralGroup.sr 0 : DihedralGroup 0) = 2 ∧
      orderOf (DihedralGroup.sr 1 : DihedralGroup 0) = 2 ∧
      closure ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup 0)) = ⊤ ∧
      Infinite (DihedralGroup 0)) ∧
    (∀ (A : Type u) [CommGroup A] (q n : ℕ), 0 < n → ∀ d : Fin q → A,
      closure (Set.range d) = ⊤ → (∀ j, d j ^ n = 1) → Finite A ∧ Nat.card A ≤ n ^ q) := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, fun A _ q n hn d hg hd =>
    card_le_of_abelian_generated q n hn d hg hd⟩
  · intro G _ _
    have hcos : ∀ a b w w' : G, w ∈ center G → w' ∈ center G → ⁅a * w, b * w'⁆ = ⁅a, b⁆ :=
      fun a b w w' hw hw' => comm_mul_center a b w w' hw hw'
    let f : (G ⧸ center G) × (G ⧸ center G) → G := fun p => ⁅p.1.out, p.2.out⁆
    have hsub : commutatorSet G ⊆ Set.range f := by
      rintro g ⟨a, b, rfl⟩
      refine ⟨(QuotientGroup.mk a, QuotientGroup.mk b), ?_⟩
      obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (center G) a
      obtain ⟨w', hw'⟩ := QuotientGroup.mk_out_eq_mul (center G) b
      simp only [f]
      rw [hw, hw']
      exact hcos a b w w' w.2 w'.2
    have hfin : (commutatorSet G).Finite := (Set.finite_range f).subset hsub
    have : Finite (commutatorSet G) := hfin.to_subtype
    have hcard : Nat.card (commutatorSet G) ≤ (center G).index ^ 2 := by
      have h1 : Nat.card (commutatorSet G) ≤ Nat.card (Set.range f) :=
        Nat.card_mono (Set.finite_range f) hsub
      have h2 := Finite.card_range_le f
      rw [Nat.card_prod] at h2
      rw [index_eq_card, sq]
      exact h1.trans h2
    have hne : (center G).index ≠ 0 := FiniteIndex.index_ne_zero
    have hdvd := relIndex_dvd_index_of_normal (center G) (commutator G)
    have hfi : ((center G).subgroupOf (commutator G)).FiniteIndex :=
      ⟨ne_zero_of_dvd_ne_zero hne hdvd⟩
    have hfg : Group.FG (commutator G) := by
      have : Finite (commutator G) := inferInstance
      infer_instance
    refine ⟨hcos, hfin, hcard, (commutator_eq_closure G).symm, pow_index_center,
      inferInstance, hfi, ?_⟩
    infer_instance
  · exact orderOf_eq_prime (by rw [sq]; decide) (by decide)
  · exact orderOf_eq_prime (by rw [sq]; simp [DihedralGroup.sr_mul_sr]) (by
      intro h; rw [DihedralGroup.one_def] at h; cases h)
  · set H := closure ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup 0))
    have h0 : (DihedralGroup.sr 0 : DihedralGroup 0) ∈ H := subset_closure (Or.inl rfl)
    have h1 : (DihedralGroup.sr 1 : DihedralGroup 0) ∈ H := subset_closure (Or.inr rfl)
    have hr : (DihedralGroup.r 1 : DihedralGroup 0) ∈ H := by
      have := mul_mem h0 h1
      rwa [DihedralGroup.sr_mul_sr, sub_zero] at this
    have hrk : ∀ k : ℤ, (DihedralGroup.r k : DihedralGroup 0) ∈ H := by
      intro k
      have := zpow_mem hr k
      rwa [DihedralGroup.r_one_zpow] at this
    rw [eq_top_iff]
    rintro (k | k) -
    · exact hrk k
    · have := mul_mem h0 (hrk k)
      rwa [DihedralGroup.sr_mul_r, zero_add] at this
  · exact Infinite.of_injective (fun k : ℤ => (DihedralGroup.r k : DihedralGroup 0))
      (fun a b h => by cases h; rfl)

/-! ### Exercise 9: the missing step -/

/-- `x.grp.extensions.schur-centre-finite-index.09.solution`. The missing step, the resulting identity,
and a case showing that without centrality the conjugate power need not be equal. -/
theorem sol09 :
    (∀ (G : Type u) [Group G] [FiniteIndex (center G)] (x y : G),
      let n := (center G).index
      let c := ⁅x, y⁆
      c ^ n ∈ center G ∧ c ^ n = y * c ^ n * y⁻¹ ∧ y * c ^ n * y⁻¹ = (y * c * y⁻¹) ^ n ∧
      c ^ (n + 1) = c * (y * c * y⁻¹) ^ n ∧
      c * (y * c * y⁻¹) ^ n = (c * (y * c * y⁻¹)) * (y * c * y⁻¹) ^ (n - 1) ∧
      c * (y * c * y⁻¹) = ⁅x, y ^ 2⁆ ∧ y * c * y⁻¹ = ⁅y * x * y⁻¹, y⁆ ∧
      c ^ (n + 1) = ⁅x, y ^ 2⁆ * ⁅y * x * y⁻¹, y⁆ ^ (n - 1)) ∧
    (∃ c y : Perm (Fin 3), c ^ 1 ≠ (y * c * y⁻¹) ^ 1) := by
  constructor
  · intro G _ _ x y n c
    have hn : n ≠ 0 := FiniteIndex.index_ne_zero
    have h1 : c ^ n ∈ center G := pow_index_mem (center G) c
    have h2 : c ^ n = y * c ^ n * y⁻¹ := by
      rw [mem_center_iff.mp h1 y, mul_inv_cancel_right]
    have h3 : y * c ^ n * y⁻¹ = (y * c * y⁻¹) ^ n := conj_pow.symm
    have h4 : c ^ (n + 1) = c * (y * c * y⁻¹) ^ n := by
      rw [pow_succ', ← h3, ← h2]
    have h5 : c * (y * c * y⁻¹) ^ n = (c * (y * c * y⁻¹)) * (y * c * y⁻¹) ^ (n - 1) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hk, Nat.succ_sub_one, pow_succ']
      exact (mul_assoc _ _ _).symm
    have h6 : c * (y * c * y⁻¹) = ⁅x, y ^ 2⁆ := by
      simp only [c, commutatorElement_def, sq]; group
    have h7 : y * c * y⁻¹ = ⁅y * x * y⁻¹, y⁆ := by
      simp only [c, commutatorElement_def]; group
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
    rw [h4, h5, h6, h7]
  · exact ⟨swap 0 1 * swap 1 2, swap 0 1, by decide⟩

/-! ### Exercise 10: ordering the lines -/

/-- `x.grp.extensions.schur-centre-finite-index.10.solution`. The lines of the proof, the conclusion,
and the failure of the extra line in `S₃`. -/
theorem sol10 :
    (∀ (G : Type u) [Group G] [FiniteIndex (center G)] (H : Subgroup G),
      let D : Subgroup H := (center G).subgroupOf H
      (∀ h h' : H, ((h : H ⧸ D) = (h' : H ⧸ D) ↔ ((h : G) : G ⧸ center G) = ((h' : G) : G ⧸ center G))) ∧
      (∃ f : H ⧸ D → G ⧸ center G, Function.Injective f ∧ ∀ h : H, f h = ((h : G) : G ⧸ center G)) ∧
      D.index ≤ (center G).index ∧ D ≤ center H ∧
      (center H).index ≤ D.index ∧ (center H).FiniteIndex ∧ Finite (commutator H)) ∧
    (center (alternatingGroup (Fin 3)) = ⊤ ∧
      (center (Perm (Fin 3))).subgroupOf (alternatingGroup (Fin 3)) = ⊥ ∧
      Nat.card (alternatingGroup (Fin 3)) = 3) := by
  constructor
  · intro G _ _ H D
    have hiff : ∀ h h' : H, ((h : H ⧸ D) = (h' : H ⧸ D) ↔
        ((h : G) : G ⧸ center G) = ((h' : G) : G ⧸ center G)) := by
      intro h h'
      rw [QuotientGroup.eq, QuotientGroup.eq]
      simp [D, mem_subgroupOf]
    let f : H ⧸ D → G ⧸ center G :=
      Quotient.lift (fun h : H => ((h : G) : G ⧸ center G)) (by
        intro a b hab
        exact (hiff a b).mp (Quotient.sound hab))
    have hf : ∀ h : H, f h = ((h : G) : G ⧸ center G) := fun _ => rfl
    have hinj : Function.Injective f := by
      intro a b hab
      induction a using QuotientGroup.induction_on with
      | H a =>
        induction b using QuotientGroup.induction_on with
        | H b => exact (hiff a b).mpr hab
    have : Finite (H ⧸ D) := Finite.of_injective f hinj
    have h1 : D.index ≤ (center G).index := by
      rw [index_eq_card, index_eq_card]
      exact Nat.card_le_card_of_injective f hinj
    have h2 : D ≤ center H := by
      intro d hd
      rw [mem_center_iff]
      intro h
      exact Subtype.ext (mem_center_iff.mp (mem_subgroupOf.mp hd) h)
    have : D.FiniteIndex := finiteIndex_of_finite_quotient
    have : (center H).FiniteIndex := finiteIndex_of_le h2
    exact ⟨hiff, ⟨f, hinj, hf⟩, h1, h2, index_antitone h2, inferInstance, finite_commutator⟩
  · have hcard : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [Nat.card_eq_fintype_card]; decide
    refine ⟨?_, ?_, hcard⟩
    · rw [eq_top_iff]
      rintro a -
      rw [mem_center_iff]
      intro b
      revert a b
      decide
    · rw [eq_bot_iff]
      intro a ha
      rw [mem_subgroupOf, mem_center_iff] at ha
      rw [mem_bot]
      revert ha
      revert a
      decide

/-! ### Exercise 11: power maps on `H₂` -/

/-- The integer Heisenberg group with the third coordinate read modulo `2`. -/
@[ext]
structure Heis2 where
  a : ℤ
  b : ℤ
  c : ZMod 2

namespace Heis2

instance : Mul Heis2 := ⟨fun g h => ⟨g.a + h.a, g.b + h.b, g.c + h.c + (g.a : ZMod 2) * (h.b : ZMod 2)⟩⟩
instance : One Heis2 := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis2 := ⟨fun g => ⟨-g.a, -g.b, -g.c + (g.a : ZMod 2) * (g.b : ZMod 2)⟩⟩

@[simp] lemma mul_a (g h : Heis2) : (g * h).a = g.a + h.a := rfl
@[simp] lemma mul_b (g h : Heis2) : (g * h).b = g.b + h.b := rfl
@[simp] lemma mul_c (g h : Heis2) : (g * h).c = g.c + h.c + (g.a : ZMod 2) * (h.b : ZMod 2) := rfl
@[simp] lemma one_a : (1 : Heis2).a = 0 := rfl
@[simp] lemma one_b : (1 : Heis2).b = 0 := rfl
@[simp] lemma one_c : (1 : Heis2).c = 0 := rfl
@[simp] lemma inv_a (g : Heis2) : g⁻¹.a = -g.a := rfl
@[simp] lemma inv_b (g : Heis2) : g⁻¹.b = -g.b := rfl
@[simp] lemma inv_c (g : Heis2) : g⁻¹.c = -g.c + (g.a : ZMod 2) * (g.b : ZMod 2) := rfl

instance : Group Heis2 :=
  Group.ofLeftAxioms
    (fun x y z => by ext <;> simp <;> ring)
    (fun x => by ext <;> simp)
    (fun x => by
      have h2 : (2 : ZMod 2) = 0 := by decide
      ext
      · simp
      · simp
      · simp
        linear_combination (x.c + (x.a : ZMod 2) * x.b) * h2)

lemma comm_eq (g h : Heis2) :
    ⁅g, h⁆ = ⟨0, 0, (g.a : ZMod 2) * h.b - (h.a : ZMod 2) * g.b⟩ := by
  rw [commutatorElement_def]
  have h2 : (2 : ZMod 2) = 0 := by decide
  ext
  · simp
  · simp
  · simp
    linear_combination (g.c + h.c + (g.a : ZMod 2) * g.b + (h.a : ZMod 2) * h.b
      + (h.a : ZMod 2) * g.b) * h2

/-- `k (k - 1) / 2`. -/
def T (k : ℤ) : ℤ := k * (k - 1) / 2

lemma T_succ (k : ℤ) : T (k + 1) = T k + k := by
  unfold T
  rw [show (k + 1) * (k + 1 - 1) = k * (k - 1) + k * 2 by ring,
    Int.add_mul_ediv_right _ _ (by norm_num)]

lemma T_pred (k : ℤ) : T (k - 1) = T k - (k - 1) := by
  have := T_succ (k - 1)
  rw [sub_add_cancel] at this
  omega

lemma zpow_eq (g : Heis2) (k : ℤ) :
    g ^ k = ⟨k * g.a, k * g.b, (k : ZMod 2) * g.c + (T k : ZMod 2) * (g.a : ZMod 2) * g.b⟩ := by
  induction k with
  | zero => ext <;> simp [T]
  | succ i ih =>
    rw [zpow_add_one, ih, T_succ]
    ext <;> simp <;> ring
  | pred i ih =>
    have neg2 : ∀ t : ZMod 2, -t = t := by decide
    rw [zpow_sub_one, ih, T_pred]
    ext <;> simp [sub_eq_add_neg, neg2] <;> ring

lemma T_even_iff (k : ℤ) : (T k : ZMod 2) = 0 ↔ k % 4 = 0 ∨ k % 4 = 1 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨q, r, hr0, hr4, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 4 ∧ k = 4 * q + r :=
    ⟨k / 4, k % 4, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num),
      (Int.mul_ediv_add_emod k 4).symm⟩
  have hT : T (4 * q + r) = T r + 2 * (q * (4 * q + 2 * r - 1)) := by
    unfold T
    rw [show (4 * q + r) * (4 * q + r - 1) = r * (r - 1) + (2 * (q * (4 * q + 2 * r - 1))) * 2 by
      ring, Int.add_mul_ediv_right _ _ (by norm_num)]
  have hm : (4 * q + r) % 4 = r := by omega
  rw [hT, hm, Nat.cast_ofNat, Int.dvd_add_left (dvd_mul_right 2 _)]
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  all_goals decide

lemma center_mem (g : Heis2) : g ∈ center Heis2 ↔ (g.a : ZMod 2) = 0 ∧ (g.b : ZMod 2) = 0 := by
  rw [mem_center_iff]
  constructor
  · intro h
    have h1 := congrArg Heis2.c (h ⟨1, 0, 0⟩)
    have h2 := congrArg Heis2.c (h ⟨0, 1, 0⟩)
    simp [add_comm] at h1 h2
    exact ⟨h2, h1⟩
  · rintro ⟨ha, hb⟩ h
    ext
    · simp [add_comm]
    · simp [add_comm]
    · simp [ha, hb, add_comm]

/-- The class of `g` modulo the centre. -/
def proj : Heis2 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun g := Multiplicative.ofAdd ((g.a : ZMod 2), (g.b : ZMod 2))
  map_one' := by simp
  map_mul' g h := by
    rw [← ofAdd_add]
    simp

lemma center_index : (center Heis2).index = 4 := by
  have hk : proj.ker = center Heis2 := by
    ext g
    rw [MonoidHom.mem_ker, center_mem]
    simp [proj, Prod.ext_iff]
  have hs : Function.Surjective proj := by
    intro p
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective p.toAdd.1
    obtain ⟨y, hy⟩ := ZMod.intCast_surjective p.toAdd.2
    refine ⟨⟨x, y, 0⟩, ?_⟩
    simp [proj, hx, hy]
  rw [← hk, index_ker, MonoidHom.range_eq_top.mpr hs, card_top, Nat.card_eq_fintype_card]
  decide

end Heis2

open Heis2 in
/-- `x.grp.extensions.schur-centre-finite-index.11.solution`. `g ↦ g ^ k` is multiplicative on `H₂`
exactly when `k` is `0` or `1` modulo `4`; the index of the centre is `4`; squaring fails. -/
theorem sol11 :
    (∀ k : ℤ, (∀ g h : Heis2, (g * h) ^ k = g ^ k * h ^ k) ↔ (k % 4 = 0 ∨ k % 4 = 1)) ∧
    (∀ g h : Heis2, (⁅g, h⁆ = 1 ∨ ⁅g, h⁆ = ⟨0, 0, 1⟩) ∧ ⁅g, h⁆ ∈ center Heis2) ∧
    (∀ (g h : Heis2) (k : ℤ), (g * h) ^ k = g ^ k * h ^ k * ⁅h, g⁆ ^ (k * (k - 1) / 2)) ∧
    (center Heis2).index = 4 ∧
    (∀ g : Heis2, g ^ 4 ∈ center Heis2) ∧
    (⟨1, 0, 0⟩ : Heis2) ^ 2 * (⟨0, 1, 0⟩ : Heis2) ^ 2 = ⟨2, 2, 0⟩ ∧
    ((⟨1, 0, 0⟩ : Heis2) * ⟨0, 1, 0⟩) ^ 2 = ⟨2, 2, 1⟩ := by
  have hcomm : ∀ g h : Heis2, (⁅g, h⁆ = 1 ∨ ⁅g, h⁆ = ⟨0, 0, 1⟩) ∧ ⁅g, h⁆ ∈ center Heis2 := by
    intro g h
    rw [comm_eq]
    constructor
    · have : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases this ((g.a : ZMod 2) * h.b - (h.a : ZMod 2) * g.b) with e | e
      · left; rw [e]; rfl
      · right; rw [e]
    · rw [center_mem]; simp
  have hpow : ∀ (g h : Heis2) (k : ℤ),
      (g * h) ^ k = g ^ k * h ^ k * ⁅h, g⁆ ^ (k * (k - 1) / 2) := by
    intro g h k
    change _ = _ * ⁅h, g⁆ ^ (T k)
    have hk : (k : ZMod 2) * (k : ZMod 2) = k := by
      have : ∀ t : ZMod 2, t * t = t := by decide
      exact this _
    have h2 : (k : ZMod 2) * ((k : ZMod 2) - 1) = 0 := by rw [mul_sub, hk, mul_one, sub_self]
    have neg2 : ∀ t : ZMod 2, -t = t := by decide
    rw [comm_eq, zpow_eq, zpow_eq, zpow_eq, zpow_eq]
    ext
    · simp; ring
    · simp; ring
    · simp only [mul_a, mul_b, mul_c, Int.cast_mul, Int.cast_add, mul_zero,
        Int.cast_zero, add_zero, sub_eq_add_neg, neg2]
      linear_combination (-(g.a : ZMod 2) * (h.b : ZMod 2)) * hk
  refine ⟨?_, hcomm, hpow, center_index, ?_, ?_, ?_⟩
  · intro k
    rw [← T_even_iff]
    constructor
    · intro H
      have e := hpow ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ k
      rw [H] at e
      have e' := left_eq_mul.mp e
      change _ ^ (T k) = (1 : Heis2) at e'
      rw [comm_eq, zpow_eq] at e'
      have := congrArg Heis2.c e'
      simp at this
      exact this
    · intro hT g h
      rw [hpow]
      change _ * ⁅h, g⁆ ^ (T k) = _
      have : ⁅h, g⁆ ^ (T k) = 1 := by
        rw [comm_eq, zpow_eq]
        ext <;> simp [hT]
      rw [this, mul_one]
  · intro g
    have := pow_index_mem (center Heis2) g
    rwa [center_index] at this
  · simp only [sq]
    ext
    · simp
    · simp
    · simp
      decide
  · simp only [sq]
    ext
    · simp
    · simp
    · simp
      decide

/-! ### Exercise 12: class two -/

/-- `x.grp.extensions.schur-centre-finite-index.12.solution`. -/
theorem sol12 (G : Type u) [Group G] (m : ℕ)
    (hab : ∀ x y : G ⧸ center G, x * y = y * x) (hm : ∀ x : G ⧸ center G, x ^ m = 1) :
    ∀ g ∈ commutator G, g ^ m = 1 := by
  have hcz : ∀ x y : G, ⁅x, y⁆ ∈ center G := by
    intro x y
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' (center G)) ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hab _ _
  have hle : commutator G ≤ center G := by
    rw [commutator_def, commutator_le]
    exact fun x _ y _ => hcz x y
  have hpow : ∀ x y : G, ⁅x, y⁆ ^ m = 1 := by
    intro x y
    have hc := hcz x y
    have key : ∀ k : ℕ, ⁅x ^ k, y⁆ = ⁅x, y⁆ ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have e : ⁅x ^ (k + 1), y⁆ = x * ⁅x ^ k, y⁆ * x⁻¹ * ⁅x, y⁆ := by
          simp only [commutatorElement_def, pow_succ']; group
        rw [e, ih, mem_center_iff.mp (pow_mem hc k) x, mul_inv_cancel_right, pow_succ]
    have hxm : x ^ m ∈ center G := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      exact hm _
    rw [← key m, commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.mp hxm y).symm
  intro g hg
  rw [commutator_eq_closure] at hg
  have : g ∈ center G ∧ g ^ m = 1 := by
    induction hg using closure_induction with
    | mem z hz =>
      obtain ⟨x, y, rfl⟩ := hz
      exact ⟨hcz x y, hpow x y⟩
    | one => exact ⟨one_mem _, one_pow _⟩
    | mul a b _ _ ha hb =>
      refine ⟨mul_mem ha.1 hb.1, ?_⟩
      have hcomm : Commute a b := (mem_center_iff.mp ha.1 b).symm
      rw [hcomm.mul_pow, ha.2, hb.2, mul_one]
    | inv a _ ha => exact ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩
  exact this.2

/-! ### Exercise 13: central quotient `S₃` -/

lemma derived_of_quotient_S3 {G : Type*} [Group G] (π : G →* Perm (Fin 3))
    (hs : Function.Surjective π) (hk : π.ker = center G) :
    IsCyclic (commutator G) ∧ Nat.card (commutator G) = 3 := by
  set c : Perm (Fin 3) := swap 0 1 * swap 1 2 with hc
  obtain ⟨u, hu⟩ := hs c
  obtain ⟨t, ht⟩ := hs (swap 0 1)
  set A : Subgroup G := (alternatingGroup (Fin 3)).comap π with hA
  have hAn : A.Normal := inferInstance
  have hZ : ∀ z ∈ center G, π z = 1 := by
    intro z hz
    rw [← MonoidHom.mem_ker, hk]; exact hz
  have hker : ∀ g : G, π g = 1 → g ∈ center G := by
    intro g hg
    rw [← hk]; exact hg
  have halt : ∀ p : Perm (Fin 3), p ∈ alternatingGroup (Fin 3) → p = 1 ∨ p = c ∨ p = c ^ 2 := by
    rw [hc]
    simp only [Equiv.Perm.mem_alternatingGroup]
    decide
  have huA : u ∈ A := by
    rw [hA, mem_comap, hu, hc, Equiv.Perm.mem_alternatingGroup]; decide
  have hdec : ∀ a ∈ A, ∃ i : ℕ, ∃ w ∈ center G, a = u ^ i * w := by
    intro a ha
    have : ∃ i : ℕ, π a = c ^ i := by
      rcases halt _ ha with h | h | h
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
      · exact ⟨2, h⟩
    obtain ⟨i, hi⟩ := this
    refine ⟨i, (u ^ i)⁻¹ * a, hker _ ?_, by group⟩
    rw [map_mul, map_inv, map_pow, hu, hi, inv_mul_cancel]
  have habel : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    intro a ha b hb
    obtain ⟨i, w, hw, rfl⟩ := hdec a ha
    obtain ⟨j, w', hw', rfl⟩ := hdec b hb
    have e : Commute (u ^ i * w) (u ^ j * w') := by
      have h1 : Commute (u ^ i) (u ^ j) := Commute.pow_pow_self u i j
      have h2 : ∀ g : G, Commute g w := fun g => mem_center_iff.mp hw g
      have h3 : ∀ g : G, Commute g w' := fun g => mem_center_iff.mp hw' g
      exact Commute.mul_left (Commute.mul_right h1 (h3 _)) ((h2 _).symm)
    exact e
  have haA : ∀ a ∈ A, ⁅a, t⁆ ∈ A := by
    intro a ha
    have e : ⁅a, t⁆ = a * (t * a⁻¹ * t⁻¹) := by rw [commutatorElement_def]; group
    rw [e]
    exact mul_mem ha (hAn.conj_mem _ (inv_mem ha) t)
  have hmul : ∀ a ∈ A, ∀ b ∈ A, ⁅a * b, t⁆ = ⁅a, t⁆ * ⁅b, t⁆ := by
    intro a ha b hb
    have e : ⁅a * b, t⁆ = (a * ⁅b, t⁆ * a⁻¹) * ⁅a, t⁆ := by
      simp only [commutatorElement_def]; group
    rw [e, habel a ha _ (haA b hb), mul_inv_cancel_right]
    exact habel _ (haA b hb) _ (haA a ha)
  let φ : A →* G :=
    MonoidHom.mk' (fun a => ⁅(a : G), t⁆) (fun a b => hmul a a.2 b b.2)
  set ρ : A →* Perm (Fin 3) := π.comp A.subtype with hρ
  have hφk : φ.ker = ρ.ker := by
    ext a
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    change ⁅(a : G), t⁆ = 1 ↔ π (a : G) = 1
    constructor
    · intro h
      rw [commutatorElement_eq_one_iff_mul_comm] at h
      apply hZ
      have hle : closure ((A : Set G) ∪ {t}) ≤ centralizer {(a : G)} := by
        rw [closure_le]
        rintro g (hg | hg)
        · rw [SetLike.mem_coe, mem_centralizer_singleton_iff]
          exact habel g hg a a.2
        · rw [Set.mem_singleton_iff] at hg
          subst hg
          rw [SetLike.mem_coe, mem_centralizer_singleton_iff]
          exact h.symm
      have htop : closure ((A : Set G) ∪ {t}) = ⊤ := by
        rw [eq_top_iff]
        intro g _
        have hA' : (A : Set G) ⊆ closure ((A : Set G) ∪ {t}) :=
          Set.subset_union_left.trans subset_closure
        have ht' : t ∈ closure ((A : Set G) ∪ {t}) := subset_closure (Or.inr rfl)
        have h2 : ∀ p : Perm (Fin 3), p ∈ alternatingGroup (Fin 3) ∨
            (swap 0 1)⁻¹ * p ∈ alternatingGroup (Fin 3) := by
          simp only [Equiv.Perm.mem_alternatingGroup]; decide
        rcases h2 (π g) with h3 | h3
        · exact hA' h3
        · have : t⁻¹ * g ∈ A := by
            rw [hA, mem_comap, map_mul, map_inv, ht]; exact h3
          have := mul_mem ht' (hA' this)
          rwa [mul_inv_cancel_left] at this
      rw [mem_center_iff]
      intro g
      have : g ∈ centralizer {(a : G)} := hle (by rw [htop]; trivial)
      exact mem_centralizer_singleton_iff.mp this
    · intro h
      rw [commutatorElement_eq_one_iff_mul_comm]
      exact (mem_center_iff.mp (hker _ h) t).symm
  have hρr : ρ.range = alternatingGroup (Fin 3) := by
    rw [hρ, MonoidHom.range_comp, range_subtype, hA, map_comap_eq_self_of_surjective hs]
  have hcard : Nat.card φ.range = 3 := by
    rw [← index_ker, hφk, index_ker, hρr, Nat.card_eq_fintype_card]
    decide
  set N := φ.range with hN
  have hNA : N ≤ A := by
    rintro _ ⟨a, rfl⟩
    exact haA a a.2
  have htop : closure ((A : Set G) ∪ {t}) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hA' : (A : Set G) ⊆ closure ((A : Set G) ∪ {t}) :=
      Set.subset_union_left.trans subset_closure
    have ht' : t ∈ closure ((A : Set G) ∪ {t}) := subset_closure (Or.inr rfl)
    have h2 : ∀ p : Perm (Fin 3), p ∈ alternatingGroup (Fin 3) ∨
        (swap 0 1)⁻¹ * p ∈ alternatingGroup (Fin 3) := by
      simp only [Equiv.Perm.mem_alternatingGroup]; decide
    rcases h2 (π g) with h3 | h3
    · exact hA' h3
    · have : t⁻¹ * g ∈ A := by
        rw [hA, mem_comap, map_mul, map_inv, ht]; exact h3
      have := mul_mem ht' (hA' this)
      rwa [mul_inv_cancel_left] at this
  have hfinN : Finite N := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have hNn : N.Normal := by
    rw [← normalizer_eq_top_iff, eq_top_iff, ← htop, closure_le]
    have key : ∀ g : G, (∀ n ∈ N, g * n * g⁻¹ ∈ N) → g ∈ normalizer (N : Set G) := by
      intro g hg
      rw [mem_normalizer_iff]
      intro n
      refine ⟨hg n, fun h => ?_⟩
      have hmap : N.map (MulAut.conj g).toMonoidHom = N := by
        apply eq_of_le_of_card_ge
        · rintro _ ⟨x, hx, rfl⟩
          exact hg x hx
        · rw [card_map_of_injective (MulAut.conj g).injective]
      rw [← hmap] at h
      obtain ⟨x, hx, e⟩ := h
      have : x = n := (MulAut.conj g).injective e
      exact this ▸ hx
    rintro g (hg | hg)
    · apply key
      intro n hn
      rw [habel g hg n (hNA hn), mul_inv_cancel_right]
      exact hn
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      apply key
      rintro _ ⟨a, rfl⟩
      refine ⟨⟨g * a * g⁻¹, hAn.conj_mem _ a.2 g⟩, ?_⟩
      change ⁅g * (a : G) * g⁻¹, g⁆ = g * ⁅(a : G), g⁆ * g⁻¹
      simp only [commutatorElement_def]; group
  have hle : commutator G ≤ N := by
    rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
    set q := QuotientGroup.mk' N with hq
    have hgen : closure (q '' ((A : Set G) ∪ {t})) = ⊤ := by
      rw [← MonoidHom.map_closure, htop]
      exact map_top_of_surjective q (QuotientGroup.mk'_surjective N)
    have hAt : ∀ a ∈ A, q a * q t = q t * q a := by
      intro a ha
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
      rw [hq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨⟨a, ha⟩, rfl⟩
    have := isMulCommutative_closure (G := G ⧸ N) (k := q '' ((A : Set G) ∪ {t})) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
      change q x * q y = q y * q x
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [← map_mul, ← map_mul, habel x hx y hy]
      · rw [Set.mem_singleton_iff] at hy; subst hy; exact hAt x hx
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact (hAt y hy).symm
      · rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy; rfl)
    rw [hgen] at this
    constructor
    constructor
    intro x y
    have h := this.is_comm.comm ⟨x, mem_top x⟩ ⟨y, mem_top y⟩
    exact congrArg Subtype.val h
  have hge : N ≤ commutator G := by
    rintro _ ⟨a, rfl⟩
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  have e : commutator G = N := le_antisymm hle hge
  rw [e]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨isCyclic_of_prime_card hcard, hcard⟩

/-- The homomorphism from the dicyclic group of order `12` onto `S₃`. -/
def dicFun : QuaternionGroup 3 → Perm (Fin 3)
  | .a i => (swap 0 1 * swap 1 2) ^ i.val
  | .xa i => swap 0 1 * (swap 0 1 * swap 1 2) ^ i.val

def dicHom : QuaternionGroup 3 →* Perm (Fin 3) :=
  MonoidHom.mk' dicFun (by decide)

lemma dic_ker : dicHom.ker = center (QuaternionGroup 3) := by
  ext g
  rw [MonoidHom.mem_ker, mem_center_iff]
  revert g
  decide

lemma prod_ker (A : Type*) [CommGroup A] :
    (MonoidHom.snd A (Perm (Fin 3))).ker = center (A × Perm (Fin 3)) := by
  have hc : ∀ p : Perm (Fin 3), (∀ q, q * p = p * q) → p = 1 := by decide
  ext ⟨a, p⟩
  rw [MonoidHom.mem_ker, mem_center_iff]
  change p = 1 ↔ _
  constructor
  · rintro rfl ⟨b, q⟩
    simp [mul_comm]
  · intro h
    exact hc p (fun q => congrArg Prod.snd (h (1, q)))

/-- `x.grp.extensions.schur-centre-finite-index.13.solution`. `G'` is cyclic of order `3` when
`G ⧸ Z(G) ≃* S₃`, and the three examples have this central quotient. -/
theorem sol13 :
    (∀ (G : Type u) [Group G], Nonempty (G ⧸ center G ≃* Perm (Fin 3)) →
      IsCyclic (commutator G) ∧ Nat.card (commutator G) = 3) ∧
    Nonempty ((Multiplicative ℤ × Perm (Fin 3)) ⧸ center (Multiplicative ℤ × Perm (Fin 3))
      ≃* Perm (Fin 3)) ∧
    Nonempty ((Multiplicative (ZMod 2) × Perm (Fin 3)) ⧸
      center (Multiplicative (ZMod 2) × Perm (Fin 3)) ≃* Perm (Fin 3)) ∧
    (Nat.card (QuaternionGroup 3) = 12 ∧ Nat.card (center (QuaternionGroup 3)) = 2 ∧
      Nonempty (QuaternionGroup 3 ⧸ center (QuaternionGroup 3) ≃* Perm (Fin 3))) := by
  have prodEq : ∀ (A : Type) [CommGroup A],
      Nonempty ((A × Perm (Fin 3)) ⧸ center (A × Perm (Fin 3)) ≃* Perm (Fin 3)) := by
    intro A _
    exact ⟨(QuotientGroup.quotientMulEquivOfEq (prod_ker A).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd A (Perm (Fin 3)))
        (fun p => ⟨(1, p), rfl⟩))⟩
  have hsurj : Function.Surjective dicHom := by
    change Function.Surjective dicFun
    unfold Function.Surjective
    decide
  refine ⟨?_, prodEq _, prodEq _, ?_, ?_, ?_⟩
  · intro G _ ⟨e⟩
    refine derived_of_quotient_S3 (e.toMonoidHom.comp (QuotientGroup.mk' (center G)))
      (e.surjective.comp (QuotientGroup.mk'_surjective _)) ?_
    ext g
    rw [MonoidHom.mem_ker]
    change e (g : G ⧸ center G) = 1 ↔ _
    rw [e.map_eq_one_iff, QuotientGroup.eq_one_iff]
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · rw [← dic_ker, Nat.card_eq_fintype_card]
    decide
  · exact ⟨(QuotientGroup.quotientMulEquivOfEq dic_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective dicHom hsurj)⟩

/-! ### Exercises 14 and 15 -/

lemma finiteIndex_centralizer {G : Type*} [Group G] (g : G) (h : (conjugatesOf g).Finite) :
    (centralizer {g}).FiniteIndex := by
  have : Finite (conjugatesOf g) := h.to_subtype
  have : Finite (MulAction.orbit (ConjAct G) g) := by
    rw [ConjAct.orbit_eq_carrier_conjClasses]
    exact this
  have : Finite (ConjAct G ⧸ MulAction.stabilizer (ConjAct G) g) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer (ConjAct G) g)
  have h1 : (MulAction.stabilizer (ConjAct G) g).FiniteIndex := finiteIndex_of_finite_quotient
  rw [ConjAct.stabilizer_eq_centralizer] at h1
  exact h1

lemma finiteIndex_center_of_fg {G : Type*} [Group G] [Group.FG G]
    (h : ∀ g : G, (conjugatesOf g).Finite) : (center G).FiniteIndex := by
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG G
  have hI : (⨅ s ∈ S, centralizer {s}).FiniteIndex :=
    finiteIndex_iInf' _ (fun s _ => finiteIndex_centralizer s (h s))
  refine finiteIndex_of_le (H := ⨅ s ∈ S, centralizer {s}) (fun x hx => ?_)
  have hle : closure (S : Set G) ≤ centralizer {x} := by
    rw [closure_le]
    intro s hs
    have h1 : x ∈ centralizer {s} := by
      simp only [mem_iInf] at hx
      exact hx s hs
    rw [SetLike.mem_coe, mem_centralizer_singleton_iff]
    exact (mem_centralizer_singleton_iff.mp h1).symm
  rw [mem_center_iff]
  intro g
  have : g ∈ centralizer {x} := hle (by rw [hS]; trivial)
  exact mem_centralizer_singleton_iff.mp this

/-- A finitely generated group with finite centre and finite derived subgroup is finite. -/
lemma finite_of_fg {G : Type*} [Group G] [Group.FG G] [Finite (center G)] [Finite (commutator G)] :
    Finite G := by
  have hcl : ∀ g : G, (conjugatesOf g).Finite := by
    intro g
    have : (Set.range fun c : commutator G => (c : G) * g).Finite := Set.finite_range _
    refine this.subset (fun y hy => ?_)
    obtain ⟨x, hx⟩ := isConj_iff.mp hy
    refine ⟨⟨⁅x, g⁆, commutator_mem_commutator (mem_top _) (mem_top _)⟩, ?_⟩
    change ⁅x, g⁆ * g = y
    rw [← hx, commutatorElement_def]; group
  have := finiteIndex_center_of_fg hcl
  have : Finite (G ⧸ center G) := finite_quotient_of_finiteIndex
  exact Finite.of_subgroup_quotient (center G)

/-! The countable central product of copies of `D₄`. -/

abbrev V := ℕ →₀ ZMod 2

noncomputable def dot (a b : V) : ZMod 2 := a.sum fun i x => x * b i

lemma dot_add_left (a a' b : V) : dot (a + a') b = dot a b + dot a' b := by
  unfold dot
  rw [Finsupp.sum_add_index']
  · simp
  · intro i x y; ring

lemma dot_add_right (a b b' : V) : dot a (b + b') = dot a b + dot a b' := by
  unfold dot
  rw [← Finsupp.sum_add]
  congr 1
  funext i x
  rw [add_apply]; ring

@[simp] lemma dot_zero_left (b : V) : dot 0 b = 0 := by simp [dot]
@[simp] lemma dot_zero_right (a : V) : dot a 0 = 0 := by simp [dot]

lemma dot_single_left (i : ℕ) (b : V) : dot (Finsupp.single i 1) b = b i := by
  unfold dot
  rw [Finsupp.sum_single_index] <;> simp

lemma dot_single_right (i : ℕ) (a : V) : dot a (Finsupp.single i 1) = a i := by
  unfold dot
  rw [Finsupp.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Finsupp.single_eq_of_ne hj, mul_zero]
  · simp

lemma dot_neg_left (a b : V) : dot (-a) b = -dot a b := by
  have h := dot_add_left (-a) a b
  rw [neg_add_cancel, dot_zero_left] at h
  exact eq_neg_of_add_eq_zero_left h.symm

@[ext]
structure W where
  a : V
  b : V
  c : ZMod 2

namespace W

noncomputable instance : Mul W := ⟨fun g h => ⟨g.a + h.a, g.b + h.b, g.c + h.c + dot g.a h.b⟩⟩
instance : One W := ⟨⟨0, 0, 0⟩⟩
noncomputable instance : Inv W := ⟨fun g => ⟨-g.a, -g.b, -g.c + dot g.a g.b⟩⟩

@[simp] lemma mul_a (g h : W) : (g * h).a = g.a + h.a := rfl
@[simp] lemma mul_b (g h : W) : (g * h).b = g.b + h.b := rfl
@[simp] lemma mul_c (g h : W) : (g * h).c = g.c + h.c + dot g.a h.b := rfl
@[simp] lemma one_a : (1 : W).a = 0 := rfl
@[simp] lemma one_b : (1 : W).b = 0 := rfl
@[simp] lemma one_c : (1 : W).c = 0 := rfl
@[simp] lemma inv_a (g : W) : g⁻¹.a = -g.a := rfl
@[simp] lemma inv_b (g : W) : g⁻¹.b = -g.b := rfl
@[simp] lemma inv_c (g : W) : g⁻¹.c = -g.c + dot g.a g.b := rfl

noncomputable instance : Group W :=
  Group.ofLeftAxioms
    (fun x y z => by
      ext1
      · simp [add_assoc]
      · simp [add_assoc]
      · simp [dot_add_left, dot_add_right]; ring)
    (fun x => by ext1 <;> simp)
    (fun x => by
      ext1
      · simp
      · simp
      · have h2 : (2 : ZMod 2) = 0 := by decide
        simp [dot_neg_left]
        linear_combination (x.c + dot x.a x.b) * h2)

lemma comm_mem (g h : W) : ⁅g, h⁆ = 1 ∨ ⁅g, h⁆ = ⟨0, 0, 1⟩ := by
  have ha : ⁅g, h⁆.a = 0 := by simp [commutatorElement_def]
  have hb : ⁅g, h⁆.b = 0 := by simp [commutatorElement_def]
  have : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases this ⁅g, h⁆.c with e | e
  · left; ext1 <;> simp [ha, hb, e]
  · right; ext1 <;> simp [ha, hb, e]

lemma center_sub (g : W) (hg : g ∈ center W) : g.a = 0 ∧ g.b = 0 := by
  rw [mem_center_iff] at hg
  constructor
  · ext i
    have h := congrArg W.c (hg ⟨0, Finsupp.single i 1, 0⟩)
    simp only [mul_c, dot_zero_left, dot_single_right, zero_add, add_zero] at h
    simpa using h.symm
  · ext i
    have h := congrArg W.c (hg ⟨Finsupp.single i 1, 0, 0⟩)
    simp only [mul_c, dot_zero_right, dot_single_left, zero_add, add_zero] at h
    simpa using h

instance finite_center : Finite (center W) := by
  refine Finite.of_injective (fun z : center W => z.1.c) (fun x y h => ?_)
  apply Subtype.ext
  have hx := center_sub x.1 x.2
  have hy := center_sub y.1 y.2
  ext1
  · rw [hx.1, hy.1]
  · rw [hx.2, hy.2]
  · exact h

instance finite_derived : Finite (commutator W) := by
  have hfin : (commutatorSet W).Finite := by
    refine (Set.toFinite ({1, ⟨0, 0, 1⟩} : Set W)).subset ?_
    rintro _ ⟨g, h, rfl⟩
    exact comm_mem g h
  have : Finite (commutatorSet W) := hfin.to_subtype
  infer_instance

instance : Infinite W :=
  Infinite.of_injective (fun i : ℕ => (⟨Finsupp.single i 1, 0, 0⟩ : W)) (fun i j h => by
    have := congrArg W.a h
    exact Finsupp.single_left_injective one_ne_zero this)

end W

/-- `x.grp.extensions.schur-centre-finite-index.14.solution`. (a) is true; (b) is false: in `W`
the centre and the derived subgroup are both `{1, z}`, and `W` is infinite and not finitely
generated. -/
theorem sol14 :
    (∀ (G : Type u) [Group G] [Group.FG G] [Finite (center G)] [Finite (commutator G)], Finite G) ∧
    ¬ (∀ (G : Type) [Group G] [Finite (center G)] [Finite (commutator G)], Finite G) ∧
    ((center W : Set W) = {1, ⟨0, 0, 1⟩} ∧ (commutator W : Set W) = {1, ⟨0, 0, 1⟩} ∧
      (⟨0, 0, 1⟩ : W) ≠ 1 ∧ Infinite W ∧ ¬ Group.FG W) := by
  have hz : (⟨0, 0, 1⟩ : W) ∈ center W := by
    rw [mem_center_iff]
    intro g
    ext1
    · simp
    · simp
    · simp [add_comm]
  have hz1 : (⟨0, 0, 1⟩ : W) ≠ 1 := fun h => one_ne_zero (congrArg W.c h)
  have hcen : (center W : Set W) = {1, ⟨0, 0, 1⟩} := by
    ext g
    constructor
    · intro hg
      obtain ⟨ha, hb⟩ := W.center_sub g hg
      have : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases this g.c with e | e
      · left; ext1 <;> simp [ha, hb, e]
      · right; rw [Set.mem_singleton_iff]; ext1 <;> simp [ha, hb, e]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact hz
  have hder : (commutator W : Set W) = {1, ⟨0, 0, 1⟩} := by
    have hzc : (⟨0, 0, 1⟩ : W) ∈ commutator W := by
      have e : ⁅(⟨Finsupp.single 0 1, 0, 0⟩ : W), (⟨0, Finsupp.single 0 1, 0⟩ : W)⁆ = ⟨0, 0, 1⟩ := by
        rw [commutatorElement_def]
        ext1
        · simp
        · simp
        · simp [dot_single_left]
      rw [← e]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
    apply Set.Subset.antisymm
    · intro g hg
      have hle : commutator W ≤ zpowers (⟨0, 0, 1⟩ : W) := by
        rw [_root_.commutator_def, commutator_le]
        intro x _ y _
        rcases W.comm_mem x y with e | e
        · rw [e]; exact one_mem _
        · rw [e]; exact mem_zpowers _
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hle hg)
      have h2 : (⟨0, 0, 1⟩ : W) ^ (2 : ℤ) = 1 := by
        rw [zpow_two]
        ext1
        · simp
        · simp
        · simp
          decide
      rw [← hk]
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · left; rw [zpow_mul, h2, one_zpow]
      · right; rw [Set.mem_singleton_iff, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro g (rfl | rfl)
      · exact one_mem _
      · exact hzc
  refine ⟨fun G _ _ _ _ => finite_of_fg, fun h => ?_, hcen, hder, hz1, inferInstance, fun hfg => ?_⟩
  · have : Finite W := @h W _ W.finite_center W.finite_derived
    exact not_finite W
  · have := W.finite_center
    have := W.finite_derived
    have : Finite W := finite_of_fg
    exact not_finite W

/-- `x.grp.extensions.schur-centre-finite-index.15.solution`. -/
theorem sol15 (G : Type u) [Group G] [Group.FG G] (h : ∀ g : G, (conjugatesOf g).Finite) :
    (center G).FiniteIndex ∧ Finite (commutator G) ∧
    ∃ T : Subgroup G, T.Normal ∧ (T : Set G) = {g | IsOfFinOrder g} ∧ Finite T := by
  have hZ := finiteIndex_center_of_fg h
  have hC : Finite (commutator G) := finite_commutator
  refine ⟨hZ, hC, ?_⟩
  let q : G →* Group.Abelianization G := Group.Abelianization.of
  have hq : q.ker = commutator G := Group.Abelianization.ker_of G
  have : Group.FG (Group.Abelianization G) :=
    Group.fg_of_surjective (f := q) (Quot.mk_surjective)
  set Tb := CommGroup.torsion (Group.Abelianization G) with hTb
  have hTbfg : Group.FG Tb := by
    have : Module.Finite ℤ (Additive (Group.Abelianization G)) :=
      Module.Finite.iff_addGroup_fg.mpr inferInstance
    have : IsNoetherian ℤ (Additive (Group.Abelianization G)) := inferInstance
    have h1 : (Subgroup.toAddSubgroup Tb).toIntSubmodule.FG := IsNoetherian.noetherian _
    rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff_add_fg]
    rwa [Submodule.fg_iff_addSubgroup_fg, AddSubgroup.toIntSubmodule_toAddSubgroup] at h1
  have hTbfin : Finite Tb := by
    refine CommGroup.finite_of_fg_isMulTorsion Tb (fun x => ?_)
    have hx : IsOfFinOrder (x : Group.Abelianization G) := x.2
    exact Submonoid.isOfFinOrder_coe.mp hx
  set T := Tb.comap q with hT
  have hset : (T : Set G) = {g | IsOfFinOrder g} := by
    ext g
    constructor
    · intro hg
      have hg' : IsOfFinOrder (q g) := hg
      obtain ⟨r, hr, e⟩ := hg'.exists_pow_eq_one
      have hmem : g ^ r ∈ commutator G := by
        rw [← hq, MonoidHom.mem_ker, map_pow, e]
      have : IsOfFinOrder (⟨g ^ r, hmem⟩ : commutator G) := isOfFinOrder_of_finite _
      have : IsOfFinOrder (g ^ r) := Submonoid.isOfFinOrder_coe.mpr this
      exact this.of_pow hr.ne'
    · intro hg
      change IsOfFinOrder (q g)
      exact q.isOfFinOrder hg
  have hfin : Finite T := by
    let f : T →* Tb := (q.comp T.subtype).codRestrict Tb (fun x => x.2)
    have hfk : Finite f.ker := by
      refine Finite.of_injective (β := commutator G)
        (fun x => ⟨((x : T) : G), by
          rw [← hq, MonoidHom.mem_ker]
          exact congrArg Subtype.val x.2⟩) (fun x y e => ?_)
      exact Subtype.ext (Subtype.ext (congrArg (fun z : commutator G => (z : G)) e))
    have : Finite (T ⧸ f.ker) :=
      Finite.of_injective _ (QuotientGroup.kerLift_injective f)
    exact Finite.of_subgroup_quotient f.ker
  exact ⟨T, inferInstance, hset, hfin⟩

end Arche.Lessons.Sol.L5.B20
