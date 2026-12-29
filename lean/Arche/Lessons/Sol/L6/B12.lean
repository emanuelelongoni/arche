import Mathlib
import Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty

/-! Witnesses against false claims about nilpotent groups. -/

namespace Arche.Lessons.Sol.L6.B12

open Matrix Subgroup
open scoped MatrixGroups

/-! ### Shared lemmas -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem not_nilpotent_of_center_eq_bot {G : Type*} [Group G] [Nontrivial G]
    (h : center G = ⊥) : ¬ Group.IsNilpotent G := by
  intro hn
  have : ∀ n, upperCentralSeries G n = ⊥ := by
    intro n
    induction n with
    | zero => exact upperCentralSeries_zero G
    | succ n ih =>
      rw [eq_bot_iff]
      intro x hx
      rw [← h, mem_center_iff]
      intro y
      simp only [mem_upperCentralSeries_succ_iff, commutatorElement_def] at hx
      have := hx y
      rw [ih, mem_bot] at this
      have h2 : x * y * x⁻¹ = y := mul_inv_eq_one.mp this
      exact (mul_inv_eq_iff_eq_mul.mp h2).symm
  obtain ⟨n, hn'⟩ := hn.nilpotent'
  rw [this n] at hn'
  exact bot_ne_top hn'

/-- The upper unitriangular matrix with entry `b`. -/
def tm {R : Type*} [CommRing R] (b : R) : SL(2, R) :=
  ⟨!![1, b; 0, 1], by simp [det_fin_two]⟩

/-- The lower unitriangular matrix with entry `b`. -/
def um {R : Type*} [CommRing R] (b : R) : SL(2, R) :=
  ⟨!![1, 0; b, 1], by simp [det_fin_two]⟩

theorem eq_tut {F : Type*} [Field F] (g : SL(2, F)) (hc : g.1 1 0 ≠ 0) :
    g = tm ((g.1 0 0 - 1) / g.1 1 0) * um (g.1 1 0) * tm ((g.1 1 1 - 1) / g.1 1 0) := by
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← det_fin_two]; exact g.2
  apply Subtype.ext
  change g.1 = !![1, (g.1 0 0 - 1) / g.1 1 0; 0, 1] * !![1, 0; g.1 1 0, 1] *
    !![1, (g.1 1 1 - 1) / g.1 1 0; 0, 1]
  conv_lhs => rw [eta_fin_two g.1]
  rw [mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;>
    first | ring1 | linear_combination (-1 : F) * hd

theorem mem_of_transvections {F : Type*} [Field F] (H : Subgroup SL(2, F))
    (ht : ∀ b : F, tm b ∈ H) (hu : ∀ b : F, um b ∈ H) : H = ⊤ := by
  have key : ∀ g : SL(2, F), g.1 1 0 ≠ 0 → g ∈ H := by
    intro g hg
    rw [eq_tut g hg]
    exact mul_mem (mul_mem (ht _) (hu _)) (ht _)
  rw [eq_top_iff]
  intro g _
  by_cases hc : g.1 1 0 = 0
  · have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      rw [← det_fin_two]; exact g.2
    have ha : g.1 0 0 ≠ 0 := by
      intro h; rw [h, hc] at hd; simp at hd
    have : (um 1 * g).1 1 0 ≠ 0 := by
      change (!![1, 0; 1, 1] * g.1 : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hc] using ha
    exact (mul_mem_cancel_left (hu 1)).mp (key _ this)
  · exact key g hc

/-! ### `SL₂(𝔽₃)` -/

abbrev S3m := SL(2, ZMod 3)

def qi : S3m := ⟨!![0, 2; 1, 0], by decide⟩
def qj : S3m := ⟨!![1, 1; 1, 2], by decide⟩

theorem card3 : Nat.card S3m = 24 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem center3 (g : S3m) : (∀ h : S3m, h * g = g * h) ↔ g = 1 ∨ g = -1 := by
  revert g; decide +kernel

theorem cen3' (g : S3m) : (∀ h : S3m, g * h = h * g ∨ g * h = -(h * g)) → g = 1 ∨ g = -1 := by
  revert g; decide +kernel

theorem q_mul (x y : S3m) : x ^ 4 = 1 → y ^ 4 = 1 → (x * y) ^ 4 = 1 := by
  revert x y; decide +kernel

def Q : Subgroup S3m where
  carrier := {x | x ^ 4 = 1}
  one_mem' := one_pow 4
  mul_mem' := fun {a b} ha hb => q_mul a b ha hb
  inv_mem' := fun {a} (ha : a ^ 4 = 1) => show a⁻¹ ^ 4 = 1 by rw [inv_pow, ha, inv_one]

theorem mem_Q (x : S3m) : x ∈ Q ↔ x ^ 4 = 1 := Iff.rfl

instance : DecidablePred (· ∈ Q) := fun x => decidable_of_iff _ (mem_Q x).symm

instance : Q.Normal := ⟨fun x hx g => by
  rw [mem_Q] at hx ⊢
  rw [conj_pow, hx, mul_one, mul_inv_cancel]⟩

theorem cardQ : Nat.card Q = 8 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem conj4 : ∀ x : S3m, x ^ 4 = 1 ∧ x ≠ 1 ∧ x ≠ -1 →
    ∀ y : S3m, y ^ 4 = 1 ∧ y ≠ 1 ∧ y ≠ -1 → ∃ h : S3m, h * x = y * h := by
  decide +kernel

theorem conj3 : ∀ x : S3m, x ^ 3 = 1 ∧ x ≠ 1 →
    ∀ y : S3m, y ^ 3 = 1 ∧ y ≠ 1 → ∃ h : S3m, h * x = y * h ∨ h * x = y * y * h := by
  decide +kernel

theorem six3 (x : S3m) : (x ^ 4) ^ 3 = 1 := by
  revert x; decide +kernel

theorem sq4 (x : S3m) : x ^ 4 = 1 → x ≠ 1 → x ≠ -1 → x ^ 2 = -1 := by
  revert x; decide +kernel

theorem tm3 (b : ZMod 3) : (tm b : S3m) ^ 3 = 1 ∧ (um b : S3m) ^ 3 = 1 := by
  revert b; decide +kernel

theorem normal3 (N : Subgroup S3m) [hN : N.Normal] :
    N = ⊥ ∨ N = zpowers (-1) ∨ N = Q ∨ N = ⊤ := by
  have conj : ∀ x ∈ N, ∀ y h : S3m, h * x = y * h → y ∈ N := by
    intro x hx y h e
    have := hN.conj_mem x hx h
    rwa [e, mul_inv_cancel_right] at this
  by_cases hout : ∃ x ∈ N, x ^ 4 ≠ 1
  · right; right; right
    obtain ⟨x, hx, hx4⟩ := hout
    have all : ∀ y : S3m, y ^ 3 = 1 → y ∈ N := by
      intro y hy
      by_cases hy1 : y = 1
      · rw [hy1]; exact one_mem _
      have hx' : x ^ 4 ∈ N := pow_mem hx 4
      obtain ⟨h, e | e⟩ := conj3 (x ^ 4) ⟨six3 x, hx4⟩ y ⟨hy, hy1⟩
      · exact conj _ hx' _ h e
      · have h2 : y * y ∈ N := conj _ hx' _ h e
        have h4 := mul_mem h2 h2
        have : y * y * (y * y) = y := by
          have : y * y * (y * y) = y ^ 3 * y := by simp [pow_succ, mul_assoc]
          rw [this, hy, one_mul]
        rwa [this] at h4
    exact mem_of_transvections N (fun b => all _ (tm3 b).1) (fun b => all _ (tm3 b).2)
  · push Not at hout
    have le : N ≤ Q := fun x hx => hout x hx
    by_cases hz : ∃ x ∈ N, x ≠ 1 ∧ x ≠ -1
    · right; right; left
      obtain ⟨x, hx, h1, h2⟩ := hz
      refine le_antisymm le fun y hy => ?_
      have neg : (-1 : S3m) ∈ N := sq4 x (hout x hx) h1 h2 ▸ pow_mem hx 2
      by_cases y1 : y = 1
      · rw [y1]; exact one_mem _
      by_cases y2 : y = -1
      · rw [y2]; exact neg
      obtain ⟨h, e⟩ := conj4 x ⟨hout x hx, h1, h2⟩ y ⟨hy, y1, y2⟩
      exact conj x hx y h e
    · push Not at hz
      by_cases hm : (-1 : S3m) ∈ N
      · right; left
        refine le_antisymm (fun x hx => ?_) (zpowers_le.mpr hm)
        by_cases h1 : x = 1
        · rw [h1]; exact one_mem _
        rw [hz x hx h1]; exact mem_zpowers _
      · left
        rw [eq_bot_iff]
        intro x hx
        rw [mem_bot]
        by_contra h1
        exact hm (hz x hx h1 ▸ hx)

theorem centre_eq3 : center S3m = zpowers (-1) := by
  have h2 : (-1 : S3m) ^ 2 = 1 := by decide
  ext g
  rw [mem_center_iff, center3, mem_zpowers_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, _root_.zpow_zero _⟩
    · exact ⟨1, _root_.zpow_one _⟩
  · rintro ⟨k, rfl⟩
    have : ∀ k : ℤ, (-1 : S3m) ^ k = 1 ∨ (-1 : S3m) ^ k = -1 := by
      intro k
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
      · left
        rw [_root_.zpow_mul]
        have : (-1 : S3m) ^ (2 : ℤ) = 1 := by exact_mod_cast h2
        rw [this, _root_.one_zpow]
      · right
        rw [_root_.zpow_add, _root_.zpow_mul, _root_.zpow_one]
        have : (-1 : S3m) ^ (2 : ℤ) = 1 := by exact_mod_cast h2
        rw [this, _root_.one_zpow, one_mul]
    exact this k

def qf : QuaternionGroup 2 → S3m
  | .a k => qi ^ k.val
  | .xa k => qj * qi ^ k.val

theorem qf_props : (∀ x y, qf (x * y) = qf x * qf y) ∧ Function.Injective qf ∧
    (∀ x, qf x ^ 4 = 1) ∧ ∀ y : S3m, y ^ 4 = 1 → ∃ x, qf x = y := by
  unfold Function.Injective
  decide +kernel

theorem q_iso : Nonempty (QuaternionGroup 2 ≃* Q) := by
  obtain ⟨hm, hi, h4, hs⟩ := qf_props
  let f : QuaternionGroup 2 →* Q :=
    MonoidHom.mk' (fun x => ⟨qf x, h4 x⟩) (fun x y => Subtype.ext (hm x y))
  refine ⟨MulEquiv.ofBijective f ⟨fun x y e => hi (congrArg Subtype.val e), fun y => ?_⟩⟩
  obtain ⟨x, hx⟩ := hs y.1 y.2
  exact ⟨x, Subtype.ext hx⟩

/-- Atom `grp.nilpotent.false-normal-meets-centre-converse.witness`. -/
theorem sl23_witness :
    Nat.card S3m = 24 ∧
    center S3m = zpowers (-1) ∧ (-1 : S3m) ≠ 1 ∧
    (∃ Q : Subgroup S3m, Q.Normal ∧ Nat.card Q = 8 ∧ Nonempty (QuaternionGroup 2 ≃* Q) ∧
      (∀ x, x ∈ Q ↔ orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 4) ∧
      (∀ N : Subgroup S3m, N.Normal ↔ N = ⊥ ∨ N = center S3m ∨ N = Q ∨ N = ⊤) ∧
      Nat.card (center S3m) = 2 ∧ center S3m ≠ Q ∧
      (⊤ : Subgroup S3m).lowerCentralSeries 1 = Q ∧
      (⊤ : Subgroup S3m).lowerCentralSeries 2 = Q) ∧
    (∀ N : Subgroup S3m, N.Normal → N ≠ ⊥ → (-1 : S3m) ∈ N ∧ N ⊓ center S3m ≠ ⊥) ∧
    Nat.card (S3m ⧸ center S3m) = 12 ∧ center (S3m ⧸ center S3m) = ⊥ ∧
    upperCentralSeries S3m 1 = center S3m ∧
    upperCentralSeries S3m 2 = upperCentralSeries S3m 1 ∧ upperCentralSeries S3m 1 ≠ ⊤ ∧
    ¬ Group.IsNilpotent S3m ∧
    ¬ (∀ (G : Type) [Group G] [Finite G],
        (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ⊓ center G ≠ ⊥) → Group.IsNilpotent G) := by
  have hne : (-1 : S3m) ≠ 1 := by decide
  have h2 : (-1 : S3m) ^ 2 = 1 := by decide
  have hZ : Nat.card (center S3m) = 2 := by
    rw [centre_eq3, Nat.card_zpowers]
    exact orderOf_eq_prime h2 hne
  have hZQ : center S3m ≠ Q := by
    intro h
    rw [h, cardQ] at hZ
    exact absurd hZ (by norm_num)
  have normals : ∀ N : Subgroup S3m, N.Normal ↔ N = ⊥ ∨ N = center S3m ∨ N = Q ∨ N = ⊤ := by
    intro N
    constructor
    · intro hN
      rw [centre_eq3]; exact normal3 N
    · rintro (rfl | rfl | rfl | rfl) <;> infer_instance
  have meets : ∀ N : Subgroup S3m, N.Normal → N ≠ ⊥ → (-1 : S3m) ∈ N ∧ N ⊓ center S3m ≠ ⊥ := by
    intro N hN hb
    have mz : (-1 : S3m) ∈ center S3m := by rw [centre_eq3]; exact mem_zpowers _
    have mq : (-1 : S3m) ∈ Q := by rw [mem_Q]; decide
    have m : (-1 : S3m) ∈ N := by
      rcases (normals N).mp hN with h | h | h | h
      · exact absurd h hb
      · rw [h]; exact mz
      · rw [h]; exact mq
      · rw [h]; exact mem_top _
    refine ⟨m, fun h => hne ?_⟩
    have : (-1 : S3m) ∈ N ⊓ center S3m := ⟨m, mz⟩
    rwa [h, mem_bot] at this
  -- quotient by the centre
  have hcard : Nat.card (S3m ⧸ center S3m) = 12 := by
    have := (center S3m).card_eq_card_quotient_mul_card_subgroup
    rw [card3, hZ] at this
    omega
  have hZ2 : upperCentralSeries S3m 2 = center S3m := by
    ext g
    simp only [mem_upperCentralSeries_succ_iff, upperCentralSeries_one, commutatorElement_def]
    constructor
    · intro h
      rw [mem_center_iff, center3]
      refine cen3' g fun y => ?_
      have h1 := (mem_center_iff.mp (h y) |> fun _ => h y)
      rw [mem_center_iff, center3] at h1
      rcases h1 with e | e
      · left
        have := mul_inv_eq_one.mp e
        exact mul_inv_eq_iff_eq_mul.mp this
      · right
        have e1 := mul_inv_eq_iff_eq_mul.mp e
        have e2 := mul_inv_eq_iff_eq_mul.mp e1
        rw [e2, neg_one_mul, neg_mul]
    · intro hg y
      have : g * y * g⁻¹ * y⁻¹ = 1 := by
        rw [← mem_center_iff.mp hg y, mul_inv_cancel_right, mul_inv_cancel]
      rw [this]; exact one_mem _
  have hcq : center (S3m ⧸ center S3m) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [mem_bot, QuotientGroup.eq_one_iff]
    have : g ∈ upperCentralSeries S3m 2 := by
      simp only [mem_upperCentralSeries_succ_iff, upperCentralSeries_one, commutatorElement_def]
      intro y
      rw [← QuotientGroup.eq_one_iff]
      have e := mem_center_iff.mp hx (QuotientGroup.mk y)
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [← e, mul_inv_cancel_right, mul_inv_cancel]
    rwa [hZ2] at this
  have hZtop : center S3m ≠ ⊤ := by
    intro h
    rw [h, card_top, card3] at hZ
    exact absurd hZ (by norm_num)
  have hnil : ¬ Group.IsNilpotent S3m := by
    intro hn
    have : Nontrivial (S3m ⧸ center S3m) := by
      rw [← Finite.one_lt_card_iff_nontrivial, hcard]; norm_num
    exact not_nilpotent_of_center_eq_bot hcq inferInstance
  -- lower central series
  have hcomm : ⁅(⊤ : Subgroup S3m), (⊤ : Subgroup S3m)⁆ = Q := by
    have le : _root_.commutator S3m ≤ Q := by
      apply Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
      have h3 : Nat.card (S3m ⧸ Q) = 3 := by
        have := Q.card_eq_card_quotient_mul_card_subgroup
        rw [card3, cardQ] at this
        omega
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have : IsCyclic (S3m ⧸ Q) := isCyclic_of_prime_card h3
      exact ⟨⟨fun a b => (IsCyclic.commGroup (α := S3m ⧸ Q)).mul_comm a b⟩⟩
    have ex : ∃ g h : S3m, (g * h * g⁻¹ * h⁻¹) ^ 4 = 1 ∧ g * h * g⁻¹ * h⁻¹ ≠ 1 ∧
        g * h * g⁻¹ * h⁻¹ ≠ -1 := by
      refine ⟨qi, ⟨!![1, 1; 0, 1], by decide⟩, ?_⟩
      decide +kernel
    obtain ⟨g, h, _, c1, c2⟩ := ex
    have mem : g * h * g⁻¹ * h⁻¹ ∈ _root_.commutator S3m := by
      rw [_root_.commutator_def]
      exact commutator_mem_commutator (mem_top g) (mem_top h)
    rw [← _root_.commutator_def]
    rcases normal3 (_root_.commutator S3m) with e | e | e | e
    · rw [e, mem_bot] at mem; exact absurd mem c1
    · rw [e, ← centre_eq3, mem_center_iff, center3] at mem
      exact absurd mem (not_or.mpr ⟨c1, c2⟩)
    · exact e
    · exact le_antisymm le (by rw [e]; exact le_top)
  have l1 : (⊤ : Subgroup S3m).lowerCentralSeries 1 = Q := by
    rw [lowerCentralSeries_succ, lowerCentralSeries_zero]; exact hcomm
  have l2 : (⊤ : Subgroup S3m).lowerCentralSeries 2 = Q := by
    rw [lowerCentralSeries_succ, l1]
    have ex : ∃ h : S3m, (qi * h * qi⁻¹ * h⁻¹) ^ 4 = 1 ∧ qi * h * qi⁻¹ * h⁻¹ ≠ 1 ∧
        qi * h * qi⁻¹ * h⁻¹ ≠ -1 := by
      refine ⟨⟨!![1, 1; 0, 1], by decide⟩, ?_⟩
      decide +kernel
    obtain ⟨h, _, c1, c2⟩ := ex
    have le : ⁅Q, (⊤ : Subgroup S3m)⁆ ≤ Q := commutator_le_left _ _
    have mem : qi * h * qi⁻¹ * h⁻¹ ∈ ⁅Q, (⊤ : Subgroup S3m)⁆ :=
      commutator_mem_commutator (by rw [mem_Q]; decide +kernel) (mem_top h)
    rcases normal3 ⁅Q, (⊤ : Subgroup S3m)⁆ with e | e | e | e
    · rw [e, mem_bot] at mem; exact absurd mem c1
    · rw [e, ← centre_eq3, mem_center_iff, center3] at mem
      exact absurd mem (not_or.mpr ⟨c1, c2⟩)
    · exact e
    · exact le_antisymm le (by rw [e]; exact le_top)
  refine ⟨card3, centre_eq3, hne, ⟨Q, inferInstance, cardQ, q_iso, ?_, normals, hZ, hZQ, l1, l2⟩,
    meets, hcard, hcq, upperCentralSeries_one S3m, ?_, ?_, hnil, ?_⟩
  · intro x
    rw [mem_Q]
    constructor
    · intro h
      have hd : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one h
      have : orderOf x ≤ 4 := Nat.le_of_dvd (by norm_num) hd
      have : 0 < orderOf x := orderOf_pos x
      have : orderOf x ≠ 3 := fun e => by rw [e] at hd; exact absurd hd (by norm_num)
      omega
    · intro h
      apply orderOf_dvd_iff_pow_eq_one.mp
      rcases h with h | h | h <;> rw [h] <;> norm_num
  · rw [hZ2, upperCentralSeries_one]
  · rw [upperCentralSeries_one]; exact hZtop
  · intro h
    exact hnil (h S3m fun N hN hb => (meets N hN hb).2)


/-! ### `S₃` -/

abbrev S3 := Equiv.Perm (Fin 3)
abbrev A3 : Subgroup S3 := alternatingGroup (Fin 3)

/-- The transposition `(1 2)`, the three-cycle `(1 2 3)` and the transposition `(1 3)`. -/
def s12 : S3 := Equiv.swap 0 1
def c3 : S3 := Equiv.swap 0 1 * Equiv.swap 1 2
def s13 : S3 := Equiv.swap 0 2

theorem card_S3 : Nat.card S3 = 6 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem card_A3 : Nat.card A3 = 3 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem zpow_c3 : zpowers c3 = A3 := by
  have h : orderOf c3 = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  refine eq_of_le_of_card_ge (zpowers_le.mpr ?_) (by rw [card_A3, Nat.card_zpowers, h])
  rw [Equiv.Perm.mem_alternatingGroup]; decide

theorem center_S3 : center S3 = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [mem_bot]
  have : ∀ g : S3, (∀ h : S3, h * g = g * h) → g = 1 := by decide
  exact this g (mem_center_iff.mp hg)

theorem not_nil_S3 : ¬ Group.IsNilpotent S3 := not_nilpotent_of_center_eq_bot center_S3

theorem upper_S3 (n : ℕ) : upperCentralSeries S3 n = ⊥ := by
  induction n with
  | zero => exact upperCentralSeries_zero S3
  | succ n ih =>
    rw [eq_bot_iff]
    intro x hx
    rw [← center_S3, mem_center_iff]
    intro y
    simp only [mem_upperCentralSeries_succ_iff, commutatorElement_def] at hx
    have := hx y
    rw [ih, mem_bot] at this
    have h2 : x * y * x⁻¹ = y := mul_inv_eq_one.mp this
    exact (mul_inv_eq_iff_eq_mul.mp h2).symm

theorem comm_S3 : ⁅(⊤ : Subgroup S3), (⊤ : Subgroup S3)⁆ = A3 ∧ ⁅A3, (⊤ : Subgroup S3)⁆ = A3 := by
  have h3 : ∃ h : S3, (c3 * c3) * h * (c3 * c3)⁻¹ * h⁻¹ = c3 := by decide
  obtain ⟨h, hh⟩ := h3
  have c3mem : c3 ∈ A3 := by rw [← zpow_c3]; exact mem_zpowers _
  have m : c3 ∈ ⁅A3, (⊤ : Subgroup S3)⁆ := by
    have := commutator_mem_commutator (mul_mem c3mem c3mem) (mem_top h)
    rwa [commutatorElement_def, hh] at this
  have le : A3 ≤ ⁅A3, (⊤ : Subgroup S3)⁆ := by
    conv_lhs => rw [← zpow_c3]
    exact zpowers_le.mpr m
  have le2 : ⁅(⊤ : Subgroup S3), (⊤ : Subgroup S3)⁆ ≤ A3 := by
    rw [← _root_.commutator_def]; exact alternatingGroup.commutator_perm_le
  have e : ⁅A3, (⊤ : Subgroup S3)⁆ = A3 := le_antisymm (commutator_le_left _ _) le
  refine ⟨le_antisymm le2 ?_, e⟩
  exact le.trans (commutator_mono le_top le_rfl)

theorem lower_S3 (n : ℕ) : (⊤ : Subgroup S3).lowerCentralSeries (n + 1) = A3 := by
  induction n with
  | zero => rw [lowerCentralSeries_succ, lowerCentralSeries_zero]; exact comm_S3.1
  | succ n ih => rw [lowerCentralSeries_succ, ih]; exact comm_S3.2

/-- Every subgroup of `S₃`. -/
theorem sub_S3 (H : Subgroup S3) : H = ⊥ ∨ (∃ t : S3, t ^ 2 = 1 ∧ t ≠ 1 ∧ H = zpowers t ∧ Nat.card H = 2) ∨
    (H = A3 ∧ Nat.card H = 3) ∨ H = ⊤ := by
  have hd : Nat.card H ∣ 6 := H.card_subgroup_dvd_card.trans (dvd_of_eq card_S3)
  have h6 : Nat.card H ≤ 6 := Nat.le_of_dvd (by norm_num) hd
  have h0 : 0 < Nat.card H := Nat.card_pos
  have : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 6 := by
    have : Nat.card H ≠ 4 := fun e => by rw [e] at hd; exact absurd hd (by norm_num)
    have : Nat.card H ≠ 5 := fun e => by rw [e] at hd; exact absurd hd (by norm_num)
    omega
  rcases this with h | h | h | h
  · exact .inl (H.eq_bot_of_card_eq h)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (dvd_of_eq h.symm)
    rw [← orderOf_coe] at hx
    refine .inr (.inl ⟨x, by simpa only [hx] using pow_orderOf_eq_one (x : S3), ?_, ?_, h⟩)
    · intro e; rw [e, orderOf_one] at hx; exact absurd hx (by norm_num)
    · exact (eq_of_le_of_card_ge (zpowers_le.mpr x.2) (by rw [Nat.card_zpowers, hx, h])).symm
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (dvd_of_eq h.symm)
    rw [← orderOf_coe] at hx
    have e : zpowers (x : S3) = H :=
      eq_of_le_of_card_ge (zpowers_le.mpr x.2) (by rw [Nat.card_zpowers, hx, h])
    have key : ∀ y : S3, y ^ 3 = 1 → y ∈ A3 := by
      intro y hy
      rw [Equiv.Perm.mem_alternatingGroup]; revert y; decide
    refine .inr (.inr (.inl ⟨?_, h⟩))
    refine eq_of_le_of_card_ge ?_ (by rw [card_A3, h])
    rw [← e, zpowers_le]
    exact key _ (by simpa only [hx] using pow_orderOf_eq_one (x : S3))
  · exact .inr (.inr (.inr (H.eq_top_of_card_eq (h.trans card_S3.symm))))

/-- Atom `grp.nilpotent.false-normaliser-condition-in-solvable.witness`. -/
theorem s3_normaliser :
    Group.IsSolvable S3 ∧ A3.Normal ∧ (∀ a b : A3, a * b = b * a) ∧
    (∀ a b : S3 ⧸ A3, a * b = b * a) ∧
    zpowers s12 ≠ ⊤ ∧ normalizer (zpowers s12 : Set S3) = zpowers s12 ∧
    center S3 = ⊥ ∧ (∀ n, upperCentralSeries S3 n = ⊥) ∧
    (∀ n, (⊤ : Subgroup S3).lowerCentralSeries (n + 1) = A3) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
        ∀ H : Subgroup G, H ≠ ⊤ → H < normalizer (H : Set G)) := by
  have abA : ∀ a b : A3, a * b = b * a := by decide
  have hcard : Nat.card (S3 ⧸ A3) = 2 := by
    have := A3.card_eq_card_quotient_mul_card_subgroup
    rw [card_S3, card_A3] at this
    omega
  have abQ : ∀ a b : S3 ⧸ A3, a * b = b * a := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic (S3 ⧸ A3) := isCyclic_of_prime_card hcard
    exact fun a b => (IsCyclic.commGroup (α := S3 ⧸ A3)).mul_comm a b
  have solv : Group.IsSolvable S3 := by
    have : Group.IsSolvable A3 := Group.isSolvable_of_comm abA
    have : Group.IsSolvable (S3 ⧸ A3) := Group.isSolvable_of_comm abQ
    exact Group.isSolvable_of_ker_le_range A3.subtype (QuotientGroup.mk' A3)
      (by rw [QuotientGroup.ker_mk', range_subtype])
  have o2 : orderOf s12 = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have c2 : Nat.card (zpowers s12) = 2 := (Nat.card_zpowers _).trans o2
  have ne : zpowers s12 ≠ ⊤ := by
    intro h
    rw [h, card_top, card_S3] at c2
    exact absurd c2 (by norm_num)
  have mem : ∀ g : S3, g ∈ zpowers s12 ↔ g = 1 ∨ g = s12 := by
    intro g
    constructor
    · rintro ⟨k, rfl⟩
      have h2 : s12 ^ (2 : ℤ) = 1 := by
        have : s12 ^ 2 = 1 := by decide
        exact_mod_cast this
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
      · left; change s12 ^ (2 * m) = 1
        rw [_root_.zpow_mul, h2, _root_.one_zpow]
      · right; change s12 ^ (2 * m + 1) = s12
        rw [_root_.zpow_add, _root_.zpow_mul, h2, _root_.one_zpow, one_mul, _root_.zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
  have norm : normalizer (zpowers s12 : Set S3) = zpowers s12 := by
    refine le_antisymm (fun g hg => ?_) le_normalizer
    have h1 := (mem_normalizer_iff.mp hg s12).mp (mem_zpowers _)
    rw [mem] at h1 ⊢
    have key : ∀ g : S3, g * s12 * g⁻¹ = 1 ∨ g * s12 * g⁻¹ = s12 → g = 1 ∨ g = s12 := by decide
    exact key g h1
  refine ⟨solv, inferInstance, abA, abQ, ne, norm, center_S3, upper_S3, lower_S3, fun h => ?_⟩
  have := h S3 solv (zpowers s12) ne
  rw [norm] at this
  exact lt_irrefl _ this

/-- Atom `grp.nilpotent.false-one-normal-sylow.witness`. -/
theorem s3_one_normal_sylow :
    (∃ P : Sylow 3 S3, (P : Subgroup S3) = zpowers c3 ∧ (P : Subgroup S3).index = 2 ∧
      (P : Subgroup S3).Normal) ∧
    Nat.card (Sylow 2 S3) = 3 ∧ center S3 = ⊥ ∧ ¬ Group.IsNilpotent S3 ∧
    {g : S3 | Odd (orderOf g)} = {1, c3, c3 * c3} ∧
    (∃ K : Subgroup S3, (K : Set S3) = {g : S3 | Odd (orderOf g)}) ∧
    (s12⁻¹ * c3⁻¹ * s12 * c3 = c3 * c3 ∧ c3 * c3 ≠ 1 ∧ c3 * c3 ∈ zpowers c3) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G],
        (∃ p : ℕ, p.Prime ∧ ∃ P : Sylow p G, (P : Subgroup G).Normal ∧ (P : Subgroup G) ≠ ⊥) →
          Group.IsNilpotent G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have f3 : (Nat.card S3).factorization 3 = 1 := by
    rw [card_S3, show (6 : ℕ) = 2 * 3 from rfl,
      Nat.factorization_mul (by norm_num) (by norm_num)]
    simp [Nat.prime_two.factorization, Nat.prime_three.factorization]
  have f2 : (Nat.card S3).factorization 2 = 1 := by
    rw [card_S3, show (6 : ℕ) = 2 * 3 from rfl,
      Nat.factorization_mul (by norm_num) (by norm_num)]
    simp [Nat.prime_two.factorization, Nat.prime_three.factorization]
  have cz : Nat.card (zpowers c3) = 3 := by rw [zpow_c3, card_A3]
  let P : Sylow 3 S3 := Sylow.ofCard (zpowers c3) (by rw [cz, f3, pow_one])
  have nP : (zpowers c3).Normal := by rw [zpow_c3]; infer_instance
  have iP : (zpowers c3).index = 2 := by
    have := (zpowers c3).card_mul_index
    rw [cz, card_S3] at this
    omega
  have o2 : orderOf s12 = 2 := orderOf_eq_prime (by decide) (by decide)
  have c2 : Nat.card (zpowers s12) = 2 := (Nat.card_zpowers _).trans o2
  have n2 : Nat.card (Sylow 2 S3) = 3 := by
    let T : Sylow 2 S3 := Sylow.ofCard (zpowers s12) (by rw [c2, f2, pow_one])
    have i2 : (zpowers s12).index = 3 := by
      have := (zpowers s12).card_mul_index
      rw [c2, card_S3] at this
      omega
    have dv : Nat.card (Sylow 2 S3) ∣ 3 := T.card_dvd_index.trans (dvd_of_eq i2)
    rcases (Nat.dvd_prime Nat.prime_three).mp dv with h | h
    · have : Subsingleton (Sylow 2 S3) := (Nat.card_eq_one_iff_unique.mp h).1
      have hn : (zpowers s12).Normal := Sylow.normal_of_subsingleton T
      have hm := hn.conj_mem s12 (mem_zpowers _) c3
      have o : c3 * s12 * c3⁻¹ ≠ 1 ∧ c3 * s12 * c3⁻¹ ≠ s12 := by decide
      obtain ⟨k, hk⟩ := hm
      have h2 : s12 ^ (2 : ℤ) = 1 := by
        have : s12 ^ 2 = 1 := by decide
        exact_mod_cast this
      change s12 ^ k = _ at hk
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
      · rw [_root_.zpow_mul, h2, _root_.one_zpow] at hk
        exact absurd hk.symm o.1
      · rw [_root_.zpow_add, _root_.zpow_mul, h2, _root_.one_zpow, one_mul, _root_.zpow_one] at hk
        exact absurd hk.symm o.2
    · exact h
  have oc : orderOf c3 = 3 := orderOf_eq_prime (by decide) (by decide)
  have occ : orderOf (c3 * c3) = 3 := orderOf_eq_prime (by decide) (by decide)
  have odd : {g : S3 | Odd (orderOf g)} = {1, c3, c3 * c3} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have key : ∀ g : S3, g = 1 ∨ g = c3 ∨ g = c3 * c3 ∨ (g ^ 2 = 1 ∧ g ≠ 1) := by decide
      rcases key g with e | e | e | ⟨e1, e2⟩
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr e)
      · rw [orderOf_eq_prime e1 e2] at h
        exact absurd h (by decide)
    · rintro (rfl | rfl | rfl)
      · rw [orderOf_one]; exact odd_one
      · rw [oc]; decide
      · rw [occ]; decide
  have sub : ∃ K : Subgroup S3, (K : Set S3) = {g : S3 | Odd (orderOf g)} := by
    refine ⟨A3, ?_⟩
    rw [odd]
    ext g
    have key : ∀ g : S3, Equiv.Perm.sign g = 1 ↔ g = 1 ∨ g = c3 ∨ g = c3 * c3 := by decide
    rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, key]
    simp
  refine ⟨⟨P, rfl, iP, nP⟩, n2, center_S3, not_nil_S3, odd, sub,
    ⟨by decide, by decide, mul_mem (mem_zpowers _) (mem_zpowers _)⟩, fun h => ?_⟩
  refine not_nil_S3 (h S3 ⟨3, Nat.prime_three, P, nP, ?_⟩)
  intro e
  change zpowers c3 = ⊥ at e
  rw [e, card_bot] at cz
  exact absurd cz (by norm_num)

/-- Atom `grp.nilpotent.false-prime-index-maximal-subgroups.witness`. -/
theorem s3_prime_index :
    (∀ H : Subgroup S3, IsCoatom H ↔ H = zpowers c3 ∨ H = zpowers s12 ∨ H = zpowers s13 ∨
      H = zpowers (Equiv.swap 1 2 : S3)) ∧
    (zpowers c3).index = 2 ∧ (zpowers s12).index = 3 ∧ (zpowers s13).index = 3 ∧
    (zpowers (Equiv.swap 1 2 : S3)).index = 3 ∧
    (zpowers s12 ≠ zpowers s13 ∧ zpowers s12 ≠ zpowers (Equiv.swap 1 2 : S3) ∧
      zpowers s13 ≠ zpowers (Equiv.swap 1 2 : S3)) ∧
    (∀ H : Subgroup S3, IsCoatom H → H.index.Prime ∧ (H.Normal ↔ H = zpowers c3)) ∧
    ¬ Group.IsNilpotent S3 ∧
    ¬ (∀ (G : Type) [Group G] [Finite G],
        (∀ H : Subgroup G, IsCoatom H → H.index.Prime) → Group.IsNilpotent G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have idx : ∀ H : Subgroup S3, Nat.card H * H.index = 6 := fun H => (H.card_mul_index).trans card_S3
  have coat : ∀ H : Subgroup S3, Nat.card H = 2 ∨ Nat.card H = 3 → IsCoatom H := by
    intro H h
    constructor
    · intro e
      rw [e, card_top, card_S3] at h
      omega
    · intro K hK
      have hdvd := card_dvd_of_le hK.le
      have hlt : Nat.card H < Nat.card K := by
        by_contra hle
        exact hK.ne (eq_of_le_of_card_ge hK.le (not_lt.mp hle))
      rcases sub_S3 K with e | ⟨t, _, _, _, c⟩ | ⟨_, c⟩ | e
      · rw [e, card_bot] at hlt; omega
      · rw [c] at hlt hdvd
        rcases h with h | h <;> omega
      · rw [c] at hlt hdvd
        rcases h with h | h <;> rw [h] at hlt hdvd <;> omega
      · exact e
  have o : ∀ t : S3, t ^ 2 = 1 → t ≠ 1 → Nat.card (zpowers t) = 2 := fun t a b =>
    (Nat.card_zpowers _).trans (orderOf_eq_prime a b)
  have c12 : Nat.card (zpowers s12) = 2 := o _ (by decide) (by decide)
  have c13 : Nat.card (zpowers s13) = 2 := o _ (by decide) (by decide)
  have c23 : Nat.card (zpowers (Equiv.swap 1 2 : S3)) = 2 := o _ (by decide) (by decide)
  have cz : Nat.card (zpowers c3) = 3 := by rw [zpow_c3, card_A3]
  have i3 : (zpowers c3).index = 2 := by have := idx (zpowers c3); rw [cz] at this; omega
  have i12 : (zpowers s12).index = 3 := by have := idx (zpowers s12); rw [c12] at this; omega
  have i13 : (zpowers s13).index = 3 := by have := idx (zpowers s13); rw [c13] at this; omega
  have i23 : (zpowers (Equiv.swap 1 2 : S3)).index = 3 := by
    have := idx (zpowers (Equiv.swap 1 2 : S3)); rw [c23] at this; omega
  have inv : ∀ t u : S3, t ^ 2 = 1 → u ∈ zpowers t → u = 1 ∨ u = t := by
    rintro t u ht ⟨k, rfl⟩
    have h2 : t ^ (2 : ℤ) = 1 := by exact_mod_cast ht
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · left; change t ^ (2 * m) = 1
      rw [_root_.zpow_mul, h2, _root_.one_zpow]
    · right; change t ^ (2 * m + 1) = t
      rw [_root_.zpow_add, _root_.zpow_mul, h2, _root_.one_zpow, one_mul, _root_.zpow_one]
  have ne : ∀ t u : S3, u ^ 2 = 1 → t ≠ 1 → t ≠ u → zpowers t ≠ zpowers u := by
    intro t u hu h1 h2 e
    rcases inv u t hu (e ▸ mem_zpowers t) with h | h
    · exact h1 h
    · exact h2 h
  have list : ∀ H : Subgroup S3, IsCoatom H ↔ H = zpowers c3 ∨ H = zpowers s12 ∨
      H = zpowers s13 ∨ H = zpowers (Equiv.swap 1 2 : S3) := by
    intro H
    constructor
    · intro hH
      rcases sub_S3 H with e | ⟨t, t2, t1, e, _⟩ | ⟨e, _⟩ | e
      · have lt : (⊥ : Subgroup S3) < zpowers c3 := by
          rw [bot_lt_iff_ne_bot]
          intro h
          rw [h, card_bot] at cz
          omega
        have := hH.2 _ (e ▸ lt)
        rw [this, card_top, card_S3] at cz
        omega
      · have key : ∀ t : S3, t ^ 2 = 1 → t ≠ 1 → t = s12 ∨ t = s13 ∨ t = Equiv.swap 1 2 := by
          decide
        rcases key t t2 t1 with h | h | h <;> rw [h] at e <;> simp [e]
      · exact .inl (e.trans zpow_c3.symm)
      · exact absurd e hH.1
    · rintro (rfl | rfl | rfl | rfl)
      exacts [coat _ (.inr cz), coat _ (.inl c12), coat _ (.inl c13), coat _ (.inl c23)]
  have prime : ∀ H : Subgroup S3, IsCoatom H → H.index.Prime ∧ (H.Normal ↔ H = zpowers c3) := by
    intro H hH
    have nc : (zpowers c3).Normal := by rw [zpow_c3]; infer_instance
    have nt : ∀ t g : S3, t ^ 2 = 1 → g * t * g⁻¹ ≠ 1 → g * t * g⁻¹ ≠ t →
        ¬ (zpowers t).Normal := by
      intro t g ht h1 h2 hn
      rcases inv t _ ht (hn.conj_mem t (mem_zpowers _) g) with h | h
      exacts [h1 h, h2 h]
    have not_c : ∀ t : S3, Nat.card (zpowers t) = 2 → zpowers t ≠ zpowers c3 := by
      intro t h e
      rw [e, cz] at h
      omega
    rcases (list H).mp hH with rfl | rfl | rfl | rfl
    · exact ⟨by rw [i3]; exact Nat.prime_two, iff_of_true nc rfl⟩
    · exact ⟨by rw [i12]; exact Nat.prime_three, iff_of_false
        (nt s12 c3 (by decide) (by decide) (by decide)) (not_c _ c12)⟩
    · exact ⟨by rw [i13]; exact Nat.prime_three, iff_of_false
        (nt s13 c3 (by decide) (by decide) (by decide)) (not_c _ c13)⟩
    · exact ⟨by rw [i23]; exact Nat.prime_three, iff_of_false
        (nt (Equiv.swap 1 2) c3 (by decide) (by decide) (by decide)) (not_c _ c23)⟩
  refine ⟨list, i3, i12, i13, i23, ⟨ne _ _ (by decide) (by decide) (by decide),
    ne _ _ (by decide) (by decide) (by decide), ne _ _ (by decide) (by decide) (by decide)⟩,
    prime, not_nil_S3, fun h => not_nil_S3 (h S3 fun H hH => (prime H hH).1)⟩

/-- Atom `grp.nilpotent.false-powers-without-subnormality.witness`. -/
theorem s3_powers :
    (zpowers s12).index = 3 ∧ s13 ^ 3 = s13 ∧ s13 ^ 3 ∉ zpowers s12 ∧
    ¬ (zpowers s12).IsSubnormal ∧ normalClosure (zpowers s12 : Set S3) = ⊤ ∧
    (∀ t : S3, t = s12 ∨ t = s13 ∨ t = Equiv.swap 1 2 →
      t ∈ normalClosure (zpowers s12 : Set S3)) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) [H.FiniteIndex] (x : G),
      x ^ H.normalCore.index ∈ H ∧ H.normalCore.index ∣ H.index.factorial) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) (x : G), x ^ H.index ∈ H) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have o2 : orderOf s12 = 2 := orderOf_eq_prime (by decide) (by decide)
  have c2 : Nat.card (zpowers s12) = 2 := (Nat.card_zpowers _).trans o2
  have i3 : (zpowers s12).index = 3 := by
    have := (zpowers s12).card_mul_index
    rw [c2, card_S3] at this
    omega
  have x3 : s13 ^ 3 = s13 := by decide
  have nmem : s13 ∉ zpowers s12 := by
    rintro ⟨k, hk⟩
    change s12 ^ k = s13 at hk
    have h2 : s12 ^ (2 : ℤ) = 1 := by
      have : s12 ^ 2 = 1 := by decide
      exact_mod_cast this
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · rw [_root_.zpow_mul, h2, _root_.one_zpow] at hk
      exact absurd hk (by decide)
    · rw [_root_.zpow_add, _root_.zpow_mul, h2, _root_.one_zpow, one_mul, _root_.zpow_one] at hk
      exact absurd hk (by decide)
  have all : ∀ t : S3, t = s12 ∨ t = s13 ∨ t = Equiv.swap 1 2 →
      t ∈ normalClosure (zpowers s12 : Set S3) := by
    intro t ht
    have m : s12 ∈ normalClosure (zpowers s12 : Set S3) := subset_normalClosure (mem_zpowers _)
    have conj : ∀ g : S3, g * s12 * g⁻¹ ∈ normalClosure (zpowers s12 : Set S3) :=
      fun g => normalClosure_normal.conj_mem _ m g
    rcases ht with rfl | rfl | rfl
    · exact m
    · have e : Equiv.swap 1 2 * s12 * (Equiv.swap 1 2 : S3)⁻¹ = s13 := by decide
      exact e ▸ conj _
    · have e : s13 * s12 * s13⁻¹ = (Equiv.swap 1 2 : S3) := by decide
      exact e ▸ conj _
  have top : normalClosure (zpowers s12 : Set S3) = ⊤ := by
    rcases sub_S3 (normalClosure (zpowers s12 : Set S3)) with e | ⟨t, t2, _, e, _⟩ | ⟨e, _⟩ | e
    · have := all s12 (.inl rfl)
      rw [e, mem_bot] at this
      exact absurd this (by decide)
    · have h1 := all s12 (.inl rfl)
      have h2 := all s13 (.inr (.inl rfl))
      rw [e] at h1 h2
      have inv : ∀ u ∈ zpowers t, u = 1 ∨ u = t := by
        rintro u ⟨k, rfl⟩
        have h2 : t ^ (2 : ℤ) = 1 := by exact_mod_cast t2
        obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
        · left; change t ^ (2 * m) = 1
          rw [_root_.zpow_mul, h2, _root_.one_zpow]
        · right; change t ^ (2 * m + 1) = t
          rw [_root_.zpow_add, _root_.zpow_mul, h2, _root_.one_zpow, one_mul, _root_.zpow_one]
      rcases inv _ h1 with a | a
      · exact absurd a (by decide)
      rcases inv _ h2 with b | b
      · exact absurd b (by decide)
      exact absurd (a.trans b.symm) (by decide)
    · have h1 := all s12 (.inl rfl)
      rw [e, Equiv.Perm.mem_alternatingGroup] at h1
      exact absurd h1 (by decide)
    · exact e
  have nsub : ¬ (zpowers s12).IsSubnormal := by
    intro h
    rcases h.lt_normal with e | ⟨K, hK, le, lt⟩
    · rw [e, card_top, card_S3] at c2
      omega
    · have : normalClosure (zpowers s12 : Set S3) ≤ K := normalClosure_le_normal le
      rw [top] at this
      exact absurd (lt_of_le_of_lt this lt) (lt_irrefl _)
  refine ⟨i3, x3, x3.symm ▸ nmem, nsub, top, all, fun G _ H _ x => ?_, fun h => ?_⟩
  · refine ⟨H.normalCore_le (H.normalCore.pow_index_mem x), ?_⟩
    have : Finite (G ⧸ H) := H.finite_quotient_of_finiteIndex
    rw [normalCore_eq_ker, index_ker]
    have h1 := (MulAction.toPermHom G (G ⧸ H)).range.card_subgroup_dvd_card
    rwa [Nat.card_perm] at h1
  · have := h S3 (zpowers s12) s13
    rw [i3, x3] at this
    exact nmem this

/-- Atom `grp.nilpotent.false-prime-power-element-orders.witness`. -/
theorem s3_element_orders :
    (∀ g : S3, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3) ∧
    orderOf (1 : S3) = 1 ∧ orderOf s12 = 2 ∧ orderOf c3 = 3 ∧
    center S3 = ⊥ ∧ (⊤ : Subgroup S3).lowerCentralSeries 1 = A3 ∧
    (⊤ : Subgroup S3).lowerCentralSeries 2 = A3 ∧ ¬ Group.IsNilpotent S3 ∧
    (∀ g : alternatingGroup (Fin 5),
      orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5) ∧
    (∀ n ∈ [1, 2, 3, 5], ∃ g : alternatingGroup (Fin 5), orderOf g = n) ∧
    ¬ Group.IsNilpotent (alternatingGroup (Fin 5)) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G],
        (∀ g : G, ∃ p k : ℕ, p.Prime ∧ orderOf g = p ^ k) → Group.IsNilpotent G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have o2 : orderOf s12 = 2 := orderOf_eq_prime (by decide) (by decide)
  have o3 : orderOf c3 = 3 := orderOf_eq_prime (by decide) (by decide)
  have S3o : ∀ g : S3, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 := by
    intro g
    by_cases h1 : g = 1
    · exact .inl (orderOf_eq_one_iff.mpr h1)
    have key : ∀ g : S3, g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide
    rcases key g with h | h
    · exact .inr (.inl (orderOf_eq_prime h h1))
    · exact .inr (.inr (orderOf_eq_prime h h1))
  have key5 : ∀ g : alternatingGroup (Fin 5), g ^ 2 = 1 ∨ g ^ 3 = 1 ∨ g ^ 5 = 1 := by
    decide +kernel
  have A5o : ∀ g : alternatingGroup (Fin 5),
      orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5 := by
    intro g
    by_cases h1 : g = 1
    · exact .inl (orderOf_eq_one_iff.mpr h1)
    rcases key5 g with h | h | h
    · exact .inr (.inl (orderOf_eq_prime h h1))
    · exact .inr (.inr (.inl (orderOf_eq_prime h h1)))
    · exact .inr (.inr (.inr (orderOf_eq_prime h h1)))
  have ex : ∀ n ∈ [1, 2, 3, 5], ∃ g : alternatingGroup (Fin 5), orderOf g = n := by
    have e2 : ∃ g : alternatingGroup (Fin 5), g ^ 2 = 1 ∧ g ≠ 1 := by decide +kernel
    have e3 : ∃ g : alternatingGroup (Fin 5), g ^ 3 = 1 ∧ g ≠ 1 := by decide +kernel
    have e5 : ∃ g : alternatingGroup (Fin 5), g ^ 5 = 1 ∧ g ≠ 1 := by decide +kernel
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact ⟨1, orderOf_one⟩
    · obtain ⟨g, a, b⟩ := e2; exact ⟨g, orderOf_eq_prime a b⟩
    · obtain ⟨g, a, b⟩ := e3; exact ⟨g, orderOf_eq_prime a b⟩
    · obtain ⟨g, a, b⟩ := e5; exact ⟨g, orderOf_eq_prime a b⟩
  have nA5 : ¬ Group.IsNilpotent (alternatingGroup (Fin 5)) := by
    have c : center (alternatingGroup (Fin 5)) = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      rw [mem_bot]
      have : ∀ g : alternatingGroup (Fin 5), (∀ h, h * g = g * h) → g = 1 := by decide +kernel
      exact this g (mem_center_iff.mp hg)
    have : Nontrivial (alternatingGroup (Fin 5)) := by
      obtain ⟨g, hg⟩ := ex 2 (by simp)
      refine ⟨⟨g, 1, fun e => ?_⟩⟩
      rw [e, orderOf_one] at hg
      omega
    exact not_nilpotent_of_center_eq_bot c
  refine ⟨S3o, orderOf_one, o2, o3, center_S3, lower_S3 0, lower_S3 1, not_nil_S3, A5o, ex, nA5,
    fun h => not_nil_S3 (h S3 fun g => ?_)⟩
  rcases S3o g with e | e | e
  · exact ⟨2, 0, Nat.prime_two, e⟩
  · exact ⟨2, 1, Nat.prime_two, e⟩
  · exact ⟨3, 1, Nat.prime_three, e⟩

/-! ### The dihedral group of order eight -/

/-- Atom `grp.nilpotent.false-power-of-product-in-class-two.witness`. -/
theorem d4_power :
    let x : DihedralGroup 4 := .r 1
    let y : DihedralGroup 4 := .sr 0
    Group.IsNilpotent (DihedralGroup 4) ∧
    (∀ _ : Group.IsNilpotent (DihedralGroup 4), Group.nilpotencyClass (DihedralGroup 4) ≤ 2) ∧
    (x * y) ^ 2 = 1 ∧ x ^ 2 * y ^ 2 = x ^ 2 ∧ x ^ 2 ≠ 1 ∧
    y⁻¹ * x⁻¹ * y * x = x ^ 2 ∧ x ^ 2 ∈ center (DihedralGroup 4) ∧
    (x * y) ^ 2 = x ^ 2 * y ^ 2 * (y⁻¹ * x⁻¹ * y * x) ^ (2 * (2 - 1) / 2) ∧
    ¬ (∀ (G : Type) [Group G] [Group.IsNilpotent G], Group.nilpotencyClass G ≤ 2 →
        ∀ (x y : G) (n : ℕ), (x * y) ^ n = x ^ n * y ^ n) := by
  intro x y
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (DihedralGroup 4) :=
    IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; norm_num)
  have nil : Group.IsNilpotent (DihedralGroup 4) := hp.isNilpotent
  have cle : _root_.commutator (DihedralGroup 4) ≤ center (DihedralGroup 4) := by
    rw [_root_.commutator_def, commutator_le]
    have key : ∀ a b g : DihedralGroup 4,
        g * (a * b * a⁻¹ * b⁻¹) = a * b * a⁻¹ * b⁻¹ * g := by decide
    intro a _ b _
    rw [mem_center_iff, commutatorElement_def]
    exact key a b
  have cl : ∀ _ : Group.IsNilpotent (DihedralGroup 4),
      Group.nilpotencyClass (DihedralGroup 4) ≤ 2 := by
    intro _
    rw [← lowerCentralSeries_eq_bot_iff_nilpotencyClass_le, lowerCentralSeries_succ,
      lowerCentralSeries_succ, lowerCentralSeries_zero, commutator_eq_bot_iff_le_centralizer,
      ← _root_.commutator_def, coe_top, centralizer_univ]
    exact cle
  have h1 : (x * y) ^ 2 = 1 := by decide
  have h2 : x ^ 2 * y ^ 2 = x ^ 2 := by decide
  have h3 : x ^ 2 ≠ 1 := by decide
  refine ⟨nil, cl, h1, h2, h3, by decide, ?_, by decide, fun h => ?_⟩
  · rw [mem_center_iff]; decide
  · have := h (DihedralGroup 4) (cl nil) x y 2
    rw [h1, h2] at this
    exact h3 this.symm

/-! ### `SL₂(𝔽₅)` -/

abbrev S5m := SL(2, ZMod 5)

/-- `diag(2, 3)`. -/
def dd : S5m := ⟨!![2, 0; 0, 3], by decide⟩

theorem comm_t (b : ZMod 5) : dd⁻¹ * (tm b)⁻¹ * dd * tm b = tm (2 * b) := by
  revert b; decide +kernel

theorem comm_u (b : ZMod 5) : (dd⁻¹)⁻¹ * (um b)⁻¹ * dd⁻¹ * um b = um (2 * b) := by
  revert b; decide +kernel

/-- A finite perfect group with non-trivial centre has order at least `120`. -/
theorem perfect_card {G : Type*} [Group G] [Finite G] (hp : _root_.commutator G = ⊤)
    (hz : center G ≠ ⊥) : 120 ≤ Nat.card G := by
  have hQ : _root_.commutator (G ⧸ center G) = ⊤ := by
    have := map_commutator_eq (QuotientGroup.mk' (center G))
    rw [hp, map_top_of_surjective _ (QuotientGroup.mk'_surjective _),
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _), ← _root_.commutator_def] at this
    exact this.symm
  have perfect_not_comm : ∀ (K : Type _) [Group K] [Nontrivial K], _root_.commutator K = ⊤ →
      ¬ ∀ a b : K, a * b = b * a := by
    intro K _ _ hK hab
    have : _root_.commutator K = ⊥ := by
      rw [_root_.commutator_def, commutator_eq_bot_iff_le_centralizer]
      intro a _
      rw [mem_centralizer_iff]
      intro b _
      exact hab b a
    exact bot_ne_top (this.symm.trans hK)
  have ne : Nontrivial (G ⧸ center G) := by
    rw [QuotientGroup.nontrivial_iff]
    intro h
    have : Nontrivial G := by
      obtain ⟨x, _, hx⟩ := (bot_or_exists_ne_one (center G)).resolve_left hz
      exact ⟨⟨x, 1, hx⟩⟩
    refine perfect_not_comm G hp fun a b => ?_
    exact mem_center_iff.mp (h ▸ mem_top b) a
  -- a maximal proper normal subgroup of the quotient
  obtain ⟨M, ⟨hMn, hMt⟩, hmax⟩ := Set.Finite.exists_maximal
    (Set.toFinite {M : Subgroup (G ⧸ center G) | M.Normal ∧ M ≠ ⊤})
    ⟨⊥, inferInstance, bot_ne_top⟩
  have nt : Nontrivial ((G ⧸ center G) ⧸ M) := by
    rw [QuotientGroup.nontrivial_iff]; exact hMt
  have simple : IsSimpleGroup ((G ⧸ center G) ⧸ M) := by
    refine ⟨fun N hN => ?_⟩
    by_cases h : N.comap (QuotientGroup.mk' M) = ⊤
    · right
      apply comap_injective (QuotientGroup.mk'_surjective M)
      rw [h, comap_top]
    · left
      have le : M ≤ N.comap (QuotientGroup.mk' M) := by
        intro x hx
        rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
        exact one_mem _
      have e := hmax ⟨hN.comap _, h⟩ le
      apply comap_injective (QuotientGroup.mk'_surjective M)
      rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
      exact le_antisymm e le
  have perf : _root_.commutator ((G ⧸ center G) ⧸ M) = ⊤ := by
    have := map_commutator_eq (QuotientGroup.mk' M)
    rw [hQ, map_top_of_surjective _ (QuotientGroup.mk'_surjective _),
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _), ← _root_.commutator_def] at this
    exact this.symm
  have big : 60 ≤ Nat.card ((G ⧸ center G) ⧸ M) := by
    by_contra h
    exact perfect_not_comm _ perf
      (Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty.by_families (not_le.mp h)).2.2
  have q : 60 ≤ Nat.card (G ⧸ center G) := by
    have := M.card_eq_card_quotient_mul_card_subgroup
    have h1 : 0 < Nat.card M := Nat.card_pos
    calc 60 ≤ Nat.card ((G ⧸ center G) ⧸ M) := big
      _ ≤ _ := by rw [this]; exact Nat.le_mul_of_pos_right _ h1
  have z : 2 ≤ Nat.card (center G) := (one_lt_card_iff_ne_bot _).mpr hz
  rw [(center G).card_eq_card_quotient_mul_card_subgroup]
  exact Nat.mul_le_mul q z

set_option maxHeartbeats 1000000 in
/-- Atom `grp.nilpotent.false-perfect-has-trivial-centre.witness`. -/
theorem sl25_witness :
    Nat.card S5m = 120 ∧
    (∀ g : S5m, g ∈ center S5m ↔ g = 1 ∨ g = -1) ∧ (-1 : S5m) ≠ 1 ∧
    (∀ b : ZMod 5, dd⁻¹ * (tm b)⁻¹ * dd * tm b = tm (2 * b)) ∧
    (∀ b : ZMod 5, (dd⁻¹)⁻¹ * (um b)⁻¹ * dd⁻¹ * um b = um (2 * b)) ∧
    _root_.commutator S5m = ⊤ ∧ center S5m ≠ ⊥ ∧
    (∀ (G : Type*) [Group G] [Finite G], _root_.commutator G = ⊤ → center G ≠ ⊥ →
      Nat.card S5m ≤ Nat.card G) ∧
    ¬ (∀ (G : Type) [Group G], _root_.commutator G = ⊤ → center G = ⊥) := by
  have c : Nat.card S5m = 120 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have cen : ∀ g : S5m, g ∈ center S5m ↔ g = 1 ∨ g = -1 := by
    intro g
    rw [mem_center_iff]
    constructor
    · intro h
      have key : ∀ g : S5m, tm 1 * g = g * tm 1 → um 1 * g = g * um 1 → g = 1 ∨ g = -1 := by
        decide +kernel
      exact key g (h _) (h _)
    · rintro (rfl | rfl) h
      · rw [one_mul, mul_one]
      · rw [mul_neg_one, neg_one_mul]
  have ne : (-1 : S5m) ≠ 1 := by decide
  have mc : ∀ a b : S5m, a⁻¹ * b⁻¹ * a * b ∈ _root_.commutator S5m := by
    intro a b
    have := commutator_mem_commutator (mem_top a⁻¹) (mem_top b⁻¹)
    rwa [commutatorElement_def, inv_inv, inv_inv, ← _root_.commutator_def] at this
  have half : ∀ b : ZMod 5, 2 * (3 * b) = b := by decide
  have perf : _root_.commutator S5m = ⊤ := by
    refine mem_of_transvections _ (fun b => ?_) (fun b => ?_)
    · rw [← half b, ← comm_t]; exact mc _ _
    · rw [← half b, ← comm_u]; exact mc _ _
  have nz : center S5m ≠ ⊥ := by
    intro h
    have : (-1 : S5m) ∈ center S5m := (cen _).mpr (.inr rfl)
    rw [h, mem_bot] at this
    exact ne this
  refine ⟨c, cen, ne, comm_t, comm_u, perf, nz, fun G _ _ h1 h2 => ?_, fun h => nz (h S5m perf)⟩
  rw [c]; exact perfect_card h1 h2

end Arche.Lessons.Sol.L6.B12
