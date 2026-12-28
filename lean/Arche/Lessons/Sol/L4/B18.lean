import Mathlib
import Arche.Lessons.CertFour.LinBasics.Centre
import Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Det

/-!
Solutions of the exercises on centres and projective groups (05 to 12).
-/

namespace Arche.Lessons.Sol.L4.B18

open Matrix Module
open Arche.Lessons.CertFour.LinBasics

/-! ### Exercise 05: roots of unity -/

theorem roots_card (F : Type*) [Field F] [Finite F] (n : ℕ) (hn : 0 < n) :
    Nat.card {a : F // a ^ n = 1} = Nat.gcd n (Nat.card F - 1) := by
  rw [← Nat.card_units, ← (Centre.roots (G := Fˣ) n).2]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun u : (powMonoidHom n : Fˣ →* Fˣ).ker =>
      (⟨u.1.val, congrArg Units.val u.2⟩ : {a : F // a ^ n = 1})) ⟨?_, ?_⟩)).symm
  · intro u v h
    exact Subtype.ext (Units.ext (congrArg Subtype.val h))
  · rintro ⟨a, ha⟩
    have ne : a ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at ha
      exact zero_ne_one ha
    exact ⟨⟨Units.mk0 a ne, Units.ext ha⟩, rfl⟩

theorem fourth_eight (F : Type*) [Field F] [Fintype F] (h : Fintype.card F = 8) (a : F) :
    a ^ 4 = 1 ↔ a = 1 := by
  refine ⟨fun ha => ?_, fun ha => by rw [ha, one_pow]⟩
  have := FiniteField.pow_card a
  rw [h, show 8 = 4 * 2 from rfl, pow_mul, ha, one_pow] at this
  exact this.symm

theorem fourth_nine (F : Type*) [Field F] [Fintype F] (h : Fintype.card F = 9) :
    (3 : F) = 0 ∧ (∃ i : F, i ^ 2 = -1) ∧
      ∀ i : F, i ^ 2 = -1 → [1, 2, i, 2 * i].Nodup ∧
        ∀ a : F, a ^ 4 = 1 ↔ a = 1 ∨ a = 2 ∨ a = i ∨ a = 2 * i := by
  have h3 : (3 : F) = 0 := by
    have h9 : ((9 : ℕ) : F) = 0 := by rw [← h]; exact Nat.cast_card_eq_zero F
    have : (3 : F) ^ 2 = 0 := by
      rw [show (3 : F) ^ 2 = ((9 : ℕ) : F) by norm_num]
      exact h9
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have two : (2 : F) = -1 := by linear_combination h3
  refine ⟨h3, ?_, fun i hi => ?_⟩
  · have : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by rw [h]; decide)
    obtain ⟨i, hi⟩ := this
    exact ⟨i, by rw [sq, ← hi]⟩
  have one : (1 : F) ≠ -1 := by
    intro e
    apply one_ne_zero (α := F)
    linear_combination h3 - e
  have i1 : i ≠ 1 := by
    rintro rfl
    rw [one_pow] at hi
    exact one hi
  have i2 : i ≠ -1 := by
    rintro rfl
    rw [neg_one_sq] at hi
    exact one hi
  have i0 : i ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hi
    exact one_ne_zero (neg_eq_zero.mp hi.symm)
  have ni : i ≠ -i := by
    intro e
    have : i * (1 - (-1)) = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact i0 h
    · exact one (sub_eq_zero.mp h)
  have twoi : 2 * i = -i := by rw [two, neg_one_mul]
  constructor
  · rw [twoi, two]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨one, i1.symm, ?_⟩, ⟨i2.symm, ?_⟩, ni⟩
    · intro e
      exact i2 (by linear_combination e)
    · intro e
      exact i1 (by linear_combination e)
  intro a
  rw [twoi, two]
  have key : a ^ 4 - 1 = (a - 1) * (a - -1) * ((a - i) * (a - -i)) := by
    linear_combination (a ^ 2 - 1) * hi
  rw [← sub_eq_zero, key, mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    sub_eq_zero, sub_eq_zero, or_assoc]

/-- x.grp.linear.centres-and-projective-groups.05.solution -/
theorem sol05 :
    (∀ a : ZMod 13, a ^ 4 = 1 ↔ a = 1 ∨ a = 5 ∨ a = 8 ∨ a = 12) ∧
    (∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 9 →
      (3 : F) = 0 ∧ (∃ i : F, i ^ 2 = -1) ∧
        ∀ i : F, i ^ 2 = -1 → [1, 2, i, 2 * i].Nodup ∧
          ∀ a : F, a ^ 4 = 1 ↔ a = 1 ∨ a = 2 ∨ a = i ∨ a = 2 * i) ∧
    (∀ a : ZMod 7, a ^ 4 = 1 ↔ a = 1 ∨ a = 6) ∧
    (∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 8 → ∀ a : F, a ^ 4 = 1 ↔ a = 1) ∧
    (∀ (F : Type*) [Field F] [Finite F] (n : ℕ), 0 < n →
      Nat.card {a : F // a ^ n = 1} = Nat.gcd n (Nat.card F - 1)) ∧
    (∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 9 → ∀ i : F, i ^ 2 = -1 →
      ∀ M : Matrix (Fin 4) (Fin 4) F,
        (∃ A ∈ Subgroup.center (SpecialLinearGroup (Fin 4) F), A.val = M) ↔
          M = 1 ∨ M = (2 : F) • 1 ∨ M = i • 1 ∨ M = (2 * i) • 1) := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨by decide, fun F _ _ h => fourth_nine F h, by decide,
    fun F _ _ h a => fourth_eight F h a, fun F _ _ n hn => roots_card F n hn, ?_⟩
  intro F _ _ h i hi M
  rw [(Centre.byTransvections F 4 (by norm_num)).2.1.1 M]
  have r := ((fourth_nine F h).2.2 i hi).2
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases (r a).mp ha with rfl | rfl | rfl | rfl
    · exact Or.inl (one_smul _ _)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, one_pow _, (one_smul _ _).symm⟩
    · exact ⟨2, (r 2).mpr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨i, (r i).mpr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
    · exact ⟨2 * i, (r _).mpr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩

/-! ### Exercise 06: two centralisers -/

/-- The permutation matrix with `P_w e_j = e_{w j}`. -/
def P (F : Type*) [Field F] {n : ℕ} (w : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if i = w j then 1 else 0

theorem P_single (F : Type*) [Field F] {n : ℕ} (w : Equiv.Perm (Fin n)) (j : Fin n) :
    P F w *ᵥ Pi.single j 1 = Pi.single (w j) 1 := by
  rw [mulVec_single_one]
  ext i
  simp [P, Matrix.col, Pi.single_apply]

theorem mul_P (F : Type*) [Field F] {n : ℕ} (w : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) : (A * P F w) i j = A i (w j) := by
  simp [P, Matrix.mul_apply]

theorem P_mul (F : Type*) [Field F] {n : ℕ} (w : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) : (P F w * A) (w i) j = A i j := by
  simp [P, Matrix.mul_apply, w.injective.eq_iff]

theorem comm_P (F : Type*) [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (∀ w : Equiv.Perm (Fin n), A * P F w = P F w * A) ↔
      ∀ (w : Equiv.Perm (Fin n)) i j, A (w i) (w j) = A i j := by
  constructor
  · intro h w i j
    rw [← mul_P F w A, h w, P_mul]
  · intro h w
    ext i j
    obtain ⟨k, rfl⟩ := w.surjective i
    rw [mul_P, P_mul, h]

/-- `aI + bJ`. -/
def aJ {F : Type*} [Field F] (n : ℕ) (a b : F) : Matrix (Fin n) (Fin n) F :=
  a • 1 + b • Matrix.of fun _ _ => 1

theorem aJ_det {F : Type*} [Field F] (n : ℕ) (hn : 2 ≤ n) (a b : F) :
    (aJ n a b).det = (a + n * b) * a ^ (n - 1) := by
  by_cases ha : a = 0
  · subst ha
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨i, j, ij⟩ := exists_pair_ne (Fin n)
    rw [zero_pow (by omega), mul_zero]
    exact det_zero_of_row_eq ij (by funext k; simp [aJ])
  · have e : aJ n a b =
        a • (1 + replicateCol (Fin 1) (fun _ => b / a) * replicateRow (Fin 1) (fun _ => (1 : F))) := by
      ext i j
      simp [aJ, Matrix.mul_apply, replicateCol, replicateRow, mul_add, mul_div_cancel₀ _ ha]
    rw [e, det_smul]
    erw [det_one_add_replicateCol_mul_replicateRow]
    rw [Fintype.card_fin]
    have : a ^ n = a ^ (n - 1) * a := by rw [← pow_succ]; congr 1; omega
    rw [this]
    simp [dotProduct]
    field_simp

theorem aJ_ne {F : Type*} [Field F] (n : ℕ) (hn : 2 ≤ n) (a b : F) :
    (aJ n a b).det ≠ 0 ↔ a ≠ 0 ∧ a + n * b ≠ 0 := by
  rw [aJ_det n hn, mul_ne_zero_iff, pow_ne_zero_iff (by omega), and_comm]

theorem comm_iff_aJ {F : Type*} [Field F] (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) F) :
    (∀ w : Equiv.Perm (Fin n), A * P F w = P F w * A) ↔ ∃ a b : F, A = aJ n a b := by
  rw [comm_P]
  constructor
  · intro h
    let z : Fin n := ⟨0, by omega⟩
    let o : Fin n := ⟨1, by omega⟩
    have zo : z ≠ o := by simp [z, o, Fin.ext_iff]
    have diag : ∀ i, A i i = A z z := by
      intro i
      have := h (Equiv.swap z i) z z
      rwa [Equiv.swap_apply_left] at this
    have off : ∀ i j, i ≠ j → A i j = A z o := by
      intro i j ij
      set u := Equiv.swap z i with hu
      set k := u.symm j with hk
      have kz : k ≠ z := by
        intro e
        apply ij
        have : u k = j := u.apply_symm_apply j
        rw [e, hu, Equiv.swap_apply_left] at this
        exact this
      set v := Equiv.swap o k with hv
      have vz : v z = z := Equiv.swap_apply_of_ne_of_ne zo kz.symm
      have vo : v o = k := Equiv.swap_apply_left _ _
      have := h (v.trans u) z o
      rw [Equiv.trans_apply, Equiv.trans_apply, vz, vo, hu, Equiv.swap_apply_left, ← hu, hk,
        u.apply_symm_apply] at this
      exact this
    refine ⟨A z z - A z o, A z o, ?_⟩
    ext i j
    by_cases ij : i = j
    · subst ij
      simp [aJ, diag i]
    · simp [aJ, ij, off i j ij]
  · rintro ⟨a, b, rfl⟩ w i j
    simp [aJ, Matrix.one_apply, w.injective.eq_iff]

/-- The invertible matrices that commute with every permutation matrix. -/
def C (F : Type*) [Field F] (n : ℕ) : Set (GL (Fin n) F) :=
  {g | ∀ w : Equiv.Perm (Fin n), g.val * P F w = P F w * g.val}

theorem C_iff {F : Type*} [Field F] (n : ℕ) (hn : 2 ≤ n) (g : GL (Fin n) F) :
    g ∈ C F n ↔ ∃ a b : F, a ≠ 0 ∧ a + n * b ≠ 0 ∧ g.val = aJ n a b := by
  change (∀ w : Equiv.Perm (Fin n), g.val * P F w = P F w * g.val) ↔ _
  rw [comm_iff_aJ n hn]
  constructor
  · rintro ⟨a, b, h⟩
    have := g.det_ne_zero
    rw [h, aJ_ne n hn] at this
    exact ⟨a, b, this.1, this.2, h⟩
  · rintro ⟨a, b, _, _, h⟩
    exact ⟨a, b, h⟩

theorem C_card {F : Type*} [Field F] (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (C F n) = Nat.card {p : F × F // p.1 ≠ 0 ∧ p.1 + n * p.2 ≠ 0} := by
  let f : {p : F × F // p.1 ≠ 0 ∧ p.1 + n * p.2 ≠ 0} → C F n := fun p =>
    ⟨GeneralLinearGroup.mkOfDetNeZero (aJ n p.1.1 p.1.2) ((aJ_ne n hn _ _).mpr p.2),
      (C_iff n hn _).mpr ⟨_, _, p.2.1, p.2.2, rfl⟩⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · rintro ⟨⟨a, b⟩, h⟩ ⟨⟨c, d⟩, h'⟩ e
    have e' : aJ n a b = aJ n c d := congrArg (fun g : C F n => g.1.val) e
    let z : Fin n := ⟨0, by omega⟩
    let o : Fin n := ⟨1, by omega⟩
    have zo : z ≠ o := by simp [z, o, Fin.ext_iff]
    have h1 := congrFun (congrFun e' z) o
    have h2 := congrFun (congrFun e' z) z
    simp [aJ, zo] at h1 h2
    subst h1
    have : a = c := add_right_cancel h2
    subst this
    rfl
  · rintro ⟨g, hg⟩
    obtain ⟨a, b, ha, hb, h⟩ := (C_iff n hn g).mp hg
    exact ⟨⟨(a, b), ha, hb⟩, Subtype.ext (Units.ext h.symm)⟩

theorem C_card_div {F : Type*} [Field F] [Finite F] (n : ℕ) (hn : 2 ≤ n) (h : (n : F) = 0) :
    Nat.card (C F n) = Nat.card F * (Nat.card F - 1) := by
  rw [C_card n hn, mul_comm, ← Nat.card_units, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun p => (Units.mk0 p.1.1 p.2.1, p.1.2)
      invFun := fun q => ⟨(q.1.val, q.2), q.1.ne_zero, by simp [h]⟩
      left_inv := fun p => rfl
      right_inv := fun q => by ext <;> rfl }

theorem C_card_not_div {F : Type*} [Field F] [Finite F] (n : ℕ) (hn : 2 ≤ n) (h : (n : F) ≠ 0) :
    Nat.card (C F n) = (Nat.card F - 1) ^ 2 := by
  rw [C_card n hn, sq, ← Nat.card_units, ← Nat.card_prod]
  have back : ∀ a c : F, a + n * ((c - a) / n) = c := by
    intro a c
    rw [mul_div_cancel₀ _ h]
    ring
  refine Nat.card_congr
    { toFun := fun p => (Units.mk0 p.1.1 p.2.1, Units.mk0 _ p.2.2)
      invFun := fun q => ⟨(q.1.val, (q.2.val - q.1.val) / n), q.1.ne_zero, by
        rw [back]; exact q.2.ne_zero⟩
      left_inv := fun p => by
        refine Subtype.ext (Prod.ext rfl ?_)
        change (p.1.1 + n * p.1.2 - p.1.1) / n = p.1.2
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h]
      right_inv := fun q => Prod.ext (Units.ext rfl) (Units.ext (back _ _)) }

/-- x.grp.linear.centres-and-projective-groups.06.solution -/
theorem sol06 :
    (∀ (F : Type*) [Field F] (E : GL (Fin 2) F), E.val = transvection 0 1 1 →
      (∀ g : GL (Fin 2) F, g ∈ Subgroup.centralizer {E} ↔
        g.val 1 0 = 0 ∧ g.val 0 0 = g.val 1 1 ∧ g.val 0 0 ≠ 0) ∧
      (Finite F → Nat.card (Subgroup.centralizer {E}) = Nat.card F * (Nat.card F - 1))) ∧
    (∀ (F : Type*) [Field F] (n : ℕ), 2 ≤ n →
      (∀ (w : Equiv.Perm (Fin n)) (j : Fin n), P F w *ᵥ Pi.single j 1 = Pi.single (w j) 1) ∧
      (∀ a b : F, (aJ n a b).det = (a + n * b) * a ^ (n - 1)) ∧
      (∀ g : GL (Fin n) F, g ∈ C F n ↔
        ∃ a b : F, a ≠ 0 ∧ a + n * b ≠ 0 ∧ g.val = aJ n a b) ∧
      (∀ p : ℕ, CharP F p → Finite F →
        (¬ p ∣ n → Nat.card (C F n) = (Nat.card F - 1) ^ 2) ∧
        (p ∣ n → Nat.card (C F n) = Nat.card F * (Nat.card F - 1)))) ∧
    C (ZMod 2) 3 = {1} ∧ Nat.card (C (ZMod 3) 3) = 6 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ E hE
    have det2 : ∀ M : Matrix (Fin 2) (Fin 2) F, M 1 0 = 0 → M 0 0 = M 1 1 → M.det = M 0 0 ^ 2 := by
      intro M h1 h2
      rw [det_fin_two, h1, ← h2]
      ring
    have mem : ∀ g : GL (Fin 2) F, g ∈ Subgroup.centralizer {E} ↔
        g.val 1 0 = 0 ∧ g.val 0 0 = g.val 1 1 ∧ g.val 0 0 ≠ 0 := by
      intro g
      rw [Subgroup.mem_centralizer_singleton_iff]
      have comm : g * E = E * g ↔ g.val * E.val = E.val * g.val := by
        rw [← Units.val_mul, ← Units.val_mul, Units.val_inj]
      have entries : g.val * E.val = E.val * g.val ↔ g.val 1 0 = 0 ∧ g.val 0 0 = g.val 1 1 := by
        rw [hE]
        constructor
        · intro h
          have h00 := congrFun (congrFun h 0) 0
          have h01 := congrFun (congrFun h 0) 1
          simp [transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.single_apply] at h00 h01
          exact ⟨h00, by linear_combination h01⟩
        · rintro ⟨h1, h2⟩
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.single_apply, h1, h2, add_comm]
      change g * E = E * g ↔ _
      rw [comm, entries]
      refine ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, fun h0 => ?_⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
      have := g.det_ne_zero
      rw [det2 _ h1 h2, h0, zero_pow two_ne_zero] at this
      exact this rfl
    refine ⟨mem, fun _ => ?_⟩
    have ne : ∀ (a : Fˣ) (b : F), (!![a.val, b; 0, a.val]).det ≠ 0 := by
      intro a b
      simp [det_fin_two]
    let f : F × Fˣ → Subgroup.centralizer {E} := fun q =>
      ⟨GeneralLinearGroup.mkOfDetNeZero _ (ne q.2 q.1),
        (mem _).mpr ⟨rfl, rfl, q.2.ne_zero⟩⟩
    have bij : Function.Bijective f := by
      constructor
      · rintro ⟨b, a⟩ ⟨d, c⟩ h
        have h' : !![a.val, b; 0, a.val] = !![c.val, d; 0, c.val] :=
          congrArg (fun g : Subgroup.centralizer {E} => g.1.val) h
        have h1 := congrFun (congrFun h' 0) 0
        have h2 := congrFun (congrFun h' 0) 1
        simp at h1 h2
        exact Prod.ext h2 (Units.ext h1)
      · rintro ⟨g, hg⟩
        obtain ⟨h1, h2, h3⟩ := (mem g).mp hg
        refine ⟨(g.val 0 1, Units.mk0 _ h3), Subtype.ext (Units.ext ?_)⟩
        change !![g.val 0 0, g.val 0 1; 0, g.val 0 0] = g.val
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h1, ← h2]
    rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, Nat.card_units]
  · intro F _ n hn
    refine ⟨P_single F, aJ_det n hn, C_iff n hn, fun p hp _ => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact C_card_not_div n hn (mt (CharP.cast_eq_zero_iff F p n).mp h)
    · exact C_card_div n hn ((CharP.cast_eq_zero_iff F p n).mpr h)
  · have one : (1 : GL (Fin 3) (ZMod 2)) ∈ C (ZMod 2) 3 := fun w => by
      rw [Units.val_one, Matrix.one_mul, Matrix.mul_one]
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨one, fun g hg => ?_⟩
    obtain ⟨a, b, ha, hb, h⟩ := (C_iff 3 (by norm_num) g).mp hg
    have key : ∀ a b : ZMod 2, a ≠ 0 → a + 3 * b ≠ 0 → a = 1 ∧ b = 0 := by decide
    obtain ⟨rfl, rfl⟩ := key a b ha (by simpa using hb)
    apply Units.ext
    rw [h]
    simp [aJ]
  · rw [C_card_div 3 (by norm_num) (ZMod.natCast_self 3)]
    simp

/-! ### Exercise 07: commuting with the diagonal matrices -/

theorem comm_diagonal {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (d : Fin n → F) (h : A * diagonal d = diagonal d * A) (i j : Fin n) (e : d i ≠ d j) :
    A i j = 0 := by
  have := congrFun (congrFun h i) j
  rw [mul_diagonal, diagonal_mul] at this
  have z : A i j * (d j - d i) = 0 := by linear_combination this
  rcases mul_eq_zero.mp z with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h).symm e

theorem diag_of_comm {F : Type*} [Field F] {n : ℕ} (t : F) (t0 : t ≠ 0) (t1 : t ≠ 1)
    (A : Matrix (Fin n) (Fin n) F)
    (h : ∀ d : Fin n → F, (∀ i, d i ≠ 0) → A * diagonal d = diagonal d * A)
    (i j : Fin n) (ij : i ≠ j) : A i j = 0 := by
  refine comm_diagonal A (Function.update 1 i t) (h _ fun k => ?_) i j ?_
  · rcases eq_or_ne k i with rfl | ne
    · rwa [Function.update_self]
    · rw [Function.update_of_ne ne]
      exact one_ne_zero
  · rwa [Function.update_self, Function.update_of_ne ij.symm]

theorem not_scalar_of_entry {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (i j : Fin n) (ij : i ≠ j) (h : A i j ≠ 0) : ¬ ∃ a : F, A = a • 1 := by
  rintro ⟨a, rfl⟩
  simp [ij] at h

theorem P_det_ne (F : Type*) [Field F] {n : ℕ} (w : Equiv.Perm (Fin n)) : (P F w).det ≠ 0 := by
  have : P F w * P F w⁻¹ = 1 := by
    ext i j
    rw [mul_P]
    simp [P, Matrix.one_apply]
  intro h
  have := congrArg det this
  rw [det_mul, h, zero_mul, det_one] at this
  exact zero_ne_one this

/-- x.grp.linear.centres-and-projective-groups.07.solution -/
theorem sol07 (n : ℕ) (hn : 2 ≤ n) :
    (∀ (F : Type*) [Field F], ∃ g : GL (Fin n) F,
      (∀ d : Fin n → F, (∀ i, d i ≠ 0) → g.val * diagonal d = diagonal d * g.val) ∧
      ¬ ∃ a : F, g.val = a • 1) ∧
    (∃ g : GL (Fin n) (ZMod 2),
      (∀ d : Fin n → ZMod 2, (∀ i, d i ≠ 0) → g.val * diagonal d = diagonal d * g.val) ∧
      g.val * P (ZMod 2) (finRotate n) = P (ZMod 2) (finRotate n) * g.val ∧
      ¬ ∃ a : ZMod 2, g.val = a • 1) ∧
    (∀ (F : Type*) [Field F], (∃ t : F, t ≠ 0 ∧ t ≠ 1) → ∀ A : Matrix (Fin n) (Fin n) F,
      (∀ d : Fin n → F, (∀ i, d i ≠ 0) → A * diagonal d = diagonal d * A) →
      A * P F (finRotate n) = P F (finRotate n) * A → ∃ a : F, A = a • 1) := by
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  have zo : z ≠ o := by simp [z, o, Fin.ext_iff]
  have two : ∀ d : Fin n → ZMod 2, (∀ i, d i ≠ 0) → diagonal d = 1 := by
    intro d hd
    have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    rw [show d = fun _ => 1 from funext fun i => key _ (hd i)]
    exact diagonal_one
  have rot : ∀ (j : Fin n) (h : j.val + 1 < n), finRotate n j = ⟨j.val + 1, h⟩ := by
    intro j h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact finRotate_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro F _
    by_cases h : ∃ t : F, t ≠ 0 ∧ t ≠ 1
    · obtain ⟨t, t0, t1⟩ := h
      let e : Fin n → F := Function.update 1 z t
      have ne : (diagonal e).det ≠ 0 := by
        rw [det_diagonal, Finset.prod_ne_zero_iff]
        intro i _
        rcases eq_or_ne i z with rfl | h
        · simpa [e] using t0
        · simp [e, h]
      refine ⟨GeneralLinearGroup.mkOfDetNeZero _ ne, fun d _ => ?_, ?_⟩
      · change diagonal e * diagonal d = diagonal d * diagonal e
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
        simp_rw [mul_comm]
      · rintro ⟨a, ha⟩
        have ha' : diagonal e = a • 1 := ha
        have h1 := congrFun (congrFun ha' z) z
        have h2 := congrFun (congrFun ha' o) o
        simp [e, zo.symm] at h1 h2
        exact t1 (h1.trans h2.symm)
    · have two' : ∀ x : F, x ≠ 0 → x = 1 := fun x x0 => by
        by_contra x1
        exact h ⟨x, x0, x1⟩
      have ne : (transvection z o (1 : F)).det ≠ 0 := by
        rw [det_transvection_of_ne _ _ zo]
        exact one_ne_zero
      refine ⟨GeneralLinearGroup.mkOfDetNeZero _ ne, fun d hd => ?_, ?_⟩
      · rw [show d = fun _ => 1 from funext fun i => two' _ (hd i), diagonal_one,
          Matrix.mul_one, Matrix.one_mul]
      · exact not_scalar_of_entry _ z o zo (by
          change transvection z o (1 : F) z o ≠ 0
          simp [transvection, zo])
  · refine ⟨GeneralLinearGroup.mkOfDetNeZero _ (P_det_ne (ZMod 2) (finRotate n)),
      fun d hd => ?_, rfl, ?_⟩
    · rw [two d hd, Matrix.mul_one, Matrix.one_mul]
    · refine not_scalar_of_entry _ o z zo.symm ?_
      have e : finRotate n z = o := rot z (by simp [z]; omega)
      change (if o = finRotate n z then (1 : ZMod 2) else 0) ≠ 0
      rw [if_pos e.symm]
      exact one_ne_zero
  · rintro F _ ⟨t, t0, t1⟩ A hd hc
    have diag := diag_of_comm t t0 t1 A hd
    have step : ∀ j, A (finRotate n j) (finRotate n j) = A j j := by
      intro j
      rw [← mul_P F (finRotate n) A, hc, P_mul]
    have all : ∀ k (h : k < n), A ⟨k, h⟩ ⟨k, h⟩ = A z z := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro h
        have := step ⟨k, by omega⟩
        rw [rot ⟨k, by omega⟩ h] at this
        exact this.trans (ih _)
    refine ⟨A z z, ?_⟩
    ext i j
    by_cases ij : i = j
    · subst ij
      simp [all i.val i.isLt]
    · simp [ij, diag i j ij]

/-! ### Exercise 08: `PGL_2(F) / π(SL_2(F))` -/

open Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Det in
/-- x.grp.linear.centres-and-projective-groups.08.solution -/
theorem sol08 :
    (img ℝ 2).Normal ∧ Nat.card (PGL ℝ 2 ⧸ img ℝ 2) = 2 ∧
    Nat.card (PGL ℂ 2 ⧸ img ℂ 2) = 1 ∧
    (Infinite (PGL ℚ 2 ⧸ img ℚ 2) ∧ (∀ x : PGL ℚ 2 ⧸ img ℚ 2, x ≠ 1 → orderOf x = 2) ∧
      ∃ f : Nat.Primes → GL (Fin 2) ℚ, (∀ p, (f p).val = diagonal ![(p.1 : ℚ), 1]) ∧
        Function.Injective fun p => (QuotientGroup.mk (piG ℚ 2 (f p)) : PGL ℚ 2 ⧸ img ℚ 2)) ∧
    (∀ (F : Type*) [Field F] [Finite F],
      (Odd (Nat.card F) → Nat.card (PGL F 2 ⧸ img F 2) = 2) ∧
      (Even (Nat.card F) → Nat.card (PGL F 2 ⧸ img F 2) = 1)) := by
  have sq : ∀ (F : Type) [Field F] (a : Fˣ),
      (QuotientGroup.mk a : Fˣ ⧸ nth F 2) = 1 ↔ ∃ c : Fˣ, c ^ 2 = a := by
    intro F _ a
    rw [QuotientGroup.eq_one_iff]
    rfl
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_congr (quotientIso ℝ 2 (by norm_num)).toEquiv, Nat.card_eq_two_iff]
    refine ⟨1, QuotientGroup.mk (-1 : ℝˣ), ?_, ?_⟩
    · intro h
      obtain ⟨c, hc⟩ := (sq ℝ _).mp h.symm
      have : (c.val) ^ 2 = -1 := by
        have := congrArg Units.val hc
        simpa using this
      nlinarith [sq_nonneg c.val]
    · refine Set.eq_univ_of_forall fun x => ?_
      refine QuotientGroup.induction_on x fun a => ?_
      rcases lt_or_gt_of_ne a.ne_zero with h | h
      · right
        rw [Set.mem_singleton_iff, QuotientGroup.eq]
        have : 0 ≤ -a.val := by linarith
        have s : Real.sqrt (-a.val) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        have e : (QuotientGroup.mk (-a) : ℝˣ ⧸ nth ℝ 2) = 1 := by
          refine (sq ℝ _).mpr ⟨Units.mk0 _ s, Units.ext ?_⟩
          simp [Real.sq_sqrt this]
        have := (QuotientGroup.eq_one_iff _).mp e
        have := (nth ℝ 2).inv_mem this
        convert this using 1
        ext
        simp
      · left
        have s : Real.sqrt a.val ≠ 0 := (Real.sqrt_pos.mpr h).ne'
        refine (sq ℝ _).mpr ⟨Units.mk0 _ s, Units.ext ?_⟩
        simp [Real.sq_sqrt h.le]
  · rw [Nat.card_congr (quotientIso ℂ 2 (by norm_num)).toEquiv, Nat.card_eq_one_iff_unique]
    have all : ∀ x : ℂˣ ⧸ nth ℂ 2, x = 1 := by
      intro x
      refine QuotientGroup.induction_on x fun a => (sq ℂ _).mpr ?_
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq a.val (n := 2) (by norm_num)
      have c0 : c ≠ 0 := by
        rintro rfl
        rw [zero_pow two_ne_zero] at hc
        exact a.ne_zero hc.symm
      exact ⟨Units.mk0 c c0, Units.ext (by simpa using hc)⟩
    exact ⟨⟨fun x y => (all x).trans (all y).symm⟩, ⟨1⟩⟩
  · have ne : ∀ p : Nat.Primes, (p.1 : ℚ) ≠ 0 := fun p => by exact_mod_cast p.2.ne_zero
    have dne : ∀ p : Nat.Primes, (diagonal ![(p.1 : ℚ), 1]).det ≠ 0 := fun p => by
      simp [det_diagonal, Fin.prod_univ_two, p.2.ne_zero]
    let f : Nat.Primes → GL (Fin 2) ℚ := fun p => GeneralLinearGroup.mkOfDetNeZero _ (dne p)
    have inj : Function.Injective fun p =>
        (QuotientGroup.mk (piG ℚ 2 (f p)) : PGL ℚ 2 ⧸ img ℚ 2) := by
      intro p q h
      have h' := QuotientGroup.eq.mp h
      rw [← delta_kernel, MonoidHom.mem_ker, map_mul, map_inv, delta_pi, delta_pi,
        ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at h'
      obtain ⟨c, hc⟩ := (sq ℚ _).mp h'
      have det : ∀ r, (GeneralLinearGroup.det (f r)).val = (r.1 : ℚ) := by
        intro r
        change (diagonal ![(r.1 : ℚ), 1]).det = _
        simp [det_diagonal, Fin.prod_univ_two]
      have e : (p.1 : ℚ) * c.val ^ 2 = q.1 := by
        have := congrArg Units.val hc
        rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val, det, det] at this
        rw [this, mul_inv_cancel_left₀ (ne p)]
      by_contra pq
      have pq' : p.1 ≠ q.1 := fun h => pq (Subtype.ext h)
      have : Fact p.1.Prime := ⟨p.2⟩
      have v := congrArg (padicValRat p.1) e
      rw [padicValRat.mul (ne p) (pow_ne_zero _ c.ne_zero), padicValRat.pow,
        padicValRat.self p.2.one_lt, padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd (fun h =>
          pq' ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp h))] at v
      omega
    have : Infinite Nat.Primes := Nat.infinite_setOf_prime.to_subtype
    refine ⟨Infinite.of_injective _ inj, fun x hx => ?_, f, fun _ => rfl, inj⟩
    refine orderOf_eq_prime ?_ hx
    apply (quotientIso ℚ 2 (by norm_num)).injective
    rw [map_pow, map_one]
    refine QuotientGroup.induction_on (quotientIso ℚ 2 (by norm_num) x) fun a => ?_
    rw [← QuotientGroup.mk_pow]
    exact (sq ℚ _).mpr ⟨a, rfl⟩
  · intro F _ _
    have card : Nat.card (PGL F 2 ⧸ img F 2) = Nat.gcd 2 (Nat.card F - 1) := by
      rw [← Subgroup.index_eq_card, finiteIndex F 2 (by norm_num)]
    have pos : 0 < Nat.card F := Nat.card_pos
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [card]
      exact Nat.gcd_eq_left (by obtain ⟨k, hk⟩ := h; omega)
    · rw [card]
      refine Nat.coprime_two_left.mpr ?_
      obtain ⟨k, hk⟩ := h
      exact ⟨k - 1, by omega⟩

/-! ### Exercise 09: hyperplanes -/

/-- x.grp.linear.centres-and-projective-groups.09.solution -/
theorem sol09 (F : Type*) [Field F] (n : ℕ) (g : GL (Fin n) F) :
    ((∀ H : Submodule F (Fin n → F), finrank F H = n - 1 → H.map g.val.mulVecLin = H) →
      ∃ a : F, g.val = a • 1) ∧
    (∀ a : F, a ≠ 0 → g.val = a • 1 →
      ∀ W : Submodule F (Fin n → F), W.map g.val.mulVecLin = W) := by
  refine ⟨fun h => ?_, fun a a0 ha W => ?_⟩
  swap
  · have act : ∀ v, g.val.mulVecLin v = a • v := fun v => by
      rw [mulVecLin_apply, ha, smul_mulVec, one_mulVec]
    apply le_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      rw [act]
      exact W.smul_mem a hw
    · intro w hw
      exact ⟨a⁻¹ • w, W.smul_mem _ hw, by rw [act, smul_inv_smul₀ a0]⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Matrix.ext fun i => i.elim0⟩
  have line : ∀ v ≠ (0 : Fin n → F), ∃ c : F, g.val.mulVecLin v = c • v := by
    intro v _
    have mem : g.val.mulVecLin v ∈ F ∙ v := by
      by_contra out
      obtain ⟨f, fne, fz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem out inferInstance
      have fv : f v = 0 := by
        have : f v ∈ (F ∙ v).map f :=
          Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self v)
        rwa [fz, Submodule.mem_bot] at this
      have f0 : f ≠ 0 := by
        rintro rfl
        exact fne rfl
      have rank : finrank F (LinearMap.ker f) = n - 1 := by
        have := Module.Dual.finrank_ker_add_one_of_ne_zero f0
        rw [finrank_fin_fun] at this
        omega
      have : g.val.mulVecLin v ∈ (LinearMap.ker f).map g.val.mulVecLin :=
        Submodule.mem_map_of_mem (LinearMap.mem_ker.mpr fv)
      rw [h _ rank] at this
      exact fne (LinearMap.mem_ker.mp this)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp mem
    exact ⟨c, hc.symm⟩
  obtain ⟨a, ha⟩ := LinesFixed.scalar_of_lines hn g.val.mulVecLin line
  refine ⟨a, Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
  change g.val *ᵥ v = (a • 1 : Matrix (Fin n) (Fin n) F) *ᵥ v
  rw [smul_mulVec, one_mulVec]
  exact ha v

/-! ### Exercise 10: centres of the triangular groups -/

/-- The group of invertible upper triangular matrices. -/
def B (F : Type*) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) where
  carrier := {g | g.val.BlockTriangular id}
  one_mem' := blockTriangular_one
  mul_mem' := fun a b => BlockTriangular.mul a b
  inv_mem' := by
    intro g hg
    have : Invertible g.val := g.invertible
    change (g⁻¹).val.BlockTriangular id
    rw [coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hg

theorem central_scalar {F : Type*} [Field F] (t : F) (t0 : t ≠ 0) (t1 : t ≠ 1) (n : ℕ)
    (hn : 2 ≤ n) (z : B F n) (hz : z ∈ Subgroup.center (B F n)) : ∃ a : F, z.1.val = a • 1 := by
  rw [Subgroup.mem_center_iff] at hz
  have comm : ∀ (M : Matrix (Fin n) (Fin n) F) (hM : M.det ≠ 0), M.BlockTriangular id →
      z.1.val * M = M * z.1.val := by
    intro M hM tri
    have := hz ⟨GeneralLinearGroup.mkOfDetNeZero M hM, tri⟩
    exact (congrArg (fun g : B F n => g.1.val) this).symm
  have diag := diag_of_comm t t0 t1 z.1.val (fun d hd => comm _
    (by rw [det_diagonal, Finset.prod_ne_zero_iff]; exact fun i _ => hd i)
    (blockTriangular_diagonal d))
  let o : Fin n := ⟨0, by omega⟩
  have same : ∀ j : Fin n, z.1.val o o = z.1.val j j := by
    intro j
    by_cases e : o = j
    · rw [e]
    have lt : o < j := lt_of_le_of_ne (Nat.zero_le j.val) e
    have := comm (transvection o j 1) (by rw [det_transvection_of_ne _ _ e]; exact one_ne_zero)
      (blockTriangular_transvection lt.le 1)
    simp only [transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      add_right_inj] at this
    simpa using congrFun (congrFun this o) j
  refine ⟨z.1.val o o, ?_⟩
  ext i j
  by_cases ij : i = j
  · subst ij
    simp [← same i]
  · simp [ij, diag i j ij]

theorem F2_diag (n : ℕ) (g : GL (Fin n) (ZMod 2)) (hg : g ∈ B (ZMod 2) n) (i : Fin n) :
    g.val i i = 1 := by
  have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  apply key
  have := g.det_ne_zero
  rw [det_of_isUpperTriangular hg, Finset.prod_ne_zero_iff] at this
  exact this i (Finset.mem_univ i)

theorem F2_two (g : GL (Fin 2) (ZMod 2)) :
    g ∈ B (ZMod 2) 2 ↔ g.val = 1 ∨ g.val = transvection 0 1 1 := by
  constructor
  · intro hg
    have d := F2_diag 2 g hg
    have l : g.val 1 0 = 0 := hg (i := 1) (j := 0) (by decide : (0 : Fin 2) < 1)
    have key : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases key (g.val 0 1) with h | h
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [d, l, h]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [transvection, d, l, h, Matrix.single_apply]
  · rintro (h | h)
    · change g.val.BlockTriangular id
      rw [h]
      exact blockTriangular_one
    · change g.val.BlockTriangular id
      rw [h]
      exact blockTriangular_transvection (by decide) 1

theorem F2_three (z : B (ZMod 2) 3) :
    z ∈ Subgroup.center (B (ZMod 2) 3) ↔ z.1.val = 1 ∨ z.1.val = transvection 0 2 1 := by
  have key : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have shape : ∀ g : B (ZMod 2) 3,
      g.1.val = !![1, g.1.val 0 1, g.1.val 0 2; 0, 1, g.1.val 1 2; 0, 0, 1] := by
    intro g
    have d := F2_diag 3 g.1 g.2
    have l1 : g.1.val 1 0 = 0 := g.2 (i := 1) (j := 0) (by decide : (0 : Fin 3) < 1)
    have l2 : g.1.val 2 0 = 0 := g.2 (i := 2) (j := 0) (by decide : (0 : Fin 3) < 2)
    have l3 : g.1.val 2 1 = 0 := g.2 (i := 2) (j := 1) (by decide : (1 : Fin 3) < 2)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d, l1, l2, l3]
  have mul : ∀ a b c a' b' c' : ZMod 2,
      !![1, a, c; 0, 1, b; 0, 0, 1] * !![1, a', c'; 0, 1, b'; 0, 0, 1] =
        !![1, a + a', c + c' + a * b'; 0, 1, b + b'; 0, 0, (1 : ZMod 2)] := by decide
  have corner : transvection (0 : Fin 3) 2 (1 : ZMod 2) = !![1, 0, 1; 0, 1, 0; 0, 0, 1] := by
    decide
  have id3 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) = !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by decide
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have test : ∀ (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hM : M.det ≠ 0), M.BlockTriangular id →
        M * z.1.val = z.1.val * M := by
      intro M hM tri
      exact congrArg (fun g : B (ZMod 2) 3 => g.1.val)
        (h ⟨GeneralLinearGroup.mkOfDetNeZero M hM, tri⟩)
    have t : ∀ i j : Fin 3, i < j →
        transvection i j (1 : ZMod 2) * z.1.val = z.1.val * transvection i j 1 := by
      intro i j ij
      exact test _ (by rw [det_transvection_of_ne _ _ ij.ne]; exact one_ne_zero)
        (blockTriangular_transvection ij.le 1)
    have e1 : transvection (0 : Fin 3) 1 (1 : ZMod 2) = !![1, 1, 0; 0, 1, 0; 0, 0, 1] := by decide
    have e2 : transvection (1 : Fin 3) 2 (1 : ZMod 2) = !![1, 0, 0; 0, 1, 1; 0, 0, 1] := by decide
    have h1 := t 0 1 (by decide)
    have h2 := t 1 2 (by decide)
    rw [shape z, e1, mul, mul] at h1
    rw [shape z, e2, mul, mul] at h2
    have b0 := congrFun (congrFun h1 0) 2
    have a0 := congrFun (congrFun h2 0) 2
    simp at a0 b0
    rw [shape z, b0, a0, id3, corner]
    rcases key (z.1.val 0 2) with c | c
    · left; rw [c]
    · right; rw [c]
  · intro h g
    apply Subtype.ext
    apply Units.ext
    change g.1.val * z.1.val = z.1.val * g.1.val
    rcases h with h | h
    · rw [h, Matrix.mul_one, Matrix.one_mul]
    · rw [h, corner, shape g, mul, mul]
      congr 1
      simp [add_comm]

/-- x.grp.linear.centres-and-projective-groups.10.solution -/
theorem sol10 :
    (∀ (F : Type*) [Field F], (∃ t : F, t ≠ 0 ∧ t ≠ 1) → ∀ (n : ℕ), 2 ≤ n → ∀ z : B F n,
      z ∈ Subgroup.center (B F n) ↔ ∃ a : F, z.1.val = a • 1) ∧
    (∀ g : GL (Fin 2) (ZMod 2),
      g ∈ B (ZMod 2) 2 ↔ g.val = 1 ∨ g.val = transvection 0 1 1) ∧
    Subgroup.center (B (ZMod 2) 2) = ⊤ ∧
    (∀ z : B (ZMod 2) 3,
      z ∈ Subgroup.center (B (ZMod 2) 3) ↔ z.1.val = 1 ∨ z.1.val = transvection 0 2 1) ∧
    (∀ (n : ℕ), ∀ g ∈ B (ZMod 2) n, ∀ i, g.val i i = 1) ∧
    (∀ (n : ℕ) (d : Fin n → ZMod 2), (∀ i, d i ≠ 0) → diagonal d = 1) := by
  refine ⟨?_, F2_two, ?_, F2_three, F2_diag, fun n d hd => ?_⟩
  rotate_left 2
  · have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    rw [show d = fun _ => 1 from funext fun i => key _ (hd i)]
    exact diagonal_one
  · rintro F _ ⟨t, t0, t1⟩ n hn z
    refine ⟨central_scalar t t0 t1 n hn z, fun ⟨a, ha⟩ => ?_⟩
    rw [Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext
    apply Units.ext
    change g.1.val * z.1.val = z.1.val * g.1.val
    rw [ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  · refine eq_top_iff.mpr fun x _ => ?_
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    apply Units.ext
    change y.1.val * x.1.val = x.1.val * y.1.val
    rcases (F2_two _).mp x.2 with h | h <;> rcases (F2_two _).mp y.2 with k | k <;>
      rw [h, k] <;> simp

/-! ### Exercise 11: the flawed step -/

/-- x.grp.linear.centres-and-projective-groups.11.solution -/
theorem sol11 :
    (∀ (F : Type*) [Field F] (n : ℕ) (z : SpecialLinearGroup (Fin n) F),
      SpecialLinearGroup.toGL z ∈ Subgroup.center (GL (Fin n) F) →
        z ∈ Subgroup.center (SpecialLinearGroup (Fin n) F)) ∧
    (∃ H : Subgroup (Equiv.Perm (Fin 3)), H = Subgroup.zpowers (Equiv.swap 0 1) ∧
      Subgroup.center H = ⊤ ∧ Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ ∧
      ¬ (Subgroup.center H).map H.subtype ≤ Subgroup.center (Equiv.Perm (Fin 3))) ∧
    (∀ (F : Type*) [Field F] (n : ℕ), 1 ≤ n → ∀ z : SpecialLinearGroup (Fin n) F,
      z ∈ Subgroup.center (SpecialLinearGroup (Fin n) F) ↔
        SpecialLinearGroup.toGL z ∈ Subgroup.center (GL (Fin n) F)) := by
  refine ⟨?_, ?_, fun F _ n hn => (Centre.byTransvections F n hn).2.1.2⟩
  · intro F _ n z h
    rw [Subgroup.mem_center_iff] at h ⊢
    intro g
    have := h (SpecialLinearGroup.toGL g)
    rw [← map_mul, ← map_mul] at this
    exact SpecialLinearGroup.toGL_injective this
  · have comm : Subgroup.center (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = ⊤ := by
      refine eq_top_iff.mpr fun x _ => ?_
      rw [Subgroup.mem_center_iff]
      intro y
      exact mul_comm' y x
    have triv : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
      have key : ∀ g : Equiv.Perm (Fin 3), (∀ h, h * g = g * h) → g = 1 := by decide
      exact eq_bot_iff.mpr fun g hg => key g (Subgroup.mem_center_iff.mp hg)
    refine ⟨_, rfl, comm, triv, fun le => ?_⟩
    have mem : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.center (Equiv.Perm (Fin 3)) := by
      apply le
      exact ⟨⟨_, Subgroup.mem_zpowers _⟩, by rw [comm]; trivial, rfl⟩
    rw [triv, Subgroup.mem_bot] at mem
    exact absurd mem (by decide)

/-! ### Exercise 12: the lines of the proof -/

/-- The set of the `E_ij(1)` in `GL_n(F)`. -/
def E (F : Type*) [Field F] (n : ℕ) : Set (GL (Fin n) F) :=
  {g | ∃ i j : Fin n, i ≠ j ∧ g.val = transvection i j 1}

theorem F2_generate (n : ℕ) : Subgroup.closure (E (ZMod 2) n) = ⊤ := by
  have key : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have main : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2), M.det ≠ 0 →
      ∃ g ∈ Subgroup.closure (E (ZMod 2) n), g.val = M := by
    intro M hM
    refine diagonal_transvection_induction_of_det_ne_zero
      (fun M => ∃ g ∈ Subgroup.closure (E (ZMod 2) n), g.val = M) M hM ?_ ?_ ?_
    · intro d hd
      refine ⟨1, one_mem _, ?_⟩
      rw [det_diagonal, Finset.prod_ne_zero_iff] at hd
      have one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      rw [show d = fun _ => 1 from funext fun i => one _ (hd i (Finset.mem_univ i)),
        diagonal_one, Units.val_one]
    · intro t
      rcases key t.c with h | h
      · exact ⟨1, one_mem _, by simp [TransvectionStruct.toMatrix, h]⟩
      · refine ⟨GeneralLinearGroup.mkOfDetNeZero t.toMatrix (by rw [t.det]; exact one_ne_zero),
          Subgroup.subset_closure ⟨t.i, t.j, t.hij, ?_⟩, rfl⟩
        change transvection t.i t.j t.c = _
        rw [h]
    · rintro A C _ _ ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩
      exact ⟨a * c, mul_mem ha hc, rfl⟩
  refine eq_top_iff.mpr fun g _ => ?_
  obtain ⟨h, mem, e⟩ := main g.val g.det_ne_zero
  rwa [show g = h from Units.ext e.symm]

/-- x.grp.linear.centres-and-projective-groups.12.solution -/
theorem sol12 (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) F)
    (hA : ∀ i j : Fin n, i ≠ j → A * transvection i j 1 = transvection i j 1 * A) :
    (∀ i j : Fin n, i ≠ j →
      transvection i j (1 : F) = 1 + single i j 1 ∧
      A * single i j 1 = single i j 1 * A ∧
      (∀ k, (A * single i j (1 : F)) k j = A k i) ∧
      (∀ k l, l ≠ j → (A * single i j (1 : F)) k l = 0) ∧
      (∀ l, (single i j (1 : F) * A) i l = A j l) ∧
      (∀ k l, k ≠ i → (single i j (1 : F) * A) k l = 0) ∧
      (∀ k, k ≠ i → A k i = 0) ∧ (∀ l, l ≠ j → A j l = 0) ∧
      A i i = A j j) ∧
    (∀ k l : Fin n, k ≠ l → A k l = 0) ∧ (∀ k l : Fin n, A k k = A l l) ∧
    A = A ⟨0, by omega⟩ ⟨0, by omega⟩ • 1 ∧
    (∀ g ∈ Subgroup.closure (E F n), g.val.det = 1) ∧
    ((∃ t : F, t ≠ 0 ∧ t ≠ 1) → Subgroup.closure (E F n) ≠ ⊤) ∧
    Subgroup.closure (E (ZMod 2) n) = ⊤ ∧
    (∀ g : GL (Fin n) F, A * g.val = g.val * A) ∧
    (∀ (M : Matrix (Fin n) (Fin n) F) (i j : Fin n),
      M * transvection i j 1 = transvection i j 1 * M ↔ M * single i j 1 = single i j 1 * M) := by
  have move : ∀ i j : Fin n, i ≠ j → A * single i j 1 = single i j 1 * A := by
    intro i j ne
    simpa only [transvection, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
      add_right_inj] using hA i j ne
  have D : ∀ i j : Fin n, i ≠ j → (∀ k, k ≠ i → A k i = 0) ∧ (∀ l, l ≠ j → A j l = 0) := by
    intro i j ne
    constructor
    · intro k hk
      have := congrFun (congrFun (move i j ne) k) j
      rwa [mul_single_apply_same, mul_one, single_mul_apply_of_ne _ _ _ _ _ hk] at this
    · intro l hl
      have := congrFun (congrFun (move i j ne) i) l
      rw [mul_single_apply_of_ne _ _ _ _ _ hl, single_mul_apply_same, one_mul] at this
      exact this.symm
  have Ee : ∀ i j : Fin n, i ≠ j → A i i = A j j := by
    intro i j ne
    have := congrFun (congrFun (move i j ne) i) j
    rwa [mul_single_apply_same, mul_one, single_mul_apply_same, one_mul] at this
  have off : ∀ k l : Fin n, k ≠ l → A k l = 0 := fun k l kl => (D l k kl.symm).2 l kl.symm
  have same : ∀ k l : Fin n, A k k = A l l := by
    intro k l
    by_cases h : k = l
    · rw [h]
    · exact Ee k l h
  have scalar : A = A ⟨0, by omega⟩ ⟨0, by omega⟩ • 1 := by
    ext i j
    by_cases h : i = j
    · subst h
      simpa using same i _
    · simp [h, off i j h]
  have det : ∀ g ∈ Subgroup.closure (E F n), g.val.det = 1 := by
    intro g hg
    have le : Subgroup.closure (E F n) ≤ (GeneralLinearGroup.det (n := Fin n) (R := F)).ker := by
      rw [Subgroup.closure_le]
      rintro x ⟨i, j, ne, h⟩
      refine MonoidHom.mem_ker.mpr (Units.ext ?_)
      change x.val.det = 1
      rw [h, det_transvection_of_ne _ _ ne]
    exact congrArg Units.val (MonoidHom.mem_ker.mp (le hg))
  refine ⟨fun i j ne => ⟨rfl, move i j ne, ?_, ?_, ?_, ?_, (D i j ne).1, (D i j ne).2,
    Ee i j ne⟩, off, same, scalar, det, ?_, F2_generate n, ?_, fun M i j => by
      simp only [transvection, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
        add_right_inj]⟩
  · intro k
    rw [mul_single_apply_same, mul_one]
  · intro k l hl
    rw [mul_single_apply_of_ne _ _ _ _ _ hl]
  · intro l
    rw [single_mul_apply_same, one_mul]
  · intro k l hk
    rw [single_mul_apply_of_ne _ _ _ _ _ hk]
  · rintro ⟨t, t0, t1⟩ top
    let z : Fin n := ⟨0, by omega⟩
    let d : Fin n → F := Function.update 1 z t
    have dt : (diagonal d).det = t := by
      rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ z)]
      simp
    have := det (GeneralLinearGroup.mkOfDetNeZero (diagonal d) (by rw [dt]; exact t0))
      (by rw [top]; trivial)
    exact t1 (dt.symm.trans this)
  · intro g
    rw [scalar, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end Arche.Lessons.Sol.L4.B18
