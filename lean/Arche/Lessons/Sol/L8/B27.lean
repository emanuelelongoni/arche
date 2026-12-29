import Mathlib
import Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Classification
import Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Torsion

/-!
Certificates for solutions of the zoo exercises on the quaternion group (13, 14) and on
the rationals and Prüfer groups (1 to 6).
-/

namespace Arche.Lessons.Sol.L8.B27

/-! ### A non-abelian group of order 8 with one involution -/

/-- `x.grp.zoo.quaternion-group.13.solution` -/
theorem q8_unique_involution {G : Type*} [Group G] [Finite G] (h8 : Nat.card G = 8)
    (hna : ¬ ∀ x y : G, x * y = y * x) (h1 : ∃! z : G, orderOf z = 2) :
    Nonempty (G ≃* QuaternionGroup 2) := by
  classical
  obtain ⟨z, hz, huniq⟩ := h1
  have hord : ∀ g : G, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 4 := by
    intro g
    have hd : orderOf g ∣ 8 := h8 ▸ orderOf_dvd_natCard g
    have h8' : orderOf g ≠ 8 := by
      intro h
      have : IsCyclic G := isCyclic_of_orderOf_eq_card g (h.trans h8.symm)
      exact hna (fun x y => by
        let := IsCyclic.commGroup (α := G)
        exact mul_comm x y)
    have hle := Nat.le_of_dvd (by norm_num) hd
    generalize orderOf g = n at *
    interval_cases n <;> omega
  obtain ⟨a, ha⟩ : ∃ a : G, orderOf a = 4 := by
    by_contra hc
    apply hna
    have hsq : ∀ g : G, g * g = 1 := by
      intro g
      rcases hord g with h | h | h
      · rw [orderOf_eq_one_iff.1 h, mul_one]
      · rw [← pow_two, ← h]; exact pow_orderOf_eq_one g
      · exact absurd ⟨g, h⟩ hc
    intro x y
    have inv : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_right (hsq g)
    calc x * y = (x * y)⁻¹ := (inv _).symm
      _ = y * x := by rw [mul_inv_rev, inv, inv]
  have sq2 : ∀ g : G, orderOf g = 4 → g ^ 2 = z := by
    intro g hg
    apply huniq
    rw [orderOf_pow' g two_ne_zero, hg]
    decide
  have ha2 := sq2 a ha
  obtain ⟨b, hb⟩ : ∃ b : G, b ∉ Subgroup.zpowers a := by
    by_contra hc
    push Not at hc
    have : Subgroup.zpowers a = ⊤ := (Subgroup.eq_top_iff' _).2 hc
    have h := Nat.card_zpowers a
    rw [this, Subgroup.card_top, h8, ha] at h
    omega
  have hb4 : orderOf b = 4 := by
    rcases hord b with h | h | h
    · exact absurd (orderOf_eq_one_iff.1 h ▸ Subgroup.one_mem _) hb
    · have : b = z := huniq b h
      exact absurd (this ▸ ha2 ▸ Subgroup.npow_mem_zpowers a 2) hb
    · exact h
  have hb2 : b ^ 2 = a ^ 2 := (sq2 b hb4).trans ha2.symm
  have hidx : (Subgroup.zpowers a).index = 2 := by
    have h := (Subgroup.zpowers a).card_mul_index
    rw [Nat.card_zpowers, ha, h8] at h
    omega
  have hnorm := Subgroup.normal_of_index_eq_two hidx
  have hconj : b * a * b⁻¹ = a⁻¹ := by
    have hm : b * a * b⁻¹ ∈ Subgroup.zpowers a := hnorm.conj_mem _ (Subgroup.mem_zpowers a) b
    have ho : orderOf (b * a * b⁻¹) = 4 := by
      rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, ha]
    have hf : IsOfFinOrder a := isOfFinOrder_of_finite a
    rw [hf.mem_zpowers_iff_mem_range_orderOf, Finset.mem_image, ha] at hm
    obtain ⟨k, hk, hk'⟩ := hm
    rw [Finset.mem_range] at hk
    have h4 : a ^ 4 = 1 := ha ▸ pow_orderOf_eq_one a
    interval_cases k
    · rw [← hk', pow_zero, orderOf_one] at ho; omega
    · exfalso
      rw [pow_one] at hk'
      have hcomm : Commute a b := by
        show a * b = b * a
        calc a * b = b * a * b⁻¹ * b := by rw [← hk']
          _ = b * a := by group
      have htop : Subgroup.closure {a, b} = ⊤ := by
        have hle : Subgroup.zpowers a ≤ Subgroup.closure {a, b} :=
          Subgroup.zpowers_le.2 (Subgroup.subset_closure (by simp))
        have hd4 : 4 ∣ Nat.card (Subgroup.closure ({a, b} : Set G)) := by
          have := Subgroup.card_dvd_of_le hle
          rwa [Nat.card_zpowers, ha] at this
        have hd8 : Nat.card (Subgroup.closure ({a, b} : Set G)) ∣ 8 :=
          h8 ▸ Subgroup.card_subgroup_dvd_card _
        have hne : Nat.card (Subgroup.closure ({a, b} : Set G)) ≠ 4 := by
          intro h
          have : Subgroup.zpowers a = Subgroup.closure {a, b} :=
            Subgroup.eq_of_le_of_card_ge hle (by rw [h, Nat.card_zpowers, ha])
          exact hb (this ▸ Subgroup.subset_closure (by simp))
        apply Subgroup.eq_top_of_card_eq
        have hle8 := Nat.le_of_dvd (by norm_num) hd8
        rw [h8]
        generalize Nat.card (Subgroup.closure ({a, b} : Set G)) = n at *
        interval_cases n <;> omega
      have : IsMulCommutative (Subgroup.closure ({a, b} : Set G)) := by
        apply Subgroup.isMulCommutative_closure
        rintro x (rfl | rfl) y (rfl | rfl)
        · exact fun _ => Commute.refl _
        · exact fun _ => hcomm
        · exact fun _ => hcomm.symm
        · exact fun _ => Commute.refl _
      apply hna
      intro x y
      have hx : x ∈ Subgroup.closure ({a, b} : Set G) := htop ▸ Subgroup.mem_top x
      have hy : y ∈ Subgroup.closure ({a, b} : Set G) := htop ▸ Subgroup.mem_top y
      exact congrArg Subtype.val
        (this.is_comm.comm (⟨x, hx⟩ : Subgroup.closure ({a, b} : Set G)) ⟨y, hy⟩)
    · exfalso
      have : orderOf (a ^ 2) = 2 := by rw [ha2, hz]
      rw [hk', ho] at this
      omega
    · rw [← hk']
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h4)
  have h4 : a ^ 4 = 1 := ha ▸ pow_orderOf_eq_one a
  set p : ZMod 4 → G := fun i => a ^ i.val with hp
  have padd : ∀ i j : ZMod 4, p (i + j) = p i * p j := by
    intro i j
    simp only [hp]
    rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ h4]
  have p0 : p 0 = 1 := by simp [hp]
  have pneg : ∀ i, p (-i) = (p i)⁻¹ := by
    intro i
    apply eq_inv_of_mul_eq_one_left
    rw [← padd, neg_add_cancel, p0]
  have pb : ∀ i, p i * b = b * p (-i) := by
    intro i
    have h : b * (a ^ i.val)⁻¹ * b⁻¹ = a ^ i.val := by
      rw [← inv_pow, ← conj_pow]
      have : b * a⁻¹ * b⁻¹ = a := by
        have := congrArg (·⁻¹) hconj
        simp only [mul_inv_rev, inv_inv] at this
        have h2 : b ^ 2 * a * (b ^ 2)⁻¹ = a := by
          rw [hb2]; group
        calc b * a⁻¹ * b⁻¹ = b * (b * a * b⁻¹) * b⁻¹ := by rw [hconj]
          _ = b ^ 2 * a * (b ^ 2)⁻¹ := by rw [pow_two]; group
          _ = a := h2
      rw [this]
    rw [pneg]
    calc p i * b = b * (a ^ i.val)⁻¹ * b⁻¹ * b := by rw [h]
      _ = b * (p i)⁻¹ := by simp only [hp]; group
  have p2 : p 2 = a ^ 2 := rfl
  let f : QuaternionGroup 2 → G := fun g =>
    match g with
    | .a i => p i
    | .xa i => b * p i
  have fmul : ∀ x y, f (x * y) = f x * f y := by
    rintro (i | i) (j | j)
    · exact padd i j
    · show b * p (j - i) = p i * (b * p j)
      rw [← mul_assoc, pb, mul_assoc, ← padd, neg_add_eq_sub]
    · show b * p (i + j) = b * p i * p j
      rw [padd, mul_assoc]
    · show p (2 + j - i) = b * p i * (b * p j)
      have e : b * p i * (b * p j) = b * b * (p (-i) * p j) := by
        rw [mul_assoc, ← mul_assoc (p i), pb]; group
      have e2 : b * b = p 2 := by rw [← pow_two, hb2, p2]
      rw [e, e2, ← padd, ← padd]
      congr 1
      ring
  let F : QuaternionGroup 2 →* G := MonoidHom.mk' f fmul
  have inj : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    rintro (i | i) h
    · change a ^ i.val = 1 at h
      have hd := orderOf_dvd_of_pow_eq_one h
      rw [ha] at hd
      have hi : i.val < 4 := ZMod.val_lt i
      have : i.val = 0 := Nat.eq_zero_of_dvd_of_lt hd hi
      have : i = 0 := (ZMod.val_eq_zero i).1 this
      subst this
      rfl
    · change b * a ^ i.val = 1 at h
      exact absurd (by
        rw [eq_inv_of_mul_eq_one_left h]
        exact Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers a _)) hb
  have bij : Function.Bijective F := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨inj, ?_⟩
    rw [h8, Nat.card_eq_fintype_card]
    rfl
  exact ⟨(MulEquiv.ofBijective F bij).symm⟩

/-! ### The 24 quaternions -/

open scoped Quaternion

def vec : Fin 24 → ℤ × ℤ × ℤ × ℤ :=
  ![(2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0), (0, 0, 2, 0), (0, 0, -2, 0), (0, 0, 0, 2), (0, 0, 0, -2), (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1), (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1), (-1, 1, 1, 1), (-1, 1, 1, -1), (-1, 1, -1, 1), (-1, 1, -1, -1), (-1, -1, 1, 1), (-1, -1, 1, -1), (-1, -1, -1, 1), (-1, -1, -1, -1)]
def tbl : Fin 24 → Fin 24 → Fin 24 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
    ![1, 0, 3, 2, 5, 4, 7, 6, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8],
    ![2, 3, 1, 0, 6, 7, 5, 4, 18, 16, 19, 17, 10, 8, 11, 9, 22, 20, 23, 21, 14, 12, 15, 13],
    ![3, 2, 0, 1, 7, 6, 4, 5, 13, 15, 12, 14, 21, 23, 20, 22, 9, 11, 8, 10, 17, 19, 16, 18],
    ![4, 5, 7, 6, 1, 0, 2, 3, 17, 21, 9, 13, 16, 20, 8, 12, 19, 23, 11, 15, 18, 22, 10, 14],
    ![5, 4, 6, 7, 0, 1, 3, 2, 14, 10, 22, 18, 15, 11, 23, 19, 12, 8, 20, 16, 13, 9, 21, 17],
    ![6, 7, 4, 5, 3, 2, 1, 0, 20, 12, 16, 8, 22, 14, 18, 10, 21, 13, 17, 9, 23, 15, 19, 11],
    ![7, 6, 5, 4, 2, 3, 0, 1, 11, 19, 15, 23, 9, 17, 13, 21, 10, 18, 14, 22, 8, 16, 12, 20],
    ![8, 23, 17, 14, 20, 11, 18, 13, 16, 4, 2, 9, 6, 12, 10, 0, 1, 21, 19, 7, 22, 3, 5, 15],
    ![9, 22, 19, 12, 16, 15, 10, 21, 2, 17, 11, 7, 8, 4, 0, 13, 18, 1, 5, 23, 6, 20, 14, 3],
    ![10, 21, 16, 15, 12, 19, 22, 9, 6, 8, 18, 2, 14, 0, 5, 11, 20, 4, 1, 17, 3, 13, 23, 7],
    ![11, 20, 18, 13, 8, 23, 14, 17, 10, 2, 5, 19, 0, 9, 15, 7, 6, 16, 22, 1, 12, 4, 3, 21],
    ![12, 19, 9, 22, 21, 10, 16, 15, 4, 13, 8, 0, 20, 3, 6, 14, 17, 7, 2, 11, 1, 23, 18, 5],
    ![13, 18, 11, 20, 17, 14, 8, 23, 9, 7, 0, 15, 4, 21, 12, 3, 2, 19, 10, 5, 16, 1, 6, 22],
    ![14, 17, 8, 23, 13, 18, 20, 11, 12, 0, 6, 10, 3, 15, 22, 5, 4, 9, 16, 2, 21, 7, 1, 19],
    ![15, 16, 10, 21, 9, 22, 12, 19, 0, 11, 14, 5, 13, 7, 3, 23, 8, 2, 6, 18, 4, 17, 20, 1],
    ![16, 15, 21, 10, 22, 9, 19, 12, 1, 20, 17, 4, 18, 6, 2, 8, 23, 3, 7, 13, 5, 14, 11, 0],
    ![17, 14, 23, 8, 18, 13, 11, 20, 19, 1, 7, 21, 2, 16, 9, 4, 5, 22, 15, 3, 10, 6, 0, 12],
    ![18, 13, 20, 11, 14, 17, 23, 8, 22, 6, 1, 16, 5, 10, 19, 2, 3, 12, 21, 4, 15, 0, 7, 9],
    ![19, 12, 22, 9, 10, 21, 15, 16, 5, 18, 23, 1, 11, 2, 7, 17, 14, 6, 3, 20, 0, 8, 13, 4],
    ![20, 11, 13, 18, 23, 8, 17, 14, 21, 3, 4, 12, 1, 22, 16, 6, 7, 15, 9, 0, 19, 5, 2, 10],
    ![21, 10, 15, 16, 19, 12, 9, 22, 7, 23, 13, 3, 17, 1, 4, 20, 11, 5, 0, 14, 2, 18, 8, 6],
    ![22, 9, 12, 19, 15, 16, 21, 10, 3, 14, 20, 6, 23, 5, 1, 18, 13, 0, 4, 8, 7, 11, 17, 2],
    ![23, 8, 14, 17, 11, 20, 13, 18, 15, 5, 3, 22, 7, 19, 21, 1, 0, 10, 12, 6, 9, 2, 4, 16]]
def inv : Fin 24 → Fin 24 := ![0, 1, 3, 2, 5, 4, 7, 6, 15, 14, 13, 12, 11, 10, 9, 8, 23, 22, 21, 20, 19, 18, 17, 16]
def ord : Fin 24 → ℕ := ![1, 2, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3]

def hm (x y : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (x.1 * y.1 - x.2.1 * y.2.1 - x.2.2.1 * y.2.2.1 - x.2.2.2 * y.2.2.2,
   x.1 * y.2.1 + x.2.1 * y.1 + x.2.2.1 * y.2.2.2 - x.2.2.2 * y.2.2.1,
   x.1 * y.2.2.1 - x.2.1 * y.2.2.2 + x.2.2.1 * y.1 + x.2.2.2 * y.2.1,
   x.1 * y.2.2.2 + x.2.1 * y.2.2.1 - x.2.2.1 * y.2.1 + x.2.2.2 * y.1)

lemma tbl_spec : ∀ i j, hm (vec i) (vec j) =
    (2 * (vec (tbl i j)).1, 2 * (vec (tbl i j)).2.1, 2 * (vec (tbl i j)).2.2.1,
      2 * (vec (tbl i j)).2.2.2) := by decide

noncomputable def quat (x : ℤ × ℤ × ℤ × ℤ) : ℍ[ℝ] :=
  ⟨x.1 / 2, x.2.1 / 2, x.2.2.1 / 2, x.2.2.2 / 2⟩

noncomputable def Q (i : Fin 24) : ℍ[ℝ] := quat (vec i)

lemma Q_mul (i j : Fin 24) : Q i * Q j = Q (tbl i j) := by
  have h := tbl_spec i j
  simp only [hm, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have c1 := congrArg (Int.cast : ℤ → ℝ) h1
  have c2 := congrArg (Int.cast : ℤ → ℝ) h2
  have c3 := congrArg (Int.cast : ℤ → ℝ) h3
  have c4 := congrArg (Int.cast : ℤ → ℝ) h4
  push_cast at c1 c2 c3 c4
  ext <;> simp only [Q, quat, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> linarith

lemma Q_zero : Q 0 = 1 := by
  ext <;> simp [Q, quat, vec]

lemma Q_injective : Function.Injective Q := by
  intro i j h
  have v : Function.Injective vec := by unfold Function.Injective; decide
  apply v
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 := congrArg QuaternionAlgebra.imI h
  have h3 := congrArg QuaternionAlgebra.imJ h
  have h4 := congrArg QuaternionAlgebra.imK h
  simp only [Q, quat] at h1 h2 h3 h4
  have k : ∀ a b : ℤ, (a : ℝ) / 2 = b / 2 → a = b := fun a b h => by
    exact_mod_cast (show (a : ℝ) = b by linarith)
  exact Prod.ext (k _ _ h1) (Prod.ext (k _ _ h2) (Prod.ext (k _ _ h3) (k _ _ h4)))

/-- The set `T` of the exercise. -/
def InT (q : ℍ[ℝ]) : Prop :=
  (q = ⟨1, 0, 0, 0⟩ ∨ q = ⟨-1, 0, 0, 0⟩ ∨ q = ⟨0, 1, 0, 0⟩ ∨ q = ⟨0, -1, 0, 0⟩ ∨
    q = ⟨0, 0, 1, 0⟩ ∨ q = ⟨0, 0, -1, 0⟩ ∨ q = ⟨0, 0, 0, 1⟩ ∨ q = ⟨0, 0, 0, -1⟩) ∨
  ∃ s t u v : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ (u = 1 ∨ u = -1) ∧
    (v = 1 ∨ v = -1) ∧ q = ⟨s / 2, t / 2, u / 2, v / 2⟩

lemma InT_iff (q : ℍ[ℝ]) : InT q ↔ ∃ i, q = Q i := by
  have e8 : Q 0 = ⟨1, 0, 0, 0⟩ ∧ Q 1 = ⟨-1, 0, 0, 0⟩ ∧ Q 2 = ⟨0, 1, 0, 0⟩ ∧
      Q 3 = ⟨0, -1, 0, 0⟩ ∧ Q 4 = ⟨0, 0, 1, 0⟩ ∧ Q 5 = ⟨0, 0, -1, 0⟩ ∧
      Q 6 = ⟨0, 0, 0, 1⟩ ∧ Q 7 = ⟨0, 0, 0, -1⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (ext <;> simp [Q, quat, vec] <;> norm_num)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := e8
  constructor
  · rintro ((h | h | h | h | h | h | h | h) | ⟨s, t, u, v, hs, ht, hu, hv, h⟩)
    · exact ⟨0, h.trans a0.symm⟩
    · exact ⟨1, h.trans a1.symm⟩
    · exact ⟨2, h.trans a2.symm⟩
    · exact ⟨3, h.trans a3.symm⟩
    · exact ⟨4, h.trans a4.symm⟩
    · exact ⟨5, h.trans a5.symm⟩
    · exact ⟨6, h.trans a6.symm⟩
    · exact ⟨7, h.trans a7.symm⟩
    have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ s = n := by
      rintro s (rfl | rfl)
      · exact ⟨1, Or.inl rfl, by simp⟩
      · exact ⟨-1, Or.inr rfl, by simp⟩
    obtain ⟨a, ha, rfl⟩ := key s hs
    obtain ⟨b, hb, rfl⟩ := key t ht
    obtain ⟨c, hc, rfl⟩ := key u hu
    obtain ⟨d, hd, rfl⟩ := key v hv
    have all : ∀ a ∈ ({1, -1} : Finset ℤ), ∀ b ∈ ({1, -1} : Finset ℤ),
        ∀ c ∈ ({1, -1} : Finset ℤ), ∀ d ∈ ({1, -1} : Finset ℤ),
        ∃ i, vec i = (a, b, c, d) := by decide
    obtain ⟨i, hi⟩ := all a (by simpa using ha) b (by simpa using hb) c (by simpa using hc)
      d (by simpa using hd)
    exact ⟨i, by rw [h, Q, hi]; rfl⟩
  · rintro ⟨i, rfl⟩
    have split : ∀ i : Fin 24, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ (((vec i).1 = 1 ∨ (vec i).1 = -1) ∧ ((vec i).2.1 = 1 ∨ (vec i).2.1 = -1) ∧
          ((vec i).2.2.1 = 1 ∨ (vec i).2.2.1 = -1) ∧
          ((vec i).2.2.2 = 1 ∨ (vec i).2.2.2 = -1)) := by decide
    rcases split i with h | h | h | h | h | h | h | h | ⟨h1, h2, h3, h4⟩
    · exact Or.inl (Or.inl (h ▸ a0))
    · exact Or.inl (Or.inr (Or.inl (h ▸ a1)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl (h ▸ a2))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (h ▸ a3)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h ▸ a4))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h ▸ a5)))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h ▸ a6))))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h ▸ a7))))))))
    have key : ∀ n : ℤ, (n = 1 ∨ n = -1) → ((n : ℝ) = 1 ∨ (n : ℝ) = -1) := by
      rintro n (rfl | rfl) <;> simp
    exact Or.inr ⟨_, _, _, _, key _ h1, key _ h2, key _ h3, key _ h4, rfl⟩

noncomputable def U (i : Fin 24) : (ℍ[ℝ])ˣ where
  val := Q i
  inv := Q (inv i)
  val_inv := by
    rw [Q_mul, show tbl i (inv i) = 0 by revert i; decide, Q_zero]
  inv_val := by
    rw [Q_mul, show tbl (inv i) i = 0 by revert i; decide, Q_zero]

lemma U_mul (i j) : U i * U j = U (tbl i j) := Units.ext (Q_mul i j)
lemma U_one : U 0 = 1 := Units.ext Q_zero
lemma U_injective : Function.Injective U := fun _ _ h => Q_injective (congrArg Units.val h)

noncomputable def T : Subgroup (ℍ[ℝ])ˣ where
  carrier := Set.range U
  one_mem' := ⟨0, U_one⟩
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨_, (U_mul i j).symm⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨inv i, Units.ext rfl⟩

noncomputable def eT : Fin 24 ≃ T :=
  Equiv.ofBijective (fun i => ⟨U i, i, rfl⟩)
    ⟨fun _ _ h => U_injective (congrArg Subtype.val h),
     fun ⟨_, i, h⟩ => ⟨i, Subtype.ext h⟩⟩

lemma eT_val (i) : (eT i : (ℍ[ℝ])ˣ) = U i := rfl

lemma eT_mul (i j) : eT i * eT j = eT (tbl i j) := Subtype.ext (U_mul i j)

def npw (i : Fin 24) : ℕ → Fin 24
  | 0 => 0
  | n + 1 => tbl (npw i n) i

lemma U_pow (i : Fin 24) (n : ℕ) : U i ^ n = U (npw i n) := by
  induction n with
  | zero => rw [pow_zero, npw, U_one]
  | succ n ih => rw [pow_succ, ih, U_mul, npw]

lemma ord_spec : ∀ i, 0 < ord i ∧ npw i (ord i) = 0 ∧
    ∀ m < ord i, 0 < m → npw i m ≠ 0 := by decide

lemma orderOf_U (i) : orderOf (U i) = ord i := by
  obtain ⟨h0, h1, h2⟩ := ord_spec i
  rw [orderOf_eq_iff h0]
  refine ⟨by rw [U_pow, h1, U_one], fun m hm hm0 h => h2 m hm hm0 (U_injective ?_)⟩
  rw [← U_pow, h, U_one]

lemma orderOf_eT (i) : orderOf (eT i) = ord i := by
  rw [← Subgroup.orderOf_coe, eT_val, orderOf_U]

lemma count_eT (P : T → Prop) (P' : Fin 24 → Prop) [DecidablePred P']
    (h : ∀ i, P' i ↔ P (eT i)) :
    Nat.card {x : T // P x} = (Finset.univ.filter P').card := by
  rw [← Nat.card_congr (eT.subtypeEquiv h), Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `Q₈` inside `T`: the first eight elements of the list. -/
noncomputable def Q8 : Subgroup T where
  carrier := {x | (eT.symm x).val < 8}
  one_mem' := by
    have : eT.symm (1 : T) = 0 := by
      rw [Equiv.symm_apply_eq]; exact Subtype.ext U_one.symm
    simp [this]
  mul_mem' := by
    intro x y hx hy
    obtain ⟨i, rfl⟩ := eT.surjective x
    obtain ⟨j, rfl⟩ := eT.surjective y
    simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply, eT_mul] at hx hy ⊢
    have h : ∀ i j : Fin 24, i.val < 8 → j.val < 8 → (tbl i j).val < 8 := by decide
    exact h i j hx hy
  inv_mem' := by
    intro x hx
    obtain ⟨i, rfl⟩ := eT.surjective x
    have : (eT i)⁻¹ = eT (inv i) := Subtype.ext (Units.ext rfl)
    simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply, this] at hx ⊢
    have h : ∀ i : Fin 24, i.val < 8 → (inv i).val < 8 := by decide
    exact h i hx

lemma mem_Q8 (i) : eT i ∈ Q8 ↔ i.val < 8 := by
  show (eT.symm (eT i)).val < 8 ↔ _
  rw [Equiv.symm_apply_apply]

lemma Q8_normal : Q8.Normal := by
  constructor
  intro x hx y
  obtain ⟨i, rfl⟩ := eT.surjective x
  obtain ⟨j, rfl⟩ := eT.surjective y
  have : (eT j)⁻¹ = eT (inv j) := Subtype.ext (Units.ext rfl)
  rw [this, eT_mul, eT_mul, mem_Q8]
  rw [mem_Q8] at hx
  have h : ∀ i j : Fin 24, i.val < 8 → (tbl (tbl j i) (inv j)).val < 8 := by decide
  exact h i j hx

/-! ### `SL₂(𝔽₃)` -/

abbrev S := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

lemma sl_card : Fintype.card S = 24 := by decide

lemma sl_inv : ∀ g : S, (g ^ 2 = 1 ∧ g ≠ 1) ↔ g.val = -1 := by decide

lemma sl_orders : ∀ g : S,
    g = 1 ∨ (g ^ 2 = 1 ∧ g ≠ 1) ∨ (g ^ 4 = 1 ∧ g ^ 2 ≠ 1) ∨ (g ^ 3 = 1 ∧ g ≠ 1) ∨
      (g ^ 6 = 1 ∧ g ^ 2 ≠ 1 ∧ g ^ 3 ≠ 1) := by decide

lemma sl_counts :
    (Finset.univ.filter fun g : S => g = 1).card = 1 ∧
    (Finset.univ.filter fun g : S => g ^ 2 = 1 ∧ g ≠ 1).card = 1 ∧
    (Finset.univ.filter fun g : S => g ^ 4 = 1 ∧ g ^ 2 ≠ 1).card = 6 ∧
    (Finset.univ.filter fun g : S => g ^ 3 = 1 ∧ g ≠ 1).card = 8 ∧
    (Finset.univ.filter fun g : S => g ^ 6 = 1 ∧ g ^ 2 ≠ 1 ∧ g ^ 3 ≠ 1).card = 8 := by decide

lemma sl_traces :
    (Finset.univ.filter fun g : S => Matrix.trace g.val = 0).card = 6 ∧
    (Finset.univ.filter fun g : S => Matrix.trace g.val = 1).card = 9 ∧
    (Finset.univ.filter fun g : S => Matrix.trace g.val = 2).card = 9 := by decide

lemma sl_trace0 : ∀ g : S, Matrix.trace g.val = 0 ↔ (g ^ 4 = 1 ∧ g ^ 2 ≠ 1) := by decide

lemma sl_trace1 : ∀ g : S, Matrix.trace g.val = 1 ↔
    (g.val = -1 ∨ (g ^ 6 = 1 ∧ g ^ 2 ≠ 1 ∧ g ^ 3 ≠ 1)) := by decide

lemma sl_trace2 : ∀ g : S, Matrix.trace g.val = 2 ↔ (g = 1 ∨ (g ^ 3 = 1 ∧ g ≠ 1)) := by decide

def slq : Subgroup S where
  carrier := {g | g ^ 4 = 1}
  one_mem' := one_pow 4
  mul_mem' := by
    intro x y hx hy
    have h : ∀ x y : S, x ^ 4 = 1 → y ^ 4 = 1 → (x * y) ^ 4 = 1 := by decide
    exact h x y hx hy
  inv_mem' := by
    intro x hx
    show x⁻¹ ^ 4 = 1
    rw [inv_pow, show x ^ 4 = 1 from hx, inv_one]

def slA : S := ⟨!![0, -1; 1, 0], by decide⟩
def slB : S := ⟨!![1, 1; 1, -1], by decide⟩

lemma slq_q8 : slq.Normal ∧ Nonempty (slq ≃* QuaternionGroup 2) := by
  refine ⟨⟨fun x hx g => ?_⟩, ?_⟩
  · show (g * x * g⁻¹) ^ 4 = 1
    rw [conj_pow, show x ^ 4 = 1 from hx]; group
  · let f : QuaternionGroup 2 → S := fun g =>
      match g with
      | .a i => slA ^ i.val
      | .xa i => slB * slA ^ i.val
    have fm : ∀ x y, f (x * y) = f x * f y := by decide
    have f4 : ∀ x, f x ^ 4 = 1 := by decide
    have inj : Function.Injective f := by unfold Function.Injective; decide
    have sur : ∀ g : S, g ^ 4 = 1 → ∃ x, f x = g := by decide
    let F : QuaternionGroup 2 →* slq :=
      MonoidHom.mk' (fun x => ⟨f x, f4 x⟩) (fun x y => Subtype.ext (fm x y))
    have bij : Function.Bijective F :=
      ⟨fun x y h => inj (congrArg Subtype.val h),
       fun ⟨g, hg⟩ => let ⟨x, hx⟩ := sur g hg; ⟨x, Subtype.ext hx⟩⟩
    exact ⟨(MulEquiv.ofBijective F bij).symm⟩

/-- `x.grp.zoo.quaternion-group.14.solution` -/
theorem binary_tetrahedral :
    -- the ambient group
    (∀ q : ℍ[ℝ], q * star q = ((Quaternion.normSq q : ℝ) : ℍ[ℝ]) ∧
      star q * q = ((Quaternion.normSq q : ℝ) : ℍ[ℝ]) ∧
      Quaternion.normSq q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 ∧
      (q ≠ 0 → q⁻¹ = (Quaternion.normSq q)⁻¹ • star q)) ∧
    -- (a)
    (∃ w i j k : (ℍ[ℝ])ˣ, (w : ℍ[ℝ]) = ⟨1/2, 1/2, 1/2, 1/2⟩ ∧ (i : ℍ[ℝ]) = ⟨0, 1, 0, 0⟩ ∧
      (j : ℍ[ℝ]) = ⟨0, 0, 1, 0⟩ ∧ (k : ℍ[ℝ]) = ⟨0, 0, 0, 1⟩ ∧
      ((w⁻¹ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ⟨1/2, -(1/2), -(1/2), -(1/2)⟩ ∧
      w * i * w⁻¹ = j ∧ w * j * w⁻¹ = k ∧ w * k * w⁻¹ = i ∧
      (w : ℍ[ℝ]) ^ 2 = w - 1 ∧ (w : ℍ[ℝ]) ^ 3 = -1 ∧ orderOf w = 6) ∧
    -- (b), (c)
    (∃ (T : Subgroup (ℍ[ℝ])ˣ) (N : Subgroup T) (_ : N.Normal) (w : T),
      (∀ u : (ℍ[ℝ])ˣ, u ∈ T ↔ InT u) ∧ (∀ q : ℍ[ℝ], InT q → ∃ u ∈ T, (u : ℍ[ℝ]) = q) ∧
      Nat.card T = 24 ∧ ((w : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ⟨1/2, 1/2, 1/2, 1/2⟩ ∧
      (∀ x : T, x ∈ N ↔ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
        (((x : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ⟨e, 0, 0, 0⟩ ∨ ((x : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ⟨0, e, 0, 0⟩ ∨
          ((x : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ⟨0, 0, e, 0⟩ ∨ ((x : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ⟨0, 0, 0, e⟩)) ∧
      (∀ x : T, x ∈ N ∨ (∃ n ∈ N, x = w * n) ∨ (∃ n ∈ N, x = w ^ 2 * n)) ∧
      (∀ x : T, (∃ n ∈ N, x = w * n) ↔
        ∃ s t u v : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ (u = 1 ∨ u = -1) ∧
          (v = 1 ∨ v = -1) ∧ s * t * u * v = 1 ∧
          ((x : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ⟨s / 2, t / 2, u / 2, v / 2⟩) ∧
      (∀ x : T, (∃ n ∈ N, x = w ^ 2 * n) ↔
        ∃ s t u v : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ (u = 1 ∨ u = -1) ∧
          (v = 1 ∨ v = -1) ∧ s * t * u * v = -1 ∧
          ((x : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ⟨s / 2, t / 2, u / 2, v / 2⟩) ∧
      Nat.card (T ⧸ N) = 3 ∧ IsCyclic (T ⧸ N) ∧
      Subgroup.zpowers (QuotientGroup.mk' N w) = ⊤ ∧
      Nat.card {x : T // orderOf x = 1} = 1 ∧ Nat.card {x : T // orderOf x = 2} = 1 ∧
      Nat.card {x : T // orderOf x = 4} = 6 ∧ Nat.card {x : T // orderOf x = 3} = 8 ∧
      Nat.card {x : T // orderOf x = 6} = 8 ∧
      (∀ x : T, orderOf x = 1 ↔ ((x : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = 1) ∧
      (∀ x : T, orderOf x = 2 ↔ ((x : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = -1) ∧
      (∀ x : T, orderOf x = 4 ↔ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
        (((x : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ⟨0, e, 0, 0⟩ ∨ ((x : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ⟨0, 0, e, 0⟩ ∨
          ((x : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ⟨0, 0, 0, e⟩)) ∧
      (∀ x : T, orderOf x = 6 ↔ ∃ t u v : ℝ, (t = 1 ∨ t = -1) ∧ (u = 1 ∨ u = -1) ∧
        (v = 1 ∨ v = -1) ∧ ((x : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ⟨1 / 2, t / 2, u / 2, v / 2⟩) ∧
      (∀ x : T, orderOf x = 3 ↔ ∃ t u v : ℝ, (t = 1 ∨ t = -1) ∧ (u = 1 ∨ u = -1) ∧
        (v = 1 ∨ v = -1) ∧ ((x : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ⟨-(1 / 2), t / 2, u / 2, v / 2⟩)) ∧
    -- the test of the conjecture
    (Nat.card S = 24 ∧ (∀ g : S, orderOf g = 2 ↔ g.val = -1) ∧
      (∃ M : Subgroup S, M.Normal ∧ (∀ g, g ∈ M ↔ g ^ 4 = 1) ∧
        Nonempty (M ≃* QuaternionGroup 2)) ∧
      Nat.card {g : S // orderOf g = 1} = 1 ∧ Nat.card {g : S // orderOf g = 2} = 1 ∧
      Nat.card {g : S // orderOf g = 4} = 6 ∧ Nat.card {g : S // orderOf g = 3} = 8 ∧
      Nat.card {g : S // orderOf g = 6} = 8 ∧
      Nat.card {g : S // Matrix.trace g.val = 0} = 6 ∧
      Nat.card {g : S // Matrix.trace g.val = 1} = 9 ∧
      Nat.card {g : S // Matrix.trace g.val = 2} = 9 ∧
      (∀ g : S, Matrix.trace g.val = 0 ↔ orderOf g = 4) ∧
      (∀ g : S, Matrix.trace g.val = 1 ↔ g.val = -1 ∨ orderOf g = 6) ∧
      (∀ g : S, Matrix.trace g.val = 2 ↔ g = 1 ∨ orderOf g = 3) ∧
      Nat.card {g : Equiv.Perm (Fin 4) // orderOf g = 2} = 9 ∧
      Nat.card {g : Multiplicative (ZMod 2) × alternatingGroup (Fin 4) // orderOf g = 2} = 7) := by
  refine ⟨fun q => ⟨Quaternion.self_mul_star q, Quaternion.star_mul_self q,
    Quaternion.normSq_def' q, fun _ => rfl⟩, ?_, ?_, ?_⟩
  · have h8 : Q 8 = ⟨1/2, 1/2, 1/2, 1/2⟩ := by ext <;> simp [Q, quat, vec]
    have h2 : Q 2 = ⟨0, 1, 0, 0⟩ := by ext <;> simp [Q, quat, vec]
    have h4 : Q 4 = ⟨0, 0, 1, 0⟩ := by ext <;> simp [Q, quat, vec]
    have h6 : Q 6 = ⟨0, 0, 0, 1⟩ := by ext <;> simp [Q, quat, vec]
    have h15 : Q (inv 8) = ⟨1/2, -(1/2), -(1/2), -(1/2)⟩ := by
      rw [show inv 8 = 15 from rfl]
      ext <;> simp [Q, quat, vec] <;> norm_num
    have hinv : (U 8)⁻¹ = U (inv 8) := Units.ext rfl
    refine ⟨U 8, U 2, U 4, U 6, h8, h2, h4, h6, h15, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hinv, U_mul, U_mul]; rfl
    · rw [hinv, U_mul, U_mul]; rfl
    · rw [hinv, U_mul, U_mul]; rfl
    · change Q 8 ^ 2 = Q 8 - 1
      rw [sq, Q_mul, show tbl 8 8 = 16 from rfl]
      ext <;> simp [Q, quat, vec] <;> norm_num
    · change Q 8 ^ 3 = -1
      rw [pow_succ, sq, Q_mul, Q_mul, show tbl (tbl 8 8) 8 = 1 from rfl]
      ext <;> simp [Q, quat, vec]
    · rw [orderOf_U]; rfl
  · have hN := Q8_normal
    have h8 : Q 8 = ⟨1/2, 1/2, 1/2, 1/2⟩ := by ext <;> simp [Q, quat, vec]
    have memT : ∀ u : (ℍ[ℝ])ˣ, u ∈ T ↔ InT u := by
      intro u
      rw [InT_iff]
      exact ⟨fun ⟨i, h⟩ => ⟨i, h ▸ rfl⟩, fun ⟨i, h⟩ => ⟨i, Units.ext h.symm⟩⟩
    have hw2 : eT 8 ^ 2 = eT 16 := by rw [sq, eT_mul]; rfl
    have coset : ∀ (c : Fin 24) (x : Fin 24),
        (∃ n ∈ Q8, eT x = eT c * n) ↔ ∃ m : Fin 24, m.val < 8 ∧ x = tbl c m := by
      intro c x
      constructor
      · rintro ⟨n, hn, h⟩
        obtain ⟨m, rfl⟩ := eT.surjective n
        rw [eT_mul] at h
        exact ⟨m, (mem_Q8 m).1 hn, eT.injective h⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨eT m, (mem_Q8 m).2 hm, (eT_mul c m).symm⟩
    have par : ∀ (c : Fin 24) (e : ℤ), (e = 1 ∨ e = -1) →
        (∀ x : Fin 24, (∃ m : Fin 24, m.val < 8 ∧ x = tbl c m) ↔
          (((vec x).1 = 1 ∨ (vec x).1 = -1) ∧ ((vec x).2.1 = 1 ∨ (vec x).2.1 = -1) ∧
          ((vec x).2.2.1 = 1 ∨ (vec x).2.2.1 = -1) ∧ ((vec x).2.2.2 = 1 ∨ (vec x).2.2.2 = -1) ∧
          (vec x).1 * (vec x).2.1 * (vec x).2.2.1 * (vec x).2.2.2 = e)) →
        ∀ x : T, (∃ n ∈ Q8, x = eT c * n) ↔
          ∃ s t u v : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ (u = 1 ∨ u = -1) ∧
            (v = 1 ∨ v = -1) ∧ s * t * u * v = e ∧
            ((x : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = ⟨s / 2, t / 2, u / 2, v / 2⟩ := by
      intro c e he H x
      obtain ⟨i, rfl⟩ := eT.surjective x
      rw [coset, H]
      have key : ∀ n : ℤ, (n = 1 ∨ n = -1) → ((n : ℝ) = 1 ∨ (n : ℝ) = -1) := by
        rintro n (rfl | rfl) <;> simp
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨_, _, _, _, key _ h1, key _ h2, key _ h3, key _ h4, by exact_mod_cast h5, rfl⟩
      · rintro ⟨s, t, u, v, hs, ht, hu, hv, hp, hx⟩
        change Q i = _ at hx
        have h1 := congrArg QuaternionAlgebra.re hx
        have h2 := congrArg QuaternionAlgebra.imI hx
        have h3 := congrArg QuaternionAlgebra.imJ hx
        have h4 := congrArg QuaternionAlgebra.imK hx
        simp only [Q, quat] at h1 h2 h3 h4
        have back : ∀ (n : ℤ) (s : ℝ), (n : ℝ) / 2 = s / 2 → (s = 1 ∨ s = -1) →
            (n = 1 ∨ n = -1) ∧ (n : ℝ) = s := by
          intro n s h hs
          have hn : (n : ℝ) = s := by linarith
          refine ⟨?_, hn⟩
          rcases hs with rfl | rfl
          · left; exact_mod_cast hn
          · right; exact_mod_cast hn
        obtain ⟨a1, b1⟩ := back _ _ h1 hs
        obtain ⟨a2, b2⟩ := back _ _ h2 ht
        obtain ⟨a3, b3⟩ := back _ _ h3 hu
        obtain ⟨a4, b4⟩ := back _ _ h4 hv
        refine ⟨a1, a2, a3, a4, ?_⟩
        rw [← b1, ← b2, ← b3, ← b4] at hp
        exact_mod_cast hp
    have cardN : Nat.card Q8 = 8 := by
      rw [count_eT (fun x => x ∈ Q8) (fun i => i.val < 8) (fun i => (mem_Q8 i).symm)]
      decide
    have cardT : Nat.card T = 24 := by
      rw [← Nat.card_congr eT, Nat.card_fin]
    have cardq : Nat.card (T ⧸ Q8) = 3 := by
      have h := Q8.card_eq_card_quotient_mul_card_subgroup
      rw [cardT, cardN] at h
      omega
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hw : QuotientGroup.mk' Q8 (eT 8) ≠ 1 := by
      rw [Ne, ← MonoidHom.mem_ker, QuotientGroup.ker_mk', mem_Q8]
      decide
    refine ⟨T, Q8, hN, eT 8, memT, ?_, cardT, h8, ?_, ?_, ?_, ?_, cardq,
      isCyclic_of_prime_card cardq,
      (Subgroup.eq_top_iff' _).2 (fun y => mem_zpowers_of_prime_card cardq hw),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨i, rfl⟩ := (InT_iff q).1 hq
      exact ⟨U i, ⟨i, rfl⟩, rfl⟩
    · intro x
      obtain ⟨i, rfl⟩ := eT.surjective x
      rw [mem_Q8]
      change i.val < 8 ↔ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (Q i = ⟨e, 0, 0, 0⟩ ∨
        Q i = ⟨0, e, 0, 0⟩ ∨ Q i = ⟨0, 0, e, 0⟩ ∨ Q i = ⟨0, 0, 0, e⟩)
      have cast : ∀ (e : ℤ) (a b c d : ℤ), vec i = (a, b, c, d) →
          Q i = ⟨(a:ℝ)/2, (b:ℝ)/2, (c:ℝ)/2, (d:ℝ)/2⟩ := by
        intro _ a b c d h
        rw [Q, h]; rfl
      constructor
      · intro hi
        have dec : ∀ i : Fin 24, i.val < 8 → ∃ e ∈ ({1, -1} : Finset ℤ),
            vec i = (2 * e, 0, 0, 0) ∨ vec i = (0, 2 * e, 0, 0) ∨ vec i = (0, 0, 2 * e, 0) ∨
              vec i = (0, 0, 0, 2 * e) := by decide
        obtain ⟨e, he, h⟩ := dec i hi
        refine ⟨e, ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> simp
        · rcases h with h | h | h | h
          · left; rw [cast 0 _ _ _ _ h]; ext <;> simp
          · right; left; rw [cast 0 _ _ _ _ h]; ext <;> simp
          · right; right; left; rw [cast 0 _ _ _ _ h]; ext <;> simp
          · right; right; right; rw [cast 0 _ _ _ _ h]; ext <;> simp
      · rintro ⟨e, he, h⟩
        have low : ∀ m : Fin 8, ∃ j : Fin 24, j.val < 8 ∧ j.val = m.val := by
          intro m; exact ⟨⟨m.val, by omega⟩, m.isLt, rfl⟩
        have ex : ∃ j : Fin 24, j.val < 8 ∧ Q i = Q j := by
          have v : ∀ (j : Fin 24) (a b c d : ℤ), vec j = (a, b, c, d) →
              Q j = ⟨(a:ℝ)/2, (b:ℝ)/2, (c:ℝ)/2, (d:ℝ)/2⟩ := by
            intro j a b c d h
            rw [Q, h]; rfl
          rcases he with rfl | rfl <;> rcases h with h | h | h | h
          · exact ⟨0, by decide, by rw [h, v 0 2 0 0 0 rfl]; ext <;> simp⟩
          · exact ⟨2, by decide, by rw [h, v 2 0 2 0 0 rfl]; ext <;> simp⟩
          · exact ⟨4, by decide, by rw [h, v 4 0 0 2 0 rfl]; ext <;> simp⟩
          · exact ⟨6, by decide, by rw [h, v 6 0 0 0 2 rfl]; ext <;> simp⟩
          · exact ⟨1, by decide, by rw [h, v 1 (-2) 0 0 0 rfl]; ext <;> simp⟩
          · exact ⟨3, by decide, by rw [h, v 3 0 (-2) 0 0 rfl]; ext <;> simp⟩
          · exact ⟨5, by decide, by rw [h, v 5 0 0 (-2) 0 rfl]; ext <;> simp⟩
          · exact ⟨7, by decide, by rw [h, v 7 0 0 0 (-2) rfl]; ext <;> simp⟩
        obtain ⟨j, hj, e⟩ := ex
        rw [Q_injective e]; exact hj
    · intro x
      obtain ⟨i, rfl⟩ := eT.surjective x
      rw [hw2, coset, coset, mem_Q8]
      have h : ∀ i : Fin 24, i.val < 8 ∨ (∃ m : Fin 24, m.val < 8 ∧ i = tbl 8 m) ∨
          (∃ m : Fin 24, m.val < 8 ∧ i = tbl 16 m) := by decide
      exact h i
    · have h := par 8 1 (Or.inl rfl) (by decide)
      simpa using h
    · rw [hw2]
      have h := par 16 (-1) (Or.inr rfl) (by decide)
      simpa using h
    rotate_left 5
    · have val : ∀ i : Fin 24, (((eT i : T) : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = Q i := fun _ => rfl
      have at_ : ∀ (i j : Fin 24) (q : ℍ[ℝ]), Q j = q → (Q i = q ↔ i = j) := by
        rintro i j q rfl
        exact Q_injective.eq_iff
      have halves : ∀ (e : ℤ) (c : ℝ), c = (e : ℝ) / 2 → (e = 1 ∨ e = -1) → ∀ i : Fin 24,
          (∀ i : Fin 24, (vec i).1 = e → ((vec i).2.1 = 1 ∨ (vec i).2.1 = -1) ∧
            ((vec i).2.2.1 = 1 ∨ (vec i).2.2.1 = -1) ∧
            ((vec i).2.2.2 = 1 ∨ (vec i).2.2.2 = -1)) →
          ((vec i).1 = e ↔ ∃ t u v : ℝ, (t = 1 ∨ t = -1) ∧ (u = 1 ∨ u = -1) ∧
            (v = 1 ∨ v = -1) ∧ Q i = ⟨c, t / 2, u / 2, v / 2⟩) := by
        intro e c hc _ i H
        have key : ∀ n : ℤ, (n = 1 ∨ n = -1) → ((n : ℝ) = 1 ∨ (n : ℝ) = -1) := by
          rintro n (rfl | rfl) <;> simp
        constructor
        · intro h
          obtain ⟨h2, h3, h4⟩ := H i h
          refine ⟨_, _, _, key _ h2, key _ h3, key _ h4, ?_⟩
          rw [hc, ← h]; rfl
        · rintro ⟨t, u, v, _, _, _, h⟩
          have h1 := congrArg QuaternionAlgebra.re h
          simp only [Q, quat] at h1
          rw [hc] at h1
          exact_mod_cast (show ((vec i).1 : ℝ) = e by linarith)
      have q0 : Q 1 = -1 := by ext <;> simp [Q, quat, vec] <;> norm_num
      refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
        obtain ⟨i, rfl⟩ := eT.surjective x <;> rw [orderOf_eT, val]
      · rw [at_ i 0 1 Q_zero]
        revert i; decide
      · rw [at_ i 1 (-1) q0]
        revert i; decide
      · have a2 : Q 2 = ⟨0, 1, 0, 0⟩ := by ext <;> simp [Q, quat, vec]
        have a3 : Q 3 = ⟨0, -1, 0, 0⟩ := by ext <;> simp [Q, quat, vec] <;> norm_num
        have a4 : Q 4 = ⟨0, 0, 1, 0⟩ := by ext <;> simp [Q, quat, vec]
        have a5 : Q 5 = ⟨0, 0, -1, 0⟩ := by ext <;> simp [Q, quat, vec] <;> norm_num
        have a6 : Q 6 = ⟨0, 0, 0, 1⟩ := by ext <;> simp [Q, quat, vec]
        have a7 : Q 7 = ⟨0, 0, 0, -1⟩ := by ext <;> simp [Q, quat, vec] <;> norm_num
        have h : ∀ i : Fin 24, ord i = 4 ↔
            (i = 2 ∨ i = 4 ∨ i = 6) ∨ (i = 3 ∨ i = 5 ∨ i = 7) := by decide
        rw [h]
        constructor
        · rintro (hi | hi)
          · refine ⟨1, Or.inl rfl, ?_⟩
            rwa [at_ i 2 _ a2, at_ i 4 _ a4, at_ i 6 _ a6]
          · refine ⟨-1, Or.inr rfl, ?_⟩
            rwa [at_ i 3 _ a3, at_ i 5 _ a5, at_ i 7 _ a7]
        · rintro ⟨e, rfl | rfl, hq⟩
          · rw [at_ i 2 _ a2, at_ i 4 _ a4, at_ i 6 _ a6] at hq
            exact Or.inl hq
          · rw [at_ i 3 _ a3, at_ i 5 _ a5, at_ i 7 _ a7] at hq
            exact Or.inr hq
      · have h : ∀ i : Fin 24, ord i = 6 ↔ (vec i).1 = 1 := by decide
        rw [h]
        exact halves 1 (1 / 2) (by norm_num) (Or.inl rfl) i (by decide)
      · have h : ∀ i : Fin 24, ord i = 3 ↔ (vec i).1 = -1 := by decide
        rw [h]
        exact halves (-1) (-(1 / 2)) (by norm_num) (Or.inr rfl) i (by decide)
    all_goals
      rw [count_eT _ (fun i => ord i = _) (fun i => by rw [orderOf_eT])]
      decide
  · have o2 : ∀ g : S, orderOf g = 2 ↔ (g ^ 2 = 1 ∧ g ≠ 1) := fun g => orderOf_eq_prime_iff
    have o3 : ∀ g : S, orderOf g = 3 ↔ (g ^ 3 = 1 ∧ g ≠ 1) := fun g => orderOf_eq_prime_iff
    have o4 : ∀ g : S, orderOf g = 4 ↔ (g ^ 4 = 1 ∧ g ^ 2 ≠ 1) := by
      intro g
      constructor
      · intro h
        refine ⟨h ▸ pow_orderOf_eq_one g, fun e => ?_⟩
        have := orderOf_dvd_of_pow_eq_one e
        rw [h] at this; omega
      · rintro ⟨h1, h2⟩
        exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h1
    have o6 : ∀ g : S, orderOf g = 6 ↔ (g ^ 6 = 1 ∧ g ^ 2 ≠ 1 ∧ g ^ 3 ≠ 1) := by
      intro g
      constructor
      · intro h
        refine ⟨h ▸ pow_orderOf_eq_one g, fun e => ?_, fun e => ?_⟩ <;>
          (have := orderOf_dvd_of_pow_eq_one e; rw [h] at this; omega)
      · rintro ⟨h1, h2, h3⟩
        have hd := orderOf_dvd_of_pow_eq_one h1
        have hle := Nat.le_of_dvd (by norm_num) hd
        have a2 : ¬ orderOf g ∣ 2 := fun d => h2 (orderOf_dvd_iff_pow_eq_one.1 d)
        have a3 : ¬ orderOf g ∣ 3 := fun d => h3 (orderOf_dvd_iff_pow_eq_one.1 d)
        generalize orderOf g = n at *
        interval_cases n <;> omega
    have cnt : ∀ (P P' : S → Prop) [DecidablePred P'], (∀ g, P g ↔ P' g) →
        Nat.card {g : S // P g} = (Finset.univ.filter P').card := by
      intro P P' _ h
      rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    obtain ⟨c1, c2, c4, c3, c6⟩ := sl_counts
    obtain ⟨t0, t1, t2⟩ := sl_traces
    have perm : ∀ {H : Type} [Group H] [Fintype H] [DecidableEq H],
        Nat.card {g : H // orderOf g = 2} =
          (Finset.univ.filter fun g : H => g ^ 2 = 1 ∧ g ≠ 1).card := by
      intro H _ _ _
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun g : H =>
        (orderOf_eq_prime_iff (x := g) (p := 2))), Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine ⟨by rw [Nat.card_eq_fintype_card, sl_card], fun g => (o2 g).trans (sl_inv g),
      ⟨slq, slq_q8.1, fun _ => Iff.rfl, slq_q8.2⟩,
      (cnt _ _ fun _ => orderOf_eq_one_iff).trans c1, (cnt _ _ o2).trans c2,
      (cnt _ _ o4).trans c4, (cnt _ _ o3).trans c3, (cnt _ _ o6).trans c6,
      (cnt _ _ fun _ => Iff.rfl).trans t0, (cnt _ _ fun _ => Iff.rfl).trans t1,
      (cnt _ _ fun _ => Iff.rfl).trans t2,
      fun g => (sl_trace0 g).trans (o4 g).symm,
      fun g => (sl_trace1 g).trans (or_congr Iff.rfl (o6 g).symm),
      fun g => (sl_trace2 g).trans (or_congr Iff.rfl (o3 g).symm), ?_, ?_⟩
    · rw [perm]; decide
    · rw [perm]; decide

/-! ### Subgroups of `ℚ` -/

open AddSubgroup
open Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1
open Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Invariants (Groups z D)
open Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Classification
  (Seq heights allowed admissible model group okDvd cancel scaling recover)

def facSeq (b : ℕ) : Seq := fun p => (b.factorization p.val : ℕ∞)

lemma allowed_fac {b d : ℕ} (hb : 0 < b) : d ∈ allowed (facSeq b) ↔ d ∣ b := by
  constructor
  · rintro ⟨hd, h⟩
    apply (Nat.factorization_le_iff_dvd hd.ne' hb.ne').1
    intro p
    by_cases hp : p.Prime
    · exact ENat.natCast_le_natCast.1 (h ⟨p, hp⟩)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro h
    have hd := Nat.pos_of_dvd_of_pos h hb
    exact ⟨hd, fun p => ENat.natCast_le_natCast.2
      ((Nat.factorization_le_iff_dvd hd.ne' hb.ne').2 h p.val)⟩

lemma model_fac (a : ℕ) {b : ℕ} (hb : 0 < b) :
    model a (facSeq b) = zmultiples ((a : ℚ) / b) := by
  ext x
  constructor
  · rintro ⟨d, hd, c, rfl⟩
    have hd0 := hd.1
    obtain ⟨k, rfl⟩ := (allowed_fac hb).1 hd
    have hk : (k : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hb).ne'
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
    refine mem_zmultiples_iff.2 ⟨c * k, ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    field_simp
  · rintro ⟨k, rfl⟩
    exact ⟨b, (allowed_fac hb).2 dvd_rfl, k, by
      show k • ((a : ℚ) / b) = _
      rw [zsmul_eq_mul, mul_div_assoc]⟩

lemma adm_fac {a b : ℕ} (h : a.Coprime b) : admissible a (facSeq b) := by
  intro p hp
  have : ¬ p.val ∣ b := fun hb => p.property.not_dvd_one (h ▸ Nat.dvd_gcd hp hb)
  simp [facSeq, Nat.factorization_eq_zero_of_not_dvd this]

/-- `x.grp.zoo.rationals-and-pruefer-groups.01.solution` -/
theorem two_generators :
    AddSubgroup.closure ({2/3, 6/5} : Set ℚ) = zmultiples (2/15) ∧
    (2/15 : ℚ) = 2 * (2/3) - 6/5 ∧ (2/3 : ℚ) = 5 * (2/15) ∧ (6/5 : ℚ) = 9 * (2/15) ∧
    (∀ x : ℚ, x ∈ AddSubgroup.closure ({2/3, 6/5} : Set ℚ) ↔ ∃ k : ℤ, x = 2 * k / 15) ∧
    (∀ k : ℤ, (∃ n : ℤ, (2 * k / 15 : ℚ) = n) ↔ (15 : ℤ) ∣ k) ∧
    (∀ n : ℤ, (n : ℚ) ∈ AddSubgroup.closure ({2/3, 6/5} : Set ℚ) ↔ (2 : ℤ) ∣ n) ∧
    (∀ k : ℤ, (2 * k / 15 : ℚ).den = 15 / Int.gcd k 15) ∧
    (∃ S : Groups, S.val = AddSubgroup.closure ({2/3, 6/5} : Set ℚ) ∧ z S = 2 ∧ D S = {1, 3, 5, 15} ∧
      ∀ p : Nat.Primes, heights S p = if p.val = 3 ∨ p.val = 5 then 1 else 0) ∧
    (4/5 : ℚ) ∈ AddSubgroup.closure ({2/3, 6/5} : Set ℚ) ∧ (1/15 : ℚ) ∉ AddSubgroup.closure ({2/3, 6/5} : Set ℚ) ∧
    (2/9 : ℚ) ∉ AddSubgroup.closure ({2/3, 6/5} : Set ℚ) := by
  have hS : AddSubgroup.closure ({2/3, 6/5} : Set ℚ) = zmultiples (2/15) := by
    apply le_antisymm
    · rw [closure_le]
      rintro x (rfl | rfl)
      · exact mem_zmultiples_iff.2 ⟨5, by norm_num⟩
      · exact mem_zmultiples_iff.2 ⟨9, by norm_num⟩
    · rw [zmultiples_le]
      have h1 : (2/3 : ℚ) ∈ AddSubgroup.closure ({2/3, 6/5} : Set ℚ) := subset_closure (by simp)
      have h2 : (6/5 : ℚ) ∈ AddSubgroup.closure ({2/3, 6/5} : Set ℚ) := subset_closure (by simp)
      have h := sub_mem (nsmul_mem h1 2) h2
      convert h using 1
      norm_num
  have mem : ∀ x : ℚ, x ∈ AddSubgroup.closure ({2/3, 6/5} : Set ℚ) ↔ ∃ k : ℤ, x = 2 * k / 15 := by
    intro x
    rw [hS, mem_zmultiples_iff]
    refine exists_congr fun k => ?_
    rw [zsmul_eq_mul]
    constructor <;> intro h <;> linarith
  have integ : ∀ k : ℤ, (∃ n : ℤ, (2 * k / 15 : ℚ) = n) ↔ (15 : ℤ) ∣ k := by
    intro k
    constructor
    · rintro ⟨n, h⟩
      have : 2 * k = 15 * n := by
        exact_mod_cast (show (2 * k : ℚ) = 15 * n by linarith)
      omega
    · rintro ⟨m, rfl⟩
      exact ⟨2 * m, by push_cast; ring⟩
  have ints : ∀ n : ℤ, (n : ℚ) ∈ AddSubgroup.closure ({2/3, 6/5} : Set ℚ) ↔ (2 : ℤ) ∣ n := by
    intro n
    rw [mem]
    constructor
    · rintro ⟨k, h⟩
      have : 15 * n = 2 * k := by
        exact_mod_cast (show (15 * n : ℚ) = 2 * k by linarith)
      omega
    · rintro ⟨m, rfl⟩
      exact ⟨15 * m, by push_cast; ring⟩
  have dens : ∀ k : ℤ, (2 * k / 15 : ℚ).den = 15 / Int.gcd k 15 := by
    intro k
    have h : (2 * k / 15 : ℚ) = Rat.divInt (2 * k) 15 := by
      rw [Rat.divInt_eq_div]; push_cast; ring
    have g : Nat.gcd 15 (2 * k).natAbs = Int.gcd k 15 := by
      rw [Int.natAbs_mul, Int.gcd_eq_natAbs, Nat.gcd_comm k.natAbs]
      exact Nat.Coprime.gcd_mul_left_cancel_right _ (by decide)
    have m : (2 * k / 15 : ℚ) = mkRat (2 * k) 15 := by
      rw [h, Rat.mkRat_eq_divInt]; rfl
    rw [m, Rat.den_mkRat, ← g]
    simp
  have hm : AddSubgroup.closure ({2/3, 6/5} : Set ℚ) = model 2 (facSeq 15) := by
    rw [hS, model_fac 2 (by norm_num : 0 < 15)]
    norm_num
  have r := recover (r := 2) (M := facSeq 15) (by norm_num) (adm_fac (by decide))
  refine ⟨hS, by norm_num, by norm_num, by norm_num, mem, integ, ints, dens,
    ⟨group 2 (by norm_num) (facSeq 15), hm.symm, r.1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [r.2.1]
    ext d
    rw [allowed_fac (by norm_num : 0 < 15)]
    have h : d ∣ 15 ↔ d ∈ Nat.divisors 15 := by simp
    rw [h, show Nat.divisors 15 = {1, 3, 5, 15} by decide]
    simp
  · intro p
    rw [r.2.2]
    have f : (15 : ℕ).factorization p.val = if p.val = 3 ∨ p.val = 5 then 1 else 0 := by
      rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.prime_three.factorization, Nat.prime_five.factorization, Finsupp.add_apply,
        Finsupp.single_apply, Finsupp.single_apply]
      by_cases h3 : p.val = 3
      · simp [h3]
      by_cases h5 : p.val = 5
      · simp [h5]
      simp [h3, h5, Ne.symm h3, Ne.symm h5]
    simp only [facSeq, f]
    split <;> simp
  · rw [mem]; exact ⟨6, by norm_num⟩
  · rw [mem]
    rintro ⟨k, h⟩
    have : 2 * k = 1 := by exact_mod_cast (show (2 * k : ℚ) = 1 by linarith)
    omega
  · rw [mem]
    rintro ⟨k, h⟩
    have : 18 * k = 30 := by exact_mod_cast (show (18 * k : ℚ) = 30 by linarith)
    omega

/-! ### `ℚ/ℤ` -/

abbrev QZ := ℚ ⧸ zmultiples (1 : ℚ)
abbrev cl (x : ℚ) : QZ := QuotientAddGroup.mk x

lemma ord_cl (x : ℚ) : addOrderOf (cl x) = x.den := Torsion.den x

local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

lemma ord_iff {n : ℕ} (hn : 0 < n) (u : QZ) :
    addOrderOf u = n ↔ ∃ m < n, m.gcd n = 1 ∧ cl ((m : ℚ) / n) = u := by
  have h := AddCircle.addOrderOf_eq_pos_iff (p := (1 : ℚ)) (u := u) hn
  simpa only [mul_one] using h

/-- `x.grp.zoo.rationals-and-pruefer-groups.02.solution` -/
theorem orders_in_QZ :
    addOrderOf (cl (15/36)) = 12 ∧
    {x : QZ | addOrderOf x = 12} = {cl (1/12), cl (5/12), cl (7/12), cl (11/12)} ∧
    (∃! H : AddSubgroup QZ, Nat.card H = 4) ∧
    Nat.card (zmultiples (cl (1/4))) = 4 ∧
    (zmultiples (cl (1/4)) : Set QZ) = {cl 0, cl (1/4), cl (1/2), cl (3/4)} ∧
    addOrderOf (cl (7/12) + cl (5/18)) = 36 := by
  have c4 : Nat.card (Torsion.layer 4) = 4 := Torsion.size (by norm_num)
  have l4 : Torsion.layer 4 = zmultiples (cl (1/4)) := rfl
  have o4 : addOrderOf (cl (1/4)) = 4 := by
    rw [ord_cl]; norm_num
  refine ⟨?_, ?_, ⟨Torsion.layer 4, c4, fun H h => Torsion.unique (by norm_num) H h⟩,
    l4 ▸ c4, ?_, ?_⟩
  · rw [ord_cl]; norm_num
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨m, hm, g, rfl⟩ := (ord_iff (by norm_num : 0 < 12) x).1 h
      interval_cases m <;> simp_all (config := {decide := true})
    · rintro (rfl | rfl | rfl | rfl) <;> rw [ord_cl] <;> norm_num
  · ext x
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    have v : ∀ k : ℕ, k • cl (1/4) = cl (k / 4) := by
      intro k
      show k • (QuotientAddGroup.mk' (zmultiples (1 : ℚ)) (1/4)) = _
      rw [← map_nsmul, nsmul_eq_mul, mul_one_div]
      rfl
    have v2 : cl (2/4) = cl (1/2) := by norm_num
    constructor
    · intro h
      have hf : IsOfFinAddOrder (cl (1/4)) := by
        rw [← addOrderOf_pos_iff, o4]; norm_num
      classical
      rw [hf.mem_zmultiples_iff_mem_range_addOrderOf, Finset.mem_image, o4] at h
      obtain ⟨k, hk, rfl⟩ := h
      rw [Finset.mem_range] at hk
      rw [v]
      interval_cases k
      · simp
      · simp
      · right; right; left; norm_num
      · simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact zero_mem _
      · exact mem_zmultiples _
      · rw [← v2, show cl (2/4) = 2 • cl (1/4) by rw [v]; norm_num]
        exact nsmul_mem (mem_zmultiples _) _
      · rw [show cl (3/4) = 3 • cl (1/4) by rw [v]; norm_num]
        exact nsmul_mem (mem_zmultiples _) _
  · have : cl (7/12) + cl (5/18) = cl (31/36) := by
      show cl (7/12 + 5/18) = _
      norm_num
    rw [this, ord_cl]; norm_num

/-- `x.grp.zoo.rationals-and-pruefer-groups.03.solution` -/
theorem squarefree_and_prime_power_denominators :
    (∃ H : AddSubgroup ℚ, (H : Set ℚ) = {x | Squarefree x.den} ∧ H = model 1 (fun _ => 1)) ∧
    (1/2 : ℚ) + 1/2 = 1 ∧ (1/6 : ℚ) + 1/10 = 4/15 ∧
    (¬ ∃ H : AddSubgroup ℚ, (H : Set ℚ) = {x | ∃ p k : ℕ, p.Prime ∧ x.den = p ^ k}) := by
  have al : ∀ d, d ∈ allowed (fun _ => 1) ↔ Squarefree d := by
    intro d
    constructor
    · rintro ⟨hd, h⟩
      rw [Nat.squarefree_iff_factorization_le_one hd.ne']
      intro p
      by_cases hp : p.Prime
      · exact ENat.natCast_le_natCast.1 (h ⟨p, hp⟩)
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    · intro h
      have hd := Nat.pos_of_ne_zero h.ne_zero
      exact ⟨hd, fun p => ENat.natCast_le_natCast.2
        ((Nat.squarefree_iff_factorization_le_one hd.ne').1 h p.val)⟩
  refine ⟨⟨model 1 (fun _ => 1), ?_, rfl⟩, by norm_num, by norm_num, ?_⟩
  · ext x
    constructor
    · intro h
      obtain ⟨_, hd, _⟩ := cancel (r := 1) (M := fun _ => 1)
        (fun p hp => absurd hp p.property.not_dvd_one) h
      exact (al _).1 hd
    · intro h
      exact ⟨x.den, (al _).2 h, x.num, by rw [Nat.cast_one, mul_one, x.num_div_den]⟩
  · rintro ⟨H, hH⟩
    have m : ∀ x : ℚ, x ∈ H ↔ ∃ p k : ℕ, p.Prime ∧ x.den = p ^ k := fun x => by
      rw [← SetLike.mem_coe, hH]; rfl
    have h2 : (1/2 : ℚ) ∈ H := (m _).2 ⟨2, 1, Nat.prime_two, by norm_num⟩
    have h3 : (1/3 : ℚ) ∈ H := (m _).2 ⟨3, 1, Nat.prime_three, by norm_num⟩
    obtain ⟨p, k, hp, h⟩ := (m _).1 (add_mem h2 h3)
    have e : (1/2 + 1/3 : ℚ).den = 6 := by norm_num
    rw [e] at h
    have a : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (h ▸ by norm_num : 2 ∣ p ^ k)
    have b : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (h ▸ by norm_num : 3 ∣ p ^ k)
    have c := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 a
    omega

/-! ### Prüfer groups -/

abbrev Pr (p : ℕ) [Fact p.Prime] := AddCommGroup.primaryComponent QZ p

lemma mem_Pr {p m : ℕ} [Fact p.Prime] {x : QZ} (h : p ^ m • x = 0) : x ∈ Pr p := by
  apply AddCommGroup.mem_primaryComponent.2
  exact ⟨m, h⟩

/-- Elements of `ℚ/ℤ` killed by `p^m` all lie in the Prüfer group. -/
def toPr (p : ℕ) [Fact p.Prime] (P : QZ → Prop) (h : ∀ x, P x → ∃ m, p ^ m • x = 0) :
    {x : Pr p // P x.val} ≃ {x : QZ // P x} where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, mem_Pr (h _ x.property).choose_spec⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_order (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Nat.card {x : Pr p // addOrderOf x = p ^ m} = (p ^ m).totient := by
  have e : {x : Pr p // addOrderOf x = p ^ m} ≃ {x : Pr p // addOrderOf x.val = p ^ m} :=
    Equiv.subtypeEquivRight fun x => by rw [AddSubgroup.addOrderOf_coe]
  rw [Nat.card_congr (e.trans (toPr p (fun x => addOrderOf x = p ^ m)
    (fun x h => ⟨m, h ▸ addOrderOf_nsmul_eq_zero x⟩)))]
  exact AddCircle.card_addOrderOf_eq_totient (p := (1 : ℚ))

lemma order_set {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (u : QZ) :
    addOrderOf u = p ^ m ↔ ∃ a : ℕ, 0 < a ∧ a < p ^ m ∧ ¬ p ∣ a ∧
      cl ((a : ℚ) / (p ^ m : ℕ)) = u := by
  have cp : ∀ a : ℕ, a.gcd (p ^ m) = 1 ↔ ¬ p ∣ a := by
    intro a
    change a.Coprime (p ^ m) ↔ _
    rw [Nat.coprime_pow_right_iff hm, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  rw [ord_iff (pow_pos hp.pos m)]
  constructor
  · rintro ⟨a, ha, g, h⟩
    rw [cp] at g
    exact ⟨a, Nat.pos_of_ne_zero (fun e => g (e ▸ dvd_zero p)), ha, g, h⟩
  · rintro ⟨a, _, ha, g, h⟩
    exact ⟨a, ha, (cp a).2 g, h⟩

/-- `x.grp.zoo.rationals-and-pruefer-groups.04.solution` -/
theorem pruefer_orders :
    (∀ x : Pr 3, addOrderOf x = 9 ↔
      ∃ a ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ), x.val = cl ((a : ℚ) / 9)) ∧
    (∀ x : Pr 3, addOrderOf x = 27 ↔
      ∃ a : ℕ, 0 < a ∧ a < 27 ∧ ¬ 3 ∣ a ∧ x.val = cl ((a : ℚ) / 27)) ∧
    Nat.card {x : Pr 3 // addOrderOf x = 27} = 18 ∧
    Nat.card {x : Pr 3 // 27 • x = 0} = 27 ∧
    (∀ x : Pr 3, 27 • x = 0 ↔ x.val ∈ zmultiples (cl (1 / 27))) ∧
    Nat.card (zmultiples (cl (1 / 27))) = 27 ∧
    Nat.card {x : Pr 3 // addOrderOf x = 1} = 1 ∧ Nat.card {x : Pr 3 // addOrderOf x = 3} = 2 ∧
    Nat.card {x : Pr 3 // addOrderOf x = 9} = 6 ∧
    (∀ a b : ℚ, cl a = cl b → Complex.exp (2 * Real.pi * Complex.I * a) =
      Complex.exp (2 * Real.pi * Complex.I * b)) ∧
    (∀ w : ℂ, (∃ a ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ),
      w = Complex.exp (2 * Real.pi * Complex.I * (a / 9))) ↔ (w ^ 9 = 1 ∧ w ^ 3 ≠ 1)) ∧
    (∀ w : ℂ, (w ^ 9 = 1 ∧ w ^ 3 ≠ 1) ↔ w ^ 6 + w ^ 3 + 1 = 0) ∧
    (∀ (p : ℕ) [Fact p.Prime] (m : ℕ), 1 ≤ m →
      Nat.card {x : Pr p // addOrderOf x = p ^ m} = p ^ m - p ^ (m - 1) ∧
      ∀ x : QZ, addOrderOf x = p ^ m ↔
        x ∈ zmultiples (cl (1 / (p ^ m : ℕ))) ∧ x ∉ zmultiples (cl (1 / (p ^ (m - 1) : ℕ)))) := by
  have set : ∀ {m : ℕ}, 0 < m → ∀ x : Pr 3, addOrderOf x = 3 ^ m ↔
      ∃ a : ℕ, 0 < a ∧ a < 3 ^ m ∧ ¬ 3 ∣ a ∧ x.val = cl ((a : ℚ) / (3 ^ m : ℕ)) := by
    intro m hm x
    rw [← AddSubgroup.addOrderOf_coe, order_set Nat.prime_three hm]
    simp only [eq_comm]
  have l27 : ∀ x : QZ, 27 • x = 0 ↔ x ∈ zmultiples (cl (1 / 27)) :=
    fun x => Torsion.killed (by norm_num : 0 < 27) x
  have s27 : Nat.card (zmultiples (cl (1 / 27))) = 27 := Torsion.size (by norm_num : 0 < 27)
  have coe0 : ∀ x : Pr 3, 27 • x = 0 ↔ 27 • x.val = 0 := by
    intro x
    rw [← AddSubgroup.coe_nsmul, ZeroMemClass.coe_eq_zero]
  refine ⟨?_, ?_, ?_, ?_, fun x => (coe0 x).trans (l27 _), s27, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, set (by norm_num)]
    constructor
    · rintro ⟨a, h0, h1, h2, h⟩
      refine ⟨a, ?_, by simpa [show (3:ℚ) ^ 2 = 9 by norm_num] using h⟩
      norm_num at h1
      interval_cases a <;> simp_all (config := {decide := true})
    · rintro ⟨a, ha, h⟩
      have f : ∀ a ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ), 0 < a ∧ a < 3 ^ 2 ∧ ¬ 3 ∣ a := by decide
      exact ⟨a, (f a ha).1, (f a ha).2.1, (f a ha).2.2,
        by simpa [show (3:ℚ) ^ 2 = 9 by norm_num] using h⟩
  · intro x
    exact set (m := 3) (by norm_num) x
  · exact (card_order 3 3).trans (by rw [Nat.totient_prime_pow Nat.prime_three (by norm_num)]; norm_num)
  · have e : {x : Pr 3 // 27 • x = 0} ≃ {x : Pr 3 // x.val ∈ zmultiples (cl (1 / 27))} :=
      Equiv.subtypeEquivRight fun x => (coe0 x).trans (l27 _)
    rw [Nat.card_congr (e.trans (toPr 3 (fun x => x ∈ zmultiples (cl (1 / 27)))
      (fun x h => ⟨3, (l27 x).2 h⟩)))]
    exact s27
  · exact (card_order 3 0).trans (by simp)
  · have h := (card_order 3 1).trans (Nat.totient_prime_pow Nat.prime_three (by norm_num : 0 < 1))
    simpa using h
  · have h := (card_order 3 2).trans (Nat.totient_prime_pow Nat.prime_three (by norm_num : 0 < 2))
    simpa using h
  · intro a b h
    obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_iff_sub_mem.1 h)
    have : a = b + k := by
      dsimp only at hk
      rw [zsmul_eq_mul, mul_one] at hk
      linarith
    rw [this]
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm _ (k : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  all_goals
    have prim : ∀ w : ℂ, (w ^ 9 = 1 ∧ w ^ 3 ≠ 1) ↔ IsPrimitiveRoot w 9 := by
      intro w
      rw [IsPrimitiveRoot.iff_orderOf]
      constructor
      · rintro ⟨h9, h3⟩
        exact orderOf_eq_prime_pow (p := 3) (n := 1) h3 h9
      · intro h
        refine ⟨h ▸ pow_orderOf_eq_one w, fun e => ?_⟩
        have := orderOf_dvd_of_pow_eq_one e
        rw [h] at this; omega
  · intro w
    rw [prim, Complex.isPrimitiveRoot_iff w 9 (by norm_num)]
    have f : ∀ a : ℕ, a < 9 → (a.Coprime 9 ↔ a ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ)) := by decide
    have g : ∀ a ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ), a < 9 := by decide
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨a, g a ha, (f a (g a ha)).2 ha, by rw [h]; norm_num⟩
    · rintro ⟨a, ha, c, h⟩
      exact ⟨a, (f a ha).1 c, by rw [← h]; norm_num⟩
  · intro w
    constructor
    · rintro ⟨h9, h3⟩
      have h : (w ^ 3 - 1) * (w ^ 6 + w ^ 3 + 1) = 0 := by linear_combination h9
      exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h3)
    · intro h
      refine ⟨by linear_combination (w ^ 3 - 1) * h, fun e => ?_⟩
      have : (3 : ℂ) = 0 := by linear_combination h - (w ^ 3 + 2) * e
      norm_num at this
  · intro p _ m hm
    have hp : p.Prime := Fact.out
    constructor
    · rw [card_order, Nat.totient_prime_pow hp hm, Nat.mul_sub_one]
      congr 1
      rw [← pow_succ, Nat.sub_add_cancel hm]
    · intro x
      have k1 : p ^ m • x = 0 ↔ x ∈ zmultiples (cl (1 / (p ^ m : ℕ))) :=
        Torsion.killed (pow_pos hp.pos m) x
      have k2 : p ^ (m - 1) • x = 0 ↔ x ∈ zmultiples (cl (1 / (p ^ (m - 1) : ℕ))) :=
        Torsion.killed (pow_pos hp.pos _) x
      rw [← k1, ← k2]
      constructor
      · intro h
        refine ⟨h ▸ addOrderOf_nsmul_eq_zero x, fun e => ?_⟩
        have := addOrderOf_dvd_of_nsmul_eq_zero e
        rw [h, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at this
        omega
      · rintro ⟨h1, h2⟩
        have := addOrderOf_eq_prime_pow (p := p) (n := m - 1) h2 (by rwa [Nat.sub_add_cancel hm])
        rwa [Nat.sub_add_cancel hm] at this

/-! ### Which `S_{z,M}` are cyclic, and inclusions among them -/

/-- The set `S_{z,M} = {qz/b : b ∈ D_M, gcd(q, b) = 1}`. -/
def Sset (r : ℕ) (M : Seq) : Set ℚ :=
  {x | ∃ b : ℕ, 0 < b ∧ (∀ p : Nat.Primes, (b.factorization p.val : ℕ∞) ≤ M p) ∧
    ∃ q : ℤ, q.natAbs.Coprime b ∧ x = (q : ℚ) * r / b}

lemma Sset_eq {r : ℕ} {M : Seq} (hr : 0 < r) (hm : admissible r M) :
    Sset r M = (model r M : Set ℚ) := by
  have R := recover hr hm
  ext x
  have h := (Invariants.sets (group r hr M) x).1
  rw [R.2.1, R.1] at h
  change _ ↔ x ∈ (group r hr M).val
  rw [h]
  constructor
  · rintro ⟨b, hb, hf, q, hq, e⟩
    exact ⟨b, ⟨hb, hf⟩, q, hq, e⟩
  · rintro ⟨b, ⟨hb, hf⟩, q, hq, e⟩
    exact ⟨b, hb, hf, q, hq, e⟩

lemma heights_unique {r r' : ℕ} {M M' : Seq} (hr : 0 < r) (hm : admissible r M) (hr' : 0 < r')
    (hm' : admissible r' M') (h : model r M = model r' M') : M = M' := by
  have e : group r hr M = group r' hr' M' := Subtype.ext h
  rw [← (recover hr hm).2.2, e, (recover hr' hm').2.2]

/-- `x.grp.zoo.rationals-and-pruefer-groups.05.solution` -/
theorem cyclic_criterion :
    (∀ (r : ℕ) (M : Seq), 0 < r → (∀ p : Nat.Primes, p.val ∣ r → M p = 0) →
      ∃ H : AddSubgroup ℚ, (H : Set ℚ) = Sset r M ∧
        (IsAddCyclic H ↔ (∀ p, M p ≠ ⊤) ∧ {p | M p ≠ 0}.Finite) ∧
        ((∀ p, M p ≠ ⊤) → {p | M p ≠ 0}.Finite →
          ∃ d : ℕ, 0 < d ∧ (∀ p : Nat.Primes, (d.factorization p.val : ℕ∞) = M p) ∧
            H = zmultiples ((r : ℚ) / d))) ∧
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      (zmultiples ((a : ℚ) / b) : Set ℚ) = Sset a (fun p => (b.factorization p.val : ℕ∞)) ∧
      (∀ n : ℤ, (n : ℚ) ∈ zmultiples ((a : ℚ) / b) ↔ (a : ℤ) ∣ n) ∧
      ∃ S : Groups, S.val = zmultiples ((a : ℚ) / b) ∧ z S = a ∧ D S = {d | d ∣ b} ∧
        ∀ p : Nat.Primes, heights S p = (b.factorization p.val : ℕ∞)) := by
  have inv : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      ∃ S : Groups, S.val = zmultiples ((a : ℚ) / b) ∧ z S = a ∧ D S = {d | d ∣ b} ∧
        ∀ p : Nat.Primes, heights S p = (b.factorization p.val : ℕ∞) := by
    intro a b ha hb hc
    have R := recover ha (adm_fac hc)
    refine ⟨group a ha (facSeq b), model_fac a hb, R.1, ?_, fun p => congrFun R.2.2 p⟩
    rw [R.2.1]
    ext d
    exact allowed_fac hb
  constructor
  · intro r M hr hm
    have fin : (∀ p, M p ≠ ⊤) → {p | M p ≠ 0}.Finite →
        ∃ d : ℕ, 0 < d ∧ (∀ p : Nat.Primes, (d.factorization p.val : ℕ∞) = M p) ∧
          model r M = zmultiples ((r : ℚ) / d) := by
      intro htop hfin
      classical
      set d := ∏ p ∈ hfin.toFinset, p.val ^ (M p).toNat with hd
      have dpos : 0 < d := Finset.prod_pos fun p _ => pow_pos p.property.pos _
      have fac : ∀ q : Nat.Primes, (d.factorization q.val : ℕ∞) = M q := by
        intro q
        have h : d.factorization q.val = (M q).toNat := by
          rw [hd, Nat.factorization_prod_apply (fun p _ => (pow_pos p.property.pos _).ne')]
          rw [Finset.sum_eq_single q]
          · rw [q.property.factorization_pow, Finsupp.single_eq_same]
          · intro p _ hpq
            rw [p.property.factorization_pow, Finsupp.single_eq_of_ne]
            exact fun e => hpq (Subtype.ext e.symm)
          · intro hq
            have : M q = 0 := by
              by_contra h
              exact hq (hfin.mem_toFinset.2 h)
            simp [this]
        rw [h, ENat.coe_toNat (htop q)]
      refine ⟨d, dpos, fac, ?_⟩
      rw [← model_fac r dpos, show facSeq d = M from funext fac]
    refine ⟨model r M, (Sset_eq hr hm).symm, ⟨?_, ?_⟩, fin⟩
    · intro hc
      obtain ⟨g, hg⟩ := (model r M).isAddCyclic_iff_exists_zmultiples_eq_top.1 hc
      have hrmem : (r : ℚ) ∈ model r M := Classification.base r M
      have g0 : g ≠ 0 := by
        intro e
        rw [← hg, e, zmultiples_zero_eq_bot, mem_bot] at hrmem
        exact hr.ne' (by exact_mod_cast hrmem)
      set a := g.num.natAbs with ha
      set b := g.den with hb
      have apos : 0 < a := Int.natAbs_pos.2 (Rat.num_ne_zero.2 g0)
      have habs : |g| = (a : ℚ) / b := by
        rw [Rat.abs_def, Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast]
      have hz : zmultiples g = zmultiples ((a : ℚ) / b) := by
        rw [← habs]
        rcases abs_choice g with h | h
        · rw [h]
        · rw [h, zmultiples_neg]
      have hmod : model r M = model a (facSeq b) := by
        rw [model_fac a g.den_pos, ← hz, hg]
      have : M = facSeq b := heights_unique hr hm apos (adm_fac g.reduced) hmod
      rw [this]
      refine ⟨fun p => ENat.natCast_ne_top _, ?_⟩
      have : {p : Nat.Primes | facSeq b p ≠ 0} ⊆ Subtype.val ⁻¹' (Set.Iic b) := by
        intro p hp
        by_contra h
        apply hp
        have : ¬ p.val ∣ b := fun d => h (Nat.le_of_dvd g.den_pos d)
        simp [facSeq, Nat.factorization_eq_zero_of_not_dvd this]
      exact ((Set.finite_Iic b).preimage Subtype.val_injective.injOn).subset this
    · rintro ⟨htop, hfin⟩
      obtain ⟨d, _, _, h⟩ := fin htop hfin
      rw [h]
      exact isAddCyclic_zmultiples _
  · intro a b ha hb hc
    have e : (zmultiples ((a : ℚ) / b) : Set ℚ) =
        Sset a (fun p => (b.factorization p.val : ℕ∞)) := by
      rw [← model_fac a hb]
      exact (Sset_eq ha (adm_fac hc)).symm
    refine ⟨e, fun n => ?_, inv a b ha hb hc⟩
    obtain ⟨S, h1, h2, _⟩ := inv a b ha hb hc
    rw [← h1, ← h2]
    exact Invariants.integers S n

lemma mem_model {r : ℕ} {M : Seq} (hr : 0 < r) (x : ℚ) :
    x ∈ model r M ↔ (x / r).den ∈ allowed M := by
  have r0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have one : admissible 1 M := fun p hp => absurd hp p.property.not_dvd_one
  rw [scaling]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mul_div_cancel_left₀ _ r0]
    obtain ⟨_, h, _⟩ := cancel one hy
    exact h
  · intro h
    refine ⟨x / r, ⟨_, h, (x / r).num, ?_⟩, (mul_div_cancel₀ _ r0).symm⟩
    rw [Nat.cast_one, mul_one, Rat.num_div_den]

lemma den_quot {r r' d : ℕ} (hr : 0 < r) (hr' : 0 < r') (hd : 0 < d) (h : r.Coprime d) :
    ((r : ℚ) / d / r').den = d * (r' / r.gcd r') := by
  have g0 : 0 < r.gcd r' := Nat.gcd_pos_of_pos_left _ hr
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left r r'
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right r r'
  have huv : u.Coprime v := by
    have h := Nat.coprime_div_gcd_div_gcd g0
    rwa [Nat.div_eq_of_eq_mul_right g0 hu, Nat.div_eq_of_eq_mul_right g0 hv] at h
  have hud : u.Coprime d := Nat.Coprime.of_dvd_left ⟨_, by rw [mul_comm]; exact hu⟩ h
  have vpos : 0 < v := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at hv; omega
  have q : r' / r.gcd r' = v := Nat.div_eq_of_eq_mul_right g0 hv
  have eq : (r : ℚ) / d / r' = ((u : ℤ) : ℚ) / ((d * v : ℕ) : ℤ) := by
    have c1 : (r : ℚ) = (r.gcd r' : ℕ) * u := by exact_mod_cast hu
    have c2 : (r' : ℚ) = (r.gcd r' : ℕ) * v := by exact_mod_cast hv
    have n1 : ((r.gcd r' : ℕ) : ℚ) ≠ 0 := by exact_mod_cast g0.ne'
    have n2 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have n3 : (v : ℚ) ≠ 0 := by exact_mod_cast vpos.ne'
    generalize r.gcd r' = g at c1 c2 n1
    rw [c1, c2]
    push_cast
    field_simp
  have := Rat.den_div_eq_of_coprime (a := (u : ℤ)) (b := ((d * v : ℕ) : ℤ))
    (by exact_mod_cast Nat.mul_pos hd vpos) (by
      simpa only [Int.natAbs_natCast] using hud.mul_right huv)
  rw [q, eq]
  exact_mod_cast this

lemma inclusion {r r' : ℕ} {M M' : Seq} (hr : 0 < r) (hm : admissible r M) (hr' : 0 < r')
    (hm' : admissible r' M') :
    Sset r M ⊆ Sset r' M' ↔
      ∀ p : Nat.Primes, M p + (r'.factorization p.val : ℕ∞) ≤
        M' p + (r.factorization p.val : ℕ∞) := by
  rw [Sset_eq hr hm, Sset_eq hr' hm', SetLike.coe_subset_coe]
  have gens : model r M ≤ model r' M' ↔ ∀ d ∈ allowed M, (r : ℚ) / d ∈ model r' M' := by
    constructor
    · intro h d hd
      exact h ⟨d, hd, 1, by simp⟩
    · rintro h x ⟨d, hd, a, rfl⟩
      have := (model r' M').zsmul_mem (h d hd) a
      rwa [zsmul_eq_mul, ← mul_div_assoc] at this
  have g0 : r.gcd r' ≠ 0 := (Nat.gcd_pos_of_pos_left _ hr).ne'
  have q0 : r' / r.gcd r' ≠ 0 :=
    (Nat.div_pos (Nat.gcd_le_right _ hr') (Nat.pos_of_ne_zero g0)).ne'
  have relp : ∀ d ∈ allowed M, r.Coprime d := fun d hd => Classification.relprime hm hd
  have one : ∀ d ∈ allowed M, ((r : ℚ) / d ∈ model r' M' ↔
      ∀ p : Nat.Primes, ((d.factorization p.val + (r'.factorization p.val -
        min (r.factorization p.val) (r'.factorization p.val)) : ℕ) : ℕ∞) ≤ M' p) := by
    intro d hd
    rw [mem_model hr', den_quot hr hr' hd.1 (relp d hd)]
    have fac : ∀ p : ℕ, (d * (r' / r.gcd r')).factorization p =
        d.factorization p + (r'.factorization p -
          min (r.factorization p) (r'.factorization p)) := by
      intro p
      rw [Nat.factorization_mul hd.1.ne' q0, Finsupp.add_apply,
        Nat.factorization_div (Nat.gcd_dvd_right r r'), Finsupp.tsub_apply,
        Nat.factorization_gcd hr.ne' hr'.ne', Finsupp.inf_apply]
    constructor
    · intro h p
      rw [← fac]; exact h.2 p
    · intro h
      refine ⟨Nat.mul_pos hd.1 (Nat.pos_of_ne_zero q0), fun p => ?_⟩
      rw [fac]; exact h p
  rw [gens]
  constructor
  · intro h p
    by_cases hp : p.val ∣ r
    · have h1 := (one 1 (Classification.okOne M)).1 (h 1 (Classification.okOne M)) p
      rw [hm p hp, zero_add]
      refine le_trans ?_ (add_le_add_left h1 _)
      rw [← Nat.cast_add, ENat.natCast_le_natCast]
      simp only [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
      omega
    · have vr : r.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd hp
      rw [vr, Nat.cast_zero, add_zero]
      have all : ∀ k : ℕ, (k : ℕ∞) ≤ M p → ((k + r'.factorization p.val : ℕ) : ℕ∞) ≤ M' p := by
        intro k hk
        have hd := (Classification.okPow M p k).2 hk
        have h1 := (one _ hd).1 (h _ hd) p
        simpa [p.property.factorization_pow, vr] using h1
      cases hM : M p with
      | top =>
        cases hM' : M' p with
        | top => exact le_top
        | coe n =>
          have h1 := all (n + 1) (by rw [hM]; exact le_top)
          rw [hM', ENat.natCast_le_natCast] at h1
          omega
      | coe k =>
        rw [← Nat.cast_add]
        exact all k (by rw [hM])
  · intro h d hd
    rw [one d hd]
    intro p
    by_cases hp : p.val ∣ r
    · have md : d.factorization p.val = 0 := by
        have h1 := hd.2 p
        rw [hm p hp] at h1
        exact Nat.le_zero.1 (by exact_mod_cast h1)
      have h1 := h p
      rw [hm p hp, zero_add] at h1
      rw [md, zero_add]
      cases hM' : M' p with
      | top => exact le_top
      | coe n =>
        rw [hM', ← Nat.cast_add, ENat.natCast_le_natCast] at h1
        rw [ENat.natCast_le_natCast]
        omega
    · have vr : r.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd hp
      have h1 := h p
      rw [vr, Nat.cast_zero, add_zero] at h1
      rw [vr, Nat.zero_min, Nat.sub_zero, Nat.cast_add]
      exact le_trans (add_le_add_left (hd.2 p) _) h1

/-- `x.grp.zoo.rationals-and-pruefer-groups.06.solution` -/
theorem inclusion_criterion :
    -- (c)
    (∀ (r r' : ℕ) (M M' : Seq), 0 < r → (∀ p : Nat.Primes, p.val ∣ r → M p = 0) →
      0 < r' → (∀ p : Nat.Primes, p.val ∣ r' → M' p = 0) →
      (Sset r M ⊆ Sset r' M' ↔ ∀ p : Nat.Primes,
        M p + (r'.factorization p.val : ℕ∞) ≤ M' p + (r.factorization p.val : ℕ∞))) ∧
    -- (a)
    (∀ (r : ℕ) (M M' : Seq), 0 < r → (∀ p : Nat.Primes, p.val ∣ r → M p = 0) →
      (∀ p : Nat.Primes, p.val ∣ r → M' p = 0) →
      (Sset r M ⊆ Sset r M' ↔ ∀ p, M p ≤ M' p)) ∧
    -- (b)
    (∀ (r r' : ℕ) (M : Seq), 0 < r → 0 < r' → (∀ p : Nat.Primes, p.val ∣ r → M p = 0) →
      (∀ p : Nat.Primes, p.val ∣ r' → M p = 0) → (Sset r M ⊆ Sset r' M ↔ r' ∣ r)) ∧
    -- the test
    (Sset 2 (fun _ => 0) = (zmultiples (2 : ℚ) : Set ℚ) ∧
      Sset 1 (fun p => if p.val = 2 then 1 else 0) = (zmultiples (1/2 : ℚ) : Set ℚ) ∧
      (zmultiples (2 : ℚ) : Set ℚ) ⊆ (zmultiples (1/2 : ℚ) : Set ℚ) ∧
      ¬ (zmultiples (1/2 : ℚ) : Set ℚ) ⊆ (zmultiples (2 : ℚ) : Set ℚ)) := by
  refine ⟨fun r r' M M' hr hm hr' hm' => inclusion hr hm hr' hm', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r M M' hr hm hm'
    rw [inclusion hr hm hr hm']
    exact forall_congr' fun p => ENat.add_le_add_iff_right (ENat.natCast_ne_top _)
  · intro r r' M hr hr' hm hm'
    rw [inclusion hr hm hr' hm', ← Nat.factorization_le_iff_dvd hr'.ne' hr.ne']
    constructor
    · intro h p
      by_cases hp : p.Prime
      · have h1 := h ⟨p, hp⟩
        cases hM : M ⟨p, hp⟩ with
        | top =>
          have : ¬ p ∣ r' := fun d => by
            have := hm' ⟨p, hp⟩ d
            rw [hM] at this
            exact ENat.top_ne_zero this
          simp [Nat.factorization_eq_zero_of_not_dvd this]
        | coe k =>
          rw [hM] at h1
          exact ENat.natCast_le_natCast.1
            ((ENat.add_le_add_iff_left (ENat.natCast_ne_top k)).1 h1)
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    · intro h p
      exact add_le_add_right (ENat.natCast_le_natCast.2 (h p.val)) _
  · have f1 : (fun _ => 0 : Seq) = facSeq 1 := by
      funext p; simp [facSeq]
    rw [Sset_eq (by norm_num) (fun _ _ => rfl), f1, model_fac 2 one_pos]
    norm_num
  · have f2 : (fun p => if p.val = 2 then 1 else 0 : Seq) = facSeq 2 := by
      funext p
      simp only [facSeq, Nat.prime_two.factorization, Finsupp.single_apply, eq_comm]
      split <;> simp
    rw [f2, Sset_eq one_pos (adm_fac (by decide)), model_fac 1 two_pos]
    norm_num
  · rw [SetLike.coe_subset_coe, zmultiples_le]
    exact mem_zmultiples_iff.2 ⟨4, by norm_num⟩
  · rw [SetLike.coe_subset_coe, zmultiples_le]
    intro h
    obtain ⟨k, hk⟩ := mem_zmultiples_iff.1 h
    rw [zsmul_eq_mul] at hk
    have : 4 * k = 1 := by exact_mod_cast (show (4 * k : ℚ) = 1 by linarith)
    omega

end Arche.Lessons.Sol.L8.B27
