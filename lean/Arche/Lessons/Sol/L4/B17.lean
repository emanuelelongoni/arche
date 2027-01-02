import Arche.Lessons.Astra.LinearPslSimple1.Exceptional
import Arche.Lessons.Astra.LinearTransvections1.Perfect
import Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Solvable
import Arche.Lessons.Astra.LinearBorelAndBruhat2.Parabolic
import Arche.Lessons.Astra.LinearBorelAndBruhat2.Normal
import Arche.Lessons.Astra.LinearBorelAndBruhat1.BN
import Arche.Lessons.Astra.LinearBorelAndBruhat1.Flags
import Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Det
import Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Triangular
import Arche.Lessons.CertFour.LinBasics.OrderByBases
import Arche.Lessons.CertFour.LinBasics.OrderSLByIndex

/-!
Certificates for worked solutions on the Borel subgroup, parabolic subgroups, centres and
projective groups.
-/

namespace Arche.Lessons.Sol.L4.B17

open Matrix Equiv Subgroup
open Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.Astra.LinearBorelAndBruhat1
open Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat
open Arche.Lessons.Astra.LinearBorelAndBruhat2
open Arche.Lessons.Astra.LinearBorelAndBruhat2.Parabolic (par s W indices)
open scoped MatrixGroups

/-! ### Exercise 4 of centres: the missing equation -/

/-- x.grp.linear.centres-and-projective-groups.04.solution -/
theorem missing_equation {F : Type*} [Field F] {n : ℕ} (g : GL (Fin n) F)
    (lam : (Fin n → F) → F) (hlam : ∀ v : Fin n → F, v ≠ 0 → g.val *ᵥ v = lam v • v)
    (u v : Fin n → F) (huv : LinearIndependent F ![u, v]) :
    u + v ≠ 0 ∧ (lam (u + v) - lam u) • u + (lam (u + v) - lam v) • v = 0 ∧
      lam u = lam (u + v) ∧ lam (u + v) = lam v := by
  rw [LinearIndependent.pair_iff] at huv
  have hu : u ≠ 0 := by
    intro h
    have := huv 1 0 (by simp [h])
    exact one_ne_zero this.1
  have hv : v ≠ 0 := by
    intro h
    have := huv 0 1 (by simp [h])
    exact one_ne_zero this.2
  have hs : u + v ≠ 0 := by
    intro h
    have := huv 1 1 (by simpa using h)
    exact one_ne_zero this.1
  have e : (lam (u + v) - lam u) • u + (lam (u + v) - lam v) • v = 0 := by
    have h1 := hlam (u + v) hs
    rw [mulVec_add, hlam u hu, hlam v hv] at h1
    rw [sub_smul, sub_smul, sub_add_sub_comm, ← smul_add, ← h1, sub_self]
  have z := huv _ _ e
  exact ⟨hs, e, (sub_eq_zero.mp z.1).symm, sub_eq_zero.mp z.2⟩

/-! ### The centre of `SL_n` over `ℝ`, `ℚ`, `ℂ` -/

lemma center_SL {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n) (A : SpecialLinearGroup (Fin n) F) :
    A ∈ center (SpecialLinearGroup (Fin n) F) ↔ ∃ a : F, a ^ n = 1 ∧ A.val = a • 1 := by
  rw [← (Arche.Lessons.CertFour.LinBasics.Centre.byTransvections F n hn).2.1.1 A.val]
  constructor
  · intro h; exact ⟨A, h, rfl⟩
  · rintro ⟨B, hB, e⟩
    exact (Subtype.ext e : B = A) ▸ hB

lemma ordered_center {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}
    (hn : 1 ≤ n) (A : SpecialLinearGroup (Fin n) F) :
    A ∈ center (SpecialLinearGroup (Fin n) F) ↔ A.val = 1 ∨ (Even n ∧ A.val = -1) := by
  rw [center_SL hn]
  constructor
  · rintro ⟨a, ha, e⟩
    have habs : |a| = 1 := by
      have : |a| ^ n = 1 := by rw [← abs_pow, ha, abs_one]
      exact (pow_eq_one_iff_of_nonneg (abs_nonneg a) (by omega)).mp this
    rcases (abs_eq (zero_le_one)).mp habs with h | h
    · left; rw [e, h, one_smul]
    · right
      subst h
      refine ⟨?_, by rw [e, neg_one_smul]⟩
      exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp ha
  · rintro (h | ⟨he, h⟩)
    · exact ⟨1, one_pow n, by rw [h, one_smul]⟩
    · exact ⟨-1, he.neg_one_pow, by rw [h, neg_one_smul]⟩

lemma complex_center (n : ℕ) (hn : 1 ≤ n) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    (∀ A : SpecialLinearGroup (Fin n) ℂ, A ∈ center (SpecialLinearGroup (Fin n) ℂ) ↔
      ∃ k < n, A.val = Complex.exp (2 * Real.pi * Complex.I * k / n) • 1) ∧
    (∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I * k / n) = ζ ^ k) ∧
    Nat.card (center (SpecialLinearGroup (Fin n) ℂ)) = n ∧
    (∃ z : SpecialLinearGroup (Fin n) ℂ, z.val = ζ • 1 ∧
      zpowers z = center (SpecialLinearGroup (Fin n) ℂ)) := by
  intro ζ
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  have prim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  have pw : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I * k / n) = ζ ^ k := by
    intro k
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  have crit : ∀ A : SpecialLinearGroup (Fin n) ℂ, A ∈ center (SpecialLinearGroup (Fin n) ℂ) ↔
      ∃ k < n, A.val = ζ ^ k • 1 := by
    intro A
    rw [center_SL hn]
    constructor
    · rintro ⟨a, ha, e⟩
      obtain ⟨k, hk, h⟩ := prim.eq_pow_of_pow_eq_one ha
      exact ⟨k, hk, by rw [e, h]⟩
    · rintro ⟨k, _, e⟩
      exact ⟨ζ ^ k, by rw [← pow_mul, mul_comm, pow_mul, prim.pow_eq_one, one_pow], e⟩
  have hdet : (ζ • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 1 := by
    rw [det_smul, det_one, mul_one, Fintype.card_fin, prim.pow_eq_one]
  obtain ⟨z, hz⟩ : ∃ z : SpecialLinearGroup (Fin n) ℂ, z.val = ζ • 1 := ⟨⟨ζ • 1, hdet⟩, rfl⟩
  have zpow : ∀ k : ℕ, (z ^ k).val = ζ ^ k • 1 := by
    intro k
    refine (Matrix.SpecialLinearGroup.coe_pow z k).trans ?_
    have h : (z : Matrix (Fin n) (Fin n) ℂ) = ζ • 1 := hz
    rw [h, smul_pow, one_pow]
  have gen : zpowers z = center (SpecialLinearGroup (Fin n) ℂ) := by
    apply le_antisymm
    · rw [zpowers_le]
      have e : ζ ^ (1 % n) = ζ := by
        have := pow_mod_orderOf ζ 1
        rwa [← prim.eq_orderOf, pow_one] at this
      exact (crit z).mpr ⟨1 % n, Nat.mod_lt _ (by omega), by rw [e]; exact hz⟩
    · intro A hA
      obtain ⟨k, _, e⟩ := (crit A).mp hA
      have : A = z ^ k := Subtype.ext (by rw [e, zpow])
      rw [this]
      exact pow_mem (mem_zpowers z) k
  have ord : orderOf z = n := by
    have key : ∀ k : ℕ, z ^ k = 1 ↔ ζ ^ k = 1 := by
      intro k
      constructor
      · intro h
        have := congrArg (fun A : SpecialLinearGroup (Fin n) ℂ => A.val ⟨0, by omega⟩ ⟨0, by omega⟩) h
        simpa [zpow] using this
      · intro h
        exact Subtype.ext (by rw [zpow, h, one_smul]; rfl)
    have : orderOf z = orderOf ζ := orderOf_eq_orderOf_iff.mpr key
    rw [this, ← prim.eq_orderOf]
  refine ⟨fun A => ?_, pw, ?_, z, hz, gen⟩
  · simp only [pw]; exact crit A
  · rw [← gen, Nat.card_zpowers, ord]

/-- x.grp.linear.centres-and-projective-groups.02.solution -/
theorem centres_R_Q_C (n : ℕ) (hn : 1 ≤ n) :
    (∀ A : SpecialLinearGroup (Fin n) ℝ, A ∈ center (SpecialLinearGroup (Fin n) ℝ) ↔
      A.val = 1 ∨ (Even n ∧ A.val = -1)) ∧
    (∀ A : SpecialLinearGroup (Fin n) ℚ, A ∈ center (SpecialLinearGroup (Fin n) ℚ) ↔
      A.val = 1 ∨ (Even n ∧ A.val = -1)) ∧
    (∀ A : SpecialLinearGroup (Fin n) ℂ, A ∈ center (SpecialLinearGroup (Fin n) ℂ) ↔
      ∃ k < n, A.val = Complex.exp (2 * Real.pi * Complex.I * k / n) • 1) ∧
    Nat.card (center (SpecialLinearGroup (Fin n) ℂ)) = n ∧
    (∃ z : SpecialLinearGroup (Fin n) ℂ,
      z.val = Complex.exp (2 * Real.pi * Complex.I / n) • 1 ∧
      zpowers z = center (SpecialLinearGroup (Fin n) ℂ)) := by
  obtain ⟨a, -, b, c⟩ := complex_center n hn
  exact ⟨ordered_center hn, ordered_center hn, a, b, c⟩

/-! ### The table of orders -/

lemma card_quotient_center (G : Type*) [Group G] [Finite G] :
    Nat.card (G ⧸ center G) * Nat.card (center G) = Nat.card G :=
  (card_eq_card_quotient_mul_card_subgroup (center G)).symm

lemma row {F : Type*} [Field F] {n q o z d g l : ℕ} (hF : Nat.card F = q) (hq : 1 < q)
    (hn : 1 ≤ n) (ho : ∏ i ∈ Finset.range n, (q ^ n - q ^ i) = o) (hz : q - 1 = z)
    (hd : Nat.gcd n (q - 1) = d) (hg : o / z = g) (hl : o / z / d = l) :
    Nat.card (GL (Fin n) F) = o ∧ Nat.card (center (GL (Fin n) F)) = z ∧
    Nat.card (center (SpecialLinearGroup (Fin n) F)) = d ∧
    Nat.card (GL (Fin n) F ⧸ center (GL (Fin n) F)) = g ∧
    Nat.card (SpecialLinearGroup (Fin n) F ⧸ center (SpecialLinearGroup (Fin n) F)) = l := by
  have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
  have C := Arche.Lessons.CertFour.LinBasics.Centre.byTransvections F n hn
  have O := Arche.Lessons.CertFour.LinBasics.OrderByBases.order F n
  have S := Arche.Lessons.CertFour.LinBasics.OrderSLByIndex.order F n hn
  have h1 : Nat.card (GL (Fin n) F) = o := by rw [O.1, hF, ho]
  have h2 : Nat.card (center (GL (Fin n) F)) = z := by
    obtain ⟨e, -⟩ := C.1.2
    rw [Nat.card_congr e.toEquiv, Nat.card_units, hF, hz]
  have h3 : Nat.card (center (SpecialLinearGroup (Fin n) F)) = d := by
    rw [(C.2.2 this).2, hF, hd]
  have zpos : 0 < z := by omega
  have dpos : 0 < d := hd ▸ Nat.gcd_pos_of_pos_right _ (by omega)
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · have := card_quotient_center (GL (Fin n) F)
    rw [h1, h2] at this
    rw [← hg, ← this, Nat.mul_div_cancel _ zpos]
  · have := card_quotient_center (SpecialLinearGroup (Fin n) F)
    have s := S.2.1
    rw [h1, hF, hz] at s
    rw [s, h3] at this
    rw [← hl, ← this, Nat.mul_div_cancel _ dpos]

/-- The five orders in one row of the table. -/
def Row (F : Type*) [Field F] (n o z d g l : ℕ) : Prop :=
  Nat.card (GL (Fin n) F) = o ∧ Nat.card (center (GL (Fin n) F)) = z ∧
    Nat.card (center (SpecialLinearGroup (Fin n) F)) = d ∧
    Nat.card (GL (Fin n) F ⧸ center (GL (Fin n) F)) = g ∧
    Nat.card (SpecialLinearGroup (Fin n) F ⧸ center (SpecialLinearGroup (Fin n) F)) = l

/-- x.grp.linear.centres-and-projective-groups.01.solution -/
theorem table :
    (∀ (F : Type*) [Field F], Nat.card F = 2 → Row F 2 6 1 1 6 6) ∧
    (∀ (F : Type*) [Field F], Nat.card F = 3 → Row F 2 48 2 2 24 12) ∧
    (∀ (F : Type*) [Field F], Nat.card F = 4 → Row F 2 180 3 1 60 60) ∧
    (∀ (F : Type*) [Field F], Nat.card F = 5 → Row F 2 480 4 2 120 60) ∧
    (∀ (F : Type*) [Field F], Nat.card F = 2 → Row F 3 168 1 1 168 168) ∧
    (∀ (F : Type*) [Field F], Nat.card F = 3 → Row F 3 11232 2 1 5616 5616) ∧
    (∀ (F : Type*) [Field F], Nat.card F = 4 → Row F 3 181440 3 3 60480 20160) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro F _ h <;>
    exact row h (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide) (by norm_num)
      (by norm_num)

/-! ### True or false -/

open Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1

lemma index_img (F : Type*) [Field F] (q n : ℕ) (h : Nat.card F = q) (hq : 1 < q) (hn : 1 ≤ n) :
    (Det.img F n).index = n.gcd (q - 1) := by
  have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
  rw [((Det.certificate F n hn).2.2.2.2.2.2.2.2.2 this).2, h]

lemma card_center_SL (F : Type*) [Field F] (q n : ℕ) (h : Nat.card F = q) (hq : 1 < q)
    (hn : 1 ≤ n) : Nat.card (center (SpecialLinearGroup (Fin n) F)) = n.gcd (q - 1) := by
  have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
  rw [((Arche.Lessons.CertFour.LinBasics.Centre.byTransvections F n hn).2.2 this).2, h]

/-- x.grp.linear.centres-and-projective-groups.03.solution -/
theorem true_false :
    -- (a) true
    (∀ (F : Type*) [Field F], Nat.card F = 8 →
      Det.img F 2 = ⊤ ∧ (Det.img F 2).index = 1 ∧ Nat.card (Det.img F 2) = 504 ∧
      Nat.card (Det.PGL F 2) = 504) ∧
    -- (b) false
    (∀ (F : Type*) [Field F], Nat.card F = 7 → (Det.img F 3).index = 3 ∧ Det.img F 3 ≠ ⊤) ∧
    -- (c) true
    (∀ (F : Type*) [Field F], Nat.card F = 5 → Function.Bijective
      (QuotientGroup.mk' (center (SpecialLinearGroup (Fin 3) F)))) ∧
    -- (d) false
    (∀ (F : Type*) [Field F], Nat.card F = 5 → (Det.img F 4).index = 4 ∧ (Det.img F 4).index ≠ 2) ∧
    -- (e) true
    (∀ (F : Type*) [Field F], Nat.card F = 4 →
      Function.Bijective (Det.res F 2) ∧ Nat.card (SpecialLinearGroup (Fin 2) F) = 60 ∧
      Nat.card (Det.PGL F 2) = 60 ∧
      Nonempty (SpecialLinearGroup (Fin 2) F ≃* Det.PGL F 2)) ∧
    -- (f) false
    (∀ (F : Type*) [Field F], Nat.card F = 5 →
      Nat.card (center (SpecialLinearGroup (Fin 2) F)) = 2 ∧ center (Det.PGL F 2) = ⊥ ∧
      ¬ Nonempty (SpecialLinearGroup (Fin 2) F ≃* Det.PGL F 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ h
    have i1 : (Det.img F 2).index = 1 := by
      rw [index_img F 8 2 h (by norm_num) (by norm_num)]; decide
    have top := index_eq_one.mp i1
    have r : Nat.card (Det.PGL F 2) = 504 :=
      (row (n := 2) (o := 3528) (z := 7) (d := 1) (g := 504) (l := 504) h (by norm_num)
        (by norm_num) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num)).2.2.2.1
    exact ⟨top, i1, by rw [top, card_top, r], r⟩
  · intro F _ h
    have i3 : (Det.img F 3).index = 3 := by
      rw [index_img F 7 3 h (by norm_num) (by norm_num)]; decide
    refine ⟨i3, fun t => ?_⟩
    rw [t, index_top] at i3
    omega
  · intro F _ h
    have c : center (SpecialLinearGroup (Fin 3) F) = ⊥ := by
      apply eq_bot_of_card_eq
      rw [card_center_SL F 5 3 h (by norm_num) (by norm_num)]; decide
    refine ⟨?_, QuotientGroup.mk'_surjective _⟩
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk']
    exact c
  · intro F _ h
    have i4 : (Det.img F 4).index = 4 := by
      rw [index_img F 5 4 h (by norm_num) (by norm_num)]; decide
    exact ⟨i4, by omega⟩
  · intro F _ h
    have c : center (SpecialLinearGroup (Fin 2) F) = ⊥ := by
      apply eq_bot_of_card_eq
      rw [card_center_SL F 4 2 h (by norm_num) (by norm_num)]; decide
    have inj : Function.Injective (Det.res F 2) := by
      rw [← MonoidHom.ker_eq_bot_iff, Det.kernel F 2 (by norm_num)]
      exact c
    have surj : Function.Surjective (Det.res F 2) := by
      rw [← MonoidHom.range_eq_top]
      apply index_eq_one.mp
      rw [index_img F 4 2 h (by norm_num) (by norm_num)]; decide
    have s60 : Nat.card (SpecialLinearGroup (Fin 2) F) = 60 := by
      have r := (row (n := 2) (o := 180) (z := 3) (d := 1) (g := 60) (l := 60) h (by norm_num)
        (by norm_num) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num)).2.2.2.2
      rw [c] at r
      rw [← r]
      exact Nat.card_congr (QuotientGroup.quotientBot (G := SpecialLinearGroup (Fin 2) F)).symm.toEquiv
    have p60 : Nat.card (Det.PGL F 2) = 60 := by
      rw [← s60]
      exact (Nat.card_congr (Equiv.ofBijective _ ⟨inj, surj⟩)).symm
    exact ⟨⟨inj, surj⟩, s60, p60, ⟨MulEquiv.ofBijective _ ⟨inj, surj⟩⟩⟩
  · intro F _ h
    have c2 : Nat.card (center (SpecialLinearGroup (Fin 2) F)) = 2 := by
      rw [card_center_SL F 5 2 h (by norm_num) (by norm_num)]; decide
    have c1 : center (Det.PGL F 2) = ⊥ :=
      (Triangular.certificate F 2 (by norm_num)).2.1
    refine ⟨c2, c1, ?_⟩
    rintro ⟨e⟩
    have c3 : center (SpecialLinearGroup (Fin 2) F) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have : e x ∈ center (Det.PGL F 2) := by
        rw [mem_center_iff]
        intro y
        have := congrArg e (mem_center_iff.mp hx (e.symm y))
        simpa using this
      rw [c1, mem_bot] at this
      exact mem_bot.mpr (e.injective (by rw [this, map_one]))
    rw [c3, card_bot] at c2
    omega

/-! ### Exercise 19 -/

section
variable {F : Type*} [Field F] {n : ℕ}

lemma cell_one : cell F (1 : Perm (Fin n)) = (B F n : Set (GL (Fin n) F)) := by
  ext g
  constructor
  · rintro ⟨b, hb, c, hc, rfl⟩
    rw [map_one, mul_one]
    exact (B F n).mul_mem hb hc
  · intro hg
    exact ⟨g, hg, 1, one_mem _, by simp⟩

lemma closure_one (i : Fin n) (w : Perm (Fin (n+1))) (h : w ∈ W {i}) : w = 1 ∨ w = s i := by
  have h' : w ∈ Subgroup.closure {s i} := by simpa [W] using h
  refine Subgroup.closure_induction (p := fun x _ => x = 1 ∨ x = s i) ?_ (Or.inl rfl) ?_ ?_ h'
  · intro x hx; exact Or.inr hx
  · rintro x y _ _ (rfl | rfl) (rfl | rfl)
    · simp
    · simp
    · simp
    · left; exact swap_mul_self _ _
  · rintro x _ (rfl | rfl)
    · simp
    · right; exact swap_inv _ _

lemma par_single (i : Fin n) : (par F {i} : Set (GL (Fin (n+1)) F)) =
    (B F (n+1) : Set (GL (Fin (n+1)) F)) ∪ cell F (s i) := by
  rw [Parabolic.cells]
  ext g
  simp only [Set.mem_iUnion, Set.mem_union, ← cell_one]
  constructor
  · rintro ⟨w, hw, h⟩
    rcases closure_one i w hw with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨1, one_mem _, h⟩
    · exact ⟨s i, Subgroup.subset_closure ⟨i, rfl, rfl⟩, h⟩

/-- x.grp.linear.borel-and-bruhat.19.solution -/
theorem union_is_subgroup (F : Type*) [Field F] (n : ℕ) (w : Perm (Fin (n+1))) (hw : w ≠ 1) :
    (∃ H : Subgroup (GL (Fin (n+1)) F), (H : Set (GL (Fin (n+1)) F)) =
      (B F (n+1) : Set (GL (Fin (n+1)) F)) ∪ cell F w) ↔
    ∃ i : Fin n, w = swap i.castSucc i.succ := by
  constructor
  · rintro ⟨H, hH⟩
    have hb : B F (n+1) ≤ H := fun g hg => by
      rw [← SetLike.mem_coe, hH]; exact Or.inl hg
    have hPw : P F w ∈ H := by
      rw [← SetLike.mem_coe, hH]; exact Or.inr (BN.rep F w)
    have hne : (indices H).Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      intro e
      have := Parabolic.classify hb
      rw [e, Parabolic.empty] at this
      rw [← this, ← SetLike.mem_coe, ← cell_one] at hPw
      exact hw ((Bruhat.partition (P F w)).unique (BN.rep F w) hPw)
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, ?_⟩
    have h : P F (s i) ∈ (H : Set (GL (Fin (n+1)) F)) := hi
    rw [hH, ← cell_one] at h
    rcases h with h | h
    · have e : s i = 1 := (Bruhat.partition (P F (s i))).unique (BN.rep F _) h
      have := congrArg (fun σ : Perm (Fin (n+1)) => σ i.castSucc) e
      simp [s] at this
      exact absurd (congrArg Fin.val this) (by simp)
    · exact ((Bruhat.partition (P F (s i))).unique h (BN.rep F _))
  · rintro ⟨i, rfl⟩
    exact ⟨par F {i}, par_single i⟩

end

/-! ### Exercise 21 -/

section
variable {F : Type*} [Field F] {n : ℕ}
local notation "GG" => GL (Fin (n+1)) F

lemma mem_conj {G : Type*} [Group G] (g x : G) (H : Subgroup G) :
    x ∈ H.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ H := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

lemma map_conj_mul {G : Type*} [Group G] (g h : G) (H : Subgroup G) :
    H.map (MulAut.conj (g * h)).toMonoidHom =
      (H.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom := by
  rw [Subgroup.map_map, map_mul]
  rfl

lemma map_conj_self {G : Type*} [Group G] {g : G} {H : Subgroup G} (h : g ∈ H) :
    H.map (MulAut.conj g).toMonoidHom = H := by
  ext x
  rw [mem_conj]
  constructor
  · intro hx
    have := H.mul_mem (H.mul_mem h hx) (H.inv_mem h)
    simpa [mul_assoc] using this
  · intro hx
    exact H.mul_mem (H.mul_mem (H.inv_mem h) hx) h

lemma perm_claim (J K : Set (Fin n)) (w : Perm (Fin (n+1)))
    (h : (par F J).map (MulAut.conj (P F w)).toMonoidHom = par F K) :
    J = K ∧ P F w ∈ par F K := by
  induction w using (measure CertFour.PermSign.Shared.inv).wf.induction with
  | h w ih =>
    by_cases e : w = 1
    · subst e
      rw [map_one] at h ⊢
      rw [map_conj_self (one_mem _)] at h
      refine ⟨?_, one_mem _⟩
      rw [← Parabolic.index_par (F := F) J, h, Parabolic.index_par]
    obtain ⟨a, b, he, d⟩ :=
      CertFour.PermSign.AdjacentLength.exists_descent (inv_ne_one.mpr e)
    let i : Fin n := ⟨a.val, by omega⟩
    have h1 : a = i.castSucc := rfl
    have h2 : b = i.succ := Fin.ext he
    rw [h1, h2] at d
    have ac : w⁻¹ i.succ < w⁻¹ i.castSucc := d
    have mem : GeneralLinearGroup.transvection i.succ i.castSucc
        (Fin.castSucc_lt_succ (i := i)).ne' (1 : F) ∈ par F K := by
      rw [← h, mem_conj]
      have mv := BN.move (F := F) (i := i.succ) (j := i.castSucc)
        (Fin.castSucc_lt_succ (i := i)).ne' 1 w
      rw [mul_assoc, mv, ← mul_assoc, inv_mul_cancel, one_mul]
      exact Parabolic.contains J (BN.upper ac 1)
    have hi : i ∈ K := by
      by_contra hi
      have := (Parabolic.cut _ _).mp (mem i hi) i.succ i.castSucc le_rfl (by simp)
      have ent : (Matrix.transvection i.succ i.castSucc (1 : F)) i.succ i.castSucc = 1 := by
        simp [Matrix.transvection, (Fin.castSucc_lt_succ (i := i)).ne']
      exact one_ne_zero (ent.symm.trans this)
    have hs : P F (s i) ∈ par F K := (Parabolic.reflection K i).mpr hi
    have small : CertFour.PermSign.Shared.inv (s i * w) < CertFour.PermSign.Shared.inv w := by
      have t := (Shared.step w (i := i.castSucc) (j := i.succ) rfl).2 d
      exact t ▸ Nat.lt_succ_self _
    have h' : (par F J).map (MulAut.conj (P F (s i * w))).toMonoidHom = par F K := by
      rw [P_mul, map_conj_mul, h, map_conj_self hs]
    obtain ⟨jk, hm⟩ := ih (s i * w) small h'
    refine ⟨jk, ?_⟩
    have hw : w = s i * (s i * w) := by rw [← mul_assoc, s, Equiv.swap_mul_self, one_mul]
    rw [hw, P_mul]
    exact mul_mem hs hm

lemma conj_par (J K : Set (Fin n)) (g : GG)
    (h : (par F J).map (MulAut.conj g).toMonoidHom = par F K) : J = K ∧ g ∈ par F J := by
  obtain ⟨w, hw, -⟩ := Bruhat.partition g
  obtain ⟨b, hb, c, hc, rfl⟩ := hw
  have hbJ : ∀ L : Set (Fin n), b ∈ par F L := fun L => Parabolic.contains L hb
  have hcJ : ∀ L : Set (Fin n), c ∈ par F L := fun L => Parabolic.contains L hc
  have h' : (par F J).map (MulAut.conj (P F w)).toMonoidHom = par F K := by
    rw [map_conj_mul, map_conj_mul, map_conj_self (hcJ J)] at h
    have := congrArg (fun H : Subgroup GG => H.map (MulAut.conj b⁻¹).toMonoidHom) h
    beta_reduce at this
    rw [← map_conj_mul, inv_mul_cancel, map_conj_self (one_mem _),
      map_conj_self ((par F K).inv_mem (hbJ K))] at this
    exact this
  obtain ⟨jk, hm⟩ := perm_claim J K w h'
  subst jk
  exact ⟨rfl, mul_mem (mul_mem (hbJ J) hm) (hcJ J)⟩

lemma normalizer_par (J : Set (Fin n)) : normalizer (par F J : Set GG) = par F J := by
  refine le_antisymm (fun g hg => ?_) le_normalizer
  refine (conj_par J J g ?_).2
  ext x
  rw [mem_conj]
  have := Subgroup.mem_normalizer_iff.mp (inv_mem hg) x
  rw [inv_inv] at this
  exact this.symm

lemma card_conjugates (J : Set (Fin n)) :
    Nat.card {H : Subgroup GG // ∃ g : GG, H = (par F J).map (MulAut.conj g).toMonoidHom} =
      (par F J).index := by
  have eq_iff : ∀ a b : GG, (par F J).map (MulAut.conj a).toMonoidHom =
      (par F J).map (MulAut.conj b).toMonoidHom ↔ a⁻¹ * b ∈ par F J := by
    intro a b
    constructor
    · intro h
      refine (conj_par J J (a⁻¹ * b) ?_).2
      rw [map_conj_mul, ← h, ← map_conj_mul, inv_mul_cancel, map_conj_self (one_mem _)]
    · intro h
      have : b = a * (a⁻¹ * b) := by group
      conv_rhs => rw [this, map_conj_mul, map_conj_self h]
  let f : GG ⧸ par F J → {H : Subgroup GG // ∃ g : GG, H = (par F J).map (MulAut.conj g).toMonoidHom} :=
    Quotient.lift (fun g => ⟨_, g, rfl⟩) (fun a b h => Subtype.ext
      ((eq_iff a b).mpr (QuotientGroup.leftRel_apply.mp h)))
  have bij : Function.Bijective f := by
    constructor
    · rintro x y h
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      exact QuotientGroup.eq.mpr ((eq_iff a b).mp (congrArg Subtype.val h))
    · rintro ⟨H, g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm

/-- Chains of subspaces `X_k` of dimension `k + 1`, one for each cut `k ∉ J`. -/
def Chains (F : Type*) [Field F] (J : Set (Fin n)) :=
  {V : {k : Fin n // k ∉ J} → Submodule F (Fin (n+1) → F) //
    Monotone V ∧ ∀ k, Module.finrank F (V k) = k.val.val + 1}

lemma between_exists {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (A C : Submodule F V) (h : A ≤ C) (hC : Module.finrank F A + 1 ≤ Module.finrank F C) :
    ∃ B : Submodule F V, A ≤ B ∧ B ≤ C ∧ Module.finrank F B = Module.finrank F A + 1 := by
  have lt : A < C := lt_of_le_of_ne h (fun e => by rw [e] at hC; omega)
  obtain ⟨v, hv, hn⟩ := exists_mem_notMem_of_lt lt
  exact ⟨A ⊔ Submodule.span F {v}, le_sup_left, sup_le h (by simpa using hv),
    Submodule.finrank_sup_span_singleton hn⟩

lemma extend_chain {J : Set (Fin n)} (V : Chains F J) :
    ∃ Wf : Flags.Flag F (n+1), ∀ k : {k : Fin n // k ∉ J},
      Wf.space k.val.succ.castSucc = V.val k := by
  classical
  let C : ℕ → Submodule F (Fin (n+1) → F) := fun j =>
    ⨅ k : {k : Fin n // k ∉ J}, ⨅ _ : j ≤ k.val.val, V.val k
  have Cmono : Monotone C := by
    intro a b hab
    refine le_iInf fun k => le_iInf fun hk => ?_
    exact iInf_le_of_le k (iInf_le_of_le (le_trans hab hk) le_rfl)
  have Crank : ∀ j ≤ n, j + 1 ≤ Module.finrank F (C j) := by
    intro j hj
    by_cases ex : ∃ m : ℕ, ∃ k : {k : Fin n // k ∉ J}, k.val.val = m ∧ j ≤ m
    · obtain ⟨k0, hk0, hjk⟩ := Nat.find_spec ex
      have e : C j = V.val k0 := by
        apply le_antisymm
        · exact iInf_le_of_le k0 (iInf_le_of_le (hk0 ▸ hjk) le_rfl)
        · refine le_iInf fun k => le_iInf fun hk => V.property.1 ?_
          change k0.val.val ≤ k.val.val
          rw [hk0]
          exact Nat.find_min' ex ⟨k, rfl, hk⟩
      rw [e, V.property.2 k0, hk0]
      omega
    · have e : C j = ⊤ := by
        refine top_unique (le_iInf fun k => le_iInf fun hk => ?_)
        exact absurd ⟨k.val.val, k, rfl, hk⟩ ex
      rw [e, finrank_top, Module.finrank_fin_fun]
      omega
  have build : ∀ m ≤ n+1, ∃ U : ℕ → Submodule F (Fin (n+1) → F),
      (∀ j ≤ m, Module.finrank F (U j) = j) ∧ (∀ j < m, U j ≤ U (j+1) ∧ U (j+1) ≤ C j) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => ⊥, fun j hj => ?_, fun j hj => by omega⟩
      obtain rfl : j = 0 := by omega
      exact finrank_bot F _
    | succ m ih =>
      intro hm
      obtain ⟨U, r, c⟩ := ih (by omega)
      have below : U m ≤ C m := by
        cases m with
        | zero =>
          have : U 0 = ⊥ := Submodule.finrank_eq_zero.mp (r 0 le_rfl)
          rw [this]; exact bot_le
        | succ l => exact (c l (by omega)).2.trans (Cmono (Nat.le_succ l))
      obtain ⟨X, hX1, hX2, hX3⟩ := between_exists (U m) (C m) below
        (by rw [r m le_rfl]; exact Crank m (by omega))
      refine ⟨Function.update U (m+1) X, fun j hj => ?_, fun j hj => ?_⟩
      · by_cases e : j = m+1
        · subst e; rw [Function.update_self, hX3, r m le_rfl]
        · rw [Function.update_of_ne e]; exact r j (by omega)
      · by_cases e : j = m
        · subst e
          rw [Function.update_self, Function.update_of_ne (by omega)]
          exact ⟨hX1, hX2⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact c j (by omega)
  obtain ⟨U, r, c⟩ := build (n+1) le_rfl
  refine ⟨⟨fun j => U j.val, ?_, fun j => r j.val (by omega)⟩, fun k => ?_⟩
  · apply Fin.monotone_iff_le_succ.mpr
    intro i
    exact (c i.val i.isLt).1
  · change U (k.val.val + 1) = V.val k
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · exact (c k.val.val (by omega)).2.trans (iInf_le_of_le k (iInf_le_of_le le_rfl le_rfl))
    · rw [r _ (by omega), V.property.2 k]

def moved (J : Set (Fin n)) (g : GG) : Chains F J :=
  ⟨fun k => (Parabolic.V F k.val).map (mulVecLin g.val),
    fun a b h => Submodule.map_mono (Submodule.span_mono (Set.image_mono fun i (hi : i.val < _) => by
      have : a.val.val ≤ b.val.val := h
      change i.val < b.val.val + 1
      omega)),
    fun k => by
      rw [← (Submodule.equivMapOfInjective _ (mulVecLin_injective g)
        (Parabolic.V F k.val)).finrank_eq]
      exact finrank_stdSpace (by omega)⟩

lemma card_chains (J : Set (Fin n)) : Nat.card (Chains F J) = (par F J).index := by
  have eq_iff : ∀ a b : GG, moved J a = moved J b ↔ a⁻¹ * b ∈ par F J := by
    intro a b
    have key : ∀ (x y : GG) (A : Submodule F (Fin (n+1) → F)),
        A.map (mulVecLin (x * y).val) = (A.map (mulVecLin y.val)).map (mulVecLin x.val) := by
      intro x y A
      rw [Units.val_mul, mulVecLin_mul, Submodule.map_comp]
    have one : ∀ A : Submodule F (Fin (n+1) → F), A.map (mulVecLin (1 : GG).val) = A := by
      intro A; rw [Units.val_one, mulVecLin_one, Submodule.map_id]
    constructor
    · intro h k hk
      have e : (Parabolic.V F k).map (mulVecLin a.val) = (Parabolic.V F k).map (mulVecLin b.val) :=
        congrFun (congrArg Subtype.val h) ⟨k, hk⟩
      rw [key, ← e, ← key, inv_mul_cancel, one]
    · intro h
      refine Subtype.ext (funext fun k => ?_)
      change (Parabolic.V F k.val).map (mulVecLin a.val) = (Parabolic.V F k.val).map (mulVecLin b.val)
      have : b = a * (a⁻¹ * b) := by group
      conv_rhs => rw [this, key, h k.val k.property]
  let f : GG ⧸ par F J → Chains F J :=
    Quotient.lift (moved J) (fun a b h => (eq_iff a b).mpr (QuotientGroup.leftRel_apply.mp h))
  have bij : Function.Bijective f := by
    constructor
    · rintro x y h
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      exact QuotientGroup.eq.mpr ((eq_iff a b).mp h)
    · intro V
      obtain ⟨Wf, hW⟩ := extend_chain V
      obtain ⟨g, hg⟩ := (Flags.flag_action F (n+1) (by omega)).1 Wf
      refine ⟨QuotientGroup.mk g, Subtype.ext (funext fun k => ?_)⟩
      change (Parabolic.V F k.val).map (mulVecLin g.val) = V.val k
      rw [← hW k, ← hg, smul_space]
      rfl
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm

lemma gl3 (F : Type*) [Field F] [Finite F] (i : Fin 2) :
    (par F ({i} : Set (Fin 2))).index = Nat.card F ^ 2 + Nat.card F + 1 ∧
    Nat.card (par F ({i} : Set (Fin 2))) = Nat.card (B F 3) * (Nat.card F + 1) := by
  classical
  have hW : ∀ w : Perm (Fin 3), w ∈ W ({i} : Set (Fin 2)) ↔ w = 1 ∨ w = s i := by
    intro w
    refine ⟨closure_one i w, ?_⟩
    rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.subset_closure ⟨i, rfl, rfl⟩
  have ord : Nat.card (par F ({i} : Set (Fin 2))) = Nat.card (B F 3) * (Nat.card F + 1) := by
    rw [Parabolic.order_by_cells]
    congr 1
    rw [← Finset.sum_subtype ({1, s i} : Finset (Perm (Fin 3))) (p := fun w => w ∈ W ({i} : Set (Fin 2)))
      (fun w => by rw [hW]; simp) (fun w => Nat.card F ^ CertFour.PermSign.Shared.inv w)]
    have h0 : CertFour.PermSign.Shared.inv (1 : Perm (Fin 3)) = 0 := by decide
    have h1 : ∀ i : Fin 2, CertFour.PermSign.Shared.inv (s i) = 1 := by decide
    have ne : (1 : Perm (Fin 3)) ≠ s i := by
      intro e; have := h1 i; rw [← e, h0] at this; omega
    rw [Finset.sum_pair ne, h0, h1, pow_zero, pow_one, add_comm]
  refine ⟨?_, ord⟩
  have a := (par F ({i} : Set (Fin 2))).index_mul_card
  have b := (B F 3).index_mul_card
  rw [ord] at a
  rw [← b, Flags.index_B] at a
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Finset.sum_range_succ,
    Finset.sum_range_zero, pow_zero, pow_one, one_mul, zero_add] at a
  have pos : 0 < Nat.card (B F 3) * (Nat.card F + 1) := Nat.mul_pos Nat.card_pos (by omega)
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [a]
  ring

/-- x.grp.linear.borel-and-bruhat.21.solution -/
theorem parabolics_not_conjugate (F : Type*) [Field F] (n : ℕ) :
    (∀ (J K : Set (Fin n)) (g : GL (Fin (n+1)) F),
      (par F J).map (MulAut.conj g).toMonoidHom = par F K → J = K ∧ g ∈ par F J) ∧
    (∀ J : Set (Fin n), normalizer (par F J : Set (GL (Fin (n+1)) F)) = par F J) ∧
    (∀ J : Set (Fin n),
      Nat.card {H : Subgroup (GL (Fin (n+1)) F) //
        ∃ g, H = (par F J).map (MulAut.conj g).toMonoidHom} = (par F J).index ∧
      Nat.card (Chains F J) = (par F J).index) ∧
    (Finite F →
      Nat.card (par F ({0} : Set (Fin 2))) = Nat.card (par F ({1} : Set (Fin 2))) ∧
      (∀ i : Fin 2, Nat.card {H : Subgroup (GL (Fin 3) F) //
          ∃ g, H = (par F ({i} : Set (Fin 2))).map (MulAut.conj g).toMonoidHom} =
        Nat.card F ^ 2 + Nat.card F + 1)) := by
  refine ⟨conj_par, normalizer_par, fun J => ⟨card_conjugates J, card_chains J⟩, fun _ => ?_⟩
  exact ⟨(gl3 F 0).2.trans (gl3 F 1).2.symm, fun i => (card_conjugates _).trans (gl3 F i).1⟩

end

/-! ### Exercise 18 -/

section
variable {F : Type*} [Field F]

lemma zeros_one {g : GL (Fin 3) F} (h : g ∈ par F ({1} : Set (Fin 2))) :
    g.val 1 0 = 0 ∧ g.val 2 0 = 0 := by
  have c := (Parabolic.cut g 0).mp (h 0 (by decide))
  exact ⟨c 1 0 (by simp) (by simp), c 2 0 (by simp) (by simp)⟩

lemma zeros_zero {g : GL (Fin 3) F} (h : g ∈ par F ({0} : Set (Fin 2))) :
    g.val 2 0 = 0 ∧ g.val 2 1 = 0 := by
  have c := (Parabolic.cut g 1).mp (h 1 (by decide))
  exact ⟨c 2 0 (by simp) (by simp), c 2 1 (by simp) (by simp)⟩

/-- The block decomposition of `P_{2}`: blocks of sizes 1 and 2. -/
def blockOne (F : Type*) [Field F] : par F ({1} : Set (Fin 2)) →* GL (Fin 2) F × Fˣ :=
  MonoidHom.prod
    (MonoidHom.toHomUnits
      { toFun := fun g => g.val.val.submatrix Fin.succ Fin.succ
        map_one' := by
          change (1 : Matrix (Fin 3) (Fin 3) F).submatrix Fin.succ Fin.succ = 1
          exact submatrix_one _ (Fin.succ_injective _)
        map_mul' := fun g h => by
          obtain ⟨a, b⟩ := zeros_one g.2
          ext i j
          change (g.val.val * h.val.val) i.succ j.succ = _
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_succ, a, b] })
    (MonoidHom.toHomUnits
      { toFun := fun g => g.val.val 0 0
        map_one' := rfl
        map_mul' := fun g h => by
          obtain ⟨a, b⟩ := zeros_one h.2
          change (g.val.val * h.val.val) 0 0 = _
          simp [Matrix.mul_apply, Fin.sum_univ_three, a, b] })

/-- The block decomposition of `P_{1}`: blocks of sizes 2 and 1. -/
def blockZero (F : Type*) [Field F] : par F ({0} : Set (Fin 2)) →* GL (Fin 2) F × Fˣ :=
  MonoidHom.prod
    (MonoidHom.toHomUnits
      { toFun := fun g => g.val.val.submatrix Fin.castSucc Fin.castSucc
        map_one' := by
          change (1 : Matrix (Fin 3) (Fin 3) F).submatrix Fin.castSucc Fin.castSucc = 1
          exact submatrix_one _ (Fin.castSucc_injective _)
        map_mul' := fun g h => by
          obtain ⟨a, b⟩ := zeros_zero h.2
          ext i j
          change (g.val.val * h.val.val) i.castSucc j.castSucc = _
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_three, a, b] })
    (MonoidHom.toHomUnits
      { toFun := fun g => g.val.val 2 2
        map_one' := rfl
        map_mul' := fun g h => by
          obtain ⟨a, b⟩ := zeros_zero g.2
          change (g.val.val * h.val.val) 2 2 = _
          simp [Matrix.mul_apply, Fin.sum_univ_three, a, b] })

lemma blockOne_surj : Function.Surjective (blockOne F) := by
  rintro ⟨A, a⟩
  let M : Matrix (Fin 3) (Fin 3) F :=
    !![a.val, 0, 0; 0, A.val 0 0, A.val 0 1; 0, A.val 1 0, A.val 1 1]
  have hd : M.det ≠ 0 := by
    have e : M.det = a.val * A.val.det := by
      simp [M, det_fin_three, det_fin_two]; ring
    rw [e]
    exact mul_ne_zero a.ne_zero A.det_ne_zero
  let g : GL (Fin 3) F := GeneralLinearGroup.mkOfDetNeZero M hd
  have hg : g ∈ par F ({1} : Set (Fin 2)) := by
    intro i hi
    have : i = 0 := by
      have : i ≠ 1 := fun h => hi h
      omega
    subst this
    refine (Parabolic.cut g 0).mpr fun r c hc hr => ?_
    change M r c = 0
    fin_cases r <;> fin_cases c <;> simp_all [M]
  refine ⟨⟨g, hg⟩, Prod.ext (Units.ext ?_) (Units.ext rfl)⟩
  change M.submatrix Fin.succ Fin.succ = A.val
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma blockZero_surj : Function.Surjective (blockZero F) := by
  rintro ⟨A, a⟩
  let M : Matrix (Fin 3) (Fin 3) F :=
    !![A.val 0 0, A.val 0 1, 0; A.val 1 0, A.val 1 1, 0; 0, 0, a.val]
  have hd : M.det ≠ 0 := by
    have e : M.det = a.val * A.val.det := by
      simp [M, det_fin_three, det_fin_two]; ring
    rw [e]
    exact mul_ne_zero a.ne_zero A.det_ne_zero
  let g : GL (Fin 3) F := GeneralLinearGroup.mkOfDetNeZero M hd
  have hg : g ∈ par F ({0} : Set (Fin 2)) := by
    intro i hi
    have : i = 1 := by
      have : i ≠ 0 := fun h => hi h
      omega
    subst this
    refine (Parabolic.cut g 1).mpr fun r c hc hr => ?_
    change M r c = 0
    fin_cases r <;> fin_cases c <;> simp_all [M]
  refine ⟨⟨g, hg⟩, Prod.ext (Units.ext ?_) (Units.ext rfl)⟩
  change M.submatrix Fin.castSucc Fin.castSucc = A.val
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma blockOne_ker : IsMulCommutative (blockOne F).ker := by
  refine ⟨⟨?_⟩⟩
  rintro ⟨g, hg⟩ ⟨h, hh⟩
  have shape : ∀ k : par F ({1} : Set (Fin 2)), k ∈ (blockOne F).ker →
      k.val.val 0 0 = 1 ∧ k.val.val 1 0 = 0 ∧ k.val.val 2 0 = 0 ∧ k.val.val 1 1 = 1 ∧
      k.val.val 1 2 = 0 ∧ k.val.val 2 1 = 0 ∧ k.val.val 2 2 = 1 := by
    intro k hk
    have A : k.val.val.submatrix Fin.succ Fin.succ = 1 :=
      congrArg (fun p : GL (Fin 2) F × Fˣ => p.1.val) hk
    have a : k.val.val 0 0 = 1 := congrArg (fun p : GL (Fin 2) F × Fˣ => p.2.val) hk
    obtain ⟨z1, z2⟩ := zeros_one k.2
    exact ⟨a, z1, z2, congrFun (congrFun A 0) 0, congrFun (congrFun A 0) 1,
      congrFun (congrFun A 1) 0, congrFun (congrFun A 1) 1⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := shape g hg
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := shape h hh
  refine Subtype.ext (Subtype.ext (Units.ext ?_))
  change g.val.val * h.val.val = h.val.val * g.val.val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3, a4, a5, a6, a7,
      b1, b2, b3, b4, b5, b6, b7, add_comm]

lemma blockZero_ker : IsMulCommutative (blockZero F).ker := by
  refine ⟨⟨?_⟩⟩
  rintro ⟨g, hg⟩ ⟨h, hh⟩
  have shape : ∀ k : par F ({0} : Set (Fin 2)), k ∈ (blockZero F).ker →
      k.val.val 2 2 = 1 ∧ k.val.val 2 0 = 0 ∧ k.val.val 2 1 = 0 ∧ k.val.val 0 0 = 1 ∧
      k.val.val 0 1 = 0 ∧ k.val.val 1 0 = 0 ∧ k.val.val 1 1 = 1 := by
    intro k hk
    have A : k.val.val.submatrix Fin.castSucc Fin.castSucc = 1 :=
      congrArg (fun p : GL (Fin 2) F × Fˣ => p.1.val) hk
    have a : k.val.val 2 2 = 1 := congrArg (fun p : GL (Fin 2) F × Fˣ => p.2.val) hk
    obtain ⟨z1, z2⟩ := zeros_zero k.2
    exact ⟨a, z1, z2, congrFun (congrFun A 0) 0, congrFun (congrFun A 0) 1,
      congrFun (congrFun A 1) 0, congrFun (congrFun A 1) 1⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := shape g hg
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := shape h hh
  refine Subtype.ext (Subtype.ext (Units.ext ?_))
  change g.val.val * h.val.val = h.val.val * g.val.val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3, a4, a5, a6, a7,
      b1, b2, b3, b4, b5, b6, b7, add_comm]

lemma solvable_iff_of_block {G : Type*} [Group G] (f : G →* GL (Fin 2) F × Fˣ)
    (hf : Function.Surjective f) (hk : IsMulCommutative f.ker) :
    Group.IsSolvable G ↔ Group.IsSolvable (GL (Fin 2) F) := by
  constructor
  · intro h
    exact Group.isSolvable_of_surjective (f := (MonoidHom.fst _ _).comp f)
      (Prod.fst_surjective.comp hf)
  · intro h
    have := hk
    exact Group.isSolvable_of_ker_le_range f.ker.subtype f (by rw [range_subtype])

/-- x.grp.linear.borel-and-bruhat.18.solution -/
theorem proper_overgroups.{u} :
    (∀ (F : Type u) [Field F],
      Group.IsSolvable (B F 3) ∧
      (∀ H : Subgroup (GL (Fin 3) F), B F 3 ≤ H → H ≠ ⊤ →
        H = B F 3 ∨ H = par F ({0} : Set (Fin 2)) ∨ H = par F ({1} : Set (Fin 2))) ∧
      (∀ i : Fin 2, B F 3 ≤ par F ({i} : Set (Fin 2)) ∧ par F ({i} : Set (Fin 2)) ≠ ⊤ ∧
        (∃ f : par F ({i} : Set (Fin 2)) →* GL (Fin 2) F × Fˣ,
          Function.Surjective f ∧ IsMulCommutative f.ker) ∧
        (Group.IsSolvable (par F ({i} : Set (Fin 2))) ↔ Group.IsSolvable (GL (Fin 2) F)))) ∧
    -- (a) true
    (∀ (F : Type u) [Field F], Nat.card F = 3 →
      Nat.card (center (GL (Fin 2) F)) = 2 ∧
      Nonempty (Matrix.ProjGenLinGroup (Fin 2) F ≃* Perm (Fin 4)) ∧
      Group.IsSolvable (GL (Fin 2) F) ∧
      ∀ H : Subgroup (GL (Fin 3) F), B F 3 ≤ H → H ≠ ⊤ → Group.IsSolvable H) ∧
    -- (b) false
    (∀ (F : Type u) [Field F], Nat.card F = 4 →
      _root_.commutator (SpecialLinearGroup (Fin 2) F) = ⊤ ∧
      Nontrivial (SpecialLinearGroup (Fin 2) F) ∧
      ¬ Group.IsSolvable (GL (Fin 2) F) ∧
      ∃ H : Subgroup (GL (Fin 3) F), B F 3 ≤ H ∧ H ≠ ⊤ ∧ ¬ Group.IsSolvable H) := by
  have borel : ∀ (F : Type u) [Field F], Group.IsSolvable (B F 3) := by
    intro F _
    have h := (Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Solvable.certificate 3 F
      (by omega)).2.2.2.2.2.1
    exact Group.isSolvable_of_isSolvable_injective
      (f := inclusion (show B F 3 ≤ Arche.Lessons.Astra.LinearGlAndSl1.Shared.B 3 F from
        fun g hg => hg)) (inclusion_injective _)
  have data : ∀ (F : Type u) [Field F] (i : Fin 2),
      ∃ f : par F ({i} : Set (Fin 2)) →* GL (Fin 2) F × Fˣ,
        Function.Surjective f ∧ IsMulCommutative f.ker := by
    intro F _ i
    fin_cases i
    · exact ⟨blockZero F, blockZero_surj, blockZero_ker⟩
    · exact ⟨blockOne F, blockOne_surj, blockOne_ker⟩
  have iff : ∀ (F : Type u) [Field F] (i : Fin 2),
      Group.IsSolvable (par F ({i} : Set (Fin 2))) ↔ Group.IsSolvable (GL (Fin 2) F) := by
    intro F _ i
    obtain ⟨f, hf, hk⟩ := data F i
    exact solvable_iff_of_block f hf hk
  have proper : ∀ (F : Type u) [Field F] (i : Fin 2), par F ({i} : Set (Fin 2)) ≠ ⊤ := by
    intro F _ i h
    rw [← Parabolic.full] at h
    have := congrArg indices h
    rw [Parabolic.index_par, Parabolic.index_par] at this
    have : (i + 1 : Fin 2) ∈ ({i} : Set (Fin 2)) := this ▸ Set.mem_univ _
    revert this
    fin_cases i <;> simp
  have three : ∀ (F : Type u) [Field F] (H : Subgroup (GL (Fin 3) F)), B F 3 ≤ H → H ≠ ⊤ →
      H = B F 3 ∨ H = par F ({0} : Set (Fin 2)) ∨ H = par F ({1} : Set (Fin 2)) := by
    intro F _ H hb hn
    have c := Parabolic.classify hb
    have sets : ∀ S : Set (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Set.univ := by
      intro S
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
      · right; left; ext x; fin_cases x <;> simp [h0, h1]
      · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
      · left; ext x; fin_cases x <;> simp [h0, h1]
    rcases sets (indices H) with h | h | h | h <;> rw [h] at c
    · left; rw [← c, Parabolic.empty]
    · right; left; exact c.symm
    · right; right; exact c.symm
    · rw [Parabolic.full] at c; exact absurd c.symm hn
  refine ⟨fun F _ => ⟨borel F, three F, fun i => ⟨Parabolic.contains _, proper F i, data F i, iff F i⟩⟩,
    ?_, ?_⟩
  · intro F _ h
    obtain ⟨e, -, -, -, all⟩ := Arche.Lessons.Astra.LinearPslSimple1.Exceptional.three h
    have sol : Group.IsSolvable (GL (Fin 2) F) := all.1
    refine ⟨(row (n := 2) (o := 48) (z := 2) (d := 2) (g := 24) (l := 12) h (by norm_num)
      (by norm_num) (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num)).2.1,
      e, sol, fun H hb hn => ?_⟩
    rcases three F H hb hn with rfl | rfl | rfl
    · exact borel F
    · exact (iff F 0).mpr sol
    · exact (iff F 1).mpr sol
  · intro F _ h
    have perfect : _root_.commutator (SpecialLinearGroup (Fin 2) F) = ⊤ :=
      (Arche.Lessons.Astra.LinearTransvections1.Perfect.certificate 1 F).1
        (Or.inr ⟨by omega, by omega⟩)
    have nt : Nontrivial (SpecialLinearGroup (Fin 2) F) := by
      let u : SpecialLinearGroup (Fin 2) F := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩
      refine ⟨u, 1, fun e => ?_⟩
      have := congrArg (fun A : SpecialLinearGroup (Fin 2) F => A.val 0 1) e
      simp [u] at this
    have ns : ¬ Group.IsSolvable (GL (Fin 2) F) := by
      intro hs
      have : Group.IsSolvable (SpecialLinearGroup (Fin 2) F) :=
        Group.isSolvable_of_isSolvable_injective
          (f := (Matrix.SpecialLinearGroup.toGL :
            SpecialLinearGroup (Fin 2) F →* GL (Fin 2) F))
          Matrix.SpecialLinearGroup.toGL_injective
      have lt := Group.IsSolvable.commutator_lt_of_ne_bot
        (H := (⊤ : Subgroup (SpecialLinearGroup (Fin 2) F))) top_ne_bot
      rw [← _root_.commutator_def, perfect] at lt
      exact lt_irrefl _ lt
    exact ⟨perfect, nt, ns, par F ({1} : Set (Fin 2)), Parabolic.contains _, proper F 1,
      fun hs => ns ((iff F 1).mp hs)⟩

end

/-! ### Exercise 20 -/

section
variable {F : Type*} [Field F]

abbrev toG (F : Type*) [Field F] (n : ℕ) : SpecialLinearGroup (Fin n) F →* GL (Fin n) F :=
  Matrix.SpecialLinearGroup.toGL

abbrev BS (F : Type*) [Field F] : Subgroup (SpecialLinearGroup (Fin 2) F) :=
  (B F 2).comap (toG F 2)

lemma mem_B2 (g : GL (Fin 2) F) : g ∈ B F 2 ↔ g.val 1 0 = 0 := by
  constructor
  · intro h; exact h 1 0 (by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j <;> simp_all

lemma mem_BS (g : SpecialLinearGroup (Fin 2) F) : g ∈ BS F ↔ g.val 1 0 = 0 := mem_B2 _

def w' (F : Type*) [Field F] : SpecialLinearGroup (Fin 2) F :=
  ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

def uu (x : F) : SpecialLinearGroup (Fin 2) F := ⟨!![1, x; 0, 1], by simp [det_fin_two]⟩

def bb (t : Fˣ) (s : F) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![t.val, s; 0, t.val⁻¹], by simp [det_fin_two]⟩

lemma uu_mem (x : F) : uu x ∈ BS F := (mem_BS _).mpr (by simp [uu])
lemma bb_mem (t : Fˣ) (s : F) : bb t s ∈ BS F := (mem_BS _).mpr (by simp [bb])

lemma det2 (g : SpecialLinearGroup (Fin 2) F) :
    g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
  rw [← det_fin_two]; exact g.2

lemma mulS (a b : SpecialLinearGroup (Fin 2) F) : (a * b).val = a.val * b.val := rfl

lemma cell_low (b c : SpecialLinearGroup (Fin 2) F) (hb : b ∈ BS F) (hc : c ∈ BS F) :
    (b * w' F * c).val 1 0 ≠ 0 := by
  rw [mem_BS] at hb hc
  have e : (b * w' F * c).val 1 0 = b.val 1 1 * c.val 0 0 := by
    rw [mulS, mulS]
    simp [w', Matrix.mul_apply, Fin.sum_univ_two, hb, hc]
  rw [e]
  have h1 := det2 b
  have h2 := det2 c
  rw [hb, mul_zero, sub_zero] at h1
  rw [hc, mul_zero, sub_zero] at h2
  exact mul_ne_zero (right_ne_zero_of_mul (h1 ▸ one_ne_zero))
    (left_ne_zero_of_mul (h2 ▸ one_ne_zero))

lemma factor (g : SpecialLinearGroup (Fin 2) F) (h : g.val 1 0 ≠ 0) :
    ∃ x : F, ∃ b ∈ BS F, g = uu x * w' F * b := by
  refine ⟨g.val 0 0 / g.val 1 0, bb (Units.mk0 _ h) (g.val 1 1), bb_mem _ _, ?_⟩
  apply Subtype.ext
  rw [mulS, mulS]
  have d := det2 g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uu, w', bb, Matrix.mul_apply, Fin.sum_univ_two, h]
  field_simp
  linear_combination -d

def DS (F : Type*) [Field F] : Set (SpecialLinearGroup (Fin 2) F) :=
  {g | ∃ b ∈ BS F, ∃ c ∈ BS F, g = b * w' F * c}

lemma DS_iff (g : SpecialLinearGroup (Fin 2) F) : g ∈ DS F ↔ g.val 1 0 ≠ 0 := by
  constructor
  · rintro ⟨b, hb, c, hc, rfl⟩
    exact cell_low b c hb hc
  · intro h
    obtain ⟨x, b, hb, e⟩ := factor g h
    exact ⟨uu x, uu_mem x, b, hb, e⟩

def normal (p : F × BS F) : DS F :=
  ⟨uu p.1 * w' F * p.2.val, uu p.1, uu_mem _, p.2.val, p.2.property, rfl⟩

lemma normal_bij : Function.Bijective (normal (F := F)) := by
  constructor
  · rintro ⟨x, b⟩ ⟨y, c⟩ h
    have e : uu x * w' F * b.val = uu y * w' F * c.val := congrArg Subtype.val h
    have entry : ∀ (z : F) (d : BS F), (uu z * w' F * d.val).val 1 0 = d.val.val 0 0 ∧
        (uu z * w' F * d.val).val 1 1 = d.val.val 0 1 ∧
        (uu z * w' F * d.val).val 0 0 = z * d.val.val 0 0 := by
      intro z d
      have hd := (mem_BS _).mp d.property
      rw [mulS, mulS]
      simp [uu, w', Matrix.mul_apply, Fin.sum_univ_two, hd]
    have e10 := congrArg (fun A : SpecialLinearGroup (Fin 2) F => A.val 1 0) e
    have e00 := congrArg (fun A : SpecialLinearGroup (Fin 2) F => A.val 0 0) e
    simp only [(entry _ _).1] at e10
    simp only [(entry _ _).2.2] at e00
    have nz : b.val.val 0 0 ≠ 0 := by
      have h2 := det2 b.val
      rw [(mem_BS _).mp b.property, mul_zero, sub_zero] at h2
      exact left_ne_zero_of_mul (h2 ▸ one_ne_zero)
    rw [← e10] at e00
    have xy : x = y := mul_right_cancel₀ nz e00
    subst xy
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  · rintro ⟨g, hg⟩
    obtain ⟨x, b, hb, e⟩ := factor g ((DS_iff g).mp hg)
    exact ⟨(x, ⟨b, hb⟩), Subtype.ext e.symm⟩

lemma card_BS [Finite F] : Nat.card (BS F) = (Nat.card F - 1) * Nat.card F := by
  let f : Fˣ × F → BS F := fun p => ⟨bb p.1 p.2, bb_mem _ _⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨t, s⟩ ⟨u, r⟩ h
      have a := congrArg (fun A : BS F => A.val.val 0 0) h
      have b := congrArg (fun A : BS F => A.val.val 0 1) h
      simp [f, bb] at a b
      exact Prod.ext (Units.ext a) b
    · rintro ⟨g, hg⟩
      have h0 := (mem_BS _).mp hg
      have d := det2 g
      rw [h0, mul_zero, sub_zero] at d
      have nz : g.val 0 0 ≠ 0 := left_ne_zero_of_mul (d ▸ one_ne_zero)
      refine ⟨(Units.mk0 _ nz, g.val 0 1), Subtype.ext (Subtype.ext ?_)⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f, bb, h0]
      exact inv_eq_of_mul_eq_one_right d
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, Nat.card_units]

lemma card_SL2 [Finite F] :
    Nat.card (SpecialLinearGroup (Fin 2) F) = (Nat.card F + 1) * Nat.card (BS F) := by
  have c : DS F = ((BS F : Set (SpecialLinearGroup (Fin 2) F)))ᶜ := by
    ext g
    rw [DS_iff, Set.mem_compl_iff, SetLike.mem_coe, mem_BS]
  have h := Set.ncard_add_ncard_compl (BS F : Set (SpecialLinearGroup (Fin 2) F))
  rw [← c, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (Equiv.ofBijective _ (normal_bij (F := F))), Nat.card_prod] at h
  rw [← h, add_mul, one_mul, add_comm]
  rfl

/-- The first basis vector. -/
abbrev e0 (F : Type*) [Field F] : Fin 2 → F := Pi.single 0 1

lemma gl_e0_ne (g : GL (Fin 2) F) : g.val *ᵥ e0 F ≠ 0 := by
  intro h
  have h1 : (g⁻¹).val *ᵥ (g.val *ᵥ e0 F) = e0 F := by
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [h, mulVec_zero] at h1
  have := congrFun h1 0
  simp at this

abbrev Line (F : Type*) [Field F] := Projectivization F (Fin 2 → F)

def pt (g : GL (Fin 2) F) : Line F := Projectivization.mk F (g.val *ᵥ e0 F) (gl_e0_ne g)

lemma stab (g : GL (Fin 2) F) : (∃ c : F, c • (g.val *ᵥ e0 F) = e0 F) ↔ g ∈ B F 2 := by
  rw [mem_B2]
  have col : g.val *ᵥ e0 F = fun i => g.val i 0 := by
    rw [mulVec_single_one]; rfl
  rw [col]
  constructor
  · rintro ⟨c, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    rcases h1 with h1 | h1
    · rw [h1, zero_mul] at h0; exact absurd h0 zero_ne_one
    · exact h1
  · intro h
    have nz : g.val 0 0 ≠ 0 := by
      intro z
      apply gl_e0_ne g
      rw [col]
      ext i; fin_cases i <;> simp [h, z]
    refine ⟨(g.val 0 0)⁻¹, ?_⟩
    ext i
    fin_cases i <;> simp [h, nz]

lemma pt_eq (a b : GL (Fin 2) F) : pt a = pt b ↔ a⁻¹ * b ∈ B F 2 := by
  rw [pt, pt, Projectivization.mk_eq_mk_iff', ← stab]
  refine exists_congr fun c => ?_
  have e : (a⁻¹ * b).val *ᵥ e0 F = (a⁻¹).val *ᵥ (b.val *ᵥ e0 F) := by
    rw [mulVec_mulVec, Units.val_mul]
  rw [e, ← mulVec_smul (a⁻¹).val]
  constructor
  · intro h
    rw [h, mulVec_mulVec, Units.inv_mul, one_mulVec]
  · intro h
    have := congrArg (fun v => a.val *ᵥ v) h
    simpa only [mulVec_mulVec, Units.mul_inv, one_mulVec] using this

lemma transitive (v : Fin 2 → F) (hv : v ≠ 0) :
    ∃ s : SpecialLinearGroup (Fin 2) F, s.val *ᵥ e0 F = v := by
  by_cases h : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      ext i; fin_cases i <;> simp [h, h1]
    refine ⟨⟨!![0, -(v 1)⁻¹; v 1, 0], by simp [det_fin_two, h1]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h]
  · refine ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], by simp [det_fin_two, h]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

lemma coset_equiv {G X : Type*} [Group G] (H : Subgroup G) (f : G → X) (hf : Function.Surjective f)
    (h : ∀ a b, f a = f b ↔ a⁻¹ * b ∈ H) : ∃ e : (G ⧸ H) ≃ X, ∀ g : G, e (QuotientGroup.mk g) = f g := by
  let k : G ⧸ H → X := Quotient.lift f (fun a b r => (h a b).mpr (QuotientGroup.leftRel_apply.mp r))
  have bij : Function.Bijective k := by
    constructor
    · intro x y e
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      exact QuotientGroup.eq.mpr ((h a b).mp e)
    · intro x
      obtain ⟨g, rfl⟩ := hf x
      exact ⟨QuotientGroup.mk g, rfl⟩
  exact ⟨Equiv.ofBijective k bij, fun _ => rfl⟩

lemma center_le_B : center (GL (Fin 2) F) ≤ B F 2 := by
  intro z hz
  obtain ⟨a, ha⟩ := ((Arche.Lessons.CertFour.LinBasics.Centre.byTransvections F 2 (by omega)).1.1 z).mp hz
  rw [mem_B2, ha]
  simp

abbrev proj (F : Type*) [Field F] := QuotientGroup.mk' (center (GL (Fin 2) F))

lemma proj_mem (g : GL (Fin 2) F) : proj F g ∈ (B F 2).map (proj F) ↔ g ∈ B F 2 := by
  change g ∈ ((B F 2).map (proj F)).comap (proj F) ↔ _
  rw [comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact center_le_B)]

lemma lines (F : Type*) [Field F] :
    (∃ e : (SpecialLinearGroup (Fin 2) F ⧸ BS F) ≃ Line F,
      ∀ g, e (QuotientGroup.mk g) = pt (toG F 2 g)) ∧
    (∃ e : (GL (Fin 2) F ⧸ B F 2) ≃ Line F, ∀ g, e (QuotientGroup.mk g) = pt g) ∧
    (∃ e : ((GL (Fin 2) F ⧸ center (GL (Fin 2) F)) ⧸ (B F 2).map (proj F)) ≃ Line F,
      ∀ g, e (QuotientGroup.mk (proj F g)) = pt g) := by
  have surjS : Function.Surjective (fun s : SpecialLinearGroup (Fin 2) F => pt (toG F 2 s)) := by
    intro x
    obtain ⟨s, hs⟩ := transitive x.rep x.rep_ne_zero
    refine ⟨s, ?_⟩
    conv_rhs => rw [← x.mk_rep]
    refine (Projectivization.mk_eq_mk_iff' F _ _ _ x.rep_ne_zero).mpr ⟨1, ?_⟩
    rw [one_smul]; exact hs.symm
  have eqS : ∀ a b : SpecialLinearGroup (Fin 2) F,
      pt (toG F 2 a) = pt (toG F 2 b) ↔ a⁻¹ * b ∈ BS F := by
    intro a b
    rw [pt_eq, BS, mem_comap, map_mul, map_inv]
  have surjG : Function.Surjective (pt (F := F)) := fun x => by
    obtain ⟨s, hs⟩ := surjS x
    exact ⟨_, hs⟩
  refine ⟨coset_equiv _ _ surjS eqS, coset_equiv _ _ surjG pt_eq, ?_⟩
  have wd : ∀ a b : GL (Fin 2) F, proj F a = proj F b → pt a = pt b := by
    intro a b h
    rw [pt_eq]
    apply center_le_B
    exact QuotientGroup.eq.mp h
  let f : GL (Fin 2) F ⧸ center (GL (Fin 2) F) → Line F :=
    Quotient.lift pt (fun a b r => wd a b (Quotient.sound r))
  have fp : ∀ g, f (proj F g) = pt g := fun _ => rfl
  have surjP : Function.Surjective f := fun x => by
    obtain ⟨g, hg⟩ := surjG x
    exact ⟨proj F g, hg⟩
  have eqP : ∀ a b, f a = f b ↔ a⁻¹ * b ∈ (B F 2).map (proj F) := by
    intro a b
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (center (GL (Fin 2) F)) a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (center (GL (Fin 2) F)) b
    change pt a = pt b ↔ (proj F a)⁻¹ * proj F b ∈ _
    rw [← map_inv, ← map_mul, proj_mem, pt_eq]
  obtain ⟨e, he⟩ := coset_equiv _ f surjP eqP
  exact ⟨e, fun g => (he (proj F g)).trans (fp g)⟩

lemma rest_transitive (v u : Fin 2 → F) (hv : v 1 ≠ 0) (hu : u 1 ≠ 0) :
    ∃ b ∈ BS F, ∃ c : F, c ≠ 0 ∧ b.val *ᵥ v = c • u := by
  refine ⟨uu ((v 1 / u 1 * u 0 - v 0) / v 1), uu_mem _, v 1 / u 1, div_ne_zero hv hu, ?_⟩
  ext i
  fin_cases i <;> simp [uu, mulVec, dotProduct, Fin.sum_univ_two, hv, hu]

lemma gl2_cell (F : Type*) [Field F] :
    cell F (swap (0 : Fin 2) 1) = (B F 2 : Set (GL (Fin 2) F))ᶜ := by
  have two : ∀ w : Perm (Fin 2), w = 1 ∨ w = swap 0 1 := by decide
  have ne : (swap (0 : Fin 2) 1) ≠ 1 := by decide
  ext g
  rw [Set.mem_compl_iff, ← cell_one]
  constructor
  · intro h h1
    exact ne ((Bruhat.partition g).unique h h1)
  · intro h
    obtain ⟨w, hw, -⟩ := Bruhat.partition g
    rcases two w with rfl | rfl
    · exact absurd hw h
    · exact hw

lemma pgl [Finite F] :
    let D : Set (GL (Fin 2) F ⧸ center (GL (Fin 2) F)) :=
      {x | ∃ b ∈ B F 2, ∃ c ∈ B F 2, x = proj F b * proj F (P F (swap 0 1)) * proj F c}
    D = (((B F 2).map (proj F) : Subgroup _) : Set (GL (Fin 2) F ⧸ center (GL (Fin 2) F)))ᶜ ∧
    Nat.card ((B F 2).map (proj F)) = Nat.card F * (Nat.card F - 1) ∧
    Nat.card D = Nat.card F ^ 2 * (Nat.card F - 1) ∧
    ((B F 2).map (proj F)).index = Nat.card F + 1 ∧
    (B F 2).index = Nat.card F + 1 := by
  intro D
  have q1 : 1 < Nat.card F := Finite.one_lt_card
  have compl : D = (((B F 2).map (proj F) : Subgroup _) :
      Set (GL (Fin 2) F ⧸ center (GL (Fin 2) F)))ᶜ := by
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (center (GL (Fin 2) F)) x
    rw [Set.mem_compl_iff, SetLike.mem_coe, proj_mem]
    constructor
    · rintro ⟨b, hb, c, hc, e⟩ hg
      rw [← map_mul, ← map_mul] at e
      have : g⁻¹ * (b * P F (swap 0 1) * c) ∈ B F 2 := center_le_B (QuotientGroup.eq.mp e)
      have h2 : b * P F (swap 0 1) * c ∈ B F 2 := by
        have := (B F 2).mul_mem hg this
        rwa [mul_inv_cancel_left] at this
      have h3 : b * P F (swap 0 1) * c ∈ cell F (swap (0 : Fin 2) 1) := ⟨b, hb, c, hc, rfl⟩
      rw [gl2_cell] at h3
      exact h3 h2
    · intro h
      have h' : g ∈ cell F (swap (0 : Fin 2) 1) := by rw [gl2_cell]; exact h
      obtain ⟨b, hb, c, hc, rfl⟩ := h'
      exact ⟨b, hb, c, hc, by rw [map_mul, map_mul]⟩
  have iB : (B F 2).index = Nat.card F + 1 := by
    rw [Flags.index_B]
    simp [Finset.prod_range_succ, Finset.sum_range_succ, add_comm]
  have iP : ((B F 2).map (proj F)).index = Nat.card F + 1 := by
    rw [index_map_eq _ (QuotientGroup.mk'_surjective _)
      (by rw [QuotientGroup.ker_mk']; exact center_le_B), iB]
  have tot : Nat.card (GL (Fin 2) F ⧸ center (GL (Fin 2) F)) =
      Nat.card F * (Nat.card F - 1) * (Nat.card F + 1) := by
    have a := card_quotient_center (GL (Fin 2) F)
    have c : Nat.card (center (GL (Fin 2) F)) = Nat.card F - 1 := by
      obtain ⟨e, -⟩ := (Arche.Lessons.CertFour.LinBasics.Centre.byTransvections F 2 (by omega)).1.2
      rw [Nat.card_congr e.toEquiv, Nat.card_units]
    have b : Nat.card (GL (Fin 2) F) =
        Nat.card F * (Nat.card F - 1) * (Nat.card F + 1) * (Nat.card F - 1) := by
      rw [← (B F 2).index_mul_card, iB, card_B]
      simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, pow_one]
      ring
    rw [c, b] at a
    exact Nat.eq_of_mul_eq_mul_right (by omega) a
  have cP : Nat.card ((B F 2).map (proj F)) = Nat.card F * (Nat.card F - 1) := by
    have a := ((B F 2).map (proj F)).card_mul_index
    rw [iP, tot] at a
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) a
  refine ⟨compl, cP, ?_, iP, iB⟩
  have h := Set.ncard_add_ncard_compl
    (((B F 2).map (proj F) : Subgroup _) : Set (GL (Fin 2) F ⧸ center (GL (Fin 2) F)))
  rw [← compl, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, tot] at h
  change Nat.card ((B F 2).map (proj F)) + Nat.card D = _ at h
  rw [cP] at h
  have e : Nat.card F * (Nat.card F - 1) * (Nat.card F + 1) =
      Nat.card F * (Nat.card F - 1) + Nat.card F ^ 2 * (Nat.card F - 1) := by ring
  omega

/-! Part (d): groups between `SL_n` and `GL_n`. -/

variable {n : ℕ}

lemma det_P (w : Perm (Fin (n+1))) : (P F w).val.det * (P F w).val.det = 1 := by
  have e : (P F w).val = (1 : Matrix (Fin (n+1)) (Fin (n+1)) F).submatrix w.symm id := by
    ext i j
    change (if i = w j then (1 : F) else 0) = (1 : Matrix (Fin (n+1)) (Fin (n+1)) F) (w.symm i) j
    rw [Matrix.one_apply]
    exact if_congr (Equiv.symm_apply_eq w).symm rfl rfl
  rw [e, det_permute, det_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign w.symm) with h | h <;> simp [h]

def dd (w : Perm (Fin (n+1))) : GL (Fin (n+1)) F :=
  GeneralLinearGroup.mkOfDetNeZero
    (Matrix.diagonal (fun i => if i = 0 then (P F w).val.det else 1)) (by
      rw [det_diagonal, Finset.prod_ite_eq' Finset.univ (0 : Fin (n+1))]
      simp only [Finset.mem_univ, ite_true]
      exact (P F w).det_ne_zero)

lemma det_dd (w : Perm (Fin (n+1))) : (dd (F := F) w).val.det = (P F w).val.det := by
  change (Matrix.diagonal (fun i : Fin (n+1) => if i = 0 then (P F w).val.det else 1)).det = _
  rw [det_diagonal, Finset.prod_ite_eq' Finset.univ (0 : Fin (n+1))]
  simp

lemma dd_mem (w : Perm (Fin (n+1))) : dd (F := F) w ∈ B F (n+1) := by
  intro i j h
  change Matrix.diagonal _ i j = 0
  exact Matrix.diagonal_apply_ne _ h.ne'

/-- The representative `n_w`. -/
def nw (w : Perm (Fin (n+1))) : GL (Fin (n+1)) F := P F w * dd w

lemma of_det (g : GL (Fin (n+1)) F) (h : g.val.det = 1) : g ∈ (toG F (n+1)).range :=
  ⟨⟨g.val, h⟩, Units.ext rfl⟩

lemma nw_special (w : Perm (Fin (n+1))) : nw (F := F) w ∈ (toG F (n+1)).range := by
  apply of_det
  rw [nw, Units.val_mul, det_mul, det_dd, det_P]

/-- The double coset of `n_w` under `B_H`. -/
def DH (H : Subgroup (GL (Fin (n+1)) F)) (w : Perm (Fin (n+1))) : Set (GL (Fin (n+1)) F) :=
  {g | ∃ b ∈ H ⊓ B F (n+1), ∃ c ∈ H ⊓ B F (n+1), g = b * nw w * c}

lemma between_groups (H : Subgroup (GL (Fin (n+1)) F)) (hH : (toG F (n+1)).range ≤ H) :
    (∀ w, nw w ∈ (toG F (n+1)).range) ∧
    (∀ g ∈ H, ∃! w, g ∈ DH H w) ∧
    (∀ w, DH H w = (H : Set (GL (Fin (n+1)) F)) ∩ cell F w) ∧
    (∀ w, ∃ f : Normal.allowed F w × (H ⊓ B F (n+1) : Subgroup _) → DH H w,
      Function.Bijective f ∧ ∀ p, (f p).val = p.1.val * nw w * p.2.val) ∧
    (Finite F →
      (∀ w, Nat.card (DH H w) = Nat.card F ^ CertFour.PermSign.Shared.inv w *
        Nat.card (H ⊓ B F (n+1) : Subgroup _)) ∧
      ((B F (n+1)).subgroupOf H).index =
        ∏ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (i+1), Nat.card F ^ j) := by
  have nwH : ∀ w, nw (F := F) w ∈ H := fun w => hH (nw_special w)
  have uH : ∀ w (u : Normal.allowed F w), u.val ∈ H := by
    intro w u
    apply hH
    apply of_det
    have hu : u.val ∈ U F (n+1) := u.property.1
    rw [det_of_isUpperTriangular (show u.val.val.IsUpperTriangular from fun i j h => hu.1 i j h)]
    exact Finset.prod_eq_one fun i _ => hu.2 i
  have sub : ∀ w, DH H w ⊆ (H : Set (GL (Fin (n+1)) F)) ∩ cell F w := by
    rintro w _ ⟨b, hb, c, hc, rfl⟩
    refine ⟨H.mul_mem (H.mul_mem hb.1 (nwH w)) hc.1, b, hb.2, dd w * c,
      (B F (n+1)).mul_mem (dd_mem w) hc.2, ?_⟩
    simp only [nw, mul_assoc]
  -- the normal form of an element of `H` in the cell of `w`
  have form : ∀ w, ∀ g ∈ H, g ∈ cell F w → ∃ u : Normal.allowed F w,
      ∃ b : (H ⊓ B F (n+1) : Subgroup _), g = u.val * nw w * b.val := by
    intro w g hg hc
    obtain ⟨⟨u, b⟩, e⟩ := Normal.onto w ⟨g, hc⟩
    have e' : u.val * P F w * b.val = g := congrArg Subtype.val e
    have hb : (dd w)⁻¹ * b.val ∈ B F (n+1) :=
      (B F (n+1)).mul_mem ((B F (n+1)).inv_mem (dd_mem w)) b.property
    have eq : g = u.val * nw w * ((dd w)⁻¹ * b.val) := by
      rw [← e', nw]; group
    have hbH : (dd w)⁻¹ * b.val ∈ H := by
      have := H.mul_mem (H.inv_mem (H.mul_mem (uH w u) (nwH w))) hg
      conv at this => arg 2; rw [eq]
      rwa [inv_mul_cancel_left] at this
    exact ⟨u, ⟨_, hbH, hb⟩, eq⟩
  have uB : ∀ w (u : Normal.allowed F w), u.val ∈ H ⊓ B F (n+1) := fun w u =>
    ⟨uH w u, U_le_B u.property.1⟩
  have eqD : ∀ w, DH H w = (H : Set (GL (Fin (n+1)) F)) ∩ cell F w := by
    intro w
    refine Set.Subset.antisymm (sub w) ?_
    rintro g ⟨hg, hc⟩
    obtain ⟨u, b, e⟩ := form w g hg hc
    exact ⟨u.val, uB w u, b.val, b.property, e⟩
  have part : ∀ g ∈ H, ∃! w, g ∈ DH H w := by
    intro g hg
    obtain ⟨w, hw, uniq⟩ := Bruhat.partition g
    refine ⟨w, ?_, fun v hv => uniq v (sub v hv).2⟩
    change g ∈ DH H w
    rw [eqD]; exact ⟨hg, hw⟩
  have bij : ∀ w, ∃ f : Normal.allowed F w × (H ⊓ B F (n+1) : Subgroup _) → DH H w,
      Function.Bijective f ∧ ∀ p, (f p).val = p.1.val * nw w * p.2.val := by
    intro w
    refine ⟨fun p => ⟨p.1.val * nw w * p.2.val, p.1.val, uB w p.1, p.2.val, p.2.property, rfl⟩,
      ⟨?_, ?_⟩, fun _ => rfl⟩
    · rintro ⟨u, b⟩ ⟨v, c⟩ h
      have e : u.val * nw w * b.val = v.val * nw w * c.val := congrArg Subtype.val h
      have := Normal.unique (F := F) w (a₁ := (u, ⟨dd w * b.val,
          (B F (n+1)).mul_mem (dd_mem w) b.property.2⟩))
        (a₂ := (v, ⟨dd w * c.val, (B F (n+1)).mul_mem (dd_mem w) c.property.2⟩))
        (Subtype.ext (by
          change u.val * P F w * (dd w * b.val) = v.val * P F w * (dd w * c.val)
          simpa only [nw, mul_assoc] using e))
      have h1 := congrArg Prod.fst this
      have h2 := congrArg (fun p => (Prod.snd p).val) this
      exact Prod.ext h1 (Subtype.ext (mul_left_cancel h2))
    · rintro ⟨g, hg⟩
      obtain ⟨hgH, hc⟩ := sub w hg
      obtain ⟨u, b, e⟩ := form w g hgH hc
      exact ⟨(u, b), Subtype.ext e.symm⟩
  refine ⟨nw_special, part, eqD, bij, fun _ => ?_⟩
  have size : ∀ w, Nat.card (DH H w) = Nat.card F ^ CertFour.PermSign.Shared.inv w *
      Nat.card (H ⊓ B F (n+1) : Subgroup _) := by
    intro w
    obtain ⟨f, hf, -⟩ := bij w
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod,
      (Normal.certificate F w).2.2.2.2.2.1]
  refine ⟨size, ?_⟩
  have total : Nat.card H = Nat.card (H ⊓ B F (n+1) : Subgroup _) *
      ∏ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (i+1), Nat.card F ^ j := by
    let f : (Σ w : Perm (Fin (n+1)), DH H w) → H := fun p => ⟨p.2.val, (sub p.1 p.2.property).1⟩
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨w, ⟨g, hg⟩⟩ ⟨v, ⟨k, hk⟩⟩ h
        obtain rfl : g = k := congrArg Subtype.val h
        obtain rfl := (part g (sub w hg).1).unique hg hk
        rfl
      · rintro ⟨g, hg⟩
        obtain ⟨w, hw, -⟩ := part g hg
        exact ⟨⟨w, g, hw⟩, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma,
      Finset.sum_congr rfl (fun w _ => size w), ← Finset.sum_mul, Cells.total, Flags.index_B,
      mul_comm]
  have a := ((B F (n+1)).subgroupOf H).card_mul_index
  have c : Nat.card ((B F (n+1)).subgroupOf H) = Nat.card (H ⊓ B F (n+1) : Subgroup _) := by
    rw [← inf_subgroupOf_left]
    exact Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv
  rw [c, total] at a
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos a

/-- x.grp.linear.borel-and-bruhat.20.solution -/
theorem bruhat_in_SL_and_PGL :
    -- (a)
    (∀ (F : Type*) [Field F],
      (w' F).val = !![0, -1; 1, 0] ∧
      (∀ g : SpecialLinearGroup (Fin 2) F, g ∈ BS F ∨ g ∈ DS F) ∧
      (∀ g : SpecialLinearGroup (Fin 2) F, ¬ (g ∈ BS F ∧ g ∈ DS F))) ∧
    -- (b)
    (∀ (F : Type*) [Field F] [Finite F],
      Nat.card (BS F) = Nat.card F * (Nat.card F - 1) ∧
      (∃ f : F × BS F → DS F, Function.Bijective f ∧
        ∀ p, (f p).val = uu p.1 * w' F * p.2.val) ∧
      Nat.card (DS F) = Nat.card F * (Nat.card F * (Nat.card F - 1)) ∧
      Nat.card (SpecialLinearGroup (Fin 2) F) = Nat.card F * (Nat.card F ^ 2 - 1) ∧
      (BS F).index = Nat.card F + 1 ∧
      (let D : Set (GL (Fin 2) F ⧸ center (GL (Fin 2) F)) :=
        {x | ∃ b ∈ B F 2, ∃ c ∈ B F 2, x = proj F b * proj F (P F (swap 0 1)) * proj F c}
      D = (((B F 2).map (proj F) : Subgroup _) : Set (GL (Fin 2) F ⧸ center (GL (Fin 2) F)))ᶜ ∧
      Nat.card ((B F 2).map (proj F)) = Nat.card F * (Nat.card F - 1) ∧
      Nat.card D = Nat.card F ^ 2 * (Nat.card F - 1) ∧
      ((B F 2).map (proj F)).index = Nat.card F + 1 ∧
      (B F 2).index = Nat.card F + 1)) ∧
    -- (c)
    (∀ (F : Type*) [Field F],
      (∃ e : (SpecialLinearGroup (Fin 2) F ⧸ BS F) ≃ Line F,
        ∀ g, e (QuotientGroup.mk g) = pt (toG F 2 g)) ∧
      (∃ e : (GL (Fin 2) F ⧸ B F 2) ≃ Line F, ∀ g, e (QuotientGroup.mk g) = pt g) ∧
      (∃ e : ((GL (Fin 2) F ⧸ center (GL (Fin 2) F)) ⧸ (B F 2).map (proj F)) ≃ Line F,
        ∀ g, e (QuotientGroup.mk (proj F g)) = pt g) ∧
      (∀ v u : Fin 2 → F, v 1 ≠ 0 → u 1 ≠ 0 →
        ∃ b ∈ BS F, ∃ c : F, c ≠ 0 ∧ b.val *ᵥ v = c • u) ∧
      (∀ g : GL (Fin 2) F, pt g = pt 1 ↔ g ∈ B F 2) ∧
      (Finite F → Nat.card (Line F) = Nat.card F + 1)) ∧
    -- (d)
    (∀ (F : Type*) [Field F] (n : ℕ) (H : Subgroup (GL (Fin (n+1)) F)),
      (toG F (n+1)).range ≤ H →
      (∀ w, nw w ∈ (toG F (n+1)).range) ∧
      (∀ g ∈ H, ∃! w, g ∈ DH H w) ∧
      (∀ w, DH H w = (H : Set (GL (Fin (n+1)) F)) ∩ cell F w) ∧
      (∀ w, ∃ f : Normal.allowed F w × (H ⊓ B F (n+1) : Subgroup _) → DH H w,
        Function.Bijective f ∧ ∀ p, (f p).val = p.1.val * nw w * p.2.val) ∧
      (Finite F →
        (∀ w, Nat.card (DH H w) = Nat.card F ^ CertFour.PermSign.Shared.inv w *
          Nat.card (H ⊓ B F (n+1) : Subgroup _)) ∧
        ((B F (n+1)).subgroupOf H).index =
          ∏ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (i+1), Nat.card F ^ j)) := by
  refine ⟨fun F _ => ⟨rfl, fun g => ?_, fun g h => ?_⟩, fun F _ _ => ?_,
    fun F _ => ?_, fun F _ n H hH => between_groups H hH⟩
  · rw [mem_BS, DS_iff]; exact em _
  · exact (DS_iff g).mp h.2 ((mem_BS g).mp h.1)
  · have q1 : 1 < Nat.card F := Finite.one_lt_card
    have b : Nat.card (BS F) = Nat.card F * (Nat.card F - 1) := by rw [card_BS, mul_comm]
    refine ⟨b, ⟨normal, normal_bij, fun _ => rfl⟩, ?_, ?_, ?_, pgl⟩
    · rw [← Nat.card_congr (Equiv.ofBijective _ (normal_bij (F := F))), Nat.card_prod, b]
    · rw [card_SL2, b]
      have : Nat.card F ^ 2 - 1 = (Nat.card F + 1) * (Nat.card F - 1) := by
        simpa using Nat.sq_sub_sq (Nat.card F) 1
      rw [this]; ring
    · have a := (BS F).card_mul_index
      rw [card_SL2, mul_comm (Nat.card F + 1)] at a
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos a
  · obtain ⟨a, b, c⟩ := lines F
    refine ⟨a, b, c, rest_transitive, fun g => ?_,
      fun _ => Projectivization.card_of_finrank_two F _ (Module.finrank_fin_fun F)⟩
    rw [eq_comm, pt_eq, inv_one, one_mul]

end

end Arche.Lessons.Sol.L4.B17
