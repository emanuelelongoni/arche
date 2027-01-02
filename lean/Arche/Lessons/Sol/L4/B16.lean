import Arche.Lessons.Astra.LinearBorelAndBruhat2.Parabolic
import Arche.Lessons.Astra.LinearBorelAndBruhat2.Normal
import Arche.Lessons.Astra.LinearBorelAndBruhat2.Normalizer
import Arche.Lessons.Astra.LinearBorelAndBruhat2.Flag
import Mathlib

/-!
Worked solutions of exercises 10 to 17 on the Borel subgroup and the Bruhat decomposition.
-/

namespace Arche.Lessons.Sol.L4.B16

open Matrix Equiv Subgroup Module
open Arche.Lessons.Catalogue.Sylow Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.CertFour.PermSign.Shared
open Arche.Lessons.CertFour.LinEuclidean
open Arche.Lessons.Astra.LinearBorelAndBruhat1
open Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat (P cell)
open Arche.Lessons.Astra.LinearBorelAndBruhat2

/-! ### Exercise 10 -/

section E10
variable {Γ : Type*} [Group Γ] (H : Subgroup Γ)

/-- Part (a) of exercise 10. -/
theorem orbitsEquivDoubleCosets :
    ∃ e : MulAction.orbitRel.Quotient Γ ((Γ ⧸ H) × (Γ ⧸ H)) ≃ DoubleCoset.Quotient (H : Set Γ) H,
      ∀ a c : Γ, e (Quotient.mk'' ((a : Γ ⧸ H), (c : Γ ⧸ H))) = DoubleCoset.mk H H (a⁻¹ * c) := by
  let f : (Γ ⧸ H) × (Γ ⧸ H) → DoubleCoset.Quotient (H : Set Γ) H :=
    fun p => DoubleCoset.mk H H (p.1.out⁻¹ * p.2.out)
  have hf : ∀ a c : Γ, f (a, c) = DoubleCoset.mk H H (a⁻¹ * c) := by
    intro a c
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H a
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H c
    refine (DoubleCoset.eq.mpr ?_).symm
    refine ⟨(h : Γ)⁻¹, H.inv_mem h.2, k, k.2, ?_⟩
    change (a : Γ ⧸ H).out⁻¹ * (c : Γ ⧸ H).out = (h : Γ)⁻¹ * (a⁻¹ * c) * k
    rw [hh, hk]; group
  have inv : ∀ p q : (Γ ⧸ H) × (Γ ⧸ H), MulAction.orbitRel Γ _ p q → f p = f q := by
    rintro p q ⟨g, rfl⟩
    obtain ⟨⟨a⟩, ⟨c⟩⟩ := q
    change f ((g * a : Γ), (g * c : Γ)) = f ((a : Γ ⧸ H), (c : Γ ⧸ H))
    rw [hf, hf, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  let F : MulAction.orbitRel.Quotient Γ ((Γ ⧸ H) × (Γ ⧸ H)) → DoubleCoset.Quotient (H : Set Γ) H :=
    Quotient.lift f inv
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨⟨⟨a⟩, ⟨c⟩⟩⟩ ⟨⟨⟨a'⟩, ⟨c'⟩⟩⟩ e
      change f ((a : Γ ⧸ H), (c : Γ ⧸ H)) = f ((a' : Γ ⧸ H), (c' : Γ ⧸ H)) at e
      rw [hf, hf, DoubleCoset.eq] at e
      obtain ⟨h, hh, k, hk, e⟩ := e
      symm
      apply Quotient.sound
      refine ⟨a' * h * a⁻¹, ?_⟩
      refine Prod.ext ?_ ?_
      · change ((a' * h * a⁻¹ * a : Γ) : Γ ⧸ H) = (a' : Γ ⧸ H)
        rw [inv_mul_cancel_right]
        exact QuotientGroup.mk_mul_of_mem a' hh
      · change ((a' * h * a⁻¹ * c : Γ) : Γ ⧸ H) = (c' : Γ ⧸ H)
        have : a' * h * a⁻¹ * c = c' * k⁻¹ := by
          have e' : a'⁻¹ * c' = h * a⁻¹ * c * k := by rw [e]; group
          have : c' = a' * (h * a⁻¹ * c * k) := by rw [← e', mul_inv_cancel_left]
          rw [this]; group
        rw [this]
        exact QuotientGroup.mk_mul_of_mem c' (H.inv_mem hk)
    · intro d
      obtain ⟨g, rfl⟩ := Quotient.exists_rep d
      refine ⟨Quotient.mk'' (((1 : Γ) : Γ ⧸ H), (g : Γ ⧸ H)), ?_⟩
      change f (((1 : Γ) : Γ ⧸ H), (g : Γ ⧸ H)) = _
      rw [hf, _root_.inv_one, one_mul]
  exact ⟨Equiv.ofBijective F bij, hf⟩

/-- Part (b) of exercise 10. -/
theorem twoTransitiveIff (hH : H ≠ ⊤) :
    (∀ x y x' y' : Γ ⧸ H, x ≠ y → x' ≠ y' → ∃ g : Γ, g • x = x' ∧ g • y = y') ↔
      Nat.card (DoubleCoset.Quotient (H : Set Γ) H) = 2 := by
  obtain ⟨e, he⟩ := orbitsEquivDoubleCosets H
  rw [← Nat.card_congr e]
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra! h
    exact hH ((eq_top_iff' H).mpr h)
  have ne : ((1 : Γ) : Γ ⧸ H) ≠ (g : Γ ⧸ H) := by
    rw [Ne, QuotientGroup.eq, _root_.inv_one, one_mul]; exact hg
  let d : MulAction.orbitRel.Quotient Γ ((Γ ⧸ H) × (Γ ⧸ H)) :=
    Quotient.mk'' (((1 : Γ) : Γ ⧸ H), ((1 : Γ) : Γ ⧸ H))
  let o : MulAction.orbitRel.Quotient Γ ((Γ ⧸ H) × (Γ ⧸ H)) :=
    Quotient.mk'' (((1 : Γ) : Γ ⧸ H), (g : Γ ⧸ H))
  have diag : ∀ p : (Γ ⧸ H) × (Γ ⧸ H), Quotient.mk'' p = d ↔ p.1 = p.2 := by
    rintro ⟨x, y⟩
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Quotient.exact' h
      have h1 := congrArg Prod.fst hk
      have h2 := congrArg Prod.snd hk
      exact h1.symm.trans h2
    · intro h
      change x = y at h
      subst h
      obtain ⟨a⟩ := x
      refine Quotient.sound' ⟨a, ?_⟩
      change (((a * 1 : Γ) : Γ ⧸ H), ((a * 1 : Γ) : Γ ⧸ H)) = _
      rw [mul_one]; rfl
  have od : o ≠ d := fun h => ne ((diag _).mp h)
  have pair : (∀ q, q ≠ d → q = o) ↔
      Nat.card (MulAction.orbitRel.Quotient Γ ((Γ ⧸ H) × (Γ ⧸ H))) = 2 := by
    rw [Nat.card_eq_two_iff' d]
    constructor
    · intro h; exact ⟨o, od, h⟩
    · rintro ⟨z, _, u⟩ q hq
      rw [u q hq, u o od]
  rw [← pair]
  constructor
  · intro h q hq
    obtain ⟨⟨x, y⟩⟩ := q
    have xy : x ≠ y := fun e => hq ((diag (x, y)).mpr e)
    obtain ⟨k, h1, h2⟩ := h _ _ x y ne xy
    refine Quotient.sound' ⟨k, ?_⟩
    exact Prod.ext h1 h2
  · intro h x y x' y' hxy hxy'
    have a := h (Quotient.mk'' (x, y)) (fun e => hxy ((diag _).mp e))
    have b := h (Quotient.mk'' (x', y')) (fun e => hxy' ((diag _).mp e))
    obtain ⟨k, hk⟩ := Quotient.exact' (b.trans a.symm)
    exact ⟨k, congrArg Prod.fst hk, congrArg Prod.snd hk⟩

end E10

variable {F : Type*} [Field F] {n : ℕ}

lemma card_doubleCosets_B :
    Nat.card (DoubleCoset.Quotient (B F n : Set (GL (Fin n) F)) (B F n)) = n.factorial := by
  let f : Perm (Fin n) → DoubleCoset.Quotient (B F n : Set (GL (Fin n) F)) (B F n) :=
    fun w => DoubleCoset.mk (B F n) (B F n) (P F w)
  have bij : Function.Bijective f := by
    constructor
    · intro v w h
      obtain ⟨a, ha, b, hb, e⟩ := DoubleCoset.eq.mp h
      have h1 : P F w ∈ cell F v := ⟨a, ha, b, hb, e⟩
      have h2 : P F w ∈ cell F w := ⟨1, one_mem _, 1, one_mem _, by simp⟩
      exact (Bruhat.partition (P F w)).unique h1 h2
    · intro d
      obtain ⟨g, rfl⟩ := Quotient.exists_rep d
      obtain ⟨w, ⟨a, ha, b, hb, e⟩, _⟩ := Bruhat.partition g
      exact ⟨w, DoubleCoset.eq.mpr ⟨a, ha, b, hb, e⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]

lemma two_lines (l1 l2 m1 m2 : Submodule F (Fin 2 → F)) (a : finrank F l1 = 1)
    (b : finrank F l2 = 1) (c : finrank F m1 = 1) (d : finrank F m2 = 1) (h : l1 ≠ l2)
    (k : m1 ≠ m2) :
    ∃ g : GL (Fin 2) F, l1.map (mulVecLin g.val) = m1 ∧ l2.map (mulVecLin g.val) = m2 := by
  have basis : ∀ l1 l2 : Submodule F (Fin 2 → F), finrank F l1 = 1 → finrank F l2 = 1 → l1 ≠ l2 →
      ∃ v : Basis (Fin 2) F (Fin 2 → F), l1 = Submodule.span F {v 0} ∧ l2 = Submodule.span F {v 1} := by
    intro l1 l2 a b h
    have gen : ∀ l : Submodule F (Fin 2 → F), finrank F l = 1 → ∃ v : Fin 2 → F, v ≠ 0 ∧ l = Submodule.span F {v} := by
      intro l hl
      have : l ≠ ⊥ := by
        rintro rfl; simp at hl
      obtain ⟨v, hv, v0⟩ := l.ne_bot_iff.mp this
      refine ⟨v, v0, (Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem v l).mpr hv) ?_).symm⟩
      rw [finrank_span_singleton v0, hl]
    obtain ⟨x, x0, rfl⟩ := gen l1 a
    obtain ⟨y, y0, rfl⟩ := gen l2 b
    have li : LinearIndependent F ![x, y] := by
      rw [LinearIndependent.pair_iff' x0]
      intro c e
      have c0 : c ≠ 0 := by
        rintro rfl; rw [zero_smul] at e; exact y0 e.symm
      apply h
      rw [← e, Submodule.span_singleton_smul_eq (IsUnit.mk0 c c0)]
    refine ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp), ?_, ?_⟩ <;> simp
  obtain ⟨v, v1, v2⟩ := basis l1 l2 a b h
  obtain ⟨w, w1, w2⟩ := basis m1 m2 c d k
  let e : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) := v.equiv w (Equiv.refl _)
  have det : (LinearMap.toMatrix' e.toLinearMap).det ≠ 0 := by
    rw [LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' e).ne_zero
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ det, ?_⟩
  have m : mulVecLin (GeneralLinearGroup.mkOfDetNeZero _ det).val = e.toLinearMap := by
    change mulVecLin (LinearMap.toMatrix' e.toLinearMap) = _
    exact LinearMap.mulVecLin_toMatrix' _
  rw [m, v1, v2, w1, w2]
  constructor <;> rw [Submodule.map_span, Set.image_singleton] <;> congr 2 <;>
    exact v.equiv_apply _ w (Equiv.refl _)

/-- Part (c) of exercise 10. -/
theorem relativePositionFlags (F : Type*) [Field F] (n : ℕ) :
    Nat.card (DoubleCoset.Quotient (B F n : Set (GL (Fin n) F)) (B F n)) = n.factorial ∧
    (∀ l1 l2 m1 m2 : Submodule F (Fin 2 → F), finrank F l1 = 1 → finrank F l2 = 1 →
      finrank F m1 = 1 → finrank F m2 = 1 → l1 ≠ l2 → m1 ≠ m2 →
      ∃ g : GL (Fin 2) F, l1.map (mulVecLin g.val) = m1 ∧ l2.map (mulVecLin g.val) = m2) ∧
    (∀ V W : CompleteFlag F (Fin n → F) n, ∃ g : GL (Fin n) F, g • V = W) ∧
    Nat.card ((Quotient.mk'' : _ → MulAction.orbitRel.Quotient (GL (Fin n) F)
        (CompleteFlag F (Fin n → F) n × CompleteFlag F (Fin n → F) n)) '' {p | p.1 ≠ p.2}) =
      n.factorial - 1 ∧
    (3 ≤ n → 2 < n.factorial) := by
  refine ⟨card_doubleCosets_B, two_lines, ?_, ?_, ?_⟩
  · intro V W
    obtain ⟨a, ha⟩ := exists_smul_std V
    obtain ⟨b, hb⟩ := exists_smul_std W
    exact ⟨b * a⁻¹, by rw [← ha, mul_smul, inv_smul_smul, hb]⟩
  · let f : Perm (Fin n) → MulAction.orbitRel.Quotient (GL (Fin n) F)
        (CompleteFlag F (Fin n → F) n × CompleteFlag F (Fin n → F) n) :=
      fun w => Quotient.mk'' (std F n, P F w • std F n)
    have inj : Function.Injective f := by
      intro v w h
      have m : (std F n, P F v • std F n) ∈ MulAction.orbit (GL (Fin n) F)
          (std F n, P F w • std F n) := Quotient.exact' h
      exact (Bruhat.orbits (std F n) (P F v • std F n)).unique
        (MulAction.mem_orbit_self _) m
    have eq : (Quotient.mk'' : _ → MulAction.orbitRel.Quotient (GL (Fin n) F)
        (CompleteFlag F (Fin n → F) n × CompleteFlag F (Fin n → F) n)) '' {p | p.1 ≠ p.2} =
        f '' {w | w ≠ 1} := by
      have diag : ∀ (g : GL (Fin n) F) (w : Perm (Fin n)),
          (g • std F n = g • (P F w • std F n)) ↔ w = 1 := by
        intro g w
        rw [smul_left_cancel_iff, eq_comm, smul_std_iff]
        constructor
        · intro h
          exact (Bruhat.partition (P F w)).unique ⟨1, one_mem _, 1, one_mem _, by simp⟩
            ⟨P F w, h, 1, one_mem _, by simp⟩
        · rintro rfl
          rw [map_one]; exact one_mem _
      ext q
      constructor
      · rintro ⟨⟨V, W⟩, h, rfl⟩
        obtain ⟨w, ⟨g, hg⟩, _⟩ := Bruhat.orbits V W
        have h1 : g • std F n = V := congrArg Prod.fst hg
        have h2 : g • (P F w • std F n) = W := congrArg Prod.snd hg
        refine ⟨w, fun e => h ?_, Quotient.sound' ⟨g⁻¹, ?_⟩⟩
        · change V = W
          rw [← h1, ← h2]; exact (diag g w).mpr e
        · change g⁻¹ • (V, W) = _
          rw [← hg, inv_smul_smul]
      · rintro ⟨w, hw, rfl⟩
        refine ⟨(std F n, P F w • std F n), fun e => hw ?_, rfl⟩
        exact (diag 1 w).mp (by rw [one_smul, one_smul]; exact e)
    rw [eq, Nat.card_image_of_injective inj]
    have : {w : Perm (Fin n) | w ≠ 1} = ({1} : Set (Perm (Fin n)))ᶜ := rfl
    rw [this, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, Nat.card_perm,
      Nat.card_fin]
  · intro h
    have : Nat.factorial 3 ≤ n.factorial := Nat.factorial_le h
    have e : Nat.factorial 3 = 6 := rfl
    omega

/-- x.grp.linear.borel-and-bruhat.10.solution -/
theorem solution10 :
    (∀ (Γ : Type*) [Group Γ] (H : Subgroup Γ),
      ∃ e : MulAction.orbitRel.Quotient Γ ((Γ ⧸ H) × (Γ ⧸ H)) ≃ DoubleCoset.Quotient (H : Set Γ) H,
      ∀ a c : Γ, e (Quotient.mk'' ((a : Γ ⧸ H), (c : Γ ⧸ H))) = DoubleCoset.mk H H (a⁻¹ * c)) ∧
    (∀ (Γ : Type*) [Group Γ] (H : Subgroup Γ), H ≠ ⊤ →
      ((∀ x y x' y' : Γ ⧸ H, x ≠ y → x' ≠ y' → ∃ g : Γ, g • x = x' ∧ g • y = y') ↔
      Nat.card (DoubleCoset.Quotient (H : Set Γ) H) = 2)) ∧
    (∀ (F : Type*) [Field F] (n : ℕ),
      Nat.card (DoubleCoset.Quotient (B F n : Set (GL (Fin n) F)) (B F n)) = n.factorial ∧
      (∀ l1 l2 m1 m2 : Submodule F (Fin 2 → F), finrank F l1 = 1 → finrank F l2 = 1 →
      finrank F m1 = 1 → finrank F m2 = 1 → l1 ≠ l2 → m1 ≠ m2 →
      ∃ g : GL (Fin 2) F, l1.map (mulVecLin g.val) = m1 ∧ l2.map (mulVecLin g.val) = m2) ∧
      (∀ V W : CompleteFlag F (Fin n → F) n, ∃ g : GL (Fin n) F, g • V = W) ∧
      Nat.card ((Quotient.mk'' : _ → MulAction.orbitRel.Quotient (GL (Fin n) F)
      (CompleteFlag F (Fin n → F) n × CompleteFlag F (Fin n → F) n)) '' {p | p.1 ≠ p.2}) =
      n.factorial - 1 ∧
      (3 ≤ n → 2 < n.factorial)) :=
  ⟨fun _ _ H => orbitsEquivDoubleCosets H, fun _ _ H h => twoTransitiveIff H h,
    fun F _ n => relativePositionFlags F n⟩

/-! ### Exercise 11 -/

lemma memB2 (g : GL (Fin 2) F) : g ∈ B F 2 ↔ g.val 1 0 = 0 := by
  constructor
  · intro h; exact h 1 0 (by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)

/-- x.grp.linear.borel-and-bruhat.11.solution -/
theorem productsInBigCell (F : Type*) [Field F] :
    (∀ g : GL (Fin 2) F, ∃ x y : GL (Fin 2) F, x.val 1 0 ≠ 0 ∧ y.val 1 0 ≠ 0 ∧ g = x * y) ∧
    (Finite F →
      Nat.card {p : GL (Fin 2) F × GL (Fin 2) F //
        p.1.val 1 0 ≠ 0 ∧ p.2.val 1 0 ≠ 0 ∧ p.1 * p.2 ∈ B F 2} =
          Nat.card F ^ 3 * (Nat.card F - 1) ^ 4 ∧
      (Nat.card {p : GL (Fin 2) F × GL (Fin 2) F //
        p.1.val 1 0 ≠ 0 ∧ p.2.val 1 0 ≠ 0 ∧ p.1 * p.2 ∈ B F 2} : ℚ) /
        (Nat.card {x : GL (Fin 2) F // x.val 1 0 ≠ 0} : ℚ) ^ 2 = 1 / Nat.card F) := by
  constructor
  · intro g
    have key : ∀ x : GL (Fin 2) F, x.val 1 0 ≠ 0 →
        x.val 0 0 * g.val 1 0 - x.val 1 0 * g.val 0 0 ≠ 0 →
        ∃ x y : GL (Fin 2) F, x.val 1 0 ≠ 0 ∧ y.val 1 0 ≠ 0 ∧ g = x * y := by
      intro x hx h
      refine ⟨x, x⁻¹ * g, hx, fun e => h ?_, (mul_inv_cancel_left _ _).symm⟩
      have eq : x.val * (x⁻¹ * g).val = g.val := by
        rw [← Units.val_mul, mul_inv_cancel_left]
      have a := congrFun (congrFun eq 0) 0
      have b := congrFun (congrFun eq 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, e, mul_zero, add_zero] at a b
      rw [← a, ← b]; ring
    by_cases h : g.val 0 0 = 0
    · have h10 : g.val 1 0 ≠ 0 := by
        intro e
        have : g.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
        rw [det_fin_two, h, e] at this
        simp at this
      have det : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by simp [det_fin_two]
      refine key (GeneralLinearGroup.mkOfDetNeZero _ det) ?_ ?_
      · change (1 : F) ≠ 0
        exact one_ne_zero
      · change (1 : F) * g.val 1 0 - 1 * g.val 0 0 ≠ 0
        simpa [h] using h10
    · have det : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by simp [det_fin_two]
      refine key (GeneralLinearGroup.mkOfDetNeZero _ det) ?_ ?_
      · change (1 : F) ≠ 0
        exact one_ne_zero
      · change (0 : F) * g.val 1 0 - 1 * g.val 0 0 ≠ 0
        simpa using h
  · intro _
    have := Fintype.ofFinite F
    obtain ⟨q, hq⟩ : ∃ q, Nat.card F = q + 1 := ⟨Nat.card F - 1, by
      have := Nat.card_pos (α := F); omega⟩
    have hq0 : 1 ≤ q := by
      have := Finite.one_lt_card (α := F); omega
    have cB : Nat.card (B F 2) = q ^ 2 * (q + 1) := by
      rw [card_B, hq]; simp
    have cG : Nat.card (GL (Fin 2) F) = ((q+1)^2 - 1) * ((q+1)^2 - (q+1)) := by
      rw [Matrix.card_GL_field, ← Nat.card_eq_fintype_card, hq, Fin.prod_univ_two]
      simp
    have cC : Nat.card {x : GL (Fin 2) F // x.val 1 0 ≠ 0} = q ^ 2 * (q + 1) ^ 2 := by
      have e : {x : GL (Fin 2) F // x.val 1 0 ≠ 0} ≃ ((B F 2 : Set (GL (Fin 2) F))ᶜ : Set _) :=
        Equiv.subtypeEquivRight fun x => not_congr (memB2 x).symm
      rw [Nat.card_congr e, Nat.card_coe_set_eq, Set.ncard_compl, cG]
      change _ - Nat.card (B F 2) = _
      rw [cB]
      have h1 : (q+1)^2 - 1 = q * (q+2) := Nat.sub_eq_of_eq_add (by ring)
      have h2 : (q+1)^2 - (q+1) = (q+1) * q := Nat.sub_eq_of_eq_add (by ring)
      rw [h1, h2]
      exact Nat.sub_eq_of_eq_add (by ring)
    have nB : ∀ (x b : GL (Fin 2) F), x.val 1 0 ≠ 0 → b ∈ B F 2 → (x⁻¹ * b).val 1 0 ≠ 0 := by
      intro x b hx hb h
      apply hx
      apply (memB2 x).mp
      have : x = b * (x⁻¹ * b)⁻¹ := by group
      rw [this]
      exact mul_mem hb (inv_mem ((memB2 _).mpr h))
    let e : {p : GL (Fin 2) F × GL (Fin 2) F //
          p.1.val 1 0 ≠ 0 ∧ p.2.val 1 0 ≠ 0 ∧ p.1 * p.2 ∈ B F 2} ≃
        {x : GL (Fin 2) F // x.val 1 0 ≠ 0} × B F 2 :=
      { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.1 * p.1.2, p.2.2.2⟩)
        invFun := fun p => ⟨(p.1.1, p.1.1⁻¹ * p.2.1), p.1.2, nB _ _ p.1.2 p.2.2,
          by rw [mul_inv_cancel_left]; exact p.2.2⟩
        left_inv := fun p => Subtype.ext (Prod.ext rfl (inv_mul_cancel_left _ _))
        right_inv := fun p => Prod.ext rfl (Subtype.ext (mul_inv_cancel_left _ _)) }
    have cP : Nat.card {p : GL (Fin 2) F × GL (Fin 2) F //
        p.1.val 1 0 ≠ 0 ∧ p.2.val 1 0 ≠ 0 ∧ p.1 * p.2 ∈ B F 2} =
          (q ^ 2 * (q + 1) ^ 2) * (q ^ 2 * (q+1)) := by
      rw [Nat.card_congr e, Nat.card_prod, cC, cB]
    refine ⟨?_, ?_⟩
    · rw [cP, hq, Nat.add_sub_cancel]; ring
    · rw [cP, cC, hq]
      have : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have : (q : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp

/-! ### Exercise 12 -/

/-- Part (a) of exercise 12. -/
theorem centraliserTorus (F : Type*) [Field F] (n : ℕ) (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1) :
    centralizer (Monomial.T n F : Set (GL (Fin n) F)) = Monomial.T n F ∧
    ∃ φ : normalizer (Monomial.T n F : Set (GL (Fin n) F)) →* Perm (Fin n),
      Function.Surjective φ ∧
      φ.ker = (centralizer (Monomial.T n F : Set (GL (Fin n) F))).subgroupOf
        (normalizer (Monomial.T n F : Set (GL (Fin n) F))) := by
  obtain ⟨a, a0, a1⟩ := hF
  have hc : centralizer (Monomial.T n F : Set (GL (Fin n) F)) = Monomial.T n F := by
    apply le_antisymm
    · intro g hg
      rw [Monomial.mem_T]
      intro k i hki
      let t : Fin n → Fˣ := Function.update 1 i (Units.mk0 a a0)
      have e := mem_centralizer_iff.mp hg (Monomial.D t) ⟨t, rfl⟩
      have e' := congrArg (fun x : GL (Fin n) F => x.val k i) e
      change (diagonal (fun j => (t j : F)) * g.val : Matrix (Fin n) (Fin n) F) k i =
        (g.val * diagonal (fun j => (t j : F)) : Matrix (Fin n) (Fin n) F) k i at e'
      rw [diagonal_mul, mul_diagonal] at e'
      simp only [t, Function.update_of_ne hki, Function.update_self, Pi.one_apply,
        Units.val_one, one_mul, Units.val_mk0] at e'
      by_contra h
      exact a1 (mul_left_cancel₀ h (by rw [mul_one]; exact e'.symm))
    · rintro _ ⟨s, rfl⟩
      rw [mem_centralizer_iff]
      rintro _ ⟨t, rfl⟩
      rw [← map_mul, ← map_mul, mul_comm]
  refine ⟨hc, ?_⟩
  have three : ∃ x y z : F, x ≠ y ∧ x ≠ z ∧ y ≠ z :=
    ⟨0, 1, a, zero_ne_one, a0.symm, a1.symm⟩
  have hN := (Monomial.monomialGroup n F).2.2.2 three
  rw [hc, ← hN]
  let e : Monomial.N n F ≃* (Fin n → Fˣ) ⋊[Monomial.permute n F] Perm (Fin n) :=
    (MulEquiv.ofBijective _ Monomial.mulMap_bijective).symm
  refine ⟨SemidirectProduct.rightHom.comp e.toMonoidHom,
    SemidirectProduct.rightHom_surjective.comp e.surjective, ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := e.symm.surjective x
  rw [MonoidHom.mem_ker, mem_subgroupOf]
  change (e (e.symm y)).right = 1 ↔ (Monomial.D y.left * Monomial.P y.right) ∈ Monomial.T n F
  rw [e.apply_symm_apply]
  constructor
  · intro h
    rw [h, map_one, mul_one]
    exact ⟨y.left, rfl⟩
  · rintro ⟨s, hs⟩
    have : Monomial.D (F := F) s * Monomial.P 1 = Monomial.D y.left * Monomial.P y.right := by
      rw [map_one, mul_one]; exact hs
    exact (Monomial.pair_unique this).2.symm

/-- Part (b) of exercise 12. -/
theorem torusOverF2 (n : ℕ) :
    Monomial.T n (ZMod 2) = ⊥ ∧
    centralizer (Monomial.T n (ZMod 2) : Set (GL (Fin n) (ZMod 2))) = ⊤ ∧
    normalizer (Monomial.T n (ZMod 2) : Set (GL (Fin n) (ZMod 2))) = ⊤ ∧
    (centralizer (Monomial.T n (ZMod 2) : Set (GL (Fin n) (ZMod 2)))).subgroupOf
      (normalizer (Monomial.T n (ZMod 2) : Set (GL (Fin n) (ZMod 2)))) = ⊤ := by
  have u : ∀ x : (ZMod 2)ˣ, x = 1 := by decide
  have h : Monomial.T n (ZMod 2) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨t, rfl⟩
    have : t = 1 := funext fun i => u _
    rw [this, map_one]; exact one_mem _
  have c : centralizer (Monomial.T n (ZMod 2) : Set (GL (Fin n) (ZMod 2))) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [mem_centralizer_iff, h]
    intro x hx
    rw [coe_bot, Set.mem_singleton_iff] at hx
    rw [hx, one_mul, mul_one]
  refine ⟨h, c, ?_, ?_⟩
  · exact top_unique (c ▸ centralizer_le_normalizer _)
  · rw [c, top_subgroupOf]

/-- Part (c) of exercise 12. -/
theorem monomialNotNormal (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) :
    ¬ (Monomial.N n F).Normal := by
  intro h
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have ij : i ≠ j := by simp [i, j, Fin.ext_iff]
  let E : GL (Fin n) F := GeneralLinearGroup.transvection i j ij 1
  have m : Monomial.P (F := F) (swap i j) ∈ Monomial.N n F := (Monomial.mem_N _).mpr ⟨1, swap i j, by simp⟩
  have mon := h.conj_mem _ m E
  set g := E * Monomial.P (F := F) (swap i j) * E⁻¹ with hg
  have eq : g.val * Matrix.transvection i j 1 =
      Matrix.transvection i j 1 * Monomial.pm (swap i j) := by
    have : g * E = E * Monomial.P (swap i j) := by rw [hg]; group
    exact congrArg Units.val this
  have row : ∀ k, g.val j k + (if k = j then g.val j i else 0) = if k = i then 1 else 0 := by
    intro k
    have e := congrFun (congrFun eq j) k
    rw [transvection_mul_apply_of_ne i j j k ij.symm] at e
    have r : Monomial.pm (F := F) (swap i j) j k = if k = i then 1 else 0 := by
      change (if j = swap i j k then (1:F) else 0) = _
      refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
      rw [eq_comm, swap_apply_eq_iff, swap_apply_right]
    rw [r] at e
    by_cases hk : k = j
    · subst hk
      rw [mul_transvection_apply_same] at e
      simpa using e
    · rw [mul_transvection_apply_of_ne i j j k hk] at e
      simpa [hk] using e
  have a : g.val j i = 1 := by
    have := row i
    simpa [ij] using this
  have b : g.val j j = -1 := by
    have := row j
    rw [a] at this
    simp [ij.symm] at this
    exact eq_neg_of_add_eq_zero_left this
  exact ij ((mon.1 j).unique (by rw [a]; exact one_ne_zero)
    (by rw [b]; exact neg_ne_zero.mpr one_ne_zero))

/-- x.grp.linear.borel-and-bruhat.12.solution -/
theorem solution12 :
    (∀ (F : Type*) [Field F] (n : ℕ), (∃ a : F, a ≠ 0 ∧ a ≠ 1) →
      (centralizer (Monomial.T n F : Set (GL (Fin n) F)) = Monomial.T n F ∧
      ∃ φ : normalizer (Monomial.T n F : Set (GL (Fin n) F)) →* Perm (Fin n),
      Function.Surjective φ ∧
      φ.ker = (centralizer (Monomial.T n F : Set (GL (Fin n) F))).subgroupOf
      (normalizer (Monomial.T n F : Set (GL (Fin n) F))))) ∧
    (∀ n : ℕ,
      Monomial.T n (ZMod 2) = ⊥ ∧
      centralizer (Monomial.T n (ZMod 2) : Set (GL (Fin n) (ZMod 2))) = ⊤ ∧
      normalizer (Monomial.T n (ZMod 2) : Set (GL (Fin n) (ZMod 2))) = ⊤ ∧
      (centralizer (Monomial.T n (ZMod 2) : Set (GL (Fin n) (ZMod 2)))).subgroupOf
      (normalizer (Monomial.T n (ZMod 2) : Set (GL (Fin n) (ZMod 2)))) = ⊤) ∧
    (∀ (F : Type*) [Field F] (n : ℕ), 2 ≤ n → ¬ (Monomial.N n F).Normal) :=
  ⟨fun F _ n h => centraliserTorus F n h, torusOverF2, fun F _ n h => monomialNotNormal F n h⟩

/-! ### Exercise 13 -/

section E13
open Arche.Lessons.Astra.LinearBorelAndBruhat2.Parabolic

def step (J : Finset (Fin 3)) (A : Finset (Perm (Fin 4))) : Finset (Perm (Fin 4)) :=
  A ∪ A.biUnion (fun a => J.image (fun i => a * s i))

def cl (J : Finset (Fin 3)) : Finset (Perm (Fin 4)) := (step J)^[6] {1}

lemma cl_le (J : Finset (Fin 3)) : ∀ w ∈ cl J, w ∈ W (J : Set (Fin 3)) := by
  have : ∀ k, ∀ w ∈ (step J)^[k] {1}, w ∈ W (J : Set (Fin 3)) := by
    intro k
    induction k with
    | zero =>
      intro w hw
      simp at hw
      subst hw; exact one_mem _
    | succ k ih =>
      intro w hw
      rw [Function.iterate_succ_apply'] at hw
      unfold step at hw
      rw [Finset.mem_union, Finset.mem_biUnion] at hw
      rcases hw with h | ⟨a, ha, h⟩
      · exact ih _ h
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
        exact mul_mem (ih _ ha) (subset_closure ⟨i, hi, rfl⟩)
  exact this 6

lemma cl_closed : ∀ J : Finset (Fin 3), 1 ∈ cl J ∧ ∀ x ∈ cl J, ∀ i ∈ J, x * s i ∈ cl J := by
  decide +kernel

lemma mem_cl (J : Finset (Fin 3)) (w : Perm (Fin 4)) : w ∈ W (J : Set (Fin 3)) ↔ w ∈ cl J := by
  refine ⟨fun h => ?_, cl_le J w⟩
  induction h using Subgroup.closure_induction_right with
  | one => exact (cl_closed J).1
  | mul_right x _ y hy ih =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact (cl_closed J).2 x ih i hi
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨i, hi, rfl⟩ := hy
    rw [s, swap_inv]
    exact (cl_closed J).2 x ih i hi

lemma order_formula (J : Finset (Fin 3)) :
    Nat.card (par (ZMod 2) (J : Set (Fin 3))) = 64 * ∑ w ∈ cl J, 2 ^ inv w := by
  classical
  rw [order_by_cells, card_B, Nat.card_zmod]
  congr 1
  exact (Finset.sum_subtype (p := fun w => w ∈ W (J : Set (Fin 3))) (cl J)
    (fun w => (mem_cl J w).symm) (fun w => 2 ^ inv w)).symm

/-- The number of the block to which the index `i` belongs. -/
def bl (J : Finset (Fin 3)) (i : Fin 4) : ℕ :=
  (Finset.univ.filter (fun k : Fin 3 => k ∉ J ∧ k.val < i.val)).card

lemma shape (J : Finset (Fin 3)) (g : GL (Fin 4) (ZMod 2)) :
    g ∈ par (ZMod 2) (J : Set (Fin 3)) ↔ g.val.BlockTriangular (bl J) := by
  classical
  rw [triangular]
  have e : ∀ i, (block (J : Set (Fin 3)) i).val = bl J i := by
    intro i
    unfold block cuts bl
    dsimp only
    rw [Finset.filter_filter]
    congr 1
    ext k; simp
  have lt : ∀ i j, (block (J : Set (Fin 3)) j < block (J : Set (Fin 3)) i ↔ bl J j < bl J i) := by
    intro i j
    rw [← e, ← e]; rfl
  exact ⟨fun h i j x => h ((lt i j).mpr x), fun h i j x => h ((lt i j).mp x)⟩

/-- x.grp.linear.borel-and-bruhat.13.solution -/
theorem subgroupsAboveBorel :
    (∀ H : Subgroup (GL (Fin 4) (ZMod 2)), B (ZMod 2) 4 ≤ H →
      ∃! J : Finset (Fin 3), par (ZMod 2) (J : Set (Fin 3)) = H) ∧
    (∀ J : Finset (Fin 3), B (ZMod 2) 4 ≤ par (ZMod 2) (J : Set (Fin 3))) ∧
    Nat.card {H : Subgroup (GL (Fin 4) (ZMod 2)) // B (ZMod 2) 4 ≤ H} = 8 ∧
    (∀ J : Finset (Fin 3), ∀ g : GL (Fin 4) (ZMod 2),
      g ∈ par (ZMod 2) (J : Set (Fin 3)) ↔ g.val.BlockTriangular (bl J)) ∧
    (bl ∅ = ![0,1,2,3] ∧ bl {0} = ![0,0,1,2] ∧ bl {1} = ![0,1,1,2] ∧ bl {2} = ![0,1,2,2] ∧
      bl {0,2} = ![0,0,1,1] ∧ bl {0,1} = ![0,0,0,1] ∧ bl {1,2} = ![0,1,1,1] ∧
      bl {0,1,2} = ![0,0,0,0]) ∧
    (Nat.card (par (ZMod 2) ((∅ : Finset (Fin 3)) : Set (Fin 3))) = 64 ∧
      Nat.card (par (ZMod 2) (({0} : Finset (Fin 3)) : Set (Fin 3))) = 192 ∧
      Nat.card (par (ZMod 2) (({1} : Finset (Fin 3)) : Set (Fin 3))) = 192 ∧
      Nat.card (par (ZMod 2) (({2} : Finset (Fin 3)) : Set (Fin 3))) = 192 ∧
      Nat.card (par (ZMod 2) (({0,2} : Finset (Fin 3)) : Set (Fin 3))) = 576 ∧
      Nat.card (par (ZMod 2) (({0,1} : Finset (Fin 3)) : Set (Fin 3))) = 1344 ∧
      Nat.card (par (ZMod 2) (({1,2} : Finset (Fin 3)) : Set (Fin 3))) = 1344 ∧
      Nat.card (par (ZMod 2) (({0,1,2} : Finset (Fin 3)) : Set (Fin 3))) = 20160) ∧
    (∀ J : Finset (Fin 3), IsCoatom (par (ZMod 2) (J : Set (Fin 3))) ↔ J.card = 2) ∧
    (∀ J : Finset (Fin 3),
      Monomial.P (F := ZMod 2) (swap (1 : Fin 4) 2) ∈ par (ZMod 2) (J : Set (Fin 3)) ↔ 1 ∈ J) ∧
    Nat.card {H : Subgroup (GL (Fin 4) (ZMod 2)) //
      B (ZMod 2) 4 ≤ H ∧ Monomial.P (F := ZMod 2) (swap (1 : Fin 4) 2) ∈ H} = 4 ∧
    (∀ g : GL (Fin 4) (ZMod 2),
      (g ∈ par (ZMod 2) (({0,2} : Finset (Fin 3)) : Set (Fin 3)) ↔
        (stdSpace (ZMod 2) 4 2).map (mulVecLin g.val) = stdSpace (ZMod 2) 4 2) ∧
      (g ∈ par (ZMod 2) (({0,1} : Finset (Fin 3)) : Set (Fin 3)) ↔
        (stdSpace (ZMod 2) 4 3).map (mulVecLin g.val) = stdSpace (ZMod 2) 4 3) ∧
      (g ∈ par (ZMod 2) (({1,2} : Finset (Fin 3)) : Set (Fin 3)) ↔
        (stdSpace (ZMod 2) 4 1).map (mulVecLin g.val) = stdSpace (ZMod 2) 4 1)) ∧
    ((∀ w : Perm (Fin 4), w ∈ W (({0,2} : Finset (Fin 3)) : Set (Fin 3)) ↔
        w ∈ ({1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3} : Finset (Perm (Fin 4)))) ∧
      Arche.Lessons.CertFour.PermSign.Shared.inv (1 : Perm (Fin 4)) = 0 ∧ Arche.Lessons.CertFour.PermSign.Shared.inv (swap (0 : Fin 4) 1) = 1 ∧ Arche.Lessons.CertFour.PermSign.Shared.inv (swap (2 : Fin 4) 3) = 1 ∧
      Arche.Lessons.CertFour.PermSign.Shared.inv (swap (0 : Fin 4) 1 * swap 2 3) = 2) := by
  classical
  have uniq : ∀ H : Subgroup (GL (Fin 4) (ZMod 2)), B (ZMod 2) 4 ≤ H →
      ∃! J : Finset (Fin 3), par (ZMod 2) (J : Set (Fin 3)) = H := by
    intro H h
    obtain ⟨J, hJ, u⟩ := unique h
    refine ⟨J.toFinset, by simpa using hJ, fun K hK => ?_⟩
    have := u _ hK
    ext x; simp [← this]
  have le : ∀ J : Finset (Fin 3), B (ZMod 2) 4 ≤ par (ZMod 2) (J : Set (Fin 3)) :=
    fun J => contains _
  have refl : ∀ J : Finset (Fin 3),
      Monomial.P (F := ZMod 2) (swap (1 : Fin 4) 2) ∈ par (ZMod 2) (J : Set (Fin 3)) ↔ 1 ∈ J :=
    fun J => reflection (F := ZMod 2) (J : Set (Fin 3)) 1
  let e : Finset (Fin 3) ≃ {H : Subgroup (GL (Fin 4) (ZMod 2)) // B (ZMod 2) 4 ≤ H} :=
    Equiv.ofBijective (fun J => ⟨par (ZMod 2) (J : Set (Fin 3)), le J⟩) (by
      constructor
      · intro J K h
        have h' : par (ZMod 2) (J : Set (Fin 3)) = par (ZMod 2) (K : Set (Fin 3)) :=
          congrArg Subtype.val h
        exact (uniq _ (le K)).unique h' rfl
      · rintro ⟨H, h⟩
        obtain ⟨J, hJ, _⟩ := uniq H h
        exact ⟨J, Subtype.ext hJ⟩)
  have stab : ∀ (J : Finset (Fin 3)) (i : Fin 3), (J : Set (Fin 3)) = {i}ᶜ →
      ∀ g : GL (Fin 4) (ZMod 2), g ∈ par (ZMod 2) (J : Set (Fin 3)) ↔
        (stdSpace (ZMod 2) 4 (i.val+1)).map (mulVecLin g.val) = stdSpace (ZMod 2) 4 (i.val+1) := by
    intro J i h g
    rw [h]; exact stabilizer i g
  have compl : ∀ (J : Finset (Fin 3)) (i : Fin 3), J = {i}ᶜ → (J : Set (Fin 3)) = {i}ᶜ := by
    intro J i h
    rw [h, Finset.coe_compl, Finset.coe_singleton]
  refine ⟨uniq, le, ?_, shape, ?_, ?_, ?_, refl, ?_,
    fun g => ⟨stab _ 1 (compl _ _ (by decide)) g, stab _ 2 (compl _ _ (by decide)) g,
      stab _ 0 (compl _ _ (by decide)) g⟩, ?_, by decide⟩
  · rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
    rfl
  · decide
  · simp only [order_formula]
    decide +kernel
  · intro J
    rw [max_iff]
    constructor
    · rintro ⟨i, h⟩
      have : J = {i}ᶜ := by
        apply Finset.coe_injective
        rw [h, Finset.coe_compl, Finset.coe_singleton]
      rw [this, Finset.card_compl]; simp
    · intro h
      have : Jᶜ.card = 1 := by rw [Finset.card_compl, h]; rfl
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp this
      refine ⟨i, ?_⟩
      rw [← Finset.coe_singleton, ← hi, Finset.coe_compl, compl_compl]
  · let e' : {J : Finset (Fin 3) // 1 ∈ J} ≃ {H : Subgroup (GL (Fin 4) (ZMod 2)) //
        B (ZMod 2) 4 ≤ H ∧ Monomial.P (F := ZMod 2) (swap (1 : Fin 4) 2) ∈ H} :=
      (e.subtypeEquiv (q := fun H => Monomial.P (F := ZMod 2) (swap (1 : Fin 4) 2) ∈ H.1)
        (fun J => (refl J).symm)).trans (Equiv.subtypeSubtypeEquivSubtypeInter (fun H => B (ZMod 2) 4 ≤ H)
          (fun H => Monomial.P (F := ZMod 2) (swap (1 : Fin 4) 2) ∈ H))
    rw [← Nat.card_congr e', Nat.card_eq_fintype_card]
    decide
  · intro w
    rw [mem_cl]
    have : cl {0,2} = {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3} := by decide +kernel
    rw [this]

end E13

/-! ### Exercise 14 -/

lemma sylow_facts {Γ : Type*} [Group Γ] [Finite Γ] (p : ℕ) [Fact p.Prime] (Q : Subgroup Γ)
    (hQ : Nat.card Q = p ^ (Nat.card Γ).factorization p) :
    (∀ R ≤ normalizer (Q : Set Γ), Nat.card R = Nat.card Q → R = Q) ∧
    normalizer (normalizer (Q : Set Γ) : Set Γ) = normalizer (Q : Set Γ) := by
  have uniq : ∀ R ≤ normalizer (Q : Set Γ), Nat.card R = Nat.card Q → R = Q := by
    intro R hR hc
    have le : Q ≤ normalizer (Q : Set Γ) := le_normalizer
    let M := normalizer (Q : Set Γ)
    have f : (Nat.card M).factorization p = (Nat.card Γ).factorization p := by
      apply le_antisymm
      · exact (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
          (card_subgroup_dvd_card M) p
      · have d : p ^ (Nat.card Γ).factorization p ∣ Nat.card M := hQ ▸ card_dvd_of_le le
        exact ((Fact.out : p.Prime).pow_dvd_iff_le_factorization Nat.card_pos.ne').mp d
    have c : ∀ S : Subgroup Γ, S ≤ M → Nat.card S = Nat.card Q →
        Nat.card (S.subgroupOf M) = p ^ (Nat.card M).factorization p := by
      intro S hS h
      rw [Nat.card_congr (subgroupOfEquivOfLe hS).toEquiv, h, hQ, f]
    let S1 : Sylow p M := Sylow.ofCard (Q.subgroupOf M) (c Q le rfl)
    let S2 : Sylow p M := Sylow.ofCard (R.subgroupOf M) (c R hR hc)
    have n1 : (S1 : Subgroup M).Normal := by
      change (Q.subgroupOf (normalizer (Q : Set Γ))).Normal
      infer_instance
    have := Sylow.unique_of_normal S1 n1
    have e : S2 = S1 := Subsingleton.elim _ _
    have e' : R.subgroupOf M = Q.subgroupOf M := congrArg (fun S : Sylow p M => (S : Subgroup M)) e
    have := congrArg (map M.subtype) e'
    rwa [map_subgroupOf_eq_of_le hR, map_subgroupOf_eq_of_le le] at this
  refine ⟨uniq, le_antisymm ?_ le_normalizer⟩
  intro g hg
  have le : Q ≤ normalizer (Q : Set Γ) := le_normalizer
  have m : Q.map (MulAut.conj g).toMonoidHom ≤ normalizer (Q : Set Γ) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_normalizer_iff.mp hg x).mp (le hx)
  have e := uniq _ m (card_map_of_injective (MulAut.conj g).injective)
  rw [mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    change h ∈ Q at hh
    have : (MulAut.conj g).toMonoidHom h ∈ Q.map (MulAut.conj g).toMonoidHom := mem_map_of_mem _ hh
    rwa [e] at this
  · intro hh
    change g * h * g⁻¹ ∈ Q at hh
    have : g * h * g⁻¹ ∈ Q.map (MulAut.conj g).toMonoidHom := e.symm ▸ hh
    obtain ⟨x, hx, ex⟩ := this
    have : x = h := (MulAut.conj g).injective ex
    exact this ▸ hx

/-- x.grp.linear.borel-and-bruhat.14.solution -/
theorem borelNormaliser (F : Type*) [Field F] [Finite F] (n p : ℕ) [Fact p.Prime] [CharP F p] :
    (∀ Q ≤ B F n, Nat.card Q = Nat.card (U F n) → Q = U F n) ∧
    normalizer (B F n : Set (GL (Fin n) F)) = B F n ∧
    (∀ (Γ : Type*) [Group Γ] [Finite Γ] (r : ℕ) [Fact r.Prime] (Q : Subgroup Γ),
      Nat.card Q = r ^ (Nat.card Γ).factorization r →
      normalizer (normalizer (Q : Set Γ) : Set Γ) = normalizer (Q : Set Γ)) := by
  obtain ⟨S, hS⟩ := exists_sylow_U (F := F) (n := n) (p := p) GeneralLinearByOrder.card_GL
  have c : Nat.card (U F n) = p ^ (Nat.card (GL (Fin n) F)).factorization p := by
    rw [← hS]; exact S.card_eq_multiplicity
  have h := sylow_facts p (U F n) c
  rw [Normalizer.nu] at h
  exact ⟨h.1, h.2, fun Γ _ _ r _ Q hQ => (sylow_facts r Q hQ).2⟩

/-! ### Exercise 15 -/

lemma sylow_count (F : Type*) [Field F] [Finite F] (n p : ℕ) [Fact p.Prime] [CharP F p] :
    Nat.card (Sylow p (GL (Fin n) F)) =
      ∏ i ∈ Finset.range n, ∑ t ∈ Finset.range (i + 1), Nat.card F ^ t :=
  ((Normalizer.certificate F n).2.2.2.2 p).1.card_sylow_sum

lemma charp_of_card (F : Type*) [Field F] [Finite F] (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0)
    (h : Nat.card F = p ^ k) : CharP F p := by
  have := Fintype.ofFinite F
  obtain ⟨r, hr⟩ := CharP.exists F
  obtain ⟨m, rp, hm⟩ := FiniteField.card F r
  have : p ∣ r ^ (m : ℕ) := by
    rw [← hm, ← Nat.card_eq_fintype_card, h]; exact dvd_pow_self p hk
  have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) rp).mp
    ((Fact.out : p.Prime).dvd_of_dvd_pow this)
  subst this; exact hr

lemma count_flags_fixed (F : Type*) [Field F] [Finite F] :
    let t : GL (Fin 3) F := GeneralLinearGroup.transvection 0 2 (by decide) 1
    Nat.card {W : CompleteFlag F (Fin 3 → F) 3 // t • W = W} = 2 * Nat.card F + 1 := by
  intro t
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  let e0 : Fin 3 → F := Pi.single 0 1
  let V2 := stdSpace F 3 2
  have dV : finrank F V2 = 2 := finrank_stdSpace (by omega)
  have e0V : e0 ∈ V2 := single_mem_stdSpace (by decide)
  have e00 : e0 ≠ 0 := by
    intro h; have := congrFun h 0; simp [e0] at this
  let A : Submodule F (Fin 3 → F) := Submodule.span F {e0}
  have dA : finrank F A = 1 := finrank_span_singleton e00
  have AV : A ≤ V2 := (Submodule.span_singleton_le_iff_mem _ _).mpr e0V
  have V2mem : ∀ v : Fin 3 → F, v ∈ V2 ↔ v 2 = 0 := by
    intro v
    rw [mem_stdSpace]
    constructor
    · intro h; exact h 2 (by decide)
    · intro h i hi
      have : i = 2 := by omega
      rw [this, h]
  have act : ∀ v : Fin 3 → F, t.val *ᵥ v = v + v 2 • e0 := by
    intro v
    change (Matrix.transvection 0 2 1 : Matrix (Fin 3) (Fin 3) F) *ᵥ v = _
    rw [Matrix.transvection, add_mulVec, one_mulVec, single_mulVec, one_mul]
    congr 1
    ext i
    by_cases h : i = 0
    · subst h; simp [e0]
    · simp [e0, h]
  have inv : ∀ X : Submodule F (Fin 3 → F),
      X.map (mulVecLin t.val) = X ↔ ∀ v ∈ X, v 2 • e0 ∈ X := by
    intro X
    constructor
    · intro h v hv
      have m : t.val *ᵥ v ∈ X := by
        rw [← h]; exact ⟨v, hv, rfl⟩
      rw [act] at m
      exact (X.add_mem_iff_right hv).mp m
    · intro h
      refine Submodule.eq_of_le_of_finrank_eq ?_
        (Submodule.equivMapOfInjective _ (mulVecLin_injective t) _).finrank_eq.symm
      rintro _ ⟨v, hv, rfl⟩
      change t.val *ᵥ v ∈ X
      rw [act]
      exact X.add_mem hv (h v hv)
  have line : ∀ L : Submodule F (Fin 3 → F), finrank F L = 1 →
      (L.map (mulVecLin t.val) = L ↔ L ≤ V2) := by
    intro L dL
    rw [inv]
    constructor
    · intro h v hv
      rw [V2mem]
      by_contra v2
      have m : e0 ∈ L := (L.smul_mem_iff v2).mp (h v hv)
      have : A = L := Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr m) (dA.trans dL.symm)
      rw [← this] at hv
      exact v2 ((V2mem v).mp (AV hv))
    · intro h v hv
      rw [(V2mem v).mp (h hv), zero_smul]
      exact zero_mem _
  have plane : ∀ M : Submodule F (Fin 3 → F), finrank F M = 2 →
      (M.map (mulVecLin t.val) = M ↔ e0 ∈ M) := by
    intro M dM
    rw [inv]
    constructor
    · intro h
      by_cases c : M ≤ V2
      · have : M = V2 := Submodule.eq_of_le_of_finrank_eq c (dM.trans dV.symm)
        rw [this]; exact e0V
      · obtain ⟨v, hv, nv⟩ := not_le_iff_exists_mem_notMem.mp c
        have v2 : v 2 ≠ 0 := fun e => nv ((V2mem v).mpr e)
        exact (M.smul_mem_iff v2).mp (h v hv)
    · exact fun h v _ => M.smul_mem _ h
  let S := {p : Submodule F (Fin 3 → F) × Submodule F (Fin 3 → F) //
    finrank F p.1 = 1 ∧ finrank F p.2 = 2 ∧ p.1 ≤ p.2 ∧ p.1 ≤ V2 ∧ e0 ∈ p.2}
  have top3 : ∀ W : CompleteFlag F (Fin 3 → F) 3, W.space 0 = ⊥ ∧ W.space 3 = ⊤ := by
    intro W
    refine ⟨Submodule.finrank_eq_zero.mp (W.finrank_space 0), Submodule.eq_top_of_finrank_eq ?_⟩
    rw [W.finrank_space, finrank_fin_fun]; rfl
  have fx : ∀ W : CompleteFlag F (Fin 3 → F) 3, t • W = W →
      W.space 1 ≤ V2 ∧ e0 ∈ W.space 2 := by
    intro W h
    have h1 : (W.space 1).map (mulVecLin t.val) = W.space 1 :=
      congrArg (fun X : CompleteFlag F (Fin 3 → F) 3 => X.space 1) h
    have h2 : (W.space 2).map (mulVecLin t.val) = W.space 2 :=
      congrArg (fun X : CompleteFlag F (Fin 3 → F) 3 => X.space 2) h
    exact ⟨(line _ (W.finrank_space 1)).mp h1, (plane _ (W.finrank_space 2)).mp h2⟩
  let f : {W : CompleteFlag F (Fin 3 → F) 3 // t • W = W} → S := fun W =>
    ⟨(W.1.space 1, W.1.space 2), W.1.finrank_space 1, W.1.finrank_space 2,
      W.1.mono (by decide : (1 : Fin 4) ≤ 2), (fx _ W.2).1, (fx _ W.2).2⟩
  have fbij : Function.Bijective f := by
    constructor
    · rintro ⟨W, hW⟩ ⟨W', hW'⟩ h
      have h1 : W.space 1 = W'.space 1 := congrArg (fun p : S => p.1.1) h
      have h2 : W.space 2 = W'.space 2 := congrArg (fun p : S => p.1.2) h
      refine Subtype.ext (CompleteFlag.ext (funext fun j => ?_))
      fin_cases j
      · exact (top3 W).1.trans (top3 W').1.symm
      · exact h1
      · exact h2
      · exact (top3 W).2.trans (top3 W').2.symm
    · rintro ⟨⟨L, M⟩, dL, dM, LM, LV, eM⟩
      let W : CompleteFlag F (Fin 3 → F) 3 :=
        { space := ![⊥, L, M, ⊤]
          mono := by
            refine Fin.monotone_iff_le_succ.mpr fun i => ?_
            fin_cases i
            · exact bot_le
            · exact LM
            · exact le_top
          finrank_space := by
            intro j
            fin_cases j
            · exact finrank_bot F _
            · exact dL
            · exact dM
            · change finrank F (⊤ : Submodule F (Fin 3 → F)) = 3
              rw [finrank_top, finrank_fin_fun] }
      have hW : t • W = W := by
        refine CompleteFlag.ext (funext fun j => ?_)
        change (W.space j).map (mulVecLin t.val) = W.space j
        fin_cases j
        · exact Submodule.map_bot _
        · exact (line L dL).mpr LV
        · exact (plane M dM).mpr eM
        · change (⊤ : Submodule F (Fin 3 → F)).map (mulVecLin t.val) = ⊤
          rw [inv]; exact fun _ _ => trivial
      exact ⟨⟨W, hW⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f fbij)]
  let T := {L : Submodule F (Fin 3 → F) // finrank F L = 1 ∧ L ≤ V2 ∧ L ≠ A}
  have join : ∀ L M : Submodule F (Fin 3 → F), finrank F L = 1 → finrank F M = 2 → L ≠ A →
      L ≤ M → A ≤ M → L ⊔ A = M := by
    intro L M dL dM ne LM AM
    refine Submodule.eq_of_le_of_finrank_le (sup_le LM AM) ?_
    have lt : A < L ⊔ A := by
      refine lt_of_le_of_ne le_sup_right fun h => ne ?_
      exact Submodule.eq_of_le_of_finrank_eq (h.symm ▸ le_sup_left) (dL.trans dA.symm)
    have := Submodule.finrank_lt_finrank_of_lt lt
    omega
  have dj : ∀ L : Submodule F (Fin 3 → F), finrank F L = 1 → L ≤ V2 → L ≠ A → L ⊔ A = V2 :=
    fun L dL LV ne => join L V2 dL dV ne LV AV
  let g : Flag.Next A ⊕ T → S := Sum.elim
    (fun M => ⟨(A, M.1), dA, by rw [M.2.2, dA], M.2.1, AV,
      M.2.1 (Submodule.mem_span_singleton_self _)⟩)
    (fun L => ⟨(L.1, V2), L.2.1, dV, L.2.2.1, L.2.2.1, e0V⟩)
  have gbij : Function.Bijective g := by
    constructor
    · rintro (M | L) (M' | L') h
      · have : M.1 = M'.1 := congrArg (fun p : S => p.1.2) h
        rw [Subtype.ext this]
      · have : A = L'.1 := congrArg (fun p : S => p.1.1) h
        exact absurd this.symm L'.2.2.2
      · have : L.1 = A := congrArg (fun p : S => p.1.1) h
        exact absurd this L.2.2.2
      · have : L.1 = L'.1 := congrArg (fun p : S => p.1.1) h
        rw [Subtype.ext this]
    · rintro ⟨⟨L, M⟩, dL, dM, LM, LV, eM⟩
      have AM : A ≤ M := (Submodule.span_singleton_le_iff_mem _ _).mpr eM
      by_cases h : L = A
      · refine ⟨Sum.inl ⟨M, AM, by rw [dA]; exact dM⟩, Subtype.ext ?_⟩
        exact Prod.ext h.symm rfl
      · refine ⟨Sum.inr ⟨L, dL, LV, h⟩, Subtype.ext ?_⟩
        exact Prod.ext rfl ((dj L dL LV h).symm.trans (join L M dL dM h LM AM))
  rw [← Nat.card_congr (Equiv.ofBijective g gbij), Nat.card_sum]
  have c1 : Nat.card (Flag.Next A) = q + 1 := by
    rw [Flag.choices A dA (by omega)]
    change (q ^ 2 - 1) / (q - 1) = q + 1
    have : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      have := Nat.sq_sub_sq q 1
      simpa using this
    rw [this, Nat.mul_div_cancel _ (by omega)]
  have c2 : Nat.card T = q := by
    have lines : Nat.card {L : Submodule F (Fin 3 → F) // finrank F L = 1 ∧ L ≤ V2} = q + 1 := by
      let e : {L' : Submodule F V2 // finrank F L' = 1} ≃
          {L : Submodule F (Fin 3 → F) // finrank F L = 1 ∧ L ≤ V2} :=
        ((Submodule.MapSubtype.orderIso V2).toEquiv.subtypeEquiv
          (q := fun L => finrank F L.1 = 1) (fun L' => by
            change _ ↔ finrank F (L'.map V2.subtype) = 1
            rw [Submodule.finrank_map_subtype_eq])).trans
          ((Equiv.subtypeSubtypeEquivSubtypeInter (fun L : Submodule F (Fin 3 → F) => L ≤ V2)
            (fun L => finrank F L = 1)).trans (Equiv.subtypeEquivRight fun _ => and_comm))
      rw [← Nat.card_congr e, ← Nat.card_congr (Projectivization.equivSubmodule F V2),
        Projectivization.card_of_finrank_two F V2 dV]
    let o : {L : Submodule F (Fin 3 → F) // finrank F L = 1 ∧ L ≤ V2} := ⟨A, dA, AV⟩
    let e : T ≃ ({o}ᶜ : Set {L : Submodule F (Fin 3 → F) // finrank F L = 1 ∧ L ≤ V2}) :=
      { toFun := fun L => ⟨⟨L.1, L.2.1, L.2.2.1⟩, fun h => L.2.2.2 (congrArg Subtype.val h)⟩
        invFun := fun L => ⟨L.1.1, L.1.2.1, L.1.2.2, fun h => L.2 (Subtype.ext h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have : Finite (Submodule F (Fin 3 → F)) :=
      Finite.of_injective (fun X : Submodule F (Fin 3 → F) => (X : Set (Fin 3 → F)))
        SetLike.coe_injective
    rw [Nat.card_congr e, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, lines,
      Nat.add_sub_cancel]
  rw [c1, c2]; omega

lemma sylow_through (F : Type*) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    Nat.card {S : Sylow p (GL (Fin 3) F) //
      GeneralLinearGroup.transvection 0 2 (by decide) (1 : F) ∈ (S : Subgroup (GL (Fin 3) F))} =
      2 * Nat.card F + 1 := by
  set t : GL (Fin 3) F := GeneralLinearGroup.transvection 0 2 (by decide) 1 with ht
  have H := ((Normalizer.certificate F 3).2.2.2.2 p).1
  obtain ⟨φ, fx, eqv⟩ := H.bijection
  obtain ⟨S0, hS0⟩ := H.sylow_U
  have pow : t ^ p = 1 := by
    have m : ∀ k : ℕ, (t ^ k).val = Matrix.transvection 0 2 (k : F) := by
      intro k
      induction k with
      | zero => simp [Matrix.transvection]
      | succ k ih =>
        rw [pow_succ, Units.val_mul, ih]
        change Matrix.transvection 0 2 (k : F) * Matrix.transvection 0 2 (1 : F) = _
        rw [transvection_mul_transvection_same 0 2 (by decide), Nat.cast_succ]
    apply Units.ext
    rw [m, CharP.cast_eq_zero F p]
    simp [Matrix.transvection]
  have iff : ∀ S : Sylow p (GL (Fin 3) F), t ∈ (S : Subgroup (GL (Fin 3) F)) ↔ t • φ S = φ S := by
    intro S
    refine ⟨fun h => fx S t h, fun h => ?_⟩
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL (Fin 3) F) S0 S
    have s0 : φ S0 = std F 3 := by
      refine (H.fixes_one S0).unique (fx S0) ?_
      rw [hS0]; exact H.U_fixes
    rw [eqv, s0, ← mul_smul] at h
    have b : g⁻¹ * t * g ∈ B F 3 := by
      apply smul_std_iff.mp
      rw [mul_smul, mul_smul, ← mul_smul t, h, inv_smul_smul]
    have o : (g⁻¹ * t * g) ^ p = 1 := by
      have := conj_pow (i := p) (a := g⁻¹) (b := t)
      rw [inv_inv] at this
      rw [this, pow, mul_one, inv_mul_cancel]
    have pg : IsPGroup p (zpowers (g⁻¹ * t * g)) := by
      rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one o) with h1 | h1
      · exact IsPGroup.of_card (n := 0) (by rw [Nat.card_zpowers, h1, pow_zero])
      · exact IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, h1, pow_one])
    have u : g⁻¹ * t * g ∈ U F 3 :=
      le_U_of_le_B pg (zpowers_le.mpr b) (mem_zpowers _)
    rw [Sylow.coe_subgroup_smul, mem_pointwise_smul_iff_inv_smul_mem, hS0]
    have e : (MulAut.conj g)⁻¹ • t = g⁻¹ * t * g := by
      rw [← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv]
    rw [e]; exact u
  rw [Nat.card_congr (φ.subtypeEquiv (q := fun W => t • W = W) iff)]
  exact count_flags_fixed F

/-- Parts (a) and (b) of exercise 15. -/
theorem sylowCounts :
    Nat.card (Sylow 3 (GL (Fin 3) (ZMod 3))) = 52 ∧
    Nat.card (Sylow 2 (GL (Fin 4) (ZMod 2))) = 315 ∧
    Nat.card (Sylow 5 (GL (Fin 2) (ZMod 5))) = 6 ∧
    (∀ (F : Type) [Field F], Nat.card F = 4 → Nat.card (Sylow 2 (GL (Fin 2) F)) = 5) ∧
    52 % 3 = 1 ∧ 315 % 2 = 1 ∧ 6 % 5 = 1 ∧ 5 % 2 = 1 ∧
    (∀ (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p],
      Nat.card {S : Sylow p (GL (Fin 3) F) //
        GeneralLinearGroup.transvection 0 2 (by decide) (1 : F) ∈
          (S : Subgroup (GL (Fin 3) F))} = 2 * Nat.card F + 1) := by
  have h3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, fun F _ _ p _ _ => sylow_through F p⟩
  · rw [sylow_count (ZMod 3) 3 3, Nat.card_zmod]; decide
  · rw [sylow_count (ZMod 2) 4 2, Nat.card_zmod]; decide
  · rw [sylow_count (ZMod 5) 2 5, Nat.card_zmod]; decide
  · intro F _ h
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    have := charp_of_card F 2 2 (by omega) h
    rw [sylow_count F 2 2, h]; decide

def conjugators : List (Matrix (Fin 3) (Fin 3) (ZMod 2)) := [!![0,0,1; 0,1,0; 1,0,1], !![0,0,1; 0,1,1; 1,0,1], !![0,1,0; 0,0,1; 1,1,0], !![0,0,1; 0,1,1; 1,1,0], !![0,0,1; 0,1,0; 1,1,1], !![0,1,0; 0,0,1; 1,1,1], !![0,0,1; 1,0,0; 0,1,1], !![0,0,1; 1,0,0; 0,1,0], !![0,0,1; 0,1,0; 1,0,0], !![0,0,1; 0,1,0; 1,1,0], !![0,1,0; 1,0,0; 0,0,1], !![0,0,1; 0,1,1; 1,1,1], !![0,1,0; 0,0,1; 1,0,0], !![0,0,1; 0,1,1; 1,0,0], !![0,1,0; 0,0,1; 1,0,1], !![1,0,0; 0,1,0; 0,0,1], !![0,1,0; 1,1,0; 0,0,1], !![1,0,0; 0,0,1; 0,1,0], !![0,0,1; 1,0,1; 0,1,0], !![0,0,1; 1,0,1; 0,1,1], !![1,0,0; 0,0,1; 0,1,1]]

lemma involutions_count :
    Fintype.card {M : Matrix (Fin 3) (Fin 3) (ZMod 2) // M * M = 1 ∧ M ≠ 1} = 21 := by
  decide +kernel

lemma unipotent_count :
    Fintype.card {M : Matrix (Fin 3) (Fin 3) (ZMod 2) //
      (M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 0 0 = 1 ∧ M 1 1 = 1 ∧ M 2 2 = 1) ∧
      M * M = 1 ∧ M ≠ 1} = 5 := by
  decide +kernel

lemma conjugate_all : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 2), M * M = 1 → M ≠ 1 →
    ∃ N ∈ conjugators, N.det = 1 ∧ N * M = Matrix.transvection 0 2 1 * N := by
  decide +kernel

/-- Part (c) of exercise 15. -/
theorem checkOverF2 :
    let G := GL (Fin 3) (ZMod 2)
    Nat.card (Sylow 2 G) = 21 ∧
    (∀ S : Sylow 2 G, Nat.card {g : G // g ∈ (S : Subgroup G) ∧ orderOf g = 2} = 5) ∧
    Nat.card {g : G // orderOf g = 2} = 21 ∧
    (∀ g h : G, orderOf g = 2 → orderOf h = 2 → IsConj g h) ∧
    Nat.card {x : Sylow 2 G × G // x.2 ∈ (x.1 : Subgroup G) ∧ orderOf x.2 = 2} = 105 ∧
    (∀ g : G, orderOf g = 2 → Nat.card {S : Sylow 2 G // g ∈ (S : Subgroup G)} = 5) := by
  intro G
  have n21 : Nat.card (Sylow 2 G) = 21 := by
    rw [sylow_count (ZMod 2) 3 2, Nat.card_zmod]; decide
  have ord : ∀ g : G, orderOf g = 2 ↔ g.val * g.val = 1 ∧ g.val ≠ 1 := by
    intro g
    rw [orderOf_eq_prime_iff, sq, Ne, Units.ext_iff, Units.ext_iff]; rfl
  have c21 : Nat.card {g : G // orderOf g = 2} = 21 := by
    let e : {g : G // orderOf g = 2} ≃
        {M : Matrix (Fin 3) (Fin 3) (ZMod 2) // M * M = 1 ∧ M ≠ 1} :=
      { toFun := fun g => ⟨g.1.val, (ord _).mp g.2⟩
        invFun := fun M => ⟨⟨M.1, M.1, M.2.1, M.2.1⟩, (ord _).mpr M.2⟩
        left_inv := fun g => Subtype.ext (Units.ext rfl)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, involutions_count]
  have cU : Nat.card {g : G // g ∈ U (ZMod 2) 3 ∧ orderOf g = 2} = 5 := by
    have mem : ∀ g : G, g ∈ U (ZMod 2) 3 ↔ (g.val 1 0 = 0 ∧ g.val 2 0 = 0 ∧ g.val 2 1 = 0 ∧
        g.val 0 0 = 1 ∧ g.val 1 1 = 1 ∧ g.val 2 2 = 1) := by
      intro g
      constructor
      · intro h
        exact ⟨h.1 1 0 (by decide), h.1 2 0 (by decide), h.1 2 1 (by decide), h.2 0, h.2 1, h.2 2⟩
      · rintro ⟨a, b, c, d, e, f⟩
        constructor
        · intro i j h
          fin_cases i <;> fin_cases j <;> first | assumption | exact absurd h (by decide)
        · intro i
          fin_cases i <;> assumption
    let e : {g : G // g ∈ U (ZMod 2) 3 ∧ orderOf g = 2} ≃
        {M : Matrix (Fin 3) (Fin 3) (ZMod 2) //
          (M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 0 0 = 1 ∧ M 1 1 = 1 ∧ M 2 2 = 1) ∧
          M * M = 1 ∧ M ≠ 1} :=
      { toFun := fun g => ⟨g.1.val, (mem _).mp g.2.1, (ord _).mp g.2.2⟩
        invFun := fun M => ⟨⟨M.1, M.1, M.2.2.1, M.2.2.1⟩, (mem _).mpr M.2.1, (ord _).mpr M.2.2⟩
        left_inv := fun g => Subtype.ext (Units.ext rfl)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, unipotent_count]
  have each : ∀ S : Sylow 2 G, Nat.card {g : G // g ∈ (S : Subgroup G) ∧ orderOf g = 2} = 5 := by
    intro S
    obtain ⟨S0, hS0⟩ := (((Normalizer.certificate (ZMod 2) 3).2.2.2.2 2).1).sylow_U
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G S0 S
    rw [← cU]
    refine (Nat.card_congr ((MulAut.conj h).toEquiv.subtypeEquiv fun g => ?_)).symm
    change g ∈ U (ZMod 2) 3 ∧ orderOf g = 2 ↔
      (MulAut.conj h) g ∈ ((h • S0 : Sylow 2 G) : Subgroup G) ∧ orderOf ((MulAut.conj h) g) = 2
    rw [MulEquiv.orderOf_eq, Sylow.coe_subgroup_smul, ← hS0]
    exact and_congr_left' (smul_mem_pointwise_smul_iff (a := MulAut.conj h)).symm
  let t : G := GeneralLinearGroup.transvection 0 2 (by decide) 1
  have conj : ∀ g : G, orderOf g = 2 → IsConj g t := by
    intro g hg
    obtain ⟨N, _, d, e⟩ := conjugate_all g.val ((ord g).mp hg).1 ((ord g).mp hg).2
    have d' : N.det ≠ 0 := by rw [d]; exact one_ne_zero
    refine isConj_iff.mpr ⟨GeneralLinearGroup.mkOfDetNeZero N d', ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    exact Units.ext e
  have all : ∀ g h : G, orderOf g = 2 → orderOf h = 2 → IsConj g h :=
    fun g h a b => (conj g a).trans (conj h b).symm
  have c105 : Nat.card {x : Sylow 2 G × G // x.2 ∈ (x.1 : Subgroup G) ∧ orderOf x.2 = 2} = 105 := by
    have := Fintype.ofFinite (Sylow 2 G)
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun (S : Sylow 2 G) (g : G) => g ∈ (S : Subgroup G) ∧ orderOf g = 2)), Nat.card_sigma,
      Finset.sum_congr rfl fun S _ => each S, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, n21]
    rfl
  refine ⟨n21, each, c21, all, c105, fun g hg => ?_⟩
  have same : ∀ k : G, orderOf k = 2 →
      Nat.card {S : Sylow 2 G // k ∈ (S : Subgroup G)} =
      Nat.card {S : Sylow 2 G // g ∈ (S : Subgroup G)} := by
    intro k hk
    obtain ⟨c, hc⟩ := isConj_iff.mp (all g k hg hk)
    refine (Nat.card_congr ((MulAction.toPerm c : Equiv.Perm (Sylow 2 G)).subtypeEquiv
      fun S => ?_)).symm
    change g ∈ (S : Subgroup G) ↔ k ∈ ((c • S : Sylow 2 G) : Subgroup G)
    have e : k = MulAut.conj c • g := by
      rw [MulAut.smul_def, MulAut.conj_apply, hc]
    rw [e, Sylow.coe_subgroup_smul]
    exact (smul_mem_pointwise_smul_iff (a := MulAut.conj c)).symm
  have := Fintype.ofFinite {k : G // orderOf k = 2}
  let e : {x : Sylow 2 G × G // x.2 ∈ (x.1 : Subgroup G) ∧ orderOf x.2 = 2} ≃
      Σ k : {k : G // orderOf k = 2}, {S : Sylow 2 G // k.1 ∈ (S : Subgroup G)} :=
    { toFun := fun x => ⟨⟨x.1.2, x.2.2⟩, ⟨x.1.1, x.2.1⟩⟩
      invFun := fun y => ⟨(y.2.1, y.1.1), y.2.2, y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := c105
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun k _ => same k.1 k.2,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, c21, smul_eq_mul] at h
  omega

/-- x.grp.linear.borel-and-bruhat.15.solution -/
theorem solution15 :
    (Nat.card (Sylow 3 (GL (Fin 3) (ZMod 3))) = 52 ∧
    Nat.card (Sylow 2 (GL (Fin 4) (ZMod 2))) = 315 ∧
    Nat.card (Sylow 5 (GL (Fin 2) (ZMod 5))) = 6 ∧
    (∀ (F : Type) [Field F], Nat.card F = 4 → Nat.card (Sylow 2 (GL (Fin 2) F)) = 5) ∧
    52 % 3 = 1 ∧ 315 % 2 = 1 ∧ 6 % 5 = 1 ∧ 5 % 2 = 1 ∧
    (∀ (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p],
      Nat.card {S : Sylow p (GL (Fin 3) F) //
        GeneralLinearGroup.transvection 0 2 (by decide) (1 : F) ∈
          (S : Subgroup (GL (Fin 3) F))} = 2 * Nat.card F + 1)) ∧
    (let G := GL (Fin 3) (ZMod 2)
    Nat.card (Sylow 2 G) = 21 ∧
    (∀ S : Sylow 2 G, Nat.card {g : G // g ∈ (S : Subgroup G) ∧ orderOf g = 2} = 5) ∧
    Nat.card {g : G // orderOf g = 2} = 21 ∧
    (∀ g h : G, orderOf g = 2 → orderOf h = 2 → IsConj g h) ∧
    Nat.card {x : Sylow 2 G × G // x.2 ∈ (x.1 : Subgroup G) ∧ orderOf x.2 = 2} = 105 ∧
    (∀ g : G, orderOf g = 2 → Nat.card {S : Sylow 2 G // g ∈ (S : Subgroup G)} = 5)) :=
  ⟨sylowCounts, checkOverF2⟩

/-! ### Exercise 16 -/

/-- Lower triangular. -/
def Low {m : ℕ} (L : Matrix (Fin m) (Fin m) F) : Prop := ∀ i j, i < j → L i j = 0
/-- Upper triangular. -/
def Up {m : ℕ} (M : Matrix (Fin m) (Fin m) F) : Prop := ∀ i j, j < i → M i j = 0

lemma minor_mul {m k : ℕ} (hk : k ≤ m) (L M : Matrix (Fin m) (Fin m) F) (hL : Low L) :
    (L * M).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      L.submatrix (Fin.castLE hk) (Fin.castLE hk) *
        M.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply]
  symm
  refine Finset.sum_of_injOn (Fin.castLE hk) (Fin.castLE_injective hk).injOn
    (fun _ _ => Finset.mem_univ _) (fun l _ hl => ?_) (fun _ _ => rfl)
  have : ¬ l.val < k := fun h => hl ⟨⟨l.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have lt : Fin.castLE hk i < l := Fin.lt_def.mpr (by
    have := i.isLt
    simp only [Fin.val_castLE]; omega)
  rw [hL _ _ lt, zero_mul]

lemma exists_lu : ∀ (m : ℕ) (g : Matrix (Fin m) (Fin m) F),
    (∀ k (hk : k ≤ m), (g.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0) →
    ∃ L M : Matrix (Fin m) (Fin m) F, Low L ∧ Up M ∧ g = L * M := by
  intro m
  induction m with
  | zero =>
    intro g _
    exact ⟨1, g, fun i => i.elim0, fun i => i.elim0, by rw [one_mul]⟩
  | succ m ih =>
    intro g h
    let e : Fin m ⊕ Fin 1 ≃ Fin (m+1) := finSumFinEquiv
    let G := g.submatrix e e
    let A := G.toBlocks₁₁
    let x := G.toBlocks₁₂
    let y := G.toBlocks₂₁
    let d := G.toBlocks₂₂
    have hA : ∀ k (hk : k ≤ m), (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := by
      intro k hk
      exact h k (hk.trans (Nat.le_succ m))
    obtain ⟨L, M, hL, hM, eq⟩ := ih A hA
    have dA : A.det ≠ 0 := h m (Nat.le_succ m)
    rw [eq, det_mul] at dA
    have iL : IsUnit L.det := IsUnit.mk0 _ (left_ne_zero_of_mul dA)
    have iM : IsUnit M.det := IsUnit.mk0 _ (right_ne_zero_of_mul dA)
    let L' := fromBlocks L 0 (y * M⁻¹) (1 : Matrix (Fin 1) (Fin 1) F)
    let M' := fromBlocks M (L⁻¹ * x) 0 (d - y * M⁻¹ * (L⁻¹ * x))
    have prod : L' * M' = G := by
      rw [fromBlocks_multiply]
      conv_rhs => rw [← fromBlocks_toBlocks G]
      congr 1
      · rw [Matrix.zero_mul, add_zero]; exact eq.symm
      · rw [Matrix.zero_mul, add_zero, mul_nonsing_inv_cancel_left _ _ iL]
      · rw [Matrix.mul_zero, add_zero, nonsing_inv_mul_cancel_right _ _ iM]
      · rw [Matrix.one_mul]; exact add_sub_cancel _ _
    have val : ∀ i : Fin m, (e (Sum.inl i)).val = i.val := fun _ => rfl
    have vr : ∀ i : Fin 1, (e (Sum.inr i)).val = m + i.val := fun _ => rfl
    refine ⟨L'.submatrix e.symm e.symm, M'.submatrix e.symm e.symm, ?_, ?_, ?_⟩
    · intro i j hij
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
      rw [Fin.lt_def] at hij
      rcases i with i | i <;> rcases j with j | j
      · exact hL i j (Fin.lt_def.mpr hij)
      · rfl
      · rw [vr, val] at hij
        have := j.isLt; omega
      · rw [vr, vr] at hij
        omega
    · intro i j hij
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
      rw [Fin.lt_def] at hij
      rcases i with i | i <;> rcases j with j | j
      · exact hM i j (Fin.lt_def.mpr hij)
      · rw [vr, val] at hij
        have := i.isLt; omega
      · rfl
      · rw [vr, vr] at hij
        omega
    · rw [submatrix_mul_equiv, prod]
      ext i j
      simp [G]

lemma lu_iff (g : GL (Fin n) F) :
    (∃ L M : Matrix (Fin n) (Fin n) F, Low L ∧ Up M ∧ g.val = L * M) ↔
      ∀ k (hk : k ≤ n), (g.val.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := by
  constructor
  · rintro ⟨L, M, hL, hM, e⟩ k hk
    have d : g.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    rw [e, det_mul, det_of_isLowerTriangular L (fun i j h => hL i j h),
      det_of_isUpperTriangular (fun i j h => hM i j h)] at d
    have dl := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul d)
    have du := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul d)
    rw [e, minor_mul hk L M hL, det_mul,
      det_of_isLowerTriangular _ (fun i j h => by
        exact hL _ _ (show Fin.castLE hk i < Fin.castLE hk j from h)),
      det_of_isUpperTriangular (fun i j h => by
        exact hM _ _ (show Fin.castLE hk j < Fin.castLE hk i from h))]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => dl _ (Finset.mem_univ _))
      (Finset.prod_ne_zero_iff.mpr fun i _ => du _ (Finset.mem_univ _))
  · exact exists_lu n g.val

lemma lu_iff_group (g : GL (Fin n) F) :
    (∃ L M : Matrix (Fin n) (Fin n) F, Low L ∧ Up M ∧ g.val = L * M) ↔
      ∃ l ∈ Normal.lower F n, ∃ b ∈ B F n, g = l * b := by
  constructor
  · rintro ⟨L, M, hL, hM, e⟩
    have d : g.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    rw [e, det_mul, det_of_isLowerTriangular L (fun i j h => hL i j h)] at d
    have dl := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul d)
    have l0 : ∀ i, L i i ≠ 0 := fun i => dl i (Finset.mem_univ _)
    let L1 : Matrix (Fin n) (Fin n) F := L * diagonal fun i => (L i i)⁻¹
    let M1 : Matrix (Fin n) (Fin n) F := (diagonal fun i => L i i) * M
    have prod : L1 * M1 = g.val := by
      have : (diagonal fun i => (L i i)⁻¹) * (diagonal fun i => L i i) = 1 := by
        rw [diagonal_mul_diagonal]
        rw [show (fun i => (L i i)⁻¹ * L i i) = fun _ => 1 from
          funext fun i => inv_mul_cancel₀ (l0 i), diagonal_one]
      rw [e]
      simp only [L1, M1]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), this, Matrix.one_mul]
    have low1 : ∀ i j, i < j → L1 i j = 0 := fun i j h => by
      simp only [L1, mul_diagonal, hL i j h, zero_mul]
    have one1 : ∀ i, L1 i i = 1 := fun i => by
      simp only [L1, mul_diagonal]; exact mul_inv_cancel₀ (l0 i)
    have det1 : L1.det ≠ 0 := by
      rw [det_of_isLowerTriangular L1 (fun i j h => low1 i j h)]; simp [one1]
    let l : GL (Fin n) F := GeneralLinearGroup.mkOfDetNeZero L1 det1
    have hl : l ∈ Normal.lower F n := (Normal.low l).mpr ⟨low1, one1⟩
    refine ⟨l, hl, l⁻¹ * g, ?_, (mul_inv_cancel_left _ _).symm⟩
    have : (l⁻¹ * g).val = M1 := by
      have c : (l⁻¹).val * L1 = 1 := l.inv_mul
      rw [Units.val_mul, ← prod, ← Matrix.mul_assoc, c, Matrix.one_mul]
    intro i j h
    rw [this]
    simp only [M1, diagonal_mul, hM i j h, mul_zero]
  · rintro ⟨l, hl, b, hb, rfl⟩
    exact ⟨l.val, b.val, ((Normal.low l).mp hl).1, hb, rfl⟩

/-- x.grp.linear.borel-and-bruhat.16.solution -/
theorem luDecomposition (F : Type*) [Field F] (n : ℕ) :
    (∀ g : GL (Fin n) F,
      (∃ L M : Matrix (Fin n) (Fin n) F, Low L ∧ Up M ∧ g.val = L * M) ↔
        ∀ k (hk : k ≤ n), (g.val.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0) ∧
    (∀ (g : GL (Fin n) F) (L1 M1 L2 M2 : Matrix (Fin n) (Fin n) F),
      Low L1 → (∀ i, L1 i i = 1) → Up M1 → Low L2 → (∀ i, L2 i i = 1) → Up M2 →
      g.val = L1 * M1 → g.val = L2 * M2 → L1 = L2 ∧ M1 = M2) ∧
    (Finite F →
      let D : Set (GL (Fin n) F) := {g | ∃ L M : Matrix (Fin n) (Fin n) F,
        Low L ∧ Up M ∧ g.val = L * M}
      Nat.card D = Nat.card F ^ (n * (n-1) / 2) * Nat.card (B F n) ∧
      Nat.card D = (Nat.card F - 1) ^ n * Nat.card F ^ (2 * (n * (n-1) / 2)) ∧
      Nat.card (cell F (Fin.revPerm (n := n))) = Nat.card D ∧
      D = (fun g => Monomial.P (F := F) (Fin.revPerm (n := n)) * g) ''
        cell F (Fin.revPerm (n := n))) := by
  refine ⟨lu_iff, ?_, ?_⟩
  · intro g L1 M1 L2 M2 l1 d1 u1 l2 d2 u2 e1 e2
    have d : g.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    have mk : ∀ L : Matrix (Fin n) (Fin n) F, Low L → (∀ i, L i i = 1) →
        ∃ l : GL (Fin n) F, l.val = L ∧ l ∈ Normal.lower F n := by
      intro L lo di
      have det : L.det ≠ 0 := by
        rw [det_of_isLowerTriangular L (fun i j h => lo i j h)]; simp [di]
      exact ⟨GeneralLinearGroup.mkOfDetNeZero L det, rfl, (Normal.low _).mpr ⟨lo, di⟩⟩
    obtain ⟨a, ea, ha⟩ := mk L1 l1 d1
    obtain ⟨b, eb, hb⟩ := mk L2 l2 d2
    have mkU : ∀ (l : GL (Fin n) F) (M : Matrix (Fin n) (Fin n) F), Up M → g.val = l.val * M →
        l⁻¹ * g ∈ B F n ∧ (l⁻¹ * g).val = M := by
      intro l M up e
      have v : (l⁻¹ * g).val = M := by
        have c : (l⁻¹).val * l.val = 1 := l.inv_mul
        rw [Units.val_mul, e, ← Matrix.mul_assoc, c, Matrix.one_mul]
      exact ⟨fun i j h => by rw [v]; exact up i j h, v⟩
    obtain ⟨m1, v1⟩ := mkU a M1 u1 (by rw [ea]; exact e1)
    obtain ⟨m2, v2⟩ := mkU b M2 u2 (by rw [eb]; exact e2)
    have low : b⁻¹ * a ∈ Normal.lower F n := mul_mem (inv_mem hb) ha
    have up : b⁻¹ * a ∈ B F n := by
      have : b⁻¹ * a = (b⁻¹ * g) * (a⁻¹ * g)⁻¹ := by group
      rw [this]; exact mul_mem m2 (inv_mem m1)
    have ab : a = b := (inv_mul_eq_one.mp (Normal.trivial_inter low up)).symm
    refine ⟨by rw [← ea, ← eb, ab], by rw [← v1, ← v2, ab]⟩
  · intro _ D
    set r : Perm (Fin n) := Fin.revPerm with hr
    have cL : Nat.card (Normal.lower F n) = Nat.card (U F n) := by
      unfold Normal.lower
      rw [comap_equiv_eq_map_symm', card_map_of_injective (MulEquiv.injective _)]
    let f : Normal.lower F n × B F n → D := fun x =>
      ⟨x.1.1 * x.2.1, (lu_iff_group _).mpr ⟨x.1.1, x.1.2, x.2.1, x.2.2, rfl⟩⟩
    have fbij : Function.Bijective f := by
      constructor
      · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ h
        have e : a * b = c * d := congrArg Subtype.val h
        have low : c⁻¹ * a ∈ Normal.lower F n := mul_mem (inv_mem hc) ha
        have up : c⁻¹ * a ∈ B F n := by
          have : c⁻¹ * a = d * b⁻¹ := by
            rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
          rw [this]; exact mul_mem hd (inv_mem hb)
        have ac : c = a := inv_mul_eq_one.mp (Normal.trivial_inter low up)
        subst ac
        have bd := mul_left_cancel e
        subst bd; rfl
      · rintro ⟨g, hg⟩
        obtain ⟨l, hl, b, hb, rfl⟩ := (lu_iff_group g).mp hg
        exact ⟨(⟨l, hl⟩, ⟨b, hb⟩), rfl⟩
    have cD : Nat.card D = Nat.card (U F n) * Nat.card (B F n) := by
      rw [← Nat.card_congr (Equiv.ofBijective f fbij), Nat.card_prod, cL]
    have cU : Nat.card (U F n) = Nat.card F ^ (n * (n-1) / 2) := card_U
    have cellc : Nat.card (cell F r) = Nat.card (U F n) * Nat.card (B F n) := by
      rw [Normal.cellSize, ← Normal.count, hr, (Normal.extremes F n).2]
    refine ⟨by rw [cD, cU], ?_, by rw [cellc, cD], ?_⟩
    · rw [cD, cU, card_B, two_mul, pow_add]; ring
    have rr : P F r * P F r = 1 := by
      rw [← map_mul]
      have : r * r = 1 := Equiv.ext fun x => Fin.rev_rev x
      rw [this, map_one]
    have ri : (P F r)⁻¹ = P F r := inv_eq_of_mul_eq_one_right rr
    have lowmem : ∀ l : GL (Fin n) F, l ∈ Normal.lower F n ↔ P F r * l * P F r ∈ U F n := by
      intro l
      change (P F r)⁻¹ * l * P F r ∈ U F n ↔ _
      rw [ri]
    have key : ∀ g : GL (Fin n) F, g ∈ D ↔ P F r * g ∈ cell F r := by
      intro g
      constructor
      · intro hg
        obtain ⟨l, hl, b, hb, rfl⟩ := (lu_iff_group g).mp hg
        refine ⟨P F r * l * P F r, U_le_B ((lowmem l).mp hl), b, hb, ?_⟩
        simp only [mul_assoc]
        rw [← mul_assoc (P F r) (P F r), rr, one_mul]
      · rintro ⟨b, hb, c, hc, e⟩
        have eg : g = (P F r * b * P F r) * c := by
          calc g = P F r * (P F r * g) := by rw [← mul_assoc, rr, one_mul]
            _ = _ := by rw [e]; simp only [mul_assoc]
        have low : ∀ i j, i < j → (P F r * b * P F r).val i j = 0 := by
          intro i j h
          have en := Normal.entry r (P F r * b * P F r) i j
          rw [ri] at en
          have : P F r * (P F r * b * P F r) * P F r = b := by
            simp only [mul_assoc]
            rw [rr, mul_one, ← mul_assoc, rr, one_mul]
          rw [this] at en
          rw [← en]
          exact hb _ _ (Fin.rev_lt_rev.mpr h)
        exact ⟨(P F r * b * P F r).val, c.val, low, hc, by rw [eg]; rfl⟩
    ext g
    change g ∈ D ↔ g ∈ (fun g => P F r * g) '' cell F r
    rw [key]
    constructor
    · intro h
      exact ⟨_, h, show P F r * (P F r * g) = g by rw [← mul_assoc, rr, one_mul]⟩
    · rintro ⟨x, hx, rfl⟩
      change P F r * (P F r * x) ∈ cell F r
      rw [← mul_assoc, rr, one_mul]; exact hx

/-! ### Exercise 17 -/

lemma inv_zero_iff (w : Perm (Fin n)) : inv w = 0 ↔ w = 1 := by
  constructor
  · intro h
    by_contra hw
    obtain ⟨i, j, e, d⟩ := (Shared.certificate (ZMod 2) w 1).2.2.2.2.2.2.2.2.2 hw
    have m : (i, j) ∈ inversions w⁻¹ := mem_inversions.mpr ⟨Fin.lt_def.mpr (by
      change i.val < j.val; omega), d⟩
    have h0 : inv w⁻¹ = 0 := (Shared.inv_inverse w).trans h
    rw [Arche.Lessons.CertFour.PermSign.Shared.inv, Finset.card_eq_zero] at h0
    rw [h0] at m
    simp at m
  · rintro rfl
    rw [Arche.Lessons.CertFour.PermSign.Shared.inv, Finset.card_eq_zero]
    ext p
    simp [mem_inversions]
    exact le_of_lt

/-- x.grp.linear.borel-and-bruhat.17.solution -/
theorem unipotentOrbits (F : Type*) [Field F] [Finite F] (n p : ℕ) [Fact p.Prime] [CharP F p] :
    let pt := fun w : Perm (Fin n) => Monomial.P (F := F) w • std F n
    (∀ w, MulAction.orbit (U F n) (pt w) = MulAction.orbit (B F n) (pt w)) ∧
    (∀ w, Nat.card (MulAction.orbit (U F n) (pt w)) = Nat.card F ^ inv w) ∧
    (∀ W : CompleteFlag F (Fin n → F) n, ∃! w, W ∈ MulAction.orbit (U F n) (pt w)) ∧
    Nat.card (MulAction.orbitRel.Quotient (U F n) (CompleteFlag F (Fin n → F) n)) = n.factorial ∧
    (∀ w, ∃ f : Normal.allowed F w → MulAction.orbit (U F n) (pt w), Function.Bijective f ∧
      ∀ u, (f u : CompleteFlag F (Fin n → F) n) = u.1 • pt w) ∧
    MulAction.fixedPoints (U F n) (CompleteFlag F (Fin n → F) n) = {std F n} ∧
    Nat.card (CompleteFlag F (Fin n → F) n) ≡ 1 [MOD p] := by
  intro pt
  have fixB : ∀ b ∈ B F n, b • std F n = std F n := fun b h => smul_std_iff.mpr h
  have UU : ∀ (w : Perm (Fin n)) (u : Normal.allowed F w), u.1 ∈ U F n := fun w u => u.2.1
  have onto : ∀ w, ∀ W ∈ MulAction.orbit (B F n) (pt w),
      ∃ u : Normal.allowed F w, u.1 • pt w = W := by
    rintro w _ ⟨⟨b, hb⟩, rfl⟩
    have m : b * P F w ∈ cell F w := ⟨b, hb, 1, one_mem _, by simp⟩
    obtain ⟨⟨u, c⟩, e, _⟩ := (Normal.certificate F w).2.2.2.2.2.2.1 _ m
    refine ⟨u, ?_⟩
    change u.1 • (P F w • std F n) = b • (P F w • std F n)
    rw [← mul_smul, ← mul_smul b, e]
    change _ = (u.1 * P F w * c.1) • std F n
    rw [mul_smul _ c.1, fixB _ c.2]
  have same : ∀ w, MulAction.orbit (U F n) (pt w) = MulAction.orbit (B F n) (pt w) := by
    intro w
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨u, hu⟩, rfl⟩
      exact ⟨⟨u, U_le_B hu⟩, rfl⟩
    · intro W hW
      obtain ⟨u, rfl⟩ := onto w W hW
      exact ⟨⟨u.1, UU w u⟩, rfl⟩
  have bij : ∀ w, ∃ f : Normal.allowed F w → MulAction.orbit (U F n) (pt w), Function.Bijective f ∧
      ∀ u, (f u : CompleteFlag F (Fin n → F) n) = u.1 • pt w := by
    intro w
    refine ⟨fun u => ⟨u.1 • pt w, ⟨⟨u.1, UU w u⟩, rfl⟩⟩, ⟨?_, ?_⟩, fun _ => rfl⟩
    · intro u v h
      have e : u.1 • (P F w • std F n) = v.1 • (P F w • std F n) := congrArg Subtype.val h
      have a : v.1⁻¹ * u.1 ∈ Normal.allowed F w :=
        mul_mem (inv_mem v.2) u.2
      have up : (P F w)⁻¹ * (v.1⁻¹ * u.1) * P F w ∈ B F n := by
        apply smul_std_iff.mp
        rw [mul_smul, mul_smul, mul_smul, e, inv_smul_smul, inv_smul_smul]
      have a2 : (P F w)⁻¹ * (v.1⁻¹ * u.1) * P F w ∈ Normal.lower F n := a.2
      have t := Normal.trivial_inter a2 up
      have : v.1⁻¹ * u.1 = 1 := by
        have h := congrArg (fun x => P F w * x * (P F w)⁻¹) t
        simpa [mul_assoc] using h
      exact Subtype.ext (inv_mul_eq_one.mp this).symm
    · rintro ⟨W, hW⟩
      rw [same] at hW
      obtain ⟨u, hu⟩ := onto w W hW
      exact ⟨u, Subtype.ext hu⟩
  have size : ∀ w, Nat.card (MulAction.orbit (U F n) (pt w)) = Nat.card F ^ inv w := by
    intro w
    obtain ⟨f, hf, _⟩ := bij w
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Normal.count]
  have all : ∀ W : CompleteFlag F (Fin n → F) n, ∃! w, W ∈ MulAction.orbit (U F n) (pt w) := by
    intro W
    obtain ⟨g, rfl⟩ := exists_smul_std W
    obtain ⟨w, ⟨b, hb, c, hc, e⟩, _⟩ := Bruhat.partition g
    have m : g • std F n ∈ MulAction.orbit (B F n) (pt w) := by
      refine ⟨⟨b, hb⟩, ?_⟩
      change b • (P F w • std F n) = g • std F n
      rw [e, mul_smul, mul_smul, fixB c hc]
    refine ⟨w, show g • std F n ∈ MulAction.orbit (U F n) (pt w) by rw [same]; exact m,
      fun v hv => ?_⟩
    change g • std F n ∈ MulAction.orbit (U F n) (pt v) at hv
    rw [same] at hv
    have h : pt v ∈ MulAction.orbit (B F n) (pt w) := by
      rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff.mpr hv, MulAction.orbit_eq_iff.mpr m]
    obtain ⟨⟨a, ha⟩, h⟩ := h
    have h' : a • (P F w • std F n) = P F v • std F n := h
    have mm : (P F v)⁻¹ * a * P F w ∈ B F n := by
      apply smul_std_iff.mp
      rw [mul_smul, mul_smul, h', inv_smul_smul]
    have c1 : P F v ∈ cell F w :=
      ⟨a, ha, ((P F v)⁻¹ * a * P F w)⁻¹, inv_mem mm, by group⟩
    have c2 : P F v ∈ cell F v := ⟨1, one_mem _, 1, one_mem _, by simp⟩
    exact (Bruhat.partition (P F v)).unique c2 c1
  have count : Nat.card (MulAction.orbitRel.Quotient (U F n) (CompleteFlag F (Fin n → F) n)) =
      n.factorial := by
    let f : Perm (Fin n) → MulAction.orbitRel.Quotient (U F n) (CompleteFlag F (Fin n → F) n) :=
      fun w => Quotient.mk'' (pt w)
    have fb : Function.Bijective f := by
      constructor
      · intro v w h
        have m : pt v ∈ MulAction.orbit (U F n) (pt w) := Quotient.exact' h
        exact (all (pt v)).unique (MulAction.mem_orbit_self _) m
      · intro q
        obtain ⟨W, rfl⟩ := Quotient.exists_rep q
        obtain ⟨w, h, _⟩ := all W
        exact ⟨w, (Quotient.sound' h).symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective f fb), Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]
  refine ⟨same, size, all, count, bij, ?_⟩
  have h := (isPGroup_U (F := F) (n := n) (p := p)).card_modEq_card_fixedPoints
    (CompleteFlag F (Fin n → F) n)
  have fp : MulAction.fixedPoints (U F n) (CompleteFlag F (Fin n → F) n) = {std F n} := by
    ext W
    rw [Set.mem_singleton_iff]
    constructor
    · intro hW
      obtain ⟨w, m, _⟩ := all W
      have o : MulAction.orbit (U F n) (pt w) = {W} := by
        rw [← MulAction.orbit_eq_iff.mpr m]
        ext V
        constructor
        · rintro ⟨u, rfl⟩; exact hW u
        · rintro rfl; exact MulAction.mem_orbit_self _
      have c := size w
      rw [o, Nat.card_unique] at c
      have q1 : 1 < Nat.card F := Finite.one_lt_card
      have i0 : inv w = 0 := by
        rcases Nat.pow_eq_one.mp c.symm with h | h
        · omega
        · exact h
      rw [(inv_zero_iff w).mp i0] at m
      obtain ⟨⟨u, hu⟩, e⟩ := m
      have p1 : pt 1 = std F n := by
        change Monomial.P (F := F) 1 • std F n = _
        rw [map_one, one_smul]
      rw [p1] at e
      exact e.symm.trans (fixB u (U_le_B hu))
    · rintro rfl ⟨u, hu⟩
      exact fixB u (U_le_B hu)
  refine ⟨fp, ?_⟩
  have one : Nat.card (MulAction.fixedPoints (U F n) (CompleteFlag F (Fin n → F) n)) = 1 := by
    rw [fp]; exact Nat.card_unique
  rwa [one] at h

end Arche.Lessons.Sol.L4.B16
