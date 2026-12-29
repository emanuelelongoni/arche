import Arche.Lessons.CertFour.LinBasics.CountSubspaces
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Certificates for the worked solutions of exercises 2 to 9 on the order of `GL_n`.
-/

namespace Arche.Lessons.Sol.L4.B27

open Matrix Module Arche.Lessons.CertFour.LinBasics Arche.Lessons.CertFour.LinBasics.Shared

/-! ### Common facts -/

theorem card_gl (F : Type*) [Field F] [Finite F] (n : ℕ) :
    Nat.card (GL (Fin n) F) = N (Nat.card F) n n := (OrderByBases.order F n).1

theorem card_sub (F : Type*) [Field F] [Finite F] (n k : ℕ) (hk : k ≤ n) :
    Nat.card (Subspaces F n k) * N (Nat.card F) k k = N (Nat.card F) n k :=
  CountSubspaces.two_counts hk

/-! ### Exercise 2: stabilisers in `GL_3(F_3)` -/

abbrev G3 := GL (Fin 3) (ZMod 3)

theorem gl3 : Nat.card G3 = 11232 := by
  rw [card_gl, Nat.card_zmod]; decide

theorem gl1 : Nat.card (GL (Fin 1) (ZMod 3)) = 2 := by
  rw [card_gl, Nat.card_zmod]; decide

theorem gl2 : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
  rw [card_gl, Nat.card_zmod]; decide

/-- The matrices of `GL_{k+m}(F_3)` with zero lower left block. -/
theorem card_block (k m : ℕ) :
    Nat.card {g : GL (Fin (k + m)) (ZMod 3) //
      ∀ i : Fin (k + m), ¬ i.val < k → ∀ j : Fin (k + m), j.val < k → g.val i j = 0} =
      Nat.card (GL (Fin k) (ZMod 3)) * Nat.card (GL (Fin m) (ZMod 3)) * 3 ^ (k * m) := by
  rw [Nat.card_congr (CountSubspaces.stab (F := ZMod 3) fun i : Fin (k + m) => i.val < k),
    Nat.card_prod, Nat.card_prod,
    Nat.card_congr (GeneralLinearGroup.reindex (ZMod 3) (CountSubspaces.firstIndices k m)).toEquiv,
    Nat.card_congr (GeneralLinearGroup.reindex (ZMod 3) (CountSubspaces.lastIndices k m)).toEquiv,
    card_matrix, Nat.card_congr (CountSubspaces.firstIndices k m),
    Nat.card_congr (CountSubspaces.lastIndices k m), Nat.card_fin, Nat.card_fin, Nat.card_zmod,
    mul_comm m k, mul_assoc]

theorem line_block :
    Nat.card {g : G3 // g.val 1 0 = 0 ∧ g.val 2 0 = 0} = 864 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun g : GL (Fin (1 + 2)) (ZMod 3) =>
    ∀ i : Fin (1 + 2), ¬ i.val < 1 → ∀ j : Fin (1 + 2), j.val < 1 → g.val i j = 0) ?_),
    card_block 1 2, gl1, gl2]
  · rfl
  intro g
  constructor
  · rintro ⟨h1, h2⟩ i hi j hj
    obtain rfl : j = 0 := Fin.ext (by simp at hj ⊢; omega)
    fin_cases i
    · simp at hi
    · exact h1
    · exact h2
  · intro h
    exact ⟨h 1 (by decide) 0 (by decide), h 2 (by decide) 0 (by decide)⟩

theorem plane_block :
    Nat.card {g : G3 // g.val 2 0 = 0 ∧ g.val 2 1 = 0} = 864 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun g : GL (Fin (2 + 1)) (ZMod 3) =>
    ∀ i : Fin (2 + 1), ¬ i.val < 2 → ∀ j : Fin (2 + 1), j.val < 2 → g.val i j = 0) ?_),
    card_block 2 1, gl1, gl2]
  · rfl
  intro g
  constructor
  · rintro ⟨h1, h2⟩ i hi j hj
    obtain rfl : i = 2 := by
      apply Fin.ext
      have := i.2
      simp
      omega
    fin_cases j
    · exact h1
    · exact h2
    · simp at hj
  · intro h
    exact ⟨h 2 (by decide) 0 (by decide), h 2 (by decide) 1 (by decide)⟩

theorem vector_block :
    Nat.card {g : G3 // g.val 0 0 = 1 ∧ g.val 1 0 = 0 ∧ g.val 2 0 = 0} = 432 := by
  have split : Nat.card {g : G3 // g.val 1 0 = 0 ∧ g.val 2 0 = 0} =
      2 * Nat.card {g : G3 // g.val 0 0 = 1 ∧ g.val 1 0 = 0 ∧ g.val 2 0 = 0} := by
    have two : ∀ c : ZMod 3, c ≠ 0 → c = 1 ∨ c = -1 := by decide
    have ne : ∀ g : G3, g.val 1 0 = 0 → g.val 2 0 = 0 → g.val 0 0 ≠ 0 := by
      intro g h1 h2 h0
      apply g.det_ne_zero
      rw [det_fin_three, h0, h1, h2]
      ring
    let s : G3 := -1
    have hs : ∀ g : G3, ∀ i j, (s * g).val i j = - g.val i j := by
      intro g i j
      simp [s]
    let P := fun g : G3 => g.val 0 0 = 1 ∧ g.val 1 0 = 0 ∧ g.val 2 0 = 0
    let f : {g : G3 // P g} ⊕ {g : G3 // P g} → {g : G3 // g.val 1 0 = 0 ∧ g.val 2 0 = 0} :=
      Sum.elim (fun g => ⟨g.1, g.2.2⟩)
        (fun g => ⟨s * g.1, by rw [hs, g.2.2.1, neg_zero], by rw [hs, g.2.2.2, neg_zero]⟩)
    have bij : Function.Bijective f := by
      have diff : (1 : ZMod 3) ≠ -1 := by decide
      constructor
      · rintro (a | a) (b | b) h
        · have : a.1 = b.1 := by
            have h' := congrArg Subtype.val h
            exact h'
          rw [Subtype.ext this]
        · have : a.1 = s * b.1 := by
            have h' := congrArg Subtype.val h
            exact h'
          have := congrArg (fun g : G3 => g.val 0 0) this
          simp only [hs, a.2.1, b.2.1] at this
          exact absurd this diff
        · have : s * a.1 = b.1 := by
            have h' := congrArg Subtype.val h
            exact h'
          have := congrArg (fun g : G3 => g.val 0 0) this
          simp only [hs, a.2.1, b.2.1] at this
          exact absurd this.symm diff
        · have : s * a.1 = s * b.1 := by
            have h' := congrArg Subtype.val h
            exact h'
          rw [Subtype.ext (mul_left_cancel this)]
      · rintro ⟨g, h1, h2⟩
        rcases two _ (ne g h1 h2) with h | h
        · exact ⟨Sum.inl ⟨g, h, h1, h2⟩, rfl⟩
        · refine ⟨Sum.inr ⟨s * g, by rw [hs, h, neg_neg], by rw [hs, h1, neg_zero],
            by rw [hs, h2, neg_zero]⟩, Subtype.ext ?_⟩
          change s * (s * g) = g
          simp [s]
    rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sum, two_mul]
  have := line_block
  omega

def e1 : Fin 3 → ZMod 3 := Pi.single 0 1
def e2 : Fin 3 → ZMod 3 := Pi.single 1 1

theorem fix_vector (g : G3) :
    g.val *ᵥ e1 = e1 ↔ g.val 0 0 = 1 ∧ g.val 1 0 = 0 ∧ g.val 2 0 = 0 := by
  rw [e1, RegularAction.mulVec_e, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp [Matrix.col]

theorem corner1 : CountSubspaces.corner (ZMod 3) (show 1 ≤ 3 by omega) = Submodule.span (ZMod 3) {e1} := by
  unfold CountSubspaces.corner
  congr 1
  rw [Set.range_unique]
  rfl

theorem corner2 : CountSubspaces.corner (ZMod 3) (show 2 ≤ 3 by omega) =
    Submodule.span (ZMod 3) {e1, e2} := by
  unfold CountSubspaces.corner
  congr 1
  ext x
  simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
    eq_comm (b := x)]
  rfl

theorem fix_line (g : G3) :
    (Submodule.span (ZMod 3) {e1}).map g.val.mulVecLin = Submodule.span (ZMod 3) {e1} ↔
      g.val 1 0 = 0 ∧ g.val 2 0 = 0 := by
  have h := CountSubspaces.mem_stabilizer (F := ZMod 3) (show 1 ≤ 3 by omega) g
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, subspace_smul] at h
  simp only [corner1] at h
  rw [h]
  constructor
  · intro h
    exact ⟨h 1 (by decide) 0 (by decide), h 2 (by decide) 0 (by decide)⟩
  · rintro ⟨h1, h2⟩ i hi j hj
    obtain rfl : j = 0 := Fin.ext (by simp at hj ⊢; omega)
    fin_cases i
    · simp at hi
    · exact h1
    · exact h2

theorem fix_plane (g : G3) :
    (Submodule.span (ZMod 3) {e1, e2}).map g.val.mulVecLin = Submodule.span (ZMod 3) {e1, e2} ↔
      g.val 2 0 = 0 ∧ g.val 2 1 = 0 := by
  have h := CountSubspaces.mem_stabilizer (F := ZMod 3) (show 2 ≤ 3 by omega) g
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, subspace_smul] at h
  simp only [corner2] at h
  rw [h]
  constructor
  · intro h
    exact ⟨h 2 (by decide) 0 (by decide), h 2 (by decide) 1 (by decide)⟩
  · rintro ⟨h1, h2⟩ i hi j hj
    obtain rfl : i = 2 := by
      apply Fin.ext
      have := i.2
      simp
      omega
    fin_cases j
    · exact h1
    · exact h2
    · simp at hj

/-- x.grp.linear.order-of-gl.02.solution -/
theorem ex02 :
    Nat.card G3 = 11232 ∧
    (∀ g : G3, g.val *ᵥ e1 = e1 ↔ g.val 0 0 = 1 ∧ g.val 1 0 = 0 ∧ g.val 2 0 = 0) ∧
    (∀ g : G3, (Submodule.span (ZMod 3) {e1}).map g.val.mulVecLin = Submodule.span (ZMod 3) {e1} ↔
      g.val 1 0 = 0 ∧ g.val 2 0 = 0) ∧
    (∀ g : G3, (Submodule.span (ZMod 3) {e1, e2}).map g.val.mulVecLin =
      Submodule.span (ZMod 3) {e1, e2} ↔ g.val 2 0 = 0 ∧ g.val 2 1 = 0) ∧
    (∀ (c x y a b d e : ZMod 3),
      (!![c, x, y; 0, a, b; 0, d, e] : Matrix (Fin 3) (Fin 3) (ZMod 3)).det = c * (!![a, b; d, e]).det) ∧
    (∀ (c x y a b d e : ZMod 3),
      (!![a, b, x; d, e, y; 0, 0, c] : Matrix (Fin 3) (Fin 3) (ZMod 3)).det = c * (!![a, b; d, e]).det) ∧
    Nat.card {g : G3 // g.val *ᵥ e1 = e1} = 432 ∧
    Nat.card {g : G3 // (Submodule.span (ZMod 3) {e1}).map g.val.mulVecLin =
      Submodule.span (ZMod 3) {e1}} = 864 ∧
    Nat.card {g : G3 // (Submodule.span (ZMod 3) {e1, e2}).map g.val.mulVecLin =
      Submodule.span (ZMod 3) {e1, e2}} = 864 ∧
    Nat.card {v : Fin 3 → ZMod 3 // v ≠ 0} = 26 ∧
    (∀ v : Fin 3 → ZMod 3, v ≠ 0 → ∃ g : G3, g.val *ᵥ e1 = v) ∧
    Nat.card (Subspaces (ZMod 3) 3 1) = 13 ∧
    Nat.card (Subspaces (ZMod 3) 3 2) = 13 ∧
    11232 / 432 = 26 ∧ 11232 / 864 = 13 ∧
    (∀ k : ℕ, k ≤ 3 → ∀ W W' : Subspaces (ZMod 3) 3 k, ∃ g : G3, g • W = W') := by
  refine ⟨gl3, fix_vector, fix_line, fix_plane, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl,
    fun k hk W W' => RegularAction.subspaces_transitive hk W W'⟩
  · intro c x y a b d e
    simp [det_fin_three, det_fin_two]
    ring
  · intro c x y a b d e
    simp [det_fin_three, det_fin_two]
    ring
  · rw [Nat.card_congr (Equiv.subtypeEquivRight fix_vector)]
    exact vector_block
  · rw [Nat.card_congr (Equiv.subtypeEquivRight fix_line)]
    exact line_block
  · rw [Nat.card_congr (Equiv.subtypeEquivRight fix_plane)]
    exact plane_block
  · rw [Nat.card_eq_fintype_card]; decide
  · intro v hv
    have ind : ∀ u : Fin 3 → ZMod 3, u ≠ 0 → LinearIndependent (ZMod 3) (fun _ : Fin 1 => u) :=
      fun u hu => LinearIndependent.of_subsingleton 0 hu
    have he : e1 ≠ 0 := by
      intro h
      exact one_ne_zero (α := ZMod 3) (by simpa [e1] using congrFun h 0)
    obtain ⟨g, hg⟩ := RegularAction.tuples_transitive (F := ZMod 3) (show 1 ≤ 3 by omega)
      ⟨fun _ => e1, ind _ he⟩ ⟨fun _ => v, ind _ hv⟩
    exact ⟨g, congrFun (congrArg Subtype.val hg) 0⟩
  · have h := card_sub (ZMod 3) 3 1 (by omega)
    rw [Nat.card_zmod, show N 3 1 1 = 2 by decide, show N 3 3 1 = 26 by decide] at h
    omega
  · have h := card_sub (ZMod 3) 3 2 (by omega)
    rw [Nat.card_zmod, show N 3 2 2 = 48 by decide, show N 3 3 2 = 624 by decide] at h
    omega

/-! ### Exercise 3: true or false -/

abbrev SLk (F : Type*) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) :=
  (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ).ker

abbrev Scal (F : Type*) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) :=
  (Units.map (Matrix.scalar (Fin n) : F →+* Matrix (Fin n) (Fin n) F).toMonoidHom).range

theorem scal_val (F : Type*) [Field F] (n : ℕ) (c : Fˣ) :
    (Units.map (Matrix.scalar (Fin n) : F →+* Matrix (Fin n) (Fin n) F).toMonoidHom c).val =
      Matrix.scalar (Fin n) (c : F) := rfl

theorem det_scal (F : Type*) [Field F] (n : ℕ) (c : Fˣ) :
    GeneralLinearGroup.det (Units.map (Matrix.scalar (Fin n) :
      F →+* Matrix (Fin n) (Fin n) F).toMonoidHom c) = c ^ n := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply, scal_val]
  simp [Matrix.scalar_apply, det_diagonal]

theorem partA (n : ℕ) : SLk (ZMod 2) n = ⊤ := by
  refine (Subgroup.eq_top_iff' _).mpr fun g => ?_
  have h : ∀ u : (ZMod 2)ˣ, u = 1 := by decide
  exact h _

theorem partB (F : Type*) [Field F] (n : ℕ) (h : (SLk F n).index = 2) : Nat.card F = 3 := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : SLk F 0 = ⊤ := by
        refine (Subgroup.eq_top_iff' _).mpr fun g => ?_
        rw [MonoidHom.mem_ker]
        apply Units.ext
        simp
      rw [this, Subgroup.index_top] at h
      omega
    · exact hn
  have surj : Function.Surjective (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ) := by
    intro d
    let i0 : Fin n := ⟨0, hn⟩
    let v : Fin n → F := Function.update (fun _ => 1) i0 (d : F)
    have hv : (diagonal v).det = (d : F) := by
      rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
      simp
    refine ⟨GeneralLinearGroup.mkOfDetNeZero (diagonal v) (by rw [hv]; exact d.ne_zero), ?_⟩
    apply Units.ext
    exact hv
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr surj, Subgroup.card_top] at h
  have : Finite Fˣ := Nat.finite_of_card_ne_zero (by omega)
  have : Finite F := by
    refine Finite.of_surjective (fun o : Option Fˣ => o.elim 0 Units.val) fun x => ?_
    by_cases hx : x = 0
    · exact ⟨none, hx.symm⟩
    · exact ⟨some (Units.mk0 x hx), rfl⟩
  rw [Nat.card_units] at h
  have : 1 < Nat.card F := Finite.one_lt_card
  omega

theorem cube (F : Type*) [Field F] (hF : Nat.card F = 4) (u : Fˣ) : u ^ 3 = 1 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have h : Nat.card Fˣ = 3 := by rw [Nat.card_units, hF]
  rw [← h]
  exact pow_card_eq_one'

theorem partC (F : Type*) [Field F] (hF : Nat.card F = 4) :
    (SLk F 2).Normal ∧ (Scal F 2).Normal ∧ SLk F 2 ⊓ Scal F 2 = ⊥ ∧ SLk F 2 ⊔ Scal F 2 = ⊤ := by
  have central : ∀ (c : Fˣ) (g : GL (Fin 2) F),
      g * Units.map (Matrix.scalar (Fin 2) : F →+* Matrix (Fin 2) (Fin 2) F).toMonoidHom c =
        Units.map (Matrix.scalar (Fin 2) : F →+* Matrix (Fin 2) (Fin 2) F).toMonoidHom c * g := by
    intro c g
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, scal_val]
    exact ((Matrix.scalar_commute (c : F) (fun _ => Commute.all _ _) g.val).eq).symm
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · refine ⟨fun z hz g => ?_⟩
    obtain ⟨c, rfl⟩ := hz
    rw [central, mul_inv_cancel_right]
    exact ⟨c, rfl⟩
  · refine (Subgroup.eq_bot_iff_forall _).mpr ?_
    rintro z ⟨hz, c, rfl⟩
    replace hz : GeneralLinearGroup.det (Units.map (Matrix.scalar (Fin 2) :
        F →+* Matrix (Fin 2) (Fin 2) F).toMonoidHom c) = 1 := hz
    rw [det_scal] at hz
    have h3 := cube F hF c
    have : c = 1 := by
      rw [pow_succ, hz, one_mul] at h3
      exact h3
    rw [this, map_one]
  · refine (Subgroup.eq_top_iff' _).mpr fun g => ?_
    set d := GeneralLinearGroup.det g with hd
    set z := Units.map (Matrix.scalar (Fin 2) : F →+* Matrix (Fin 2) (Fin 2) F).toMonoidHom (d ^ 2)
      with hz
    have hdz : GeneralLinearGroup.det z = d := by
      rw [hz, det_scal, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, cube F hF, one_mul]
    have hs : g * z⁻¹ ∈ SLk F 2 := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hdz, ← hd, mul_inv_cancel]
    have := Subgroup.mul_mem_sup (S := SLk F 2) (T := Scal F 2) hs (show z ∈ Scal F 2 from ⟨d ^ 2, rfl⟩)
    simpa using this

theorem partD (F : Type*) [Field F] (hF : Nat.card F = 4) :
    (∃ w : F, w ≠ 0 ∧ w ≠ 1) ∧
    (∀ w : F, w ≠ 0 → w ≠ 1 → w ^ 2 = w + 1 ∧ w ^ 3 = 1) ∧
    SLk F 3 ⊓ Scal F 3 ≠ ⊥ := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have ex : ∃ w : F, w ≠ 0 ∧ w ≠ 1 := by
    by_contra h
    push Not at h
    have : Nat.card F ≤ Nat.card Bool := by
      classical
      refine Nat.card_le_card_of_injective (fun x : F => decide (x = 0)) fun a b hab => ?_
      by_cases ha : a = 0
      · have : b = 0 := by simpa [ha] using hab
        rw [ha, this]
      · have hb : b ≠ 0 := by simpa [ha] using hab
        rw [h a ha, h b hb]
    rw [hF, Nat.card_eq_fintype_card (α := Bool)] at this
    simp at this
  have two : (2 : F) = 0 := by
    have := Fintype.ofFinite F
    have h := Nat.cast_card_eq_zero F
    rw [← Nat.card_eq_fintype_card, hF] at h
    have : (2 : F) ^ 2 = 0 := by
      rw [← h]
      norm_num
    exact eq_zero_of_pow_eq_zero this
  have facts : ∀ w : F, w ≠ 0 → w ≠ 1 → w ^ 2 = w + 1 ∧ w ^ 3 = 1 := by
    intro w h0 h1
    have h3 : w ^ 3 = 1 := by
      have := congrArg Units.val (cube F hF (Units.mk0 w h0))
      simpa using this
    have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination h3
    have q := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h1)
    exact ⟨by linear_combination q - (w + 1) * two, h3⟩
  refine ⟨ex, facts, fun h => ?_⟩
  obtain ⟨w, h0, h1⟩ := ex
  set c := Units.mk0 w h0 with hc
  have mem : Units.map (Matrix.scalar (Fin 3) : F →+* Matrix (Fin 3) (Fin 3) F).toMonoidHom c ∈
      SLk F 3 ⊓ Scal F 3 := by
    refine ⟨?_, c, rfl⟩
    change GeneralLinearGroup.det _ = 1
    rw [det_scal]
    exact cube F hF c
  rw [h, Subgroup.mem_bot] at mem
  have := congrArg (fun g : GL (Fin 3) F => g.val 0 0) mem
  simp only [scal_val, Units.val_one, Matrix.scalar_apply, diagonal_apply_eq, one_apply_eq] at this
  exact h1 this

/-- x.grp.linear.order-of-gl.03.solution -/
theorem ex03 :
    (∀ n : ℕ, 1 ≤ n → SLk (ZMod 2) n = ⊤) ∧
    (∀ (F : Type*) [Field F] (n : ℕ), (SLk F n).index = 2 → Nat.card F = 3) ∧
    (∀ (F : Type*) [Field F], Nat.card F = 4 →
      (SLk F 2).Normal ∧ (Scal F 2).Normal ∧ SLk F 2 ⊓ Scal F 2 = ⊥ ∧ SLk F 2 ⊔ Scal F 2 = ⊤) ∧
    (∀ (F : Type*) [Field F], Nat.card F = 4 →
      (∃ w : F, w ≠ 0 ∧ w ≠ 1) ∧
      (∀ w : F, w ≠ 0 → w ≠ 1 → w ^ 2 = w + 1 ∧ w ^ 3 = 1) ∧
      SLk F 3 ⊓ Scal F 3 ≠ ⊥) :=
  ⟨fun n _ => partA n, fun F _ n h => partB F n h, fun F _ h => partC F h, fun F _ h => partD F h⟩

/-! ### Exercise 4: the missing step -/

/-- x.grp.linear.order-of-gl.04.solution -/
theorem ex04 (F : Type*) [Field F] [Finite F] (a c : F) (h : a ≠ 0 ∨ c ≠ 0) :
    Nat.card {p : F × F // a * p.2 - p.1 * c = 1} = Nat.card F := by
  by_cases ha : a ≠ 0
  · refine Nat.card_congr
      { toFun := fun p => p.1.1
        invFun := fun b => ⟨(b, (1 + b * c) / a), by field_simp; ring⟩
        left_inv := fun p => Subtype.ext (Prod.ext rfl (by
          change (1 + p.1.1 * c) / a = p.1.2
          rw [div_eq_iff ha]
          linear_combination -p.2))
        right_inv := fun _ => rfl }
  · have ha : a = 0 := not_not.mp ha
    subst a
    have hc : c ≠ 0 := h.resolve_left (fun h => h rfl)
    refine Nat.card_congr
      { toFun := fun p => p.1.2
        invFun := fun d => ⟨(-1 / c, d), by field_simp; ring⟩
        left_inv := fun p => Subtype.ext (Prod.ext (by
          change -1 / c = p.1.1
          rw [div_eq_iff hc]
          linear_combination p.2) rfl)
        right_inv := fun _ => rfl }

/-! ### Exercise 5: the wrong step -/

theorem singular_count (F : Type*) [Field F] [Finite F] :
    Nat.card {M : Matrix (Fin 2) (Fin 2) F // M.det = 0} =
      Nat.card F ^ 3 + Nat.card F ^ 2 - Nat.card F := by
  classical
  set q := Nat.card F with hq
  have q1 : 1 < q := Finite.one_lt_card
  have total : Nat.card (Matrix (Fin 2) (Fin 2) F) = q ^ 4 := by
    rw [card_matrix, Nat.card_fin, hq]
  have unit : Nat.card {M : Matrix (Fin 2) (Fin 2) F // ¬ M.det = 0} = (q ^ 2 - 1) * (q ^ 2 - q) := by
    have e : GL (Fin 2) F ≃ {M : Matrix (Fin 2) (Fin 2) F // ¬ M.det = 0} :=
      { toFun := fun g => ⟨g.val, g.det_ne_zero⟩
        invFun := fun M => GeneralLinearGroup.mkOfDetNeZero M.1 M.2
        left_inv := fun _ => Units.ext rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_congr e, card_gl, ← hq]
    simp [N, Finset.prod_range_succ]
  have := Nat.card_congr (Equiv.sumCompl fun M : Matrix (Fin 2) (Fin 2) F => M.det = 0)
  rw [Nat.card_sum, total, unit] at this
  have h1 : q ≤ q ^ 2 := Nat.le_self_pow (by omega) q
  have h2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : q ≤ q ^ 3 + q ^ 2 := by omega
  zify [h1, h2, h3] at this ⊢
  linear_combination this

theorem zero_row_count (F : Type*) [Field F] [Finite F] :
    Nat.card {M : Matrix (Fin 2) (Fin 2) F // M 0 = 0} = Nat.card F ^ 2 ∧
    Nat.card {M : Matrix (Fin 2) (Fin 2) F // M 1 = 0} = Nat.card F ^ 2 ∧
    (∀ M : Matrix (Fin 2) (Fin 2) F, M 0 = 0 ∧ M 1 = 0 ↔ M = 0) ∧
    Nat.card {M : Matrix (Fin 2) (Fin 2) F // M 0 = 0 ∨ M 1 = 0} = 2 * Nat.card F ^ 2 - 1 := by
  classical
  have one : ∀ i j : Fin 2, i ≠ j → (∀ k, k = i ∨ k = j) →
      Nat.card {M : Matrix (Fin 2) (Fin 2) F // M i = 0} = Nat.card F ^ 2 := by
    intro i j hij hk
    have e : {M : Matrix (Fin 2) (Fin 2) F // M i = 0} ≃ (Fin 2 → F) :=
      { toFun := fun M => M.1 j
        invFun := fun v => ⟨Function.update (0 : Fin 2 → Fin 2 → F) j v, by
          rw [Function.update_of_ne hij]; rfl⟩
        left_inv := fun M => Subtype.ext (funext fun k => by
          rcases hk k with h | h
          · subst h
            change Function.update (0 : Fin 2 → Fin 2 → F) j (M.1 j) k = M.1 k
            rw [Function.update_of_ne hij, M.2]; rfl
          · subst h
            change Function.update (0 : Fin 2 → Fin 2 → F) k (M.1 k) k = M.1 k
            rw [Function.update_self])
        right_inv := fun v => by
          change Function.update (0 : Fin 2 → Fin 2 → F) j v j = v
          rw [Function.update_self] }
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]
  have h0 := one 0 1 (by decide) (by decide)
  have h1 := one 1 0 (by decide) (by decide)
  have both : ∀ M : Matrix (Fin 2) (Fin 2) F, M 0 = 0 ∧ M 1 = 0 ↔ M = 0 := by
    intro M
    constructor
    · rintro ⟨a, b⟩
      funext i
      fin_cases i
      exacts [a, b]
    · rintro rfl
      exact ⟨rfl, rfl⟩
  refine ⟨h0, h1, both, ?_⟩
  have := Fintype.ofFinite F
  have key := Set.ncard_union_add_ncard_inter {M : Matrix (Fin 2) (Fin 2) F | M 0 = 0}
    {M : Matrix (Fin 2) (Fin 2) F | M 1 = 0} (Set.toFinite _) (Set.toFinite _)
  have inter : {M : Matrix (Fin 2) (Fin 2) F | M 0 = 0} ∩ {M | M 1 = 0} = {0} := by
    ext M
    exact both M
  rw [inter, Set.ncard_singleton] at key
  have a : Set.ncard {M : Matrix (Fin 2) (Fin 2) F | M 0 = 0} = Nat.card F ^ 2 :=
    (Nat.card_coe_set_eq _).symm.trans h0
  have b : Set.ncard {M : Matrix (Fin 2) (Fin 2) F | M 1 = 0} = Nat.card F ^ 2 :=
    (Nat.card_coe_set_eq _).symm.trans h1
  have u : Nat.card {M : Matrix (Fin 2) (Fin 2) F // M 0 = 0 ∨ M 1 = 0} =
      Set.ncard ({M : Matrix (Fin 2) (Fin 2) F | M 0 = 0} ∪ {M | M 1 = 0}) :=
    Nat.card_coe_set_eq (({M : Matrix (Fin 2) (Fin 2) F | M 0 = 0} ∪ {M | M 1 = 0}) :
      Set (Matrix (Fin 2) (Fin 2) F))
  rw [u]
  omega

theorem dependent_iff (F : Type*) [Field F] (M : Matrix (Fin 2) (Fin 2) F) :
    M.det = 0 ↔ M 0 = 0 ∨ M 1 = 0 ∨ ∃ c : F, c ≠ 0 ∧ M 1 = c • M 0 := by
  rw [det_fin_two]
  constructor
  · intro h
    by_cases h0 : M 0 = 0
    · exact Or.inl h0
    by_cases h1 : M 1 = 0
    · exact Or.inr (Or.inl h1)
    refine Or.inr (Or.inr ?_)
    have : ∃ c : F, M 1 = c • M 0 := by
      by_cases ha : M 0 0 = 0
      · have hb : M 0 1 ≠ 0 := by
          intro hb
          apply h0
          funext j
          fin_cases j
          exacts [ha, hb]
        have hc : M 1 0 = 0 := by
          rw [ha, zero_mul, zero_sub, neg_eq_zero] at h
          exact (mul_eq_zero.mp h).resolve_left hb
        refine ⟨M 1 1 / M 0 1, funext fun j => ?_⟩
        fin_cases j
        · simp [ha, hc]
        · simp [hb]
      · refine ⟨M 1 0 / M 0 0, funext fun j => ?_⟩
        fin_cases j
        · simp [ha]
        · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
          field_simp
          linear_combination h
    obtain ⟨c, hc⟩ := this
    refine ⟨c, fun c0 => h1 ?_, hc⟩
    rw [hc, c0, zero_smul]
  · rintro (h | h | ⟨c, _, h⟩)
    · simp [h]
    · simp [h]
    · simp [h]
      ring

/-- x.grp.linear.order-of-gl.05.solution -/
theorem ex05 (F : Type*) [Field F] [Finite F] :
    (∀ M : Matrix (Fin 2) (Fin 2) F, IsUnit M ↔ M.det ≠ 0) ∧
    ((!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) F).det = 0 ∧
      (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) F) 0 ≠ 0 ∧
      (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) F) 1 ≠ 0) ∧
    ¬ (∀ M : Matrix (Fin 2) (Fin 2) F, M.det = 0 ↔ M 0 = 0 ∨ M 1 = 0) ∧
    (Nat.card {M : Matrix (Fin 2) (Fin 2) F // M 0 = 0} = Nat.card F ^ 2 ∧
      Nat.card {M : Matrix (Fin 2) (Fin 2) F // M 1 = 0} = Nat.card F ^ 2 ∧
      (∀ M : Matrix (Fin 2) (Fin 2) F, M 0 = 0 ∧ M 1 = 0 ↔ M = 0) ∧
      Nat.card {M : Matrix (Fin 2) (Fin 2) F // M 0 = 0 ∨ M 1 = 0} = 2 * Nat.card F ^ 2 - 1) ∧
    ((Nat.card F : ℤ) ^ 4 - (2 * (Nat.card F : ℤ) ^ 2 - 1) = ((Nat.card F : ℤ) ^ 2 - 1) ^ 2) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) F,
      M.det = 0 ↔ M 0 = 0 ∨ M 1 = 0 ∨ ∃ c : F, c ≠ 0 ∧ M 1 = c • M 0) ∧
    Nat.card {M : Matrix (Fin 2) (Fin 2) F // M.det = 0} =
      Nat.card F ^ 3 + Nat.card F ^ 2 - Nat.card F ∧
    (Nat.card {M : Matrix (Fin 2) (Fin 2) F // M.det = 0 ∧ M 0 ≠ 0 ∧ M 1 ≠ 0} =
      (Nat.card F ^ 2 - 1) * (Nat.card F - 1)) ∧
    Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧ (2 ^ 2 - 1) ^ 2 = 9 ∧
    Nat.card {M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M.det = 0} = 10 ∧
    Nat.card {M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M 0 = 0 ∨ M 1 = 0} = 7 := by
  classical
  have w : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) F).det = 0 ∧
      (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) F) 0 ≠ 0 ∧
      (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) F) 1 ≠ 0 := by
    refine ⟨by simp [det_fin_two], fun h => ?_, fun h => ?_⟩
    · exact one_ne_zero (α := F) (by simpa using congrFun h 0)
    · exact one_ne_zero (α := F) (by simpa using congrFun h 0)
  have zr := zero_row_count F
  have sing := singular_count F
  have q1 : 1 < Nat.card F := Finite.one_lt_card
  refine ⟨fun M => ?_, w, fun h => ?_, zr, by ring, dependent_iff F, sing, ?_, ?_, rfl, ?_, ?_⟩
  · rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  · rcases (h _).mp w.1 with h | h
    exacts [w.2.1 h, w.2.2 h]
  · have e := Nat.card_congr (Equiv.sumCompl fun M : {M : Matrix (Fin 2) (Fin 2) F // M.det = 0} =>
      M.1 0 = 0 ∨ M.1 1 = 0)
    have a : Nat.card {M : {M : Matrix (Fin 2) (Fin 2) F // M.det = 0} // M.1 0 = 0 ∨ M.1 1 = 0} =
        2 * Nat.card F ^ 2 - 1 := by
      rw [← zr.2.2.2]
      refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtype
        (p := fun M : Matrix (Fin 2) (Fin 2) F => M.det = 0)
        (q := fun M : Matrix (Fin 2) (Fin 2) F => M 0 = 0 ∨ M 1 = 0) ?_))
      intro M h
      exact (dependent_iff F M).mpr (h.imp_right Or.inl)
    have b : Nat.card {M : {M : Matrix (Fin 2) (Fin 2) F // M.det = 0} // ¬ (M.1 0 = 0 ∨ M.1 1 = 0)} =
        Nat.card {M : Matrix (Fin 2) (Fin 2) F // M.det = 0 ∧ M 0 ≠ 0 ∧ M 1 ≠ 0} :=
      Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
        (fun M : Matrix (Fin 2) (Fin 2) F => M.det = 0)
        (fun M : Matrix (Fin 2) (Fin 2) F => ¬ (M 0 = 0 ∨ M 1 = 0))).trans
        (Equiv.subtypeEquivRight fun M => and_congr_right fun _ => not_or))
    rw [Nat.card_sum, a, b, sing] at e
    have h1 : Nat.card F ≤ Nat.card F ^ 2 := Nat.le_self_pow (by omega) _
    have h2 : 1 ≤ Nat.card F ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h3 : Nat.card F ≤ Nat.card F ^ 3 + Nat.card F ^ 2 := by omega
    have h4 : 1 ≤ 2 * Nat.card F ^ 2 := by omega
    have h5 : 1 ≤ Nat.card F := by omega
    zify [h2, h3, h4, h5] at e ⊢
    linear_combination e
  · rw [card_gl, Nat.card_zmod]; decide
  · rw [singular_count, Nat.card_zmod]; rfl
  · rw [(zero_row_count (ZMod 2)).2.2.2, Nat.card_zmod]; rfl

/-! ### Exercise 6: matrices of given rank -/

theorem rank_count (F : Type*) [Field F] [Finite F] (n r : ℕ) (hr : r ≤ n) :
    Nat.card {M : Matrix (Fin n) (Fin n) F // M.rank = r} =
      Nat.card (Subspaces F n r) * N (Nat.card F) n r := by
  classical
  have := Fintype.ofFinite (Subspaces F n r)
  have split : {M : Matrix (Fin n) (Fin n) F // M.rank = r} ≃
      Σ W : Subspaces F n r, {M : Matrix (Fin n) (Fin n) F // LinearMap.range M.mulVecLin = W.1} :=
    { toFun := fun M => ⟨⟨LinearMap.range M.1.mulVecLin, (finrank_range_mulVecLin M.1).trans M.2⟩, M.1, rfl⟩
      invFun := fun p => ⟨p.2.1, (finrank_range_mulVecLin p.2.1).symm.trans (by
        rw [p.2.2]; exact p.1.2)⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨W, hW⟩, M, hM⟩
        change LinearMap.range M.mulVecLin = W at hM
        subst hM
        rfl }
  have fibre : ∀ W : Subspaces F n r,
      Nat.card {M : Matrix (Fin n) (Fin n) F // LinearMap.range M.mulVecLin = W.1} =
        N (Nat.card F) n r := by
    intro W
    let b : Basis (Fin r) F W.1 := finBasisOfFinrankEq F W.1 W.2
    let B : Matrix (Fin n) (Fin r) F := Matrix.of fun i j => (b j).1 i
    have hB : B.mulVecLin = W.1.subtype ∘ₗ (b.equivFun.symm : (Fin r → F) →ₗ[F] W.1) := by
      apply LinearMap.ext
      intro x
      change B *ᵥ x = ((b.equivFun.symm x : W.1) : Fin n → F)
      rw [b.equivFun_symm_apply]
      funext i
      simp [B, mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have Binj : Function.Injective B.mulVecLin := by
      rw [hB]
      exact Subtype.val_injective.comp b.equivFun.symm.injective
    have Brange : LinearMap.range B.mulVecLin = W.1 := by
      rw [hB, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
    have onto : ∀ C : Matrix (Fin r) (Fin n) F,
        LinearMap.range (B * C).mulVecLin = W.1 ↔ LinearIndependent F C.row := by
      intro C
      have a : LinearMap.range (B * C).mulVecLin = W.1 ↔ LinearMap.range C.mulVecLin = ⊤ := by
        rw [mulVecLin_mul, LinearMap.range_comp]
        constructor
        · intro h
          apply Submodule.map_injective_of_injective Binj
          rw [h, Submodule.map_top, Brange]
        · intro h
          rw [h, Submodule.map_top, Brange]
      have c : LinearMap.range C.mulVecLin = ⊤ ↔ C.rank = r := by
        constructor
        · intro h
          rw [← finrank_range_mulVecLin, h, finrank_top, finrank_fin_fun]
        · intro h
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_fin_fun, finrank_range_mulVecLin]; exact h
      rw [a, c, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
        Matrix.finrank_span_range_row, eq_comm]
    let f : {C : Matrix (Fin r) (Fin n) F // LinearIndependent F C.row} →
        {M : Matrix (Fin n) (Fin n) F // LinearMap.range M.mulVecLin = W.1} :=
      fun C => ⟨B * C.1, (onto C.1).mpr C.2⟩
    have bij : Function.Bijective f := by
      constructor
      · intro C C' h
        have h : B * C.1 = B * C'.1 := congrArg Subtype.val h
        apply Subtype.ext
        apply Matrix.ext_of_mulVec_single
        intro j
        apply Binj
        change B *ᵥ (C.1 *ᵥ Pi.single j 1) = B *ᵥ (C'.1 *ᵥ Pi.single j 1)
        rw [mulVec_mulVec, mulVec_mulVec, h]
      · rintro ⟨M, hM⟩
        have col : ∀ j, ∃ x : Fin r → F, B *ᵥ x = M *ᵥ Pi.single j 1 := by
          intro j
          have : M *ᵥ Pi.single j 1 ∈ LinearMap.range B.mulVecLin := by
            rw [Brange, ← hM]
            exact ⟨Pi.single j 1, rfl⟩
          exact this
        choose x hx using col
        let C : Matrix (Fin r) (Fin n) F := Matrix.of fun i j => x j i
        have e : B * C = M := by
          apply Matrix.ext_of_mulVec_single
          intro j
          rw [← mulVec_mulVec]
          have : C *ᵥ Pi.single j 1 = x j := by
            funext i
            simp [C]
          rw [this, hx]
        exact ⟨⟨C, (onto C).mp (by rw [e]; exact hM)⟩, Subtype.ext e⟩
    rw [← Nat.card_congr (Equiv.ofBijective f bij)]
    exact CountTuples.count F n r hr
  rw [Nat.card_congr split, Nat.card_sigma, Finset.sum_congr rfl fun W _ => fibre W,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]

theorem sub_count (F : Type*) [Field F] [Finite F] (n r q s a b : ℕ) (hr : r ≤ n)
    (hq : Nat.card F = q) (ha : N q r r = a) (hb : N q n r = s * a) (hpos : 0 < a) (_ : b = s) :
    Nat.card (Subspaces F n r) = b := by
  have h := card_sub F n r hr
  rw [hq, ha, hb] at h
  subst b
  exact Nat.eq_of_mul_eq_mul_right hpos h

/-- x.grp.linear.order-of-gl.06.solution -/
theorem ex06 :
    (∀ (F : Type*) [Field F] [Finite F] (n r : ℕ), r ≤ n →
      Nat.card {M : Matrix (Fin n) (Fin n) F // M.rank = r} =
        Nat.card (Subspaces F n r) * ∏ i ∈ Finset.range r, (Nat.card F ^ n - Nat.card F ^ i)) ∧
    (∀ (F : Type*) [Field F] [Finite F],
      Nat.card {M : Matrix (Fin 2) (Fin 2) F // M.rank = 0} = 1 ∧
      Nat.card {M : Matrix (Fin 2) (Fin 2) F // M.rank = 1} =
        (Nat.card F + 1) * (Nat.card F ^ 2 - 1) ∧
      Nat.card {M : Matrix (Fin 2) (Fin 2) F // M.rank = 2} =
        (Nat.card F ^ 2 - 1) * (Nat.card F ^ 2 - Nat.card F)) ∧
    Nat.card {M : Matrix (Fin 3) (Fin 3) (ZMod 2) // M.rank = 0} = 1 ∧
    Nat.card {M : Matrix (Fin 3) (Fin 3) (ZMod 2) // M.rank = 1} = 49 ∧
    Nat.card {M : Matrix (Fin 3) (Fin 3) (ZMod 2) // M.rank = 2} = 294 ∧
    Nat.card {M : Matrix (Fin 3) (Fin 3) (ZMod 2) // M.rank = 3} = 168 := by
  have zero : ∀ (F : Type) [Field F] [Finite F] (n : ℕ), Nat.card (Subspaces F n 0) = 1 := by
    intro F _ _ n
    exact sub_count F n 0 _ 1 1 1 (Nat.zero_le _) rfl (by simp [N]) (by simp [N]) one_pos rfl
  refine ⟨fun F _ _ n r hr => rank_count F n r hr, fun F _ _ => ?_, ?_, ?_, ?_, ?_⟩
  · have q1 : 1 < Nat.card F := Finite.one_lt_card
    set q := Nat.card F with hq
    have s0 : Nat.card (Subspaces F 2 0) = 1 := by
      have := card_sub F 2 0 (by omega)
      simpa [N] using this
    have s2 : Nat.card (Subspaces F 2 2) = 1 := by
      have := card_sub F 2 2 le_rfl
      rw [← hq] at this
      have h1 : q < q ^ 2 := lt_self_pow₀ q1 (by omega)
      have pos : 0 < N q 2 2 := by
        simp only [N, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one]
        exact Nat.mul_pos (by omega) (by omega)
      exact Nat.eq_of_mul_eq_mul_right pos (by rw [this, one_mul])
    have s1 : Nat.card (Subspaces F 2 1) = q + 1 := by
      have := card_sub F 2 1 (by omega)
      rw [← hq] at this
      have a : N q 1 1 = q - 1 := by simp [N]
      have b : N q 2 1 = (q + 1) * (q - 1) := by
        simp only [N, Finset.prod_range_one, pow_zero]
        have := Nat.sq_sub_sq q 1
        simpa using this
      rw [a, b] at this
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    refine ⟨?_, ?_, ?_⟩
    · rw [rank_count F 2 0 (by omega), s0]; simp [N]
    · rw [rank_count F 2 1 (by omega), s1, ← hq]; simp [N]
    · rw [rank_count F 2 2 le_rfl, s2, ← hq]; simp [N, Finset.prod_range_succ]
  all_goals
    have c (r : ℕ) (hr : r ≤ 3) (a s : ℕ) (ha : N 2 r r = a) (hb : N 2 3 r = s * a) (pos : 0 < a) :
        Nat.card {M : Matrix (Fin 3) (Fin 3) (ZMod 2) // M.rank = r} = s * (s * a) := by
      rw [rank_count (ZMod 2) 3 r hr,
        sub_count (ZMod 2) 3 r 2 s a s hr (Nat.card_zmod 2) ha hb pos rfl, Nat.card_zmod, hb]
  · exact c 0 (by omega) 1 1 (by decide) (by decide) (by omega)
  · exact c 1 (by omega) 1 7 (by decide) (by decide) (by omega)
  · exact c 2 (by omega) 6 7 (by decide) (by decide) (by omega)
  · exact c 3 (by omega) 168 1 (by decide) (by decide) (by omega)

/-! ### Exercise 7: subspaces and complete flags -/

/-- Chains `0 = W_0 ⊆ W_1 ⊆ ⋯ ⊆ W_n` with `dim W_k = k`. -/
abbrev Flags (F : Type*) [Field F] (n : ℕ) :=
  {W : Fin (n + 1) → Submodule F (Fin n → F) //
    (∀ k : Fin (n + 1), finrank F (W k) = k.val) ∧ Monotone W}

theorem card_diff (F : Type*) [Field F] [Finite F] {n : ℕ} (A B : Submodule F (Fin n → F))
    (h : B ≤ A) : Nat.card {x // x ∈ A ∧ x ∉ B} =
      Nat.card F ^ finrank F A - Nat.card F ^ finrank F B := by
  have e : Nat.card {x // x ∈ A ∧ x ∉ B} =
      Set.ncard ((A : Set (Fin n → F)) \ (B : Set (Fin n → F))) :=
    Nat.card_coe_set_eq (((A : Set (Fin n → F)) \ (B : Set (Fin n → F))) : Set (Fin n → F))
  have card : ∀ C : Submodule F (Fin n → F), (C : Set (Fin n → F)).ncard = Nat.card F ^ finrank F C :=
    fun C => (Nat.card_coe_set_eq _).symm.trans (Module.natCard_eq_pow_finrank (K := F) (V := C))
  rw [e, Set.ncard_sdiff h (Set.toFinite _), card, card]

theorem chain (F : Type*) [Field F] {n : ℕ} (W : Flags F n) (v : Fin n → Fin n → F)
    (hv : ∀ k : Fin n, v k ∈ W.1 k.succ ∧ v k ∉ W.1 k.castSucc) :
    ∀ (m : ℕ) (hm : m ≤ n), LinearIndependent F (fun i : Fin m => v (Fin.castLE hm i)) ∧
      Submodule.span F (Set.range fun i : Fin m => v (Fin.castLE hm i)) = W.1 ⟨m, by omega⟩ := by
  intro m
  induction m with
  | zero =>
    intro hm
    refine ⟨linearIndependent_empty_type, ?_⟩
    have : W.1 ⟨0, by omega⟩ = ⊥ := Submodule.finrank_eq_zero.mp (W.2.1 _)
    rw [this, Set.range_eq_empty, Submodule.span_empty]
  | succ m ih =>
    intro hm
    obtain ⟨ind, sp⟩ := ih (by omega)
    have snoc : (fun i : Fin (m + 1) => v (Fin.castLE hm i)) =
        Fin.snoc (α := fun _ => Fin n → F) (fun i : Fin m => v (Fin.castLE (by omega : m ≤ n) i))
          (v ⟨m, by omega⟩) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]; rfl
      · rw [Fin.snoc_castSucc]; rfl
    have ind' : LinearIndependent F (fun i : Fin (m + 1) => v (Fin.castLE hm i)) := by
      rw [snoc]
      refine (CountTuples.extend_iff ind _).mpr ?_
      rw [sp]
      exact (hv ⟨m, by omega⟩).2
    refine ⟨ind', Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      have := (hv (Fin.castLE hm i)).1
      refine W.2.2 ?_ this
      exact Fin.mk_le_mk.mpr (by simp; omega)
    · rw [finrank_span_eq_card ind', Fintype.card_fin, W.2.1]

theorem flags_times (F : Type*) [Field F] [Finite F] (n : ℕ) :
    Nat.card (Flags F n) * ∏ k ∈ Finset.range n, (Nat.card F ^ (k + 1) - Nat.card F ^ k) =
      N (Nat.card F) n n := by
  classical
  have := Fintype.ofFinite (Flags F n)
  let S (W : Flags F n) := {v : Fin n → Fin n → F // ∀ k : Fin n, v k ∈ W.1 k.succ ∧ v k ∉ W.1 k.castSucc}
  have fibre : ∀ W : Flags F n, Nat.card (S W) =
      ∏ k ∈ Finset.range n, (Nat.card F ^ (k + 1) - Nat.card F ^ k) := by
    intro W
    have e : S W ≃ ∀ k : Fin n, {x // x ∈ W.1 k.succ ∧ x ∉ W.1 k.castSucc} :=
      Equiv.subtypePiEquivPi (p := fun (k : Fin n) (x : Fin n → F) => x ∈ W.1 k.succ ∧ x ∉ W.1 k.castSucc)
    rw [Nat.card_congr e, Nat.card_pi, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [card_diff F _ _ (W.2.2 (Fin.castSucc_le_succ k)), W.2.1, W.2.1]
    simp
  let f : (Σ W : Flags F n, S W) → Frames F n := fun p =>
    ⟨p.2.1, (chain F p.1 p.2.1 p.2.2 n le_rfl).1, spans (chain F p.1 p.2.1 p.2.2 n le_rfl).1⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨W, v, hv⟩ ⟨W', v', hv'⟩ h
      have h : v = v' := congrArg Subtype.val h
      subst h
      have : W = W' := by
        apply Subtype.ext
        funext m
        have a := (chain F W v hv m.val (by omega)).2
        have b := (chain F W' v hv' m.val (by omega)).2
        exact a.symm.trans b
      subst this
      rfl
    · rintro ⟨v, ind, sp⟩
      let U : Fin (n + 1) → Submodule F (Fin n → F) := fun m =>
        Submodule.span F (Set.range fun i : Fin m.val => v (Fin.castLE (by omega : m.val ≤ n) i))
      have dim : ∀ m : Fin (n + 1), finrank F (U m) = m.val := by
        intro m
        exact (finrank_span_eq_card (ind.comp _ (Fin.castLE_injective _))).trans (Fintype.card_fin _)
      have mono : Monotone U := by
        intro a b hab
        refine Submodule.span_mono ?_
        rintro _ ⟨i, rfl⟩
        exact ⟨Fin.castLE hab i, rfl⟩
      have mem : ∀ k : Fin n, v k ∈ U k.succ ∧ v k ∉ U k.castSucc := by
        intro k
        constructor
        · exact Submodule.subset_span ⟨⟨k.val, by simp⟩, rfl⟩
        · intro h
          have sub : U k.castSucc ≤ Submodule.span F (v '' {i : Fin n | i.val < k.val}) := by
            refine Submodule.span_mono ?_
            rintro _ ⟨i, rfl⟩
            exact ⟨_, i.2, rfl⟩
          exact ind.notMem_span_image (s := {i : Fin n | i.val < k.val}) (x := k) (lt_irrefl k.val)
            (sub h)
      exact ⟨⟨⟨U, dim, mono⟩, v, mem⟩, rfl⟩
  have frames : Nat.card (Frames F n) = N (Nat.card F) n n := by
    have e : Frames F n ≃ Tuples F n n :=
      Equiv.subtypeEquivRight fun v => ⟨fun h => h.1, fun h => ⟨h, spans h⟩⟩
    rw [Nat.card_congr e]
    exact CountTuples.count F n n le_rfl
  rw [← frames, ← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sigma,
    Finset.sum_congr rfl fun W _ => fibre W, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, smul_eq_mul]

theorem flags_count (F : Type*) [Field F] [Finite F] (n : ℕ) :
    Nat.card (Flags F n) = ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), Nat.card F ^ j := by
  have h := flags_times F n
  have q1 : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨x, hx⟩ : ∃ x, Nat.card F = x + 1 := ⟨Nat.card F - 1, by omega⟩
  have x0 : 0 < x := by omega
  rw [second_form, ← Finset.sum_range_id, ← Finset.prod_pow_eq_pow_sum] at h
  have icc : ∀ (f : ℕ → ℕ) (m : ℕ), ∏ i ∈ Finset.Icc 1 m, f i = ∏ i ∈ Finset.range m, f (i + 1) := by
    intro f m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ih]
  rw [icc, ← Finset.prod_mul_distrib] at h
  have a : ∀ k, Nat.card F ^ (k + 1) - Nat.card F ^ k = Nat.card F ^ k * x := by
    intro k
    rw [pow_succ]
    conv_lhs => arg 1; arg 2; rw [hx]
    rw [mul_add, mul_one, Nat.add_sub_cancel]
  have b : ∀ k, Nat.card F ^ (k + 1) - 1 = x * ∑ j ∈ Finset.range (k + 1), Nat.card F ^ j := by
    intro k
    have := geom_sum_mul_add x (k + 1)
    rw [hx, ← this, Nat.add_sub_cancel, mul_comm]
  have c : ∏ i ∈ Finset.range n, Nat.card F ^ i * (Nat.card F ^ (i + 1) - 1) =
      (∏ k ∈ Finset.range n, (Nat.card F ^ (k + 1) - Nat.card F ^ k)) *
        ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), Nat.card F ^ j := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [a, b, mul_assoc]
  rw [c, mul_comm] at h
  refine Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun k _ => ?_) h
  rw [a]
  exact Nat.mul_pos (pow_pos (by omega) _) x0

theorem two_in_four (F : Type*) [Field F] [Finite F] :
    Nat.card (Subspaces F 4 2) =
      (Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 + Nat.card F + 1) := by
  have h := card_sub F 4 2 (by omega)
  have q1 : 1 < Nat.card F := Finite.one_lt_card
  set q := Nat.card F with hq
  have h1 : q < q ^ 2 := lt_self_pow₀ q1 (by omega)
  have h2 : q < q ^ 4 := lt_self_pow₀ q1 (by omega)
  have h3 : 1 < q ^ 2 := by omega
  have h4 : 1 < q ^ 4 := by omega
  have e : N q 4 2 = ((q ^ 2 + 1) * (q ^ 2 + q + 1)) * N q 2 2 := by
    simp only [N, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one]
    zify [h1.le, h2.le, h3.le, h4.le]
    ring
  have pos : 0 < N q 2 2 := by
    simp only [N, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one]
    exact Nat.mul_pos (by omega) (by omega)
  rw [e] at h
  exact Nat.eq_of_mul_eq_mul_right pos h

theorem pairs_flags (F : Type*) [Field F] :
    Nat.card {p : Submodule F (Fin 3 → F) × Submodule F (Fin 3 → F) //
      finrank F p.1 = 1 ∧ finrank F p.2 = 2 ∧ p.1 ≤ p.2} = Nat.card (Flags F 3) := by
  have ends : ∀ W : Flags F 3, W.1 0 = ⊥ ∧ W.1 3 = ⊤ := by
    intro W
    refine ⟨Submodule.finrank_eq_zero.mp (W.2.1 0), Submodule.eq_top_of_finrank_eq ?_⟩
    rw [finrank_fin_fun]; exact W.2.1 3
  refine Nat.card_congr
    { toFun := fun p => ⟨![⊥, p.1.1, p.1.2, ⊤], ?_, ?_⟩
      invFun := fun W => ⟨(W.1 1, W.1 2), W.2.1 1, W.2.1 2, W.2.2 (by decide)⟩
      left_inv := fun _ => rfl
      right_inv := fun W => Subtype.ext (funext fun k => ?_) }
  · intro k
    fin_cases k
    · exact finrank_bot F _
    · exact p.2.1
    · exact p.2.2.1
    · change finrank F (⊤ : Submodule F (Fin 3 → F)) = 3
      rw [finrank_top, finrank_fin_fun]
  · refine Fin.monotone_iff_le_succ.mpr fun i => ?_
    fin_cases i
    · exact bot_le
    · exact p.2.2.2
    · exact le_top
  · fin_cases k
    exacts [(ends W).1.symm, rfl, rfl, (ends W).2.symm]

/-- x.grp.linear.order-of-gl.07.solution -/
theorem ex07 (F : Type*) [Field F] [Finite F] :
    Nat.card (Subspaces F 4 2) = (Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 + Nat.card F + 1) ∧
    Nat.card {p : Submodule F (Fin 3 → F) × Submodule F (Fin 3 → F) //
      finrank F p.1 = 1 ∧ finrank F p.2 = 2 ∧ p.1 ≤ p.2} =
      (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ∧
    (∀ n : ℕ, Nat.card (Flags F n) =
      ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), Nat.card F ^ j) ∧
    Nat.card (Subspaces (ZMod 2) 4 2) = 35 ∧
    Nat.card {p : Submodule (ZMod 2) (Fin 3 → ZMod 2) × Submodule (ZMod 2) (Fin 3 → ZMod 2) //
      finrank (ZMod 2) p.1 = 1 ∧ finrank (ZMod 2) p.2 = 2 ∧ p.1 ≤ p.2} = 21 := by
  have three : ∀ (K : Type _) [Field K] [Finite K],
      Nat.card {p : Submodule K (Fin 3 → K) × Submodule K (Fin 3 → K) //
        finrank K p.1 = 1 ∧ finrank K p.2 = 2 ∧ p.1 ≤ p.2} =
        (Nat.card K ^ 2 + Nat.card K + 1) * (Nat.card K + 1) := by
    intro K _ _
    rw [pairs_flags, flags_count]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Finset.sum_range_succ,
      Finset.sum_range_zero, pow_zero, pow_one, zero_add, one_mul]
    ring
  refine ⟨two_in_four F, three F, flags_count F, ?_, ?_⟩
  · rw [two_in_four, Nat.card_zmod]; norm_num
  · rw [pairs_flags, flags_count, Nat.card_zmod]
    decide

/-! ### Exercise 8: symmetry of the number of subspaces -/

/-- `W^⊥` for the form `v ⬝ w`. -/
def perp {F : Type*} [Field F] {n : ℕ} (W : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  LinearMap.BilinForm.orthogonal (Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) F)) W

theorem mem_perp {F : Type*} [Field F] {n : ℕ} (W : Submodule F (Fin n → F)) (v : Fin n → F) :
    v ∈ perp W ↔ ∀ w ∈ W, v ⬝ᵥ w = 0 := by
  rw [perp, LinearMap.BilinForm.mem_orthogonal_iff]
  refine forall₂_congr fun w _ => ?_
  change (Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) F)) w v = 0 ↔ v ⬝ᵥ w = 0
  rw [Matrix.toBilin'_apply', one_mulVec, dotProduct_comm]

theorem perp_facts {F : Type*} [Field F] {n : ℕ} (W : Submodule F (Fin n → F)) :
    finrank F (perp W) = n - finrank F W ∧ perp (perp W) = W := by
  have nd : (Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) F)).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' 1 (by simp)
  have refl : (Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) F)).IsRefl := by
    intro x y h
    rw [Matrix.toBilin'_apply', one_mulVec] at h ⊢
    rwa [dotProduct_comm]
  refine ⟨?_, LinearMap.BilinForm.orthogonal_orthogonal nd refl W⟩
  rw [perp, LinearMap.BilinForm.finrank_orthogonal nd, finrank_fin_fun]

def perpEquiv (F : Type*) [Field F] (n k : ℕ) (hk : k ≤ n) : Subspaces F n k ≃ Subspaces F n (n - k) where
  toFun W := ⟨perp W.1, by rw [(perp_facts W.1).1, W.2]⟩
  invFun U := ⟨perp U.1, by rw [(perp_facts U.1).1, U.2]; omega⟩
  left_inv W := Subtype.ext (perp_facts W.1).2
  right_inv U := Subtype.ext (perp_facts U.1).2

theorem qbinom (F : Type*) [Field F] [Finite F] (n k : ℕ) (hk : k ≤ n) :
    (Nat.card (Subspaces F n k) : ℚ) =
      ∏ i ∈ Finset.range k, ((Nat.card F : ℚ) ^ (n - i) - 1) / ((Nat.card F : ℚ) ^ (i + 1) - 1) :=
  (CountSubspaces.byOrbit F n k hk).1

/-- x.grp.linear.order-of-gl.08.solution -/
theorem ex08 :
    (∀ (F : Type*) [Field F] [Finite F] (n k : ℕ), k ≤ n →
      (Nat.card (Subspaces F n k) : ℚ) = (Nat.card (GL (Fin n) F) : ℚ) /
        (Nat.card (GL (Fin k) F) * Nat.card (GL (Fin (n - k)) F) *
          (Nat.card F : ℚ) ^ (k * (n - k))) ∧
      Nat.card (Subspaces F n k) = Nat.card (Subspaces F n (n - k))) ∧
    (∀ (F : Type*) [Field F] (n : ℕ) (W : Submodule F (Fin n → F)),
      (∀ v, v ∈ perp W ↔ ∀ w ∈ W, v ⬝ᵥ w = 0) ∧
      finrank F (perp W) = n - finrank F W ∧ perp (perp W) = W) ∧
    (∀ (F : Type*) [Field F] (n k : ℕ), k ≤ n →
      ∃ e : Subspaces F n k ≃ Subspaces F n (n - k), ∀ W, (e W).1 = perp W.1) ∧
    perp (Submodule.span (ZMod 2) {![1, 1]}) = Submodule.span (ZMod 2) {![1, 1]} ∧
    (∀ (q : ℚ) (m : ℕ), q ^ m - 1 = (q - 1) * ∑ j ∈ Finset.range m, q ^ j) ∧
    (∀ (q : ℚ) (n k : ℕ), q ≠ 1 → k ≤ n →
      ∏ i ∈ Finset.range k, (q ^ (n - i) - 1) / (q ^ (i + 1) - 1) =
        ∏ i ∈ Finset.range k,
          (∑ j ∈ Finset.range (n - i), q ^ j) / (∑ j ∈ Finset.range (i + 1), q ^ j)) ∧
    (∀ n k : ℕ, k ≤ n →
      ∏ i ∈ Finset.range k,
        (∑ j ∈ Finset.range (n - i), (1 : ℚ) ^ j) / (∑ j ∈ Finset.range (i + 1), (1 : ℚ) ^ j) =
          (n.choose k : ℚ)) := by
  have geom : ∀ (q : ℚ) (m : ℕ), q ^ m - 1 = (q - 1) * ∑ j ∈ Finset.range m, q ^ j :=
    fun q m => (mul_geom_sum q m).symm
  refine ⟨fun F _ _ n k hk => ⟨?_, ?_⟩, fun F _ n W => ⟨mem_perp W, perp_facts W⟩,
    fun F _ n k hk => ⟨perpEquiv F n k hk, fun _ => rfl⟩, ?_, geom, ?_, ?_⟩
  · exact (CountSubspaces.byOrbit F n k hk).2.2.1
  · exact Nat.card_congr (perpEquiv F n k hk)
  · have v0 : (![1, 1] : Fin 2 → ZMod 2) ≠ 0 := by decide
    have dim : finrank (ZMod 2) (Submodule.span (ZMod 2) {(![1, 1] : Fin 2 → ZMod 2)}) = 1 :=
      finrank_span_singleton v0
    symm
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, mem_perp]
      intro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [dotProduct_smul, show (![1, 1] : Fin 2 → ZMod 2) ⬝ᵥ ![1, 1] = 0 by decide, smul_zero]
    · rw [(perp_facts _).1, dim]
  · intro q n k hq _
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [geom, geom q (i + 1), mul_div_mul_left _ _ (sub_ne_zero.mpr hq)]
  · intro n k hk
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih (by omega)]
      have h := Nat.choose_succ_right_eq n k
      have h' : (n.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) = n.choose k * ((n - k : ℕ) : ℚ) := by
        exact_mod_cast h
      rw [← mul_div_assoc, div_eq_iff (by positivity)]
      exact h'.symm

/-! ### Exercise 9: subgroups of elementary abelian groups -/

/-- The subgroups of order `p^k` of `C_p^n` are the `k`-dimensional subspaces of `F_p^n`. -/
def subEquiv (p n : ℕ) [Fact p.Prime] :
    Subgroup (Multiplicative (Fin n → ZMod p)) ≃ Submodule (ZMod p) (Fin n → ZMod p) :=
  (AddSubgroup.toSubgroup (A := Fin n → ZMod p)).symm.toEquiv.trans (AddSubgroup.toZModSubmodule p).toEquiv

theorem card_subEquiv (p n : ℕ) [Fact p.Prime] (H : Subgroup (Multiplicative (Fin n → ZMod p))) :
    Nat.card H = p ^ finrank (ZMod p) (subEquiv p n H) := by
  have e : Nat.card H = Nat.card (subEquiv p n H) := Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
  rw [e, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

theorem of_order (p n k : ℕ) [Fact p.Prime] :
    Nat.card {H : Subgroup (Multiplicative (Fin n → ZMod p)) // Nat.card H = p ^ k} =
      Nat.card (Subspaces (ZMod p) n k) := by
  refine Nat.card_congr ((subEquiv p n).subtypeEquiv fun H => ?_)
  rw [card_subEquiv]
  exact ⟨fun h => Nat.pow_right_injective (Fact.out : p.Prime).two_le h, fun h => by rw [h]⟩

theorem sub_value (p n k s : ℕ) [Fact p.Prime] (hk : k ≤ n) (h : N p n k = s * N p k k)
    (pos : 0 < N p k k) : Nat.card (Subspaces (ZMod p) n k) = s :=
  sub_count (ZMod p) n k p s _ s hk (Nat.card_zmod p) rfl h pos rfl

/-- x.grp.linear.order-of-gl.09.solution -/
theorem ex09 :
    Nat.card {H : Subgroup (Multiplicative (Fin 3 → ZMod 2)) // Nat.card H = 4} = 7 ∧
    Nat.card {H : Subgroup (Multiplicative (Fin 4 → ZMod 3)) // Nat.card H = 9} = 130 ∧
    Nat.card (Subgroup (Multiplicative (Fin 4 → ZMod 2))) = 67 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (of_order 2 3 2).trans (sub_value 2 3 2 7 (by omega) (by decide) (by decide))
  · exact (of_order 3 4 2).trans (sub_value 3 4 2 130 (by omega) (by decide) (by decide))
  · have e : Submodule (ZMod 2) (Fin 4 → ZMod 2) ≃ Σ k : Fin 5, Subspaces (ZMod 2) 4 k.val :=
      { toFun := fun W => ⟨⟨finrank (ZMod 2) W, by
            have := Submodule.finrank_le W
            rw [finrank_fin_fun] at this
            omega⟩, W, rfl⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨⟨k, hk⟩, W, hW⟩
          change finrank (ZMod 2) W = k at hW
          subst hW
          rfl }
    rw [Nat.card_congr ((subEquiv 2 4).trans e), Nat.card_sigma, Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    change Nat.card (Subspaces (ZMod 2) 4 0) + Nat.card (Subspaces (ZMod 2) 4 1) +
      Nat.card (Subspaces (ZMod 2) 4 2) + Nat.card (Subspaces (ZMod 2) 4 3) +
      Nat.card (Subspaces (ZMod 2) 4 4) = 67
    rw [sub_value 2 4 0 1 (by omega) (by decide) (by decide),
      sub_value 2 4 1 15 (by omega) (by decide) (by decide),
      sub_value 2 4 2 35 (by omega) (by decide) (by decide),
      sub_value 2 4 3 15 (by omega) (by decide) (by decide),
      sub_value 2 4 4 1 le_rfl (by decide) (by decide)]

end Arche.Lessons.Sol.L4.B27
