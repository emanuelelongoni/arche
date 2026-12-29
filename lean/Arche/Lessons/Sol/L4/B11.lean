import Mathlib
import Arche.Lessons.CertFour.LinIwasawa.SmallFields
import Arche.Lessons.CertFour.LinEuclidean.Shared
import Arche.Lessons.Astra.LinearProjectiveSpace1.Stabiliser
import Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Det

/-! Witnesses against eight false claims on linear and projective groups. -/

set_option linter.unusedSectionVars false

namespace Arche.Lessons.Sol.L4.B11

open Matrix MulAction
open scoped MatrixGroups LinearAlgebra.Projectivization

section PGL2

open Arche.Lessons.CertFour.LinIwasawa OnePoint

/-- Over a field with 2 or 3 elements `PGL₂` is 4-transitive (vacuously for 2). -/
theorem small_four_transitive (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : Nat.card F = 2 ∨ Nat.card F = 3) (p q : Fin 4 ↪ OnePoint F) :
    ∃ g : PGL(2, F), ∀ i, g • p i = q i := by
  have hc : Fintype.card (OnePoint F) = Nat.card F + 1 := by
    rw [← Nat.card_eq_fintype_card, Line.card_line]
  rcases h with h | h
  · have := Fintype.card_le_of_embedding p
    rw [Fintype.card_fin, hc, h] at this
    omega
  · have hb := (SmallFields.three h).1
    have h4 : Fintype.card (Fin 4) = Fintype.card (OnePoint F) := by
      rw [Fintype.card_fin, hc, h]
    let p' : Fin 4 ≃ OnePoint F := Equiv.ofBijective p
      ((Fintype.bijective_iff_injective_and_card p).2 ⟨p.injective, h4⟩)
    let q' : Fin 4 ≃ OnePoint F := Equiv.ofBijective q
      ((Fintype.bijective_iff_injective_and_card q).2 ⟨q.injective, h4⟩)
    obtain ⟨g, hg⟩ := hb.2 (p'.symm.trans q')
    refine ⟨g, fun i => ?_⟩
    have := congrArg (fun σ : Equiv.Perm (OnePoint F) => σ (p' i)) hg
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at this
    exact this

/-- grp.linear.false-pgl2-four-transitive.witness -/
theorem pgl2_not_four_transitive :
    (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Nat.card F = 4 ∧ Nat.card PGL(2, F) = 60 ∧ Nat.card (Fin 4 ↪ OnePoint F) = 120 ∧
      ∃ w : F, w ≠ 0 ∧ w ≠ 1 ∧ w ^ 2 ≠ 0 ∧ w ^ 2 ≠ 1 ∧ w ^ 2 ≠ w ∧
        (¬ ∃ g : PGL(2, F), g • (∞ : OnePoint F) = ∞ ∧
          g • ((0 : F) : OnePoint F) = (0 : F) ∧ g • ((1 : F) : OnePoint F) = (1 : F) ∧
          g • (w : OnePoint F) = ((w ^ 2 : F) : OnePoint F)) ∧
        ¬ ∀ p q : Fin 4 ↪ OnePoint F, ∃ g : PGL(2, F), ∀ i, g • p i = q i) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] (g : PGL(2, F)), g • (∞ : OnePoint F) = ∞ →
      g • ((0 : F) : OnePoint F) = (0 : F) → g • ((1 : F) : OnePoint F) = (1 : F) → g = 1) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Nat.card F = 2 ∨ Nat.card F = 3 →
      ∀ p q : Fin 4 ↪ OnePoint F, ∃ g : PGL(2, F), ∀ i, g • p i = q i) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Nat.card F = 2 →
      Nat.card (OnePoint F) = 3) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Nat.card F = 3 →
      Nat.card (OnePoint F) = 4 ∧ Nonempty (PGL(2, F) ≃* Equiv.Perm (Fin 4))) := by
  classical
  refine ⟨?_, fun F _ _ g h1 h2 h3 => Line.eq_one_of_fix h1 h2 h3,
    fun F _ _ _ h => small_four_transitive F h,
    fun F _ _ _ h => by rw [Line.card_line, h],
    fun F _ _ _ h => ⟨by rw [Line.card_line, h], (SmallFields.three h).2.2.1⟩⟩
  have hF : Nat.card (GaloisField 2 2) = 4 := by rw [GaloisField.card 2 2 (by norm_num)]; norm_num
  haveI := Fintype.ofFinite (GaloisField 2 2)
  refine ⟨GaloisField 2 2, inferInstance, inferInstance, inferInstance, hF, ?_, ?_, ?_⟩
  · rw [Line.card_pgl, hF]
  · have hl : Fintype.card (OnePoint (GaloisField 2 2)) = 5 := by
      rw [← Nat.card_eq_fintype_card, Line.card_line, hF]
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, hl, Fintype.card_fin]
    rfl
  obtain ⟨w, hw⟩ : ∃ w : GaloisField 2 2, w ∉ ({0, 1} : Finset (GaloisField 2 2)) := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (s := Finset.univ) (t := ({0, 1} : Finset (GaloisField 2 2)))
      (fun x _ => h x)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hF] at this
    have := this.trans Finset.card_le_two
    omega
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨h0, h1⟩ := hw
  have h3 : w ^ 3 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one w h0
    rwa [← Nat.card_eq_fintype_card, hF] at this
  have s0 : w ^ 2 ≠ 0 := pow_ne_zero _ h0
  have s1 : w ^ 2 ≠ 1 := fun h => h1 (by
    have : w ^ 3 = w := by rw [pow_succ, h, one_mul]
    exact this.symm.trans h3)
  have sw : w ^ 2 ≠ w := fun h => h1 (by
    have : w * w = w * 1 := by rw [← pow_two, mul_one, h]
    exact mul_left_cancel₀ h0 this)
  have key : ¬ ∃ g : PGL(2, GaloisField 2 2), g • (∞ : OnePoint (GaloisField 2 2)) = ∞ ∧
      g • ((0 : GaloisField 2 2) : OnePoint (GaloisField 2 2)) = (0 : GaloisField 2 2) ∧
      g • ((1 : GaloisField 2 2) : OnePoint (GaloisField 2 2)) = (1 : GaloisField 2 2) ∧
      g • (w : OnePoint (GaloisField 2 2)) = ((w ^ 2 : GaloisField 2 2) : OnePoint _) := by
    rintro ⟨g, a, b, c, d⟩
    rw [Line.eq_one_of_fix a b c, one_smul] at d
    exact sw (OnePoint.coe_injective d).symm
  refine ⟨w, h0, h1, s0, s1, sw, key, fun h => key ?_⟩
  have inj : ∀ x : GaloisField 2 2, x ≠ 0 → x ≠ 1 →
      Function.Injective ![(∞ : OnePoint (GaloisField 2 2)), ((0 : GaloisField 2 2) : OnePoint _),
        ((1 : GaloisField 2 2) : OnePoint _), (x : OnePoint _)] := by
    intro x x0 x1 i j hij
    fin_cases i <;> fin_cases j <;>
      simp [x0, x1, Ne.symm x0, Ne.symm x1] at hij ⊢
  obtain ⟨g, hg⟩ := h ⟨_, inj w h0 h1⟩ ⟨_, inj (w ^ 2) s0 s1⟩
  exact ⟨g, hg 0, hg 1, hg 2, hg 3⟩

end PGL2

section PGL3

/-- The three points `⟨e₀⟩, ⟨e₁⟩, ⟨e₀+e₁⟩` cannot be carried to `⟨e₀⟩, ⟨e₁⟩, ⟨e₂⟩`. -/
theorem collinear_stuck (F : Type*) [Field F] (n : ℕ) (hn : 3 ≤ n) :
    ∃ p q : Fin 3 → ℙ F (Fin n → F), Function.Injective p ∧ Function.Injective q ∧
      ¬ ∃ g : (Fin n → F) ≃ₗ[F] (Fin n → F), ∀ i, g • p i = q i := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have d01 : i0 ≠ i1 := by simp [i0, i1]
  have d02 : i0 ≠ i2 := by simp [i0, i2]
  have d12 : i1 ≠ i2 := by simp [i1, i2]
  let e : Fin n → (Fin n → F) := fun i => Pi.single i 1
  have ne : ∀ i, e i ≠ 0 := fun i h => by simpa [e] using congrFun h i
  have ne01 : e i0 + e i1 ≠ 0 := fun h => by
    simpa [e, d01] using congrFun h i0
  have key : ∀ (v w : Fin n → F) (hv : v ≠ 0) (hw : w ≠ 0) (i : Fin n),
      v i = 0 → w i ≠ 0 → Projectivization.mk F v hv ≠ Projectivization.mk F w hw := by
    intro v w hv hw i h1 h2 h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F v w hv hw).1 h
    have := congrFun ha i
    rw [Pi.smul_apply, h1, Units.smul_def, smul_eq_mul] at this
    exact h2 ((mul_eq_zero.1 this).resolve_left a.ne_zero)
  let p : Fin 3 → ℙ F (Fin n → F) := ![Projectivization.mk F (e i0) (ne _),
    Projectivization.mk F (e i1) (ne _), Projectivization.mk F (e i0 + e i1) ne01]
  let q : Fin 3 → ℙ F (Fin n → F) := ![Projectivization.mk F (e i0) (ne _),
    Projectivization.mk F (e i1) (ne _), Projectivization.mk F (e i2) (ne _)]
  have a01 : Projectivization.mk F (e i0) (ne _) ≠ Projectivization.mk F (e i1) (ne _) :=
    key _ _ _ _ i1 (by simp [e, d01.symm]) (by simp [e])
  have a0s : Projectivization.mk F (e i0) (ne _) ≠ Projectivization.mk F (e i0 + e i1) ne01 :=
    key _ _ _ _ i1 (by simp [e, d01.symm]) (by simp [e, d01.symm])
  have a1s : Projectivization.mk F (e i1) (ne _) ≠ Projectivization.mk F (e i0 + e i1) ne01 :=
    key _ _ _ _ i0 (by simp [e, d01]) (by simp [e, d01])
  have a02 : Projectivization.mk F (e i0) (ne _) ≠ Projectivization.mk F (e i2) (ne _) :=
    key _ _ _ _ i2 (by simp [e, d02.symm]) (by simp [e])
  have a12 : Projectivization.mk F (e i1) (ne _) ≠ Projectivization.mk F (e i2) (ne _) :=
    key _ _ _ _ i2 (by simp [e, d12.symm]) (by simp [e])
  refine ⟨p, q, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h a01 | exact absurd h.symm a01
      | exact absurd h a0s | exact absurd h.symm a0s
      | exact absurd h a1s | exact absurd h.symm a1s
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h a01 | exact absurd h.symm a01
      | exact absurd h a02 | exact absurd h.symm a02
      | exact absurd h a12 | exact absurd h.symm a12
  · rintro ⟨g, hg⟩
    have h0 : g • Projectivization.mk F (e i0) (ne _) = Projectivization.mk F (e i0) (ne _) := hg 0
    have h1 : g • Projectivization.mk F (e i1) (ne _) = Projectivization.mk F (e i1) (ne _) := hg 1
    have h2 : g • Projectivization.mk F (e i0 + e i1) ne01
        = Projectivization.mk F (e i2) (ne _) := hg 2
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at h0 h1 h2
    obtain ⟨a, ha⟩ := h0
    obtain ⟨b, hb⟩ := h1
    obtain ⟨c, hc⟩ := h2
    have : c • e i2 = a • e i0 + b • e i1 := by
      rw [hc, ha, hb]
      exact map_add g (e i0) (e i1)
    have := congrFun this i2
    simp [e, d02.symm, d12.symm, Units.smul_def] at this

/-- grp.linear.false-pgl3-three-transitive.witness -/
theorem pgl3_not_three_transitive :
    Nat.card (Matrix.ProjGenLinGroup (Fin 3) (ZMod 2)) = 168 ∧
    Nat.card (ℙ (ZMod 2) (Fin 3 → ZMod 2)) = 7 ∧
    Nat.card (Fin 3 ↪ ℙ (ZMod 2) (Fin 3 → ZMod 2)) = 210 ∧
    (∀ (h1 : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ 0) (h2 : (![0, 1, 0] : Fin 3 → ZMod 2) ≠ 0)
      (h3 : (![1, 1, 0] : Fin 3 → ZMod 2) ≠ 0) (h4 : (![0, 0, 1] : Fin 3 → ZMod 2) ≠ 0),
      ¬ ∃ g : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2),
        g • Projectivization.mk (ZMod 2) _ h1 = Projectivization.mk (ZMod 2) _ h1 ∧
        g • Projectivization.mk (ZMod 2) _ h2 = Projectivization.mk (ZMod 2) _ h2 ∧
        g • Projectivization.mk (ZMod 2) _ h3 = Projectivization.mk (ZMod 2) _ h4) ∧
    (∀ (F : Type) [Field F] (n : ℕ), 3 ≤ n →
      ∃ p q : Fin 3 → ℙ F (Fin n → F), Function.Injective p ∧ Function.Injective q ∧
        ¬ ∃ g : (Fin n → F) ≃ₗ[F] (Fin n → F), ∀ i, g • p i = q i) := by
  classical
  have h7 : Nat.card (ℙ (ZMod 2) (Fin 3 → ZMod 2)) = 7 := by
    have := Projectivization.card (ZMod 2) (Fin 3 → ZMod 2)
    have h8 : Nat.card (Fin 3 → ZMod 2) = 8 := by
      rw [Nat.card_eq_fintype_card]; rfl
    rw [h8, Nat.card_zmod] at this
    omega
  refine ⟨?_, h7, ?_, ?_, fun F _ n hn => collinear_stuck F n hn⟩
  · have hinj : Function.Injective
        (Matrix.ProjGenLinGroup.mk : GL (Fin 3) (ZMod 2) →* _) := by
      intro A B h
      obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.1 h
      have : u = 1 := Subsingleton.elim _ _
      rwa [this, map_one, mul_one] at hu
    rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, Matrix.ProjGenLinGroup.mk_surjective⟩),
      Matrix.card_GL_field, ZMod.card]
    rfl
  · haveI := Fintype.ofFinite (ℙ (ZMod 2) (Fin 3 → ZMod 2))
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, ← Nat.card_eq_fintype_card, h7,
      Fintype.card_fin]
    rfl
  · rintro h1 h2 h3 h4 ⟨g, a, b, c⟩
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at a b c
    obtain ⟨x, hx⟩ := a
    obtain ⟨y, hy⟩ := b
    obtain ⟨z, hz⟩ := c
    have hs : (![1, 1, 0] : Fin 3 → ZMod 2) = ![1, 0, 0] + ![0, 1, 0] := by
      ext i; fin_cases i <;> rfl
    have : z • (![0, 0, 1] : Fin 3 → ZMod 2) = x • ![1, 0, 0] + y • ![0, 1, 0] := by
      rw [hz, hx, hy, hs]
      exact map_add g _ _
    have := congrFun this 2
    simp [Units.smul_def] at this

end PGL3

section Stabiliser

open Arche.Lessons.Astra.LinearProjectiveSpace1

/-- `GL(V)` moves any non-zero vector to any other. -/
lemma move_vector {F W : Type*} [Field F] [AddCommGroup W] [Module F W] [Finite W]
    (v w : W) (hv : v ≠ 0) (hw : w ≠ 0) : ∃ g : W ≃ₗ[F] W, g v = w := by
  classical
  have hsv : LinearIndepOn F id ({v} : Set W) := LinearIndepOn.singleton hv
  have hsw : LinearIndepOn F id ({w} : Set W) := LinearIndepOn.singleton hw
  let b := Module.Basis.extend hsv
  let c := Module.Basis.extend hsw
  let e := b.indexEquiv c
  let i : hsv.extend (Set.subset_univ _) := ⟨v, hsv.subset_extend _ rfl⟩
  let j : hsw.extend (Set.subset_univ _) := ⟨w, hsw.subset_extend _ rfl⟩
  refine ⟨b.equiv c (e.trans (Equiv.swap (e i) j)), ?_⟩
  have hb : b i = v := Module.Basis.extend_apply_self hsv i
  have hc : c j = w := Module.Basis.extend_apply_self hsw j
  have key : b.equiv c (e.trans (Equiv.swap (e i) j)) (b i) = c j := by
    rw [Module.Basis.equiv_apply, Equiv.trans_apply, Equiv.swap_apply_left]
  exact (congrArg _ hb).symm.trans (key.trans hc)

/-- grp.linear.false-point-stabiliser-is-smaller-gl.witness -/
theorem point_stabiliser_not_smaller_gl :
    (∀ (F : Type) [Field F] [Finite F] (n : ℕ), 1 ≤ n →
      ∀ p : ℙ F (Unit ⊕ Fin n → F),
        Nat.card (stabilizer (GL (Unit ⊕ Fin n) F) p)
          = Nat.card F ^ n * (Nat.card F - 1) * Nat.card (GL (Fin n) F) ∧
        IsEmpty (stabilizer (GL (Unit ⊕ Fin n) F) p ≃* GL (Fin n) F)) ∧
    (∀ (F : Type) [Field F] [Finite F] (n : ℕ), 1 ≤ n →
      Nat.card (Stabiliser.P F n)
          = Nat.card F ^ n * (Nat.card F - 1) * Nat.card (GL (Fin n) F) ∧
      Nat.card (GL (Fin n) F) < Nat.card (Stabiliser.P F n) ∧
      IsEmpty (Stabiliser.P F n ≃* GL (Fin n) F) ∧
      ∃ f : Stabiliser.P F n →* GL (Fin n) F,
        (∀ (a : Fˣ) (u : Fin n → F) (A : GL (Fin n) F), f (Stabiliser.make a u A) = A) ∧
        Function.Surjective f ∧ ¬ Function.Injective f ∧
        Nat.card f.ker = Nat.card F ^ n * (Nat.card F - 1)) ∧
    (Nat.card (Stabiliser.P (ZMod 2) 1) = 2 ∧ Nat.card (GL (Fin 1) (ZMod 2)) = 1 ∧
      ∃ t : Stabiliser.P (ZMod 2) 1, t ≠ 1 ∧ (t : GL (Unit ⊕ Fin 1) (ZMod 2)).val
        = Matrix.fromBlocks 1 (Matrix.of fun _ _ => 1) 0 1) := by
  have main : ∀ (F : Type) [Field F] [Finite F] (n : ℕ), 1 ≤ n →
      Nat.card (Stabiliser.P F n)
          = Nat.card F ^ n * (Nat.card F - 1) * Nat.card (GL (Fin n) F) ∧
      Nat.card (GL (Fin n) F) < Nat.card (Stabiliser.P F n) ∧
      IsEmpty (Stabiliser.P F n ≃* GL (Fin n) F) ∧
      ∃ f : Stabiliser.P F n →* GL (Fin n) F,
        (∀ (a : Fˣ) (u : Fin n → F) (A : GL (Fin n) F), f (Stabiliser.make a u A) = A) ∧
        Function.Surjective f ∧ ¬ Function.Injective f ∧
        Nat.card f.ker = Nat.card F ^ n * (Nat.card F - 1) := by
    intro F _ _ n hn
    have hs := (Stabiliser.sizes (F := F) (n := n)).2
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have hk : 2 ≤ Nat.card F ^ n * (Nat.card F - 1) := by
      have h1 : 2 ≤ Nat.card F ^ n := hq.trans (Nat.le_self_pow (by omega) _)
      exact h1.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hg : 0 < Nat.card (GL (Fin n) F) := Nat.card_pos
    have hlt : Nat.card (GL (Fin n) F) < Nat.card (Stabiliser.P F n) := by
      rw [hs]
      calc Nat.card (GL (Fin n) F) < 2 * Nat.card (GL (Fin n) F) := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hk
    let f : Stabiliser.P F n →* GL (Fin n) F := (MonoidHom.snd _ _).comp Stabiliser.diag
    have fm : ∀ (a : Fˣ) (u : Fin n → F) (A : GL (Fin n) F), f (Stabiliser.make a u A) = A := by
      intro a u A
      simp [f]
    have fs : Function.Surjective f := fun A => ⟨_, fm 1 0 A⟩
    have hker : Nat.card f.ker = Nat.card F ^ n * (Nat.card F - 1) := by
      have := Subgroup.card_ker_mul_card_of_surjective fs
      rw [hs] at this
      exact Nat.eq_of_mul_eq_mul_right hg this
    refine ⟨hs, hlt, ⟨fun e => (Nat.card_congr e.toEquiv ▸ hlt).false⟩, f, fm, fs, fun hi => ?_,
      hker⟩
    have := Nat.card_le_card_of_injective f hi
    omega
  have hg1 : Nat.card (GL (Fin 1) (ZMod 2)) = 1 := by
    rw [Matrix.card_GL_field, ZMod.card]
    rfl
  have every : ∀ (F : Type) [Field F] [Finite F] (n : ℕ), 1 ≤ n →
      ∀ p : ℙ F (Unit ⊕ Fin n → F),
        Nat.card (stabilizer (GL (Unit ⊕ Fin n) F) p)
          = Nat.card F ^ n * (Nat.card F - 1) * Nat.card (GL (Fin n) F) ∧
        IsEmpty (stabilizer (GL (Unit ⊕ Fin n) F) p ≃* GL (Fin n) F) := by
    intro F _ _ n hn p
    obtain ⟨g, hg⟩ := move_vector (F := F) Stabiliser.e p.rep Stabiliser.ne p.rep_nonzero
    let G : GL (Unit ⊕ Fin n) F := Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv g)
    have hG : G • (Stabiliser.e : Unit ⊕ Fin n → F) = p.rep := by
      rw [← hg]
      change (Matrix.GeneralLinearGroup.toLin G).val Stabiliser.e = g Stabiliser.e
      rw [MulEquiv.apply_symm_apply]
      rfl
    have hp : G • (Stabiliser.x : ℙ F (Unit ⊕ Fin n → F)) = p := by
      conv_rhs => rw [← p.mk_rep]
      rw [Stabiliser.x, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff]
      exact ⟨1, by rw [one_smul]; exact hG.symm⟩
    have hs : stabilizer (GL (Unit ⊕ Fin n) F) p
        = (Stabiliser.P F n).map (MulAut.conj G).toMonoidHom := by
      rw [← hp]
      exact stabilizer_smul_eq_stabilizer_map_conj _ _
    have iso : Stabiliser.P F n ≃* stabilizer (GL (Unit ⊕ Fin n) F) p :=
      ((MulAut.conj G).subgroupMap (Stabiliser.P F n)).trans (MulEquiv.subgroupCongr hs.symm)
    have h := main F n hn
    exact ⟨(Nat.card_congr iso.toEquiv).symm.trans h.1,
      ⟨fun f => h.2.2.1.false (iso.trans f)⟩⟩
  refine ⟨every, main, ?_, hg1, Stabiliser.make 1 (fun _ => 1) 1, ?_, ?_⟩
  · rw [(main (ZMod 2) 1 le_rfl).1, hg1, Nat.card_zmod]
    rfl
  · intro h
    rw [← Stabiliser.ident] at h
    have := (Stabiliser.unique h).2.1
    exact one_ne_zero (congrFun this 0)
  · change Stabiliser.block 1 (fun _ => 1) 1 = _
    rfl

end Stabiliser

section Fano

abbrev V := Fin 3 → ZMod 2

/-- The lines of the Fano plane: the planes of `𝔽₂³`. -/
abbrev Line := {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) W = 2}


def e0 : V := ![1, 0, 0]

lemma e0_ne : e0 ≠ 0 := by decide

/-- The transvection `v ↦ v + vᵢ u`. -/
def tv (i : Fin 3) (u : V) (h : u i = 0) : V ≃ₗ[ZMod 2] V :=
  LinearEquiv.transvection (f := LinearMap.proj i) (v := u) h

lemma tv_apply (i : Fin 3) (u : V) (h : u i = 0) (v : V) : tv i u h v = v + v i • u := by
  rfl

/-- No line is preserved by every map fixing `e0`. -/
lemma no_fixed_line (W : Submodule (ZMod 2) V) (hW : Module.finrank (ZMod 2) W = 2)
    (h : ∀ g : V ≃ₗ[ZMod 2] V, g e0 = e0 → W.map (g : V →ₗ[ZMod 2] V) = W) : False := by
  have mem : ∀ (i : Fin 3) (u : V) (hu : u i = 0), i ≠ 0 → ∀ w ∈ W, w i ≠ 0 → u ∈ W := by
    intro i u hu hi w hw hwi
    have h1 : w i = 1 := by
      revert hwi
      generalize w i = a
      revert a; decide
    have hfix : tv i u hu e0 = e0 := by
      rw [tv_apply]
      have : e0 i = 0 := by
        fin_cases i
        · exact absurd rfl hi
        · rfl
        · rfl
      rw [this, zero_smul, add_zero]
    have h2 : tv i u hu w ∈ W := by
      rw [← h _ hfix]
      exact Submodule.mem_map_of_mem hw
    rw [tv_apply, h1, one_smul] at h2
    simpa using W.sub_mem h2 hw
  have top : e0 ∈ W → (![0, 1, 0] : V) ∈ W → (![0, 0, 1] : V) ∈ W → False := by
    intro a b c
    have : W = ⊤ := by
      refine (Submodule.eq_top_iff').2 fun v => ?_
      have hv : v = v 0 • e0 + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
        ext j
        fin_cases j <;> simp [e0]
      rw [hv]
      exact W.add_mem (W.add_mem (W.smul_mem _ a) (W.smul_mem _ b)) (W.smul_mem _ c)
    rw [this, finrank_top] at hW
    simp at hW
  by_cases he : e0 ∈ W
  · obtain ⟨w, hw, hn⟩ : ∃ w ∈ W, w 1 ≠ 0 ∨ w 2 ≠ 0 := by
      by_contra hc
      push Not at hc
      have : W ≤ Submodule.span (ZMod 2) {e0} := by
        intro w hw
        refine Submodule.mem_span_singleton.2 ⟨w 0, ?_⟩
        ext j
        fin_cases j <;> simp [e0, (hc w hw).1, (hc w hw).2]
      have := Submodule.finrank_mono this
      rw [hW, finrank_span_singleton e0_ne] at this
      omega
    rcases hn with hn | hn
    · have c := mem 1 ![0, 0, 1] rfl (by decide) w hw hn
      have b := mem 2 ![0, 1, 0] rfl (by decide) _ c (by decide)
      exact top he b c
    · have b := mem 2 ![0, 1, 0] rfl (by decide) w hw hn
      have c := mem 1 ![0, 0, 1] rfl (by decide) _ b (by decide)
      exact top he b c
  · obtain ⟨w, hw, hn⟩ : ∃ w ∈ W, w 1 ≠ 0 ∨ w 2 ≠ 0 := by
      by_contra hc
      push Not at hc
      have hb : W ≠ ⊥ := fun hb => by
        rw [hb, finrank_bot] at hW
        omega
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      have hww : w = w 0 • e0 := by
        ext j
        fin_cases j <;> simp [e0, (hc w hw).1, (hc w hw).2]
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h01 (w 0) with h0 | h0
      · exact hw0 (by rw [hww, h0, zero_smul])
      · rw [h0, one_smul] at hww
        exact he (hww ▸ hw)
    rcases hn with hn | hn
    · exact he (mem 1 e0 rfl (by decide) w hw hn)
    · exact he (mem 2 e0 rfl (by decide) w hw hn)

def form (a : V) : V →ₗ[ZMod 2] ZMod 2 := ∑ i, a i • LinearMap.proj i

lemma form_apply (a v : V) : form a v = a ⬝ᵥ v := by
  simp [form, dotProduct]

lemma ker_finrank (a : V) (ha : a ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker (form a)) = 2 := by
  have h0 : form a ≠ 0 := by
    intro h
    apply ha
    funext i
    have := DFunLike.congr_fun h (Pi.single i 1)
    simpa [form_apply] using this
  have := Module.Dual.finrank_ker_add_one_of_ne_zero h0
  rw [Module.finrank_fin_fun] at this
  omega

def K (a : {a : V // a ≠ 0}) : Line := ⟨LinearMap.ker (form a.1), ker_finrank _ a.2⟩

lemma K_bij : Function.Bijective K := by
  constructor
  · intro a b h
    have h' : ∀ v : V, a.1 ⬝ᵥ v = 0 ↔ b.1 ⬝ᵥ v = 0 := by
      intro v
      have := congrArg (fun W : Line => v ∈ W.1) h
      simpa [K, form_apply] using this
    have key : ∀ a b : V, (∀ v : V, a ⬝ᵥ v = 0 ↔ b ⬝ᵥ v = 0) → a = b := by decide
    exact Subtype.ext (key _ _ h')
  · rintro ⟨W, hW⟩
    have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    rw [hW, Module.finrank_fin_fun] at h1
    have hb : W.dualAnnihilator ≠ ⊥ := fun hb => by
      rw [hb, finrank_bot] at h1
      omega
    obtain ⟨f, hf, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    let a : V := fun i => f (Pi.single i 1)
    have hfa : f = form a := by
      apply LinearMap.pi_ext'
      intro i
      apply LinearMap.ext_ring
      simp [form_apply, a]
    have ha : a ≠ 0 := by
      intro h
      apply f0
      rw [hfa, h]
      simp [form]
    refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
    change LinearMap.ker (form a) = W
    refine (Submodule.eq_of_le_of_finrank_eq ?_ (by rw [hW, ker_finrank a ha])).symm
    intro w hw
    rw [LinearMap.mem_ker, ← hfa]
    exact (Submodule.mem_dualAnnihilator f).1 hf w hw

set_option maxRecDepth 20000 in
lemma move : ∀ a b : V, a ≠ 0 → b ≠ 0 → (a 0 = 0 ↔ b 0 = 0) →
    ∃ x y p q r s : ZMod 2, p * s - q * r ≠ 0 ∧
      b ᵥ* !![1, x, y; 0, p, q; 0, r, s] = a := by decide +kernel

/-- Two lines both through `e0`, or both not, are in one orbit of the stabiliser of `e0`. -/
lemma same_orbit (W W' : Line) (h : e0 ∈ W.1 ↔ e0 ∈ W'.1) :
    ∃ g : V ≃ₗ[ZMod 2] V, g e0 = e0 ∧ W.1.map (g : V →ₗ[ZMod 2] V) = W'.1 := by
  obtain ⟨a, rfl⟩ := K_bij.2 W
  obtain ⟨b, rfl⟩ := K_bij.2 W'
  have he : ∀ c : V, c ⬝ᵥ e0 = c 0 := by
    intro c
    simp [e0, dotProduct, Fin.sum_univ_three]
  have h' : a.1 0 = 0 ↔ b.1 0 = 0 := by
    simpa [K, form_apply, he] using h
  obtain ⟨x, y, p, q, r, s, hd, hm⟩ := move a.1 b.1 a.2 b.2 h'
  set M : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, x, y; 0, p, q; 0, r, s] with hM
  have hdet : M.det ≠ 0 := by
    have : M.det = p * s - q * r := by
      rw [hM, det_fin_three]
      simp
    rwa [this]
  let g : V ≃ₗ[ZMod 2] V := Matrix.toLinearEquiv' M
    (M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 hdet))
  have hg : ∀ v, g v = M *ᵥ v := fun v => rfl
  have hg0 : g e0 = e0 := by
    rw [hg]
    ext j
    fin_cases j <;> simp [hM, e0, mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨g, hg0, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    change form b.1 (M *ᵥ v) = 0
    change form a.1 v = 0 at hv
    rw [form_apply] at hv ⊢
    rw [dotProduct_mulVec, hm, hv]
  · rw [LinearEquiv.finrank_map_eq, (K a).2, (K b).2]

lemma count_lines (P : V → Prop) [DecidablePred P] (n : ℕ)
    (hn : Fintype.card {a : {a : V // a ≠ 0} // P a.1} = n)
    (Q : Line → Prop) (hPQ : ∀ a : {a : V // a ≠ 0}, P a.1 ↔ Q (K a)) :
    Nat.card {W : Line // Q W} = n := by
  rw [← Nat.card_congr ((Equiv.ofBijective K K_bij).subtypeEquiv (p := fun a => P a.1) hPQ),
    Nat.card_eq_fintype_card, hn]

/-- grp.linear.false-points-and-lines-equivalent.witness -/
theorem points_lines_not_isomorphic :
    Nat.card (ℙ (ZMod 2) V) = 7 ∧ Nat.card Line = 7 ∧
    Nat.card {W : Line // e0 ∈ W.1} = 3 ∧ Nat.card {W : Line // e0 ∉ W.1} = 4 ∧
    (∀ (g : V ≃ₗ[ZMod 2] V) (W : Line), g e0 = e0 →
      (e0 ∈ W.1.map (g : V →ₗ[ZMod 2] V) ↔ e0 ∈ W.1)) ∧
    (∀ W W' : Line, (e0 ∈ W.1 ↔ e0 ∈ W'.1) →
      ∃ g : V ≃ₗ[ZMod 2] V, g e0 = e0 ∧ W.1.map (g : V →ₗ[ZMod 2] V) = W'.1) ∧
    (∀ W : Line, ¬ ∀ g : V ≃ₗ[ZMod 2] V, g e0 = e0 → W.1.map (g : V →ₗ[ZMod 2] V) = W.1) ∧
    ¬ ∃ φ : ℙ (ZMod 2) V ≃ Line, ∀ (g : V ≃ₗ[ZMod 2] V) (p : ℙ (ZMod 2) V),
      (φ (g • p)).1 = (φ p).1.map (g : V →ₗ[ZMod 2] V) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, same_orbit, fun W h => no_fixed_line W.1 W.2 h, ?_⟩
  · have := Projectivization.card (ZMod 2) V
    have h8 : Nat.card V = 8 := by
      rw [Nat.card_eq_fintype_card]; rfl
    rw [h8, Nat.card_zmod] at this
    omega
  · rw [← Nat.card_congr (Equiv.ofBijective K K_bij), Nat.card_eq_fintype_card]
    rfl
  · refine count_lines (fun a => a 0 = 0) 3 (by decide) _ fun a => ?_
    change _ ↔ form a.1 e0 = 0
    simp [form_apply, e0, dotProduct, Fin.sum_univ_three]
  · refine count_lines (fun a => a 0 ≠ 0) 4 (by decide) _ fun a => ?_
    change _ ↔ ¬ form a.1 e0 = 0
    simp [form_apply, e0, dotProduct, Fin.sum_univ_three]
  · intro g W hg
    constructor
    · rintro ⟨v, hv, h⟩
      have : v = e0 := g.injective (h.trans hg.symm)
      exact this ▸ hv
    · intro h
      exact ⟨e0, h, hg⟩
  · rintro ⟨φ, hφ⟩
    refine no_fixed_line (φ (Projectivization.mk (ZMod 2) e0 e0_ne)).1 (φ _).2 fun g hg => ?_
    have hp : g • Projectivization.mk (ZMod 2) e0 e0_ne = Projectivization.mk (ZMod 2) e0 e0_ne := by
      rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff]
      exact ⟨1, by rw [one_smul]; exact hg.symm⟩
    rw [← hφ, hp]

end Fano

section Reflections

open Arche.Lessons.CertFour.LinEuclidean.Shared Real

lemma ref_ref (p q : ℝ) : Ref p * Ref q = Rot (2 * (p - q)) := by
  unfold Ref Rot
  rw [mul_sub, cos_sub, sin_sub, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma det_ref (p : ℝ) : (Ref p).det = -1 := by
  rw [Ref, det_fin_two_of]
  linear_combination -(sin_sq_add_cos_sq (2 * p))

lemma det_rot (t : ℝ) : (Rot t).det = 1 := by
  rw [Rot, det_fin_two_of]
  linear_combination (sin_sq_add_cos_sq t)

/-- grp.linear.false-product-of-reflections-is-a-reflection.witness -/
theorem product_of_reflections :
    Ref 0 * Ref (π / 4) = Rot (-(π / 2)) ∧ Ref 0 * Ref (π / 4) = !![0, 1; -1, 0] ∧
    (¬ ∃ r : ℝ, Ref 0 * Ref (π / 4) = Ref r) ∧
    (∀ p q : ℝ, Ref p * Ref q = Rot (2 * (p - q)) ∧ (Ref p * Ref q).det = 1 ∧
      (¬ ∃ r : ℝ, Ref p * Ref q = Ref r) ∧ (Ref p * Ref q = 1 ↔ Ref p = Ref q)) ∧
    (∀ p : ℝ, (Ref p).det = -1) ∧ (∀ t : ℝ, (Rot t).det = 1) := by
  have notref : ∀ p q : ℝ, ¬ ∃ r : ℝ, Ref p * Ref q = Ref r := by
    rintro p q ⟨r, h⟩
    have := congrArg Matrix.det h
    rw [det_mul, det_ref, det_ref, det_ref] at this
    norm_num at this
  have h1 : Ref 0 * Ref (π / 4) = Rot (-(π / 2)) := by
    rw [ref_ref]
    congr 1
    ring
  have h2 : Rot (-(π / 2)) = !![0, 1; -1, 0] := by
    simp [Rot]
  refine ⟨h1, h1.trans h2, notref _ _, fun p q => ⟨ref_ref p q, ?_, notref p q, ?_⟩,
    det_ref, det_rot⟩
  · rw [det_mul, det_ref, det_ref]; norm_num
  · have sq : Ref q * Ref q = 1 := by
      rw [ref_ref, sub_self, mul_zero]
      simp [Rot, Matrix.one_fin_two]
    constructor
    · intro h
      calc Ref p = Ref p * (Ref q * Ref q) := by rw [sq, mul_one]
        _ = Ref q := by rw [← mul_assoc, h, one_mul]
    · intro h
      rw [h, sq]

end Reflections

section Transvections

/-- `I + u f` with `u`, `f` non-zero and `f u = 0`. -/
def IsTransvection {n : ℕ} {F : Type*} [Field F] (g : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ u f : Fin n → F, u ≠ 0 ∧ f ≠ 0 ∧ f ⬝ᵥ u = 0 ∧ g = 1 + vecMulVec u f

lemma trace_transvection {n : ℕ} {F : Type*} [Field F] {g : Matrix (Fin n) (Fin n) F}
    (h : IsTransvection g) : g.trace = n := by
  obtain ⟨u, f, -, -, hf, rfl⟩ := h
  rw [trace_add, trace_one, trace_vecMulVec, dotProduct_comm, hf, add_zero, Fintype.card_fin]

lemma e12 (F : Type*) [Field F] : IsTransvection (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) F) := by
  refine ⟨![1, 0], ![0, 1], fun h => one_ne_zero (congrFun h 0),
    fun h => one_ne_zero (congrFun h 1), by simp [dotProduct, Fin.sum_univ_two], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecMulVec]

lemma e21 (F : Type*) [Field F] : IsTransvection (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) F) := by
  refine ⟨![0, 1], ![1, 0], fun h => one_ne_zero (congrFun h 1),
    fun h => one_ne_zero (congrFun h 0), by simp [dotProduct, Fin.sum_univ_two], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecMulVec]

/-- The product `E₁₂(1) E₂₁(1)` over any field. -/
lemma product_facts (F : Type*) [Field F] :
    let M : Matrix (Fin 2) (Fin 2) F := !![1, 1; 0, 1] * !![1, 0; 1, 1]
    M = !![2, 1; 1, 1] ∧ M.trace = 3 ∧ M ≠ 1 ∧ ¬ IsTransvection M ∧
      (∀ v : Fin 2 → F, M *ᵥ v = v → v = 0) := by
  intro M
  have hM : M = !![2, 1; 1, 1] := by
    simp only [M, Matrix.mul_fin_two]
    norm_num
  have ht : M.trace = 3 := by
    rw [hM, trace_fin_two_of]
    norm_num
  have h32 : (3 : F) ≠ 2 := fun h => one_ne_zero (α := F) (by linear_combination h)
  refine ⟨hM, ht, ?_, ?_, ?_⟩
  · intro h
    rw [h, trace_one, Fintype.card_fin, Nat.cast_ofNat] at ht
    exact h32 ht.symm
  · intro h
    have := trace_transvection h
    rw [ht, Nat.cast_ofNat] at this
    exact h32 this
  · intro v hv
    have a := congrFun hv 0
    have b := congrFun hv 1
    simp [hM, mulVec, dotProduct, Fin.sum_univ_two] at a b
    funext i
    fin_cases i
    · exact b
    · change v 1 = 0
      linear_combination a - b

lemma common_fixed {n : ℕ} {F : Type*} [Field F] (u f u' f' v : Fin n → F)
    (h : f ⬝ᵥ v = 0) (h' : f' ⬝ᵥ v = 0) :
    ((1 + vecMulVec u f) * (1 + vecMulVec u' f')) *ᵥ v = v := by
  have : ∀ a b : Fin n → F, b ⬝ᵥ v = 0 → (1 + vecMulVec a b) *ᵥ v = v := by
    intro a b hb
    rw [add_mulVec, one_mulVec, vecMulVec_mulVec, hb]
    simp
  rw [← mulVec_mulVec, this _ _ h', this _ _ h]

lemma inter_dim {n : ℕ} {F : Type*} [Field F] (φ ψ : Module.Dual F (Fin n → F))
    (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (hne : LinearMap.ker φ ≠ LinearMap.ker ψ) :
    Module.finrank F (LinearMap.ker φ ⊓ LinearMap.ker ψ : Submodule F (Fin n → F)) = n - 2 := by
  have a := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
  have b := Module.Dual.finrank_ker_add_one_of_ne_zero hψ
  rw [Module.finrank_fin_fun] at a b
  have c := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker φ) (LinearMap.ker ψ)
  have d : Module.finrank F (LinearMap.ker φ ⊔ LinearMap.ker ψ : Submodule F (Fin n → F)) ≤ n :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun F)
  have e : Module.finrank F (LinearMap.ker φ)
      < Module.finrank F (LinearMap.ker φ ⊔ LinearMap.ker ψ : Submodule F (Fin n → F)) := by
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun h => hne ?_)
    have : LinearMap.ker ψ ≤ LinearMap.ker φ := by
      rw [h]; exact le_sup_right
    exact (Submodule.eq_of_le_of_finrank_eq this (by omega)).symm
  omega

/-- grp.linear.false-product-of-transvections-is-a-transvection.witness -/
theorem product_of_transvections :
    (∀ (F : Type) [Field F],
      IsTransvection (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) F) ∧
      IsTransvection (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) F) ∧
      (let M : Matrix (Fin 2) (Fin 2) F := !![1, 1; 0, 1] * !![1, 0; 1, 1]
       M = !![2, 1; 1, 1] ∧ M.trace = 3 ∧ M ≠ 1 ∧ ¬ IsTransvection M ∧
        (∀ v : Fin 2 → F, M *ᵥ v = v → v = 0))) ∧
    (∀ (F : Type) [Field F] (g : Matrix (Fin 2) (Fin 2) F), IsTransvection g → g.trace = 2) ∧
    (let r : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 0, 1] * !![1, 0; 1, 1]
     r = !![0, 1; 1, 1] ∧ r ≠ 1 ∧ r ^ 2 ≠ 1 ∧ r ^ 3 = 1 ∧ orderOf r = 3) ∧
    (∀ g : Matrix (Fin 2) (Fin 2) (ZMod 2), IsTransvection g → orderOf g = 2) ∧
    (∀ x : ℝ, (!![2, 1; 1, 1] - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
      x = (3 + √5) / 2 ∨ x = (3 - √5) / 2) ∧
    (∀ (F : Type) [Field F] (n : ℕ) (u f u' f' v : Fin n → F), f ⬝ᵥ v = 0 → f' ⬝ᵥ v = 0 →
      ((1 + vecMulVec u f) * (1 + vecMulVec u' f')) *ᵥ v = v) ∧
    (∀ (F : Type) [Field F] (n : ℕ) (φ ψ : Module.Dual F (Fin n → F)), φ ≠ 0 → ψ ≠ 0 →
      LinearMap.ker φ ≠ LinearMap.ker ψ →
      Module.finrank F (LinearMap.ker φ ⊓ LinearMap.ker ψ : Submodule F (Fin n → F)) = n - 2) := by
  refine ⟨fun F _ => ⟨e12 F, e21 F, product_facts F⟩,
    fun F _ g h => by simpa using trace_transvection h, ?_, ?_, ?_,
    fun F _ n u f u' f' v h h' => common_fixed u f u' f' v h h',
    fun F _ n φ ψ a b c => inter_dim φ ψ a b c⟩
  · intro r
    have a : r = !![0, 1; 1, 1] := by decide
    have b : r ≠ 1 := by decide
    have c : r ^ 2 ≠ 1 := by decide
    have d : r ^ 3 = 1 := by decide
    exact ⟨a, b, c, d, orderOf_eq_prime d b⟩
  · intro g hg
    have h1 : g ≠ 1 := by
      obtain ⟨u, f, hu, hf, -, rfl⟩ := hg
      intro h
      have h' : vecMulVec u f = 0 := by simpa using h
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hf
      exact mul_ne_zero hi hj (congrFun (congrFun h' i) j)
    have h2 : g ^ 2 = 1 := by
      obtain ⟨u, f, -, -, hf, rfl⟩ := hg
      have key : ∀ u f : Fin 2 → ZMod 2, f ⬝ᵥ u = 0 → (1 + vecMulVec u f) ^ 2 = 1 := by decide
      exact key u f hf
    exact orderOf_eq_prime h2 h1
  · intro x
    have h5 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have hd : (!![2, 1; 1, 1] - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det
        = (x - (3 + √5) / 2) * (x - (3 - √5) / 2) := by
      rw [det_fin_two]
      simp
      linear_combination (1 / 4 : ℝ) * h5
    rw [hd, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end Transvections

section PSL

open Arche.Lessons.CertFour.LinIwasawa


abbrev S2 := SL(2, ZMod 2)
abbrev S3 := SL(2, ZMod 3)

/-- The elements of order dividing 3 in `SL₂(𝔽₂)`. -/
def A : Subgroup S2 where
  carrier := {s | s ^ 3 = 1}
  one_mem' := one_pow _
  mul_mem' {a b} ha hb := by
    have key : ∀ a b : S2, a ^ 3 = 1 → b ^ 3 = 1 → (a * b) ^ 3 = 1 := by decide +kernel
    exact key a b ha hb
  inv_mem' {a} ha := by
    change a⁻¹ ^ 3 = 1
    rw [inv_pow, show a ^ 3 = 1 from ha, inv_one]

instance : DecidablePred (· ∈ A) := fun s => decEq (s ^ 3) 1

/-- `±I` and the trace-zero matrices of `SL₂(𝔽₃)`. -/
def Q : Subgroup S3 where
  carrier := {s | s.1.trace = 0 ∨ s = 1 ∨ s = -1}
  one_mem' := Or.inr (Or.inl rfl)
  mul_mem' {a b} ha hb := by
    have key : ∀ a b : S3, (a.1.trace = 0 ∨ a = 1 ∨ a = -1) → (b.1.trace = 0 ∨ b = 1 ∨ b = -1) →
        ((a * b).1.trace = 0 ∨ a * b = 1 ∨ a * b = -1) := by decide +kernel
    exact key a b ha hb
  inv_mem' {a} ha := by
    have key : ∀ a : S3, (a.1.trace = 0 ∨ a = 1 ∨ a = -1) →
        (a⁻¹.1.trace = 0 ∨ a⁻¹ = 1 ∨ a⁻¹ = -1) := by decide +kernel
    exact key a ha

instance : DecidablePred (· ∈ Q) := fun s =>
  inferInstanceAs (Decidable (s.1.trace = 0 ∨ s = 1 ∨ s = -1))

lemma A_normal : A.Normal := by
  refine ⟨fun a ha g => ?_⟩
  change (g * a * g⁻¹) ^ 3 = 1
  rw [conj_pow, show a ^ 3 = 1 from ha, mul_one, mul_inv_cancel]

lemma Q_normal : Q.Normal := by
  refine ⟨fun a ha g => ?_⟩
  have key : ∀ a g : S3, (a.1.trace = 0 ∨ a = 1 ∨ a = -1) →
      ((g * a * g⁻¹).1.trace = 0 ∨ g * a * g⁻¹ = 1 ∨ g * a * g⁻¹ = -1) := by decide +kernel
  exact key a g ha

lemma card_S2 : Nat.card S2 = 6 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel
lemma card_S3 : Nat.card S3 = 24 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel
lemma card_A : Nat.card A = 3 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel
lemma card_Q : Nat.card Q = 8 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma comm_A : commutator S2 = A := by
  apply le_antisymm
  · rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    have key : ∀ a b : S2, (a * b * a⁻¹ * b⁻¹) ^ 3 = 1 := by decide +kernel
    exact key a b
  · intro x hx
    have key : ∀ x : S2, x ^ 3 = 1 → ∃ a b : S2, a * b * a⁻¹ * b⁻¹ = x := by decide +kernel
    obtain ⟨a, b, h⟩ := key x hx
    rw [← h, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

lemma comm_Q : commutator S3 = Q := by
  apply le_antisymm
  · rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    have key : ∀ a b : S3, ((a * b * a⁻¹ * b⁻¹).1.trace = 0 ∨ a * b * a⁻¹ * b⁻¹ = 1
        ∨ a * b * a⁻¹ * b⁻¹ = -1) := by decide +kernel
    exact key a b
  · intro x hx
    have key : ∀ x : S3, (x.1.trace = 0 ∨ x = 1 ∨ x = -1) →
        ∃ a b : S3, a * b * a⁻¹ * b⁻¹ = x := by decide +kernel
    obtain ⟨a, b, h⟩ := key x hx
    rw [← h, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

lemma center_le_Q : Subgroup.center S3 ≤ Q := by
  intro z hz
  have key : ∀ z : S3, (∀ g : S3, g * z = z * g) → (z.1.trace = 0 ∨ z = 1 ∨ z = -1) := by
    decide +kernel
  exact key z (Subgroup.mem_center_iff.1 hz)

lemma card_center : Nat.card (Subgroup.center S3) = 2 := by
  have h : ∀ z : S3, z ∈ Subgroup.center S3 ↔ z = 1 ∨ z = -1 := by
    intro z
    rw [Subgroup.mem_center_iff]
    have key : ∀ z : S3, (∀ g : S3, g * z = z * g) ↔ z = 1 ∨ z = -1 := by decide +kernel
    exact key z
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]
  decide +kernel

/-- grp.linear.false-psl-always-simple.witness -/
theorem psl_not_always_simple :
    (¬ ∀ (n : ℕ), 2 ≤ n → ∀ (F : Type) [Field F],
      IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin n) F)) ∧
    (Nonempty (PSL(2, ZMod 2) ≃* Equiv.Perm (Fin 3)) ∧
      (alternatingGroup (Fin 3)).Normal ∧ alternatingGroup (Fin 3) ≠ ⊥ ∧
      alternatingGroup (Fin 3) ≠ ⊤ ∧ ¬ IsSimpleGroup PSL(2, ZMod 2)) ∧
    (Nonempty (PSL(2, ZMod 3) ≃* alternatingGroup (Fin 4)) ∧ Nat.card PSL(2, ZMod 3) = 12 ∧
      (∃ N : Subgroup PSL(2, ZMod 3), N.Normal ∧ Nat.card N = 4 ∧
        ∀ x, x ∈ N ↔ x = 1 ∨ ∃ s : S3, s.1.trace = 0 ∧ QuotientGroup.mk s = x) ∧
      ¬ IsSimpleGroup PSL(2, ZMod 3)) ∧
    ((commutator S2).index = 2 ∧ (commutator S3).index = 3) := by
  have c2 : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have c3 : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  -- over 𝔽₃
  have e3 := (SmallFields.three (F := ZMod 3) c3).2.2.2
  have hc12 : Nat.card PSL(2, ZMod 3) = 12 := by
    obtain ⟨e⟩ := e3
    rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
    rfl
  let π : S3 →* PSL(2, ZMod 3) := QuotientGroup.mk' (Subgroup.center S3)
  have hN : (Q.map π).Normal := Q_normal.map π (QuotientGroup.mk'_surjective _)
  have hNc : Nat.card (Q.map π) = 4 := by
    have h := Subgroup.card_mul_index (Q.map π)
    have hi : (Q.map π).index = Q.index := by
      refine Subgroup.index_map_eq Q (QuotientGroup.mk'_surjective _) ?_
      rw [QuotientGroup.ker_mk']
      exact center_le_Q
    have hq := Subgroup.card_mul_index Q
    rw [card_Q, card_S3] at hq
    rw [hi, hc12, show Q.index = 3 by omega] at h
    omega
  have hmem : ∀ x, x ∈ Q.map π ↔ x = 1 ∨ ∃ s : S3, s.1.trace = 0 ∧ QuotientGroup.mk s = x := by
    intro x
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases hs with h | h | h
      · exact Or.inr ⟨s, h, rfl⟩
      · exact Or.inl (by rw [h, map_one])
      · refine Or.inl ((QuotientGroup.eq_one_iff s).2 ?_)
        rw [h, Subgroup.mem_center_iff]
        intro g
        rw [mul_neg, neg_mul, mul_one, one_mul]
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact one_mem _
      · exact ⟨s, Or.inl hs, rfl⟩
  have ns3 : ¬ IsSimpleGroup PSL(2, ZMod 3) := by
    intro h
    rcases hN.eq_bot_or_eq_top with h1 | h1
    · rw [h1, Subgroup.card_bot] at hNc
      omega
    · rw [h1, Subgroup.card_top, hc12] at hNc
      omega
  -- over 𝔽₂
  have t := SmallFields.two (F := ZMod 2) c2
  have e2 : Nonempty (PSL(2, ZMod 2) ≃* Equiv.Perm (Fin 3)) := by
    obtain ⟨e⟩ := t.2.1
    exact ⟨(MulEquiv.ofBijective _ t.2.2.2.2).symm.trans ((MulEquiv.ofBijective _ t.2.2.2.1).trans
      ((MulEquiv.ofBijective _ t.2.2.1).trans e))⟩
  have hA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    rfl
  have hP3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    rfl
  have nb : alternatingGroup (Fin 3) ≠ ⊥ := fun h => by
    rw [h, Subgroup.card_bot] at hA3
    omega
  have nt : alternatingGroup (Fin 3) ≠ ⊤ := fun h => by
    rw [h, Subgroup.card_top, hP3] at hA3
    omega
  have ns2 : ¬ IsSimpleGroup PSL(2, ZMod 2) := by
    intro h
    obtain ⟨e⟩ := e2
    have : IsSimpleGroup (Equiv.Perm (Fin 3)) := by
      haveI : Nontrivial (Equiv.Perm (Fin 3)) := e.symm.toEquiv.nontrivial
      exact IsSimpleGroup.isSimpleGroup_of_surjective e.toMonoidHom e.surjective
    rcases (inferInstance : (alternatingGroup (Fin 3)).Normal).eq_bot_or_eq_top with h1 | h1
    · exact nb h1
    · exact nt h1
  refine ⟨fun h => ns3 (h 2 le_rfl (ZMod 3)), ⟨e2, inferInstance, nb, nt, ns2⟩,
    ⟨e3, hc12, ⟨_, hN, hNc, hmem⟩, ns3⟩, ?_, ?_⟩
  · have := Subgroup.card_mul_index (commutator S2)
    rw [comm_A, card_A, card_S2] at this
    rw [comm_A]; omega
  · have := Subgroup.card_mul_index (commutator S3)
    rw [comm_Q, card_Q, card_S3] at this
    rw [comm_Q]; omega

end PSL

section PSLPGL

open Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1

/-- grp.linear.false-psl-equals-pgl.witness -/
theorem psl_not_pgl :
    Nat.card (Det.PSL (ZMod 3) 2) = 12 ∧ Nat.card (Det.PGL (ZMod 3) 2) = 24 ∧
    (∀ g : GL (Fin 2) (ZMod 3), g.val = !![2, 0; 0, 1] →
      g.val.det = 2 ∧ Det.piG (ZMod 3) 2 g ∉ Det.img (ZMod 3) 2) ∧
    (∀ (s : SL(2, ZMod 3)) (c : (ZMod 3)ˣ),
      (s.1 * Matrix.scalar (Fin 2) (c : ZMod 3)).det = 1) ∧
    Det.img (ZMod 3) 2 ≠ ⊤ ∧
    (∀ (F : Type) [Field F] [Finite F] (n : ℕ), 1 ≤ n →
      (Det.img F n).index = n.gcd (Nat.card F - 1) ∧
      (Det.img F n = ⊤ ↔ n.gcd (Nat.card F - 1) = 1)) := by
  have gen : ∀ (F : Type) [Field F] [Finite F] (n : ℕ), 1 ≤ n →
      (Det.img F n).index = n.gcd (Nat.card F - 1) ∧
      (Det.img F n = ⊤ ↔ n.gcd (Nat.card F - 1) = 1) := by
    intro F _ _ n hn
    have h := Det.finiteIndex F n hn
    exact ⟨h, by rw [← Subgroup.index_eq_one, h]⟩
  have hi : (Det.img (ZMod 3) 2).index = 2 := by
    rw [(gen (ZMod 3) 2 (by norm_num)).1, Nat.card_zmod]
    rfl
  have hpgl : Nat.card (Det.PGL (ZMod 3) 2) = 24 := by
    have := Arche.Lessons.CertFour.LinIwasawa.Line.card_pgl (F := ZMod 3)
    rw [Nat.card_zmod] at this
    exact this
  have nt : Det.img (ZMod 3) 2 ≠ ⊤ := fun h => by
    rw [h, Subgroup.index_top] at hi
    omega
  have hdet : ∀ (s : SL(2, ZMod 3)) (c : (ZMod 3)ˣ),
      (s.1 * Matrix.scalar (Fin 2) (c : ZMod 3)).det = 1 := by
    intro s c
    rw [det_mul, s.2, one_mul]
    have key : ∀ c : (ZMod 3)ˣ, (Matrix.scalar (Fin 2) (c : ZMod 3)).det = 1 := by decide
    exact key c
  refine ⟨?_, hpgl, ?_, hdet, nt, gen⟩
  · rw [Nat.card_congr (Det.identify (ZMod 3) 2 (by norm_num)).toEquiv]
    have := Subgroup.card_mul_index (Det.img (ZMod 3) 2)
    rw [hi, hpgl] at this
    omega
  · intro g hg
    have hd : g.val.det = 2 := by
      rw [hg, det_fin_two_of]
      simp
    refine ⟨hd, fun h => ?_⟩
    obtain ⟨s, z, hz, e⟩ := (Det.image_criterion (ZMod 3) 2 g).1 h
    have hz' : z.val.det = 1 := by
      have key : ∀ z : GL (Fin 2) (ZMod 3), (∀ h : GL (Fin 2) (ZMod 3), h * z = z * h) →
          z.val.det = 1 := by decide +kernel
      exact key z (Subgroup.mem_center_iff.1 hz)
    have := congrArg (fun x : GL (Fin 2) (ZMod 3) => x.val.det) e
    simp only [Units.val_mul, det_mul, hz', mul_one, hd] at this
    have hs : (SpecialLinearGroup.toGL s).val.det = 1 := s.2
    rw [hs] at this
    exact absurd this (by decide)

end PSLPGL

end Arche.Lessons.Sol.L4.B11
