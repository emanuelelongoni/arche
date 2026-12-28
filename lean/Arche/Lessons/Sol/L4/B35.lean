import Arche.Lessons.Astra.LinearProjectiveSpace1.Clear
import Arche.Lessons.Astra.LinearProjectiveSpace1.Space
import Arche.Lessons.Astra.LinearProjectiveSpace2.Additive
import Arche.Lessons.Astra.LinearPslSimple1.Orders

/-! Certificates for the worked solutions of exercises on projective space and on `PSL`. -/

namespace Arche.Lessons.Sol.L4.B35

open Matrix Module MulAction Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization Pointwise
open Arche.Lessons.Astra.LinearProjectiveSpace1
open Arche.Lessons.Astra.LinearPslSimple1

/-! ### Exercise 13 -/

section Thirteen
variable {F : Type*} [Field F] {n : ℕ}

/-- `I` together with the transvections with direction `x`. -/
def Q (x : ℙ F (Fin n → F)) : Set (GL (Fin n) F) :=
  {g | ∃ f : (Fin n → F) →ₗ[F] F, f x.rep = 0 ∧ ∀ v, g.val *ᵥ v = v + f v • x.rep}

lemma Q_mk (u : Fin n → F) (hu : u ≠ 0) (g : GL (Fin n) F) :
    g ∈ Q (Projectivization.mk F u hu) ↔
      ∃ f : (Fin n → F) →ₗ[F] F, f u = 0 ∧ ∀ v, g.val *ᵥ v = v + f v • u := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep F u hu
  have ha' : (a : F) • u = (Projectivization.mk F u hu).rep := ha
  constructor
  · rintro ⟨f, h0, h⟩
    refine ⟨(a : F) • f, ?_, fun v => ?_⟩
    · rw [← ha', map_smul, smul_eq_mul] at h0
      simpa using h0
    · rw [h v, ← ha', smul_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  · rintro ⟨f, h0, h⟩
    refine ⟨(a : F)⁻¹ • f, ?_, fun v => ?_⟩
    · rw [← ha']; simp [h0]
    · rw [h v, ← ha', smul_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm (a : F)⁻¹,
        inv_mul_cancel_right₀ a.ne_zero]

lemma conj_mem (g : GL (Fin n) F) (x : ℙ F (Fin n → F)) {h : GL (Fin n) F} (hh : h ∈ Q x) :
    g * h * g⁻¹ ∈ Q (g • x) := by
  obtain ⟨f, h0, hf⟩ := hh
  have ne : g.val *ᵥ x.rep ≠ 0 := by
    change g • x.rep ≠ 0
    exact (smul_ne_zero_iff_ne g).mpr x.rep_ne_zero
  have e : g • x = Projectivization.mk F (g.val *ᵥ x.rep) ne := by
    conv_lhs => rw [← x.mk_rep]
    rw [smul_mk]; rfl
  rw [e, Q_mk]
  have inv : ∀ v : Fin n → F, (g⁻¹).val *ᵥ (g.val *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have inv' : ∀ v : Fin n → F, g.val *ᵥ ((g⁻¹).val *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  refine ⟨f.comp (g⁻¹).val.mulVecLin, ?_, fun v => ?_⟩
  · simp only [LinearMap.comp_apply, mulVecLin_apply, inv, h0]
  · simp only [Units.val_mul, ← mulVec_mulVec, hf, mulVec_add, mulVec_smul, inv',
      LinearMap.comp_apply, mulVecLin_apply]

lemma conj_Q (g : GL (Fin n) F) (x : ℙ F (Fin n → F)) :
    (fun h => g * h * g⁻¹) '' Q x = Q (g • x) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨h, hh, rfl⟩
    exact conj_mem g x hh
  · intro k hk
    have := conj_mem g⁻¹ (g • x) hk
    rw [inv_smul_smul, inv_inv] at this
    exact ⟨_, this, by group⟩

/-- The elements of `SL` lying in `Q x`. -/
def QS (x : ℙ F (Fin n → F)) : Set SL(n, F) :=
  {A | Matrix.SpecialLinearGroup.toGL A ∈ Q x}

lemma conj_QS (g h : SL(n, F)) (x : ℙ F (Fin n → F)) (hh : h ∈ QS x) :
    g * h * g⁻¹ ∈ QS (g • x) := by
  change Matrix.SpecialLinearGroup.toGL (g * h * g⁻¹) ∈ Q (Matrix.SpecialLinearGroup.toGL g • x)
  rw [map_mul, map_mul, map_inv]
  exact conj_mem _ _ hh

lemma generate13 (hn : 2 ≤ n) (x : ℙ F (Fin n → F)) :
    Subgroup.closure (⋃ g : SL(n, F), (fun h => g * h * g⁻¹) '' QS x) = ⊤ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have tr := ((Clear.stabiliserRoute (F := F) hn).1).2.toIsPretransitive
  apply Shared.generate
  intro i j hij c
  let u : Fin n → F := Pi.single i 1
  have hu : u ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  obtain ⟨g, hg⟩ := exists_smul_eq SL(n, F) x (Projectivization.mk F u hu)
  have mem : Matrix.SpecialLinearGroup.transvection hij c ∈ QS (Projectivization.mk F u hu) := by
    change _ ∈ Q _
    rw [Q_mk]
    refine ⟨c • LinearMap.proj j, ?_, fun v => ?_⟩
    · simp [u, hij.symm]
    · change (1 + Matrix.single i j c) *ᵥ v = _
      rw [add_mulVec, one_mulVec, single_mulVec_eq]
      congr 1
  have back := conj_QS g⁻¹ _ _ mem
  rw [inv_inv, ← hg, inv_smul_smul] at back
  apply Subgroup.subset_closure
  refine Set.mem_iUnion.mpr ⟨g, _, back, ?_⟩
  group

lemma notNormal13 (hn : 2 ≤ n) (x : ℙ F (Fin n → F)) :
    ∃ g h : SL(n, F), h ∈ QS x ∧ g * h * g⁻¹ ∉ QS x := by
  have tr := ((Clear.stabiliserRoute (F := F) hn).1).2.toIsPretransitive
  obtain ⟨i, hi⟩ : ∃ i, x.rep i ≠ 0 := Function.ne_iff.mp x.rep_ne_zero
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := exists_ne i
  let f : (Fin n → F) →ₗ[F] F := x.rep i • LinearMap.proj j - x.rep j • LinearMap.proj i
  have f0 : f x.rep = 0 := by simp [f, mul_comm]
  let T := LinearMap.transvection f x.rep
  have det : (LinearMap.toMatrix' T).det = 1 := by
    rw [LinearMap.det_toMatrix', LinearMap.transvection.det, f0, add_zero]
  let h : SL(n, F) := ⟨LinearMap.toMatrix' T, det⟩
  have hv : ∀ v, h.val *ᵥ v = v + f v • x.rep := fun v => by
    change LinearMap.toMatrix' T *ᵥ v = _
    rw [LinearMap.toMatrix'_mulVec]; rfl
  have hmem : h ∈ QS x := ⟨f, f0, hv⟩
  obtain ⟨y, hy⟩ : ∃ y : ℙ F (Fin n → F), y ≠ x := by
    have : Nontrivial (ℙ F (Fin n → F)) := by
      refine ⟨⟨.mk F (Pi.single i 1) (Pi.single_ne_zero_iff.mpr one_ne_zero),
        .mk F (Pi.single j 1) (Pi.single_ne_zero_iff.mpr one_ne_zero), fun e => ?_⟩⟩
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F _ _ _ _).mp e
      have := congrFun ha i
      simp [hj.symm] at this
    exact exists_ne x
  obtain ⟨g, hg⟩ := exists_smul_eq SL(n, F) x y
  refine ⟨g, h, hmem, fun bad => ?_⟩
  have m := conj_QS g h x hmem
  rw [hg] at m
  obtain ⟨f1, _, h1⟩ := m
  obtain ⟨f2, _, h2⟩ := bad
  have triv : ∀ v, (Matrix.SpecialLinearGroup.toGL (g * h * g⁻¹)).val *ᵥ v = v := by
    intro v
    have z : f2 v = 0 := by
      by_contra nz
      have e := (h2 v).symm.trans (h1 v)
      have e' : f2 v • x.rep = f1 v • y.rep := add_left_cancel e
      apply hy
      rw [← y.mk_rep, ← x.mk_rep, mk_eq_mk_iff']
      refine ⟨(f1 v)⁻¹ * f2 v, ?_⟩
      have nz1 : f1 v ≠ 0 := by
        intro z1
        rw [z1, zero_smul] at e'
        exact (smul_ne_zero nz x.rep_ne_zero) e'
      rw [mul_smul, e', inv_smul_smul₀ nz1]
    rw [h2 v, z, zero_smul, add_zero]
  have one : g * h * g⁻¹ = 1 := by
    apply Subtype.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [toLin'_apply, toLin'_apply, Matrix.SpecialLinearGroup.coe_one, one_mulVec]
    exact triv v
  have h1' : h = 1 := by
    have := congrArg (fun k => g⁻¹ * k * g) one
    simpa [mul_assoc] using this
  have := hv (Pi.single j 1)
  rw [h1', Matrix.SpecialLinearGroup.coe_one, one_mulVec] at this
  have z : f (Pi.single j 1) • x.rep = 0 := left_eq_add.mp this
  have : f (Pi.single j 1) = x.rep i := by simp [f, hj.symm]
  rw [this] at z
  exact smul_ne_zero hi x.rep_ne_zero z

/-- `x.grp.linear.projective-space.13.solution`. -/
theorem stabiliserTransvections (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F]
    (x : ℙ F (Fin n → F)) :
    (∀ g : GL (Fin n) F, (fun h => g * h * g⁻¹) '' Q x = Q (g • x)) ∧
    Subgroup.closure (⋃ g : SL(n, F), (fun h => g * h * g⁻¹) '' QS x) = ⊤ ∧
    (∃ g h : SL(n, F), h ∈ QS x ∧ g * h * g⁻¹ ∉ QS x) :=
  ⟨fun g => conj_Q g x, generate13 hn x, notNormal13 hn x⟩

end Thirteen

/-! ### Exercise 16 -/

/-- `x.grp.linear.projective-space.16.solution`. -/
theorem stabiliserMaximal (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F]
    (x : ℙ F (Fin n → F)) (H : Subgroup SL(n, F)) (hH : stabilizer SL(n, F) x ≤ H) :
    H = stabilizer SL(n, F) x ∨ H = ⊤ := by
  have prim := ((Clear.stabiliserRoute (F := F) hn).1).2
  have : Nontrivial (ℙ F (Fin n → F)) := by
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    refine ⟨⟨.mk F (Pi.single i 1) (Pi.single_ne_zero_iff.mpr one_ne_zero),
      .mk F (Pi.single j 1) (Pi.single_ne_zero_iff.mpr one_ne_zero), fun e => ?_⟩⟩
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F _ _ _ _).mp e
    have := congrFun ha i
    simp [hij] at this
  have max : IsCoatom (stabilizer SL(n, F) x) := by
    have := prim
    exact IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive SL(n, F) x
  rcases hH.lt_or_eq with h | h
  · exact .inr (max.2 H h)
  · exact .inl h.symm

/-! ### Exercise 15 -/

section Fifteen
variable {F : Type*} [Field F] [Fintype F]

lemma two_zero (h4 : Fintype.card F = 4) : (2 : F) = 0 := by
  have h : ((4 : ℕ) : F) = 0 := by rw [← h4]; exact Nat.cast_card_eq_zero F
  have : (2 : F) * 2 = 0 := by rw [← h]; norm_num
  exact mul_self_eq_zero.mp this

lemma zmod_sq : ∀ a : ZMod 2, a ^ 2 = a := by decide
lemma zmod_one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
lemma zmod_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
lemma card_nonzero : Nat.card {v : Fin 3 → ZMod 2 // v ≠ 0} = 7 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- Points of `P²(F₄)`: the squaring permutation and its properties. -/
theorem squaring (F : Type) [Field F] [Fintype F] (h4 : Fintype.card F = 4) (w : F)
    (hw : w ^ 2 = w + 1) :
    ∃ φ : Equiv.Perm (ℙ F (Fin 3 → F)),
      (∀ (v : Fin 3 → F) (hv : v ≠ 0), ∃ hv' : (fun i => v i ^ 2) ≠ 0,
        φ (Projectivization.mk F v hv) = Projectivization.mk F (fun i => v i ^ 2) hv') ∧
      (∀ W : Submodule F (Fin 3 → F), finrank F W = 2 →
        ∃ W' : Submodule F (Fin 3 → F), finrank F W' = 2 ∧
          ∀ x, (φ x).submodule ≤ W' ↔ x.submodule ≤ W) ∧
      (∀ g : GL (Fin 3) F, ∃ x, g • x ≠ φ x) ∧
      (∀ g : PGL(Fin 3, F), ∃ x, g • x ≠ φ x) ∧
      Nat.card {x : ℙ F (Fin 3 → F) // φ x = x} = 7 := by
  have h2 := two_zero h4
  have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have four : ∀ a : F, (a ^ 2) ^ 2 = a := fun a => by
    rw [← pow_mul]
    have := FiniteField.pow_card a
    rwa [h4] at this
  let σ : F →+* F := frobenius F 2
  have σa : ∀ a, σ a = a ^ 2 := fun a => rfl
  have : RingHomSurjective σ := ⟨fun a => ⟨a ^ 2, four a⟩⟩
  let f : (Fin 3 → F) →ₛₗ[σ] (Fin 3 → F) :=
    { toFun := fun v i => v i ^ 2
      map_add' := fun u v => by
        funext i
        exact map_add σ (u i) (v i)
      map_smul' := fun c v => by
        funext i
        exact mul_pow c (v i) 2 }
  have fa : ∀ v, f v = fun i => v i ^ 2 := fun v => rfl
  have ff : ∀ v, f (f v) = v := fun v => funext fun i => four (v i)
  have finj : Function.Injective f := fun u v e => by rw [← ff u, ← ff v, e]
  have fne : ∀ v, v ≠ 0 → f v ≠ 0 := fun v hv e => hv (finj (e.trans (map_zero f).symm))
  let P := Projectivization.map f finj
  have Pmk : ∀ v hv, P (Projectivization.mk F v hv) = Projectivization.mk F (f v) (fne v hv) :=
    fun v hv => rfl
  have PP : ∀ x, P (P x) = x := by
    intro x
    induction x using Projectivization.ind with
    | h v hv =>
      rw [Pmk, Pmk]
      congr 1
      exact ff v
  let φ : Equiv.Perm (ℙ F (Fin 3 → F)) := ⟨P, P, PP, PP⟩
  have w0 : w ≠ 0 := by
    intro h; rw [h] at hw; simp at hw
  have w1 : w ≠ 1 := by
    intro h; rw [h] at hw
    have : (1 : F) = 0 := by
      have := congrArg (fun a => a - 1) hw
      simpa using this.symm
    exact one_ne_zero this
  have nofix : ∀ g : GL (Fin 3) F, ∃ x, g • x ≠ φ x := by
    intro g
    by_contra! all
    have key : ∀ (v : Fin 3 → F) (hv : v ≠ 0), (∀ i, v i ^ 2 = v i) →
        ∃ c : F, g.val *ᵥ v = c • v := by
      intro v hv h01
      have e := all (Projectivization.mk F v hv)
      change g • Projectivization.mk F v hv = P (Projectivization.mk F v hv) at e
      rw [Pmk, smul_mk, mk_eq_mk_iff'] at e
      obtain ⟨c, hc⟩ := e
      refine ⟨c, ?_⟩
      have : f v = v := funext h01
      rw [this] at hc
      exact hc.symm
    have basis : ∀ i : Fin 3, ∃ c : F, g.val *ᵥ Pi.single i 1 = c • Pi.single i 1 := by
      intro i
      refine key _ (Pi.single_ne_zero_iff.mpr one_ne_zero) (fun j => ?_)
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    choose a ha using basis
    obtain ⟨c, hc⟩ := key (fun _ => 1) (fun e => one_ne_zero (congrFun e 0)) (fun _ => one_pow _)
    have sum : (fun _ : Fin 3 => (1 : F)) =
        Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 := by
      funext i; fin_cases i <;> simp
    have ac : ∀ i, a i = c := by
      have e := hc
      conv_lhs at e => rw [sum, mulVec_add, mulVec_add, ha, ha, ha]
      intro i
      have := congrFun e i
      fin_cases i <;> simpa using this
    have gscal : ∀ v : Fin 3 → F, g.val *ᵥ v = c • v := by
      intro v
      have dec : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
        funext i; fin_cases i <;> simp
      conv_lhs => rw [dec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul,
        ha, ha, ha, ac, ac, ac]
      conv_rhs => rw [dec]
      simp only [smul_add, smul_comm c]
    have hv : (![1, w, 0] : Fin 3 → F) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
    have e := all (Projectivization.mk F _ hv)
    change g • Projectivization.mk F _ hv = P (Projectivization.mk F _ hv) at e
    rw [Pmk, smul_mk] at e
    have fix : Projectivization.mk F (g • ![1, w, 0]) ((smul_ne_zero_iff_ne g).mpr hv) =
        Projectivization.mk F ![1, w, 0] hv := by
      rw [mk_eq_mk_iff']
      exact ⟨c, (gscal _).symm⟩
    rw [fix, mk_eq_mk_iff'] at e
    obtain ⟨d, hd⟩ := e
    have d1 : d = 1 := by
      have := congrFun hd 0
      simpa [fa] using this
    have := congrFun hd 1
    simp [fa, d1] at this
    have : w * (w - 1) = 0 := by
      linear_combination this
    rcases mul_eq_zero.mp this with h | h
    · exact w0 h
    · exact w1 (sub_eq_zero.mp h)
  refine ⟨φ, fun v hv => ⟨fne v hv, rfl⟩, ?_, nofix, ?_, ?_⟩
  · intro W hW
    refine ⟨W.map f, ?_, fun x => ?_⟩
    · have c : Nat.card (W.map f) = Nat.card W := by
        have e : ((W.map f : Submodule F (Fin 3 → F)) : Set (Fin 3 → F)) = f '' (W : Set _) :=
          Submodule.map_coe f W
        change Nat.card ((W.map f : Submodule F (Fin 3 → F)) : Set (Fin 3 → F)) =
          Nat.card (W : Set (Fin 3 → F))
        rw [e, Nat.card_image_of_injective finj]
      rw [natCard_eq_pow_finrank (K := F), natCard_eq_pow_finrank (K := F) (V := W),
        Nat.card_eq_fintype_card, h4] at c
      exact (Nat.pow_right_injective (by norm_num) c).trans hW
    · induction x using Projectivization.ind with
      | h v hv =>
        change (P (Projectivization.mk F v hv)).submodule ≤ _ ↔ _
        rw [Pmk, submodule_mk, submodule_mk, Submodule.span_singleton_le_iff_mem,
          Submodule.span_singleton_le_iff_mem]
        constructor
        · rintro ⟨u, hu, e⟩
          rwa [finj e] at hu
        · exact fun h => ⟨v, h, rfl⟩
  · intro g
    obtain ⟨a, rfl⟩ := ProjGenLinGroup.mk_surjective g
    exact nofix a
  · let c : ZMod 2 →+* F := ZMod.castHom dvd_rfl F
    have cinj : Function.Injective c := c.injective
    have sq : ∀ a : ZMod 2, c a ^ 2 = c a := fun a => by
      rw [← map_pow, zmod_sq]
    let V2 := {v : Fin 3 → ZMod 2 // v ≠ 0}
    have nz : ∀ v : V2, (fun i => c (v.val i)) ≠ 0 := by
      intro v e
      apply v.property
      funext i
      apply cinj
      rw [Pi.zero_apply, map_zero]
      exact congrFun e i
    let m : V2 → {x : ℙ F (Fin 3 → F) // φ x = x} := fun v =>
      ⟨Projectivization.mk F _ (nz v), by
        show P (Projectivization.mk F _ (nz v)) = _
        rw [Pmk]
        congr 1
        funext i
        exact sq _⟩
    have bij : Function.Bijective m := by
      constructor
      · intro u v e
        obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F _ _ _ _).mp (congrArg Subtype.val e)
        obtain ⟨i, hi⟩ : ∃ i, v.val i ≠ 0 := Function.ne_iff.mp v.property
        have a1 : a = 1 := by
          have h := congrFun ha i
          simp only [Pi.smul_apply, smul_eq_mul, zmod_one _ hi, map_one, mul_one] at h
          rcases zmod_cases (u.val i) with z | z
          · rw [z, map_zero] at h
            rw [h, zero_smul] at ha
            exact (nz u ha.symm).elim
          · rwa [z, map_one] at h
        apply Subtype.ext
        funext j
        apply cinj
        have h := congrFun ha j
        rw [a1, one_smul] at h
        exact h.symm
      · rintro ⟨x, hx⟩
        obtain ⟨i, hi⟩ : ∃ i, x.rep i ≠ 0 := Function.ne_iff.mp x.rep_ne_zero
        let v : Fin 3 → F := (x.rep i)⁻¹ • x.rep
        have vi : v i = 1 := by simp [v, hi]
        have v0 : v ≠ 0 := fun e => by
          rw [e] at vi; exact zero_ne_one vi
        have xv : Projectivization.mk F v v0 = x := by
          conv_rhs => rw [← x.mk_rep]
          rw [mk_eq_mk_iff']
          exact ⟨_, rfl⟩
        have fix : P (Projectivization.mk F v v0) = Projectivization.mk F v v0 := by
          rw [xv]; exact hx
        rw [Pmk, mk_eq_mk_iff'] at fix
        obtain ⟨a, ha⟩ := fix
        have a1 : a = 1 := by
          have h := congrFun ha i
          simpa [fa, vi] using h
        have h01 : ∀ j, v j = 0 ∨ v j = 1 := by
          intro j
          have h := congrFun ha j
          rw [a1, one_smul] at h
          change v j = v j ^ 2 at h
          have : v j * (v j - 1) = 0 := by linear_combination -h
          exact (mul_eq_zero.mp this).imp id sub_eq_zero.mp
        classical
        let u : Fin 3 → ZMod 2 := fun j => if v j = 0 then 0 else 1
        have cu : (fun j => c (u j)) = v := by
          funext j
          rcases h01 j with h | h
          · simp [u, h]
          · simp [u, h]
        have u0 : u ≠ 0 := by
          intro e
          apply v0
          rw [← cu, e]
          funext j
          exact map_zero c
        refine ⟨⟨u, u0⟩, Subtype.ext ?_⟩
        change Projectivization.mk F (fun j => c (u j)) _ = x
        rw [← xv]
        congr 1
    rw [← Nat.card_congr (Equiv.ofBijective m bij)]
    exact card_nonzero

end Fifteen

/-! ### Exercise 14 -/

section Fourteen
variable {F : Type*} [Field F]

abbrev Ln (F : Type*) [Field F] := Space.Line 4 F

instance : MulAction (GL (Fin 4) F) (Ln F) where
  smul g l := ⟨l.val.map g.val.mulVecLin, by
    have : g.val.mulVecLin = (Duality.act g).toLinearMap := rfl
    rw [this, LinearEquiv.finrank_map_eq, l.property]⟩
  one_smul l := Subtype.ext (by
    change l.val.map (1 : Matrix (Fin 4) (Fin 4) F).mulVecLin = l.val
    rw [mulVecLin_one, Submodule.map_id])
  mul_smul g h l := Subtype.ext (by
    change l.val.map (g.val * h.val).mulVecLin = (l.val.map h.val.mulVecLin).map g.val.mulVecLin
    rw [mulVecLin_mul, Submodule.map_comp])

lemma smul_val (g : GL (Fin 4) F) (l : Ln F) : (g • l).val = l.val.map g.val.mulVecLin := rfl

lemma inf_smul (g : GL (Fin 4) F) (l m : Ln F) :
    finrank F ((g • l).val ⊓ (g • m).val : Submodule F (Fin 4 → F)) =
      finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) := by
  have h : g.val.mulVecLin = (Duality.act g).toLinearMap := rfl
  rw [smul_val, smul_val, h, ← Submodule.map_inf _ (Duality.act g).injective,
    LinearEquiv.finrank_map_eq]

abbrev e (i : Fin 4) : Fin 4 → F := Pi.single i 1

lemma pair_line {u v : Fin 4 → F} (h : LinearIndependent F ![u, v]) :
    finrank F (Submodule.span F {u, v}) = 2 := by
  have := finrank_span_eq_card h
  rw [show Set.range ![u, v] = {u, v} by simp [Matrix.range_cons, Set.pair_comm]] at this
  simpa using this

lemma li_pair {u v : Fin 4 → F} (hu : u ≠ 0) (hv : v ∉ Submodule.span F {u}) :
    LinearIndependent F ![u, v] := by
  rw [LinearIndependent.pair_iff' hu]
  intro a ha
  exact hv (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)

lemma std_li (i j : Fin 4) (h : i ≠ j) : LinearIndependent F ![(e i : Fin 4 → F), e j] := by
  apply li_pair (Pi.single_ne_zero_iff.mpr one_ne_zero)
  intro hm
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  have := congrFun ha j
  simp [h.symm] at this

def stdLine (F : Type*) [Field F] (i j : Fin 4) (h : i ≠ j) : Ln F :=
  ⟨Submodule.span F {e i, e j}, pair_line (std_li i j h)⟩

abbrev l0 (F : Type*) [Field F] : Ln F := stdLine F 0 1 (by decide)
abbrev m0 (F : Type*) [Field F] : Ln F := stdLine F 0 2 (by decide)
abbrev k0 (F : Type*) [Field F] : Ln F := stdLine F 2 3 (by decide)

/-- The invertible matrix with four given independent columns. -/
lemma columns (v : Fin 4 → Fin 4 → F) (h : LinearIndependent F v) :
    ∃ g : GL (Fin 4) F, ∀ i, g.val *ᵥ e i = v i := by
  let M : Matrix (Fin 4) (Fin 4) F := (Matrix.of v)ᵀ
  have u : IsUnit M := linearIndependent_cols_iff_isUnit.mp (by
    change LinearIndependent F v
    exact h)
  refine ⟨u.unit, fun i => ?_⟩
  rw [IsUnit.unit_spec, mulVec_single_one]
  rfl

lemma image_line (g : GL (Fin 4) F) (v : Fin 4 → Fin 4 → F) (hg : ∀ i, g.val *ᵥ e i = v i)
    (i j : Fin 4) (h : i ≠ j) (l : Ln F) (hi : v i ∈ l.val) (hj : v j ∈ l.val) :
    g • stdLine F i j h = l := by
  apply Subtype.ext
  apply Submodule.eq_of_le_of_finrank_eq
  · change Submodule.map g.val.mulVecLin (Submodule.span F {e i, e j}) ≤ _
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl
    · rw [mulVecLin_apply, hg]; exact hi
    · rw [mulVecLin_apply, hg]; exact hj
  · rw [(g • stdLine F i j h).property, l.property]

lemma meeting (l m : Ln F)
    (h : finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = 1) :
    ∃ g : GL (Fin 4) F, g • l0 F = l ∧ g • m0 F = m := by
  obtain ⟨v1, hv1, span1⟩ := finrank_eq_one_iff'.mp h
  have v10 : (v1 : Fin 4 → F) ≠ 0 := fun z => hv1 (Subtype.ext z)
  have mem1 := v1.property
  have pick : ∀ k : Ln F, ∃ u ∈ k.val, u ∉ Submodule.span F {(v1 : Fin 4 → F)} := by
    intro k
    by_contra! all
    have := Submodule.finrank_mono (show k.val ≤ Submodule.span F {(v1 : Fin 4 → F)} from all)
    rw [k.property, finrank_span_singleton v10] at this
    omega
  obtain ⟨v2, h2, n2⟩ := pick l
  obtain ⟨v3, h3, n3⟩ := pick m
  have li2 := li_pair v10 n2
  have el : Submodule.span F {(v1 : Fin 4 → F), v2} = l.val :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (by rintro x (rfl | rfl); exacts [mem1.1, h2]))
      (by rw [pair_line li2, l.property])
  have v3l : v3 ∉ l.val := by
    intro hl
    obtain ⟨c, hc⟩ := span1 ⟨v3, hl, h3⟩
    exact n3 (Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩)
  have rng : Set.range ![(v1 : Fin 4 → F), v2] = {(v1 : Fin 4 → F), v2} := by
    simp [Matrix.range_cons, Set.pair_comm]
  have li3 : LinearIndependent F (Fin.snoc ![(v1 : Fin 4 → F), v2] v3 : Fin 3 → Fin 4 → F) := by
    rw [linearIndependent_finSnoc]
    exact ⟨li2, by rw [rng, el]; exact v3l⟩
  obtain ⟨v4, n4⟩ : ∃ v4 : Fin 4 → F,
      v4 ∉ Submodule.span F (Set.range (Fin.snoc ![(v1 : Fin 4 → F), v2] v3 : Fin 3 → _)) := by
    by_contra! all
    have top : Submodule.span F (Set.range (Fin.snoc ![(v1 : Fin 4 → F), v2] v3 : Fin 3 → _))
        = ⊤ := top_unique fun x _ => all x
    have := finrank_span_eq_card li3
    rw [top, finrank_top] at this
    simp at this
  have li4 := linearIndependent_finSnoc.mpr ⟨li3, n4⟩
  obtain ⟨g, hg⟩ := columns _ li4
  refine ⟨g, image_line g _ hg 0 1 (by decide) l mem1.1 h2,
    image_line g _ hg 0 2 (by decide) m mem1.2 h3⟩

lemma skew (l m : Ln F)
    (h : finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = 0) :
    ∃ g : GL (Fin 4) F, g • l0 F = l ∧ g • k0 F = m := by
  have dis : Disjoint l.val m.val := disjoint_iff.mpr (Submodule.finrank_eq_zero.mp h)
  let a := finBasisOfFinrankEq F l.val l.property
  let b := finBasisOfFinrankEq F m.val m.property
  have la : LinearIndependent F (l.val.subtype ∘ a) :=
    a.linearIndependent.map' _ (Submodule.ker_subtype _)
  have lb : LinearIndependent F (m.val.subtype ∘ b) :=
    b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have sum : LinearIndependent F (Sum.elim (l.val.subtype ∘ a) (m.val.subtype ∘ b)) := by
    apply la.sum_type lb
    refine dis.mono (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩; exact (a i).property
    · rintro _ ⟨i, rfl⟩; exact (b i).property
  have li := sum.comp _ (finSumFinEquiv (m := 2) (n := 2)).symm.injective
  obtain ⟨g, hg⟩ := columns _ li
  refine ⟨g, image_line g _ hg 0 1 (by decide) l ?_ ?_,
    image_line g _ hg 2 3 (by decide) m ?_ ?_⟩
  · exact (a 0).property
  · exact (a 1).property
  · exact (b 0).property
  · exact (b 1).property

lemma dichotomy (l m : Ln F) (h : l ≠ m) :
    finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = 1 ∨
    finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = 0 := by
  have le : finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) ≤ 2 :=
    (Submodule.finrank_mono inf_le_left).trans_eq l.property
  have : finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) ≠ 2 := by
    intro two
    have a : l.val ⊓ m.val = l.val :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (two.trans l.property.symm)
    have b : l.val ⊓ m.val = m.val :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (two.trans m.property.symm)
    exact h (Subtype.ext (a.symm.trans b))
  generalize finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = d at le this ⊢
  omega

lemma ne_of_inf {l m : Ln F} {t : ℕ}
    (h : finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = t) (ht : t ≠ 2) : l ≠ m := by
  rintro rfl
  rw [inf_idem, l.property] at h
  exact ht h.symm

lemma same_type {t : ℕ} (ht : t ≠ 2) (l m m' : Ln F) (hm : m ≠ l)
    (h : finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = t)
    (h' : finrank F (l.val ⊓ m'.val : Submodule F (Fin 4 → F)) = t) :
    ∃ g : GL (Fin 4) F, g • l = l ∧ g • m = m' := by
  rcases dichotomy l m hm.symm with d | d <;> rw [h] at d <;> subst d
  · obtain ⟨a, al, am⟩ := meeting l m h
    obtain ⟨b, bl, bm⟩ := meeting l m' h'
    refine ⟨b * a⁻¹, ?_, ?_⟩
    · rw [mul_smul, ← al, inv_smul_smul, bl, al]
    · rw [mul_smul, ← am, inv_smul_smul, bm]
  · obtain ⟨a, al, am⟩ := skew l m h
    obtain ⟨b, bl, bm⟩ := skew l m' h'
    refine ⟨b * a⁻¹, ?_, ?_⟩
    · rw [mul_smul, ← al, inv_smul_smul, bl, al]
    · rw [mul_smul, ← am, inv_smul_smul, bm]

lemma transitive (l m : Ln F) : ∃ g : GL (Fin 4) F, g • l = m := by
  have std : ∀ x : Ln F, ∃ g : GL (Fin 4) F, g • l0 F = x := by
    intro x
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl x.val
    have r := Submodule.finrank_add_eq_of_isCompl hW
    rw [x.property, finrank_fin_fun] at r
    have z : finrank F (x.val ⊓ W : Submodule F (Fin 4 → F)) = 0 := by
      rw [hW.inf_eq_bot, finrank_bot]
    obtain ⟨g, hg, _⟩ := skew x ⟨W, by omega⟩ z
    exact ⟨g, hg⟩
  obtain ⟨a, ha⟩ := std l
  obtain ⟨b, hb⟩ := std m
  exact ⟨b * a⁻¹, by rw [mul_smul, ← ha, inv_smul_smul, hb]⟩

lemma std_inf (t : ℕ) (a b : Ln F)
    (h : ∀ x, x ∈ a.val → x ∈ b.val → x = 0) (ht : t = 0) :
    finrank F (a.val ⊓ b.val : Submodule F (Fin 4 → F)) = t := by
  subst ht
  rw [Submodule.finrank_eq_zero, eq_bot_iff]
  intro x hx
  exact h x hx.1 hx.2

lemma mem_std (i j : Fin 4) (h : i ≠ j) (x : Fin 4 → F) (hx : x ∈ (stdLine F i j h).val)
    (k : Fin 4) (hi : k ≠ i) (hj : k ≠ j) : x k = 0 := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
  simp [hi, hj]

lemma l0_m0 : finrank F ((l0 F).val ⊓ (m0 F).val : Submodule F (Fin 4 → F)) = 1 := by
  have ne : l0 F ≠ m0 F := by
    intro h
    have : (e 1 : Fin 4 → F) ∈ (m0 F).val := by
      rw [← h]; exact Submodule.subset_span (by simp)
    have := mem_std 0 2 (by decide) _ this 1 (by decide) (by decide)
    simp at this
  rcases dichotomy _ _ ne with d | d
  · exact d
  · rw [Submodule.finrank_eq_zero] at d
    have mem : (e 0 : Fin 4 → F) ∈ (l0 F).val ⊓ (m0 F).val :=
      ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
    rw [d, Submodule.mem_bot] at mem
    exact absurd mem (Pi.single_ne_zero_iff.mpr one_ne_zero)

lemma l0_k0 : finrank F ((l0 F).val ⊓ (k0 F).val : Submodule F (Fin 4 → F)) = 0 := by
  apply std_inf 0 _ _ _ rfl
  intro x hl hk
  funext i
  fin_cases i
  · exact mem_std 2 3 (by decide) x hk 0 (by decide) (by decide)
  · exact mem_std 2 3 (by decide) x hk 1 (by decide) (by decide)
  · exact mem_std 0 1 (by decide) x hl 2 (by decide) (by decide)
  · exact mem_std 0 1 (by decide) x hl 3 (by decide) (by decide)

/-- A line skew to both `l0` and `m0`. -/
lemma common_skew : ∃ n : Ln F,
    finrank F ((l0 F).val ⊓ n.val : Submodule F (Fin 4 → F)) = 0 ∧
    finrank F ((m0 F).val ⊓ n.val : Submodule F (Fin 4 → F)) = 0 := by
  have li : LinearIndependent F ![(e 1 + e 2 : Fin 4 → F), e 3] := by
    apply li_pair
    · intro h
      have := congrFun h 1
      simp at this
    · intro h
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
      have h3 := congrFun ha 3
      simp at h3
  let n : Ln F := ⟨_, pair_line li⟩
  have coords : ∀ x ∈ n.val, x 0 = 0 ∧ x 1 = x 2 ∧ (x 1 = 0 → x 3 = 0 → x = 0) := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    refine ⟨by simp, by simp, fun h1 h3 => ?_⟩
    have ha : a = 0 := by simpa using h1
    have hb : b = 0 := by simpa using h3
    simp [ha, hb]
  refine ⟨n, std_inf 0 _ _ (fun x hl hn => ?_) rfl, std_inf 0 _ _ (fun x hm hn => ?_) rfl⟩
  · obtain ⟨_, h12, z⟩ := coords x hn
    have h2 := mem_std 0 1 (by decide) x hl 2 (by decide) (by decide)
    have h3 := mem_std 0 1 (by decide) x hl 3 (by decide) (by decide)
    exact z (h12.trans h2) h3
  · obtain ⟨_, _, z⟩ := coords x hn
    have h1 := mem_std 0 2 (by decide) x hm 1 (by decide) (by decide)
    have h3 := mem_std 0 2 (by decide) x hm 3 (by decide) (by decide)
    exact z h1 h3

lemma common_meet : ∃ n : Ln F,
    finrank F ((l0 F).val ⊓ n.val : Submodule F (Fin 4 → F)) = 1 ∧
    finrank F ((k0 F).val ⊓ n.val : Submodule F (Fin 4 → F)) = 1 := by
  refine ⟨m0 F, l0_m0, ?_⟩
  have ne : k0 F ≠ m0 F := by
    intro h
    have : (e 0 : Fin 4 → F) ∈ (k0 F).val := by
      rw [h]; exact Submodule.subset_span (by simp)
    have := mem_std 2 3 (by decide) _ this 0 (by decide) (by decide)
    simp at this
  rcases dichotomy _ _ ne with d | d
  · exact d
  · rw [Submodule.finrank_eq_zero] at d
    have mem : (e 2 : Fin 4 → F) ∈ (k0 F).val ⊓ (m0 F).val :=
      ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
    rw [d, Submodule.mem_bot] at mem
    exact absurd mem (Pi.single_ne_zero_iff.mpr one_ne_zero)

lemma primitive14 : IsPreprimitive (GL (Fin 4) F) (Ln F) := by
  have : IsPretransitive (GL (Fin 4) F) (Ln F) := ⟨transitive⟩
  refine { isTrivialBlock_of_isBlock := fun {B} hB => ?_ }
  rcases B.subsingleton_or_nontrivial with s | ⟨l, hl, m, hm, ne⟩
  · exact .inl s
  right
  obtain ⟨t, ht⟩ : ∃ t, finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = t := ⟨_, rfl⟩
  have t01 : t = 1 ∨ t = 0 := by rw [← ht]; exact dichotomy l m ne
  have t2 : t ≠ 2 := by omega
  -- the block is closed under the relation "meets in dimension t"
  have closed : ∀ a ∈ B, ∀ x : Ln F,
      finrank F (a.val ⊓ x.val : Submodule F (Fin 4 → F)) = t → x ∈ B := by
    intro a ha x hx
    obtain ⟨g, hg⟩ := transitive l a
    have gB : g • B = B := hB.smul_eq_of_mem hl (hg.symm ▸ ha)
    have hy : finrank F (l.val ⊓ (g⁻¹ • x).val : Submodule F (Fin 4 → F)) = t := by
      have := inf_smul g⁻¹ a x
      rw [← hg, inv_smul_smul] at this
      rw [this, hg]; exact hx
    obtain ⟨h, hl', hm'⟩ := same_type t2 l m (g⁻¹ • x) ne.symm ht hy
    have hBh : h • B = B := hB.smul_eq_of_mem hl (hl'.symm ▸ hl)
    have mem : g⁻¹ • x ∈ B := by
      rw [← hBh, ← hm']
      exact Set.smul_mem_smul_set hm
    rw [← gB]
    have := Set.smul_mem_smul_set (a := g) mem
    rwa [smul_inv_smul] at this
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x = l
  · exact hx ▸ hl
  have types := dichotomy l x (Ne.symm hx)
  by_cases same : finrank F (l.val ⊓ x.val : Submodule F (Fin 4 → F)) = t
  · exact closed l hl x same
  obtain ⟨y, hy, hz⟩ : ∃ y : Ln F,
      finrank F (l.val ⊓ y.val : Submodule F (Fin 4 → F)) = t ∧
      finrank F (y.val ⊓ x.val : Submodule F (Fin 4 → F)) = t := by
    rcases t01 with t1 | t0
    · have x0 : finrank F (l.val ⊓ x.val : Submodule F (Fin 4 → F)) = 0 := by omega
      obtain ⟨g, gl, gx⟩ := skew l x x0
      obtain ⟨n, n1, n2⟩ := common_meet (F := F)
      refine ⟨g • n, ?_, ?_⟩
      · rw [← gl, inf_smul, t1]; exact n1
      · rw [← gx, inf_smul, t1, inf_comm]; exact n2
    · have x1 : finrank F (l.val ⊓ x.val : Submodule F (Fin 4 → F)) = 1 := by omega
      obtain ⟨g, gl, gx⟩ := meeting l x x1
      obtain ⟨n, n1, n2⟩ := common_skew (F := F)
      refine ⟨g • n, ?_, ?_⟩
      · rw [← gl, inf_smul, t0]; exact n1
      · rw [← gx, inf_smul, t0, inf_comm]; exact n2
  exact closed y (closed l hl y hy) x hz

lemma skew_count (F : Type*) [Field F] [Finite F] (l : Ln F) :
    Nat.card {m : Ln F // finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = 0}
      = Nat.card F ^ 4 := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl l.val
  have dimc : ∀ U : Submodule F (Fin 4 → F), IsCompl l.val U → finrank F U = 2 := by
    intro U hU
    have r : finrank F l.val + finrank F U = 4 :=
      (Submodule.finrank_add_eq_of_isCompl hU).trans (finrank_fin_fun F)
    exact Nat.add_left_cancel (show finrank F l.val + finrank F U = finrank F l.val + 2 by
      rw [r, l.property])
  let a : {m : Ln F // finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = 0} ≃
      {U : Submodule F (Fin 4 → F) // IsCompl l.val U} :=
    { toFun := fun m => ⟨m.val.val, by
        have dis : Disjoint l.val m.val.val :=
          disjoint_iff.mpr (Submodule.finrank_eq_zero.mp m.property)
        refine ⟨dis, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
        have r := Submodule.finrank_sup_add_finrank_inf_eq l.val m.val.val
        rw [m.property, l.property, m.val.property] at r
        rw [finrank_fin_fun]; omega⟩
      invFun := fun U => ⟨⟨U.val, dimc _ U.property⟩, by
        change finrank F (l.val ⊓ U.val : Submodule F (Fin 4 → F)) = 0
        rw [U.property.inf_eq_bot, finrank_bot]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let b : {f : (Fin 4 → F) →ₗ[F] l.val // ∀ x : l.val, f x = x} ≃ (W →ₗ[F] l.val) :=
    { toFun := fun f => f.val.comp W.subtype
      invFun := fun g => ⟨LinearMap.ofIsCompl hW LinearMap.id g, fun x => by
        rw [LinearMap.ofIsCompl_apply_left]; rfl⟩
      left_inv := fun f => by
        apply Subtype.ext
        change LinearMap.ofIsCompl hW LinearMap.id (f.val.comp W.subtype) = f.val
        apply LinearMap.ofIsCompl_eq
        · exact fun x => (f.property x).symm
        · exact fun _ => rfl
      right_inv := fun g => by
        apply LinearMap.ext
        intro x
        change LinearMap.ofIsCompl hW LinearMap.id g x = g x
        rw [LinearMap.ofIsCompl_apply_right] }
  rw [Nat.card_congr (a.trans ((Submodule.isComplEquivProj l.val).trans b)),
    natCard_eq_pow_finrank (K := F), finrank_linearMap, dimc W hW, l.property]

lemma line_count (F : Type*) [Field F] [Finite F] :
    Nat.card (Ln F) = (Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 + Nat.card F + 1) := by
  have h := Space.lines (F := F) (n := 4) (by norm_num)
  have q1 : (1 : ℚ) < (Nat.card F : ℚ) := by
    exact_mod_cast Finite.one_lt_card (α := F)
  have a : (Nat.card F : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr q1.ne'
  have b : (Nat.card F : ℚ) ^ 2 - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ q1 two_ne_zero).ne'
  have : (Nat.card (Ln F) : ℚ) =
      (((Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 + Nat.card F + 1) : ℕ) : ℚ) := by
    rw [h]
    push_cast
    rw [div_eq_iff (mul_ne_zero b a)]
    ring
  exact_mod_cast this

lemma meet_count (F : Type*) [Field F] [Finite F] (l : Ln F) :
    Nat.card {m : Ln F // finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = 1}
      = Nat.card F * (Nat.card F + 1) ^ 2 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Fintype (Ln F) := Fintype.ofFinite _
  have total := line_count F
  have sk := skew_count F l
  rw [Nat.card_eq_fintype_card] at total
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at sk ⊢
  have split : (Finset.univ : Finset (Ln F)) =
      insert l (Finset.univ.filter (fun m : Ln F =>
          finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = 1) ∪
        Finset.univ.filter (fun m : Ln F =>
          finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = 0)) := by
    symm
    apply Finset.eq_univ_of_forall
    intro m
    by_cases h : m = l
    · simp [h]
    · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact .inr (dichotomy l m (Ne.symm h))
  have c := congrArg Finset.card split
  rw [Finset.card_univ, total, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint,
    sk] at c
  · apply Nat.add_right_cancel (m := Nat.card F ^ 4 + 1)
    have : (Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 + Nat.card F + 1) =
        Nat.card F * (Nat.card F + 1) ^ 2 + (Nat.card F ^ 4 + 1) := by ring
    omega
  · rw [Finset.disjoint_filter]
    intro m _ h h'
    omega
  · have h2 : finrank F (l.val ⊓ l.val : Submodule F (Fin 4 → F)) = 2 := by
      rw [inf_idem]; exact l.property
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h2]
    omega

lemma orbit_eq (l m : Ln F) (t : ℕ) (ht : t ≠ 2)
    (h : finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = t) :
    orbit (stabilizer (GL (Fin 4) F) l) m =
      {x | finrank F (l.val ⊓ x.val : Submodule F (Fin 4 → F)) = t} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨g, hg⟩, rfl⟩
    change finrank F (l.val ⊓ (g • m).val : Submodule F (Fin 4 → F)) = t
    have := inf_smul g l m
    rw [mem_stabilizer_iff.mp hg] at this
    rw [this, h]
  · intro x hx
    obtain ⟨g, gl, gm⟩ := same_type ht l m x (ne_of_inf h ht).symm h hx
    exact ⟨⟨g, gl⟩, gm⟩

/-- `x.grp.linear.projective-space.14.solution`. -/
theorem linesOfThreeSpace (F : Type*) [Field F] [Finite F] (l : Ln F) :
    let G := GL (Fin 4) F
    let q := Nat.card F
    let M := {m : Ln F | finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = 1}
    let S := {m : Ln F | finrank F (l.val ⊓ m.val : Submodule F (Fin 4 → F)) = 0}
    (orbit (stabilizer G l) l = {l} ∧ (∀ m ∈ M, orbit (stabilizer G l) m = M) ∧
      (∀ m ∈ S, orbit (stabilizer G l) m = S) ∧ (∀ m, m ≠ l → m ∈ M ∨ m ∈ S)) ∧
    (M.ncard = q * (q + 1) ^ 2 ∧ S.ncard = q ^ 4 ∧
      Nat.card (Ln F) = 1 + q * (q + 1) ^ 2 + q ^ 4 ∧
      Nat.card (Ln F) = (q ^ 2 + 1) * (q ^ 2 + q + 1)) ∧
    (q = 2 → M.ncard = 18 ∧ S.ncard = 16 ∧ Nat.card (Ln F) = 35) ∧
    ((∃ a b c d : Ln F, a ≠ b ∧ c ≠ d ∧ (∀ g : G, ¬ (g • a = c ∧ g • b = d)) ∧
        ∀ x y : Ln F, x ≠ y →
          (∃ g : G, g • a = x ∧ g • b = y) ∨ (∃ g : G, g • c = x ∧ g • d = y)) ∧
      ¬ IsMultiplyPretransitive G (Ln F) 2) ∧
    IsPreprimitive G (Ln F) := by
  intro G q M S
  have mc : M.ncard = q * (q + 1) ^ 2 := by
    rw [← Nat.card_coe_set_eq]; exact meet_count F l
  have sc : S.ncard = q ^ 4 := by
    rw [← Nat.card_coe_set_eq]; exact skew_count F l
  have tot := line_count F
  have tot' : Nat.card (Ln F) = 1 + q * (q + 1) ^ 2 + q ^ 4 := by
    rw [tot]; simp only [q]; ring
  have apart : ∀ g : G, ¬ (g • l0 F = l0 F ∧ g • m0 F = k0 F) := by
    rintro g ⟨a, b⟩
    have h := inf_smul g (l0 F) (m0 F)
    rw [a, b, l0_k0, l0_m0] at h
    exact zero_ne_one h
  have nl : l0 F ≠ m0 F := ne_of_inf l0_m0 (by decide)
  have nk : l0 F ≠ k0 F := ne_of_inf l0_k0 (by decide)
  refine ⟨⟨?_, fun m hm => orbit_eq l m 1 (by decide) hm,
    fun m hm => orbit_eq l m 0 (by decide) hm,
    fun m hm => dichotomy l m hm.symm⟩, ⟨mc, sc, tot', tot⟩, ?_, ⟨?_, ?_⟩, primitive14⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨⟨g, hg⟩, rfl⟩
      exact mem_stabilizer_iff.mp hg
    · rintro _ rfl
      exact mem_orbit_self _
  · intro h
    rw [mc, sc, tot', h]
    decide
  · refine ⟨l0 F, m0 F, l0 F, k0 F, nl, nk, apart, fun x y h => ?_⟩
    rcases dichotomy x y h with d | d
    · exact .inl (meeting x y d)
    · exact .inr (skew x y d)
  · intro two
    obtain ⟨g, hg⟩ := is_two_pretransitive_iff.mp two nl nk
    exact apart g hg

end Fourteen

/-! ### Exercise 17 -/

section Seventeen
variable {F : Type*} [Field F] {n : ℕ}
open Duality Hyperplanes

instance : MulAction (GL (Fin n) F) (Hyper n F) where
  smul := move
  one_smul H := Subtype.ext (by
    change H.val.map (act 1).toLinearMap = H.val
    have : (act (1 : GL (Fin n) F)).toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro v
      change (1 : Matrix (Fin n) (Fin n) F) *ᵥ v = v
      rw [one_mulVec]
    rw [this, Submodule.map_id])
  mul_smul g h H := Subtype.ext (by
    change H.val.map (act (g * h)).toLinearMap =
      (H.val.map (act h).toLinearMap).map (act g).toLinearMap
    have : (act (g * h)).toLinearMap = (act g).toLinearMap.comp (act h).toLinearMap := by
      apply LinearMap.ext; intro v
      change (g.val * h.val) *ᵥ v = g.val *ᵥ (h.val *ᵥ v)
      rw [mulVec_mulVec]
    rw [this, Submodule.map_comp])

lemma hyper_val (g : GL (Fin n) F) (H : Hyper n F) : (g • H).val = H.val.map g.val.mulVecLin := rfl

lemma orbit_numbers (F : Type*) [Field F] [Finite F] (n : ℕ) (H : Subgroup (GL (Fin n) F)) :
    Nat.card (orbitRel.Quotient H (Hyper n F)) =
      Nat.card (orbitRel.Quotient H (Point n F)) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Finite (Point n F) := Hyperplanes.finite_point
  have : Finite (Hyper n F) := Finite.of_equiv _ (delta (n := n) (F := F)).symm
  have : Fintype H := Fintype.ofFinite _
  have burn : ∀ (X : Type _) [MulAction H X] [Finite X],
      ∑ h : H, Nat.card (fixedBy X h) = Nat.card (orbitRel.Quotient H X) * Nat.card H := by
    intro X _ _
    have : Fintype X := Fintype.ofFinite X
    have : Fintype (orbitRel.Quotient H X) := Fintype.ofFinite _
    have : ∀ h : H, Fintype (fixedBy X h) := fun h => Fintype.ofFinite _
    have := sum_card_fixedBy_eq_card_orbits_mul_card_group H X
    simpa only [Nat.card_eq_fintype_card] using this
  have eq : ∀ h : H, Nat.card (fixedBy (Hyper n F) h) = Nat.card (fixedBy (Point n F) h) := by
    intro h
    exact (Nat.card_congr (Hyperplanes.fixed (h : GL (Fin n) F))).symm
  have a := burn (Hyper n F)
  have b := burn (Point n F)
  rw [Finset.sum_congr rfl (fun h _ => eq h), b] at a
  exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos a).symm

/-- Two independent families of the same length are carried to each other. -/
lemma carry {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ}
    (a b : Fin k → V) (ha : LinearIndependent F a) (hb : LinearIndependent F b) :
    ∃ f : V ≃ₗ[F] V, ∀ i, f (a i) = b i := by
  let A := Submodule.span F (Set.range a)
  let B := Submodule.span F (Set.range b)
  let eAB : A ≃ₗ[F] B := (Basis.span ha).equiv (Basis.span hb) (Equiv.refl _)
  obtain ⟨Ac, hA⟩ := Submodule.exists_isCompl A
  obtain ⟨Bc, hB⟩ := Submodule.exists_isCompl B
  have dA := Submodule.finrank_add_eq_of_isCompl hA
  have dB := Submodule.finrank_add_eq_of_isCompl hB
  have dAB := eAB.finrank_eq
  let ec : Ac ≃ₗ[F] Bc := LinearEquiv.ofFinrankEq _ _ (by omega)
  refine ⟨(Submodule.prodEquivOfIsCompl A Ac hA).symm ≪≫ₗ (eAB.prodCongr ec) ≪≫ₗ
    Submodule.prodEquivOfIsCompl B Bc hB, fun i => ?_⟩
  have mem : a i ∈ Submodule.span F (Set.range a) := Submodule.subset_span ⟨i, rfl⟩
  let y : A := ⟨a i, mem⟩
  have s : (Submodule.prodEquivOfIsCompl A Ac hA).symm (a i) = (y, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hA y
  have t : eAB y = ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩ := by
    have h1 : y = Basis.span ha i := (Basis.span_apply ha i).symm
    rw [h1]
    change (Basis.span ha).equiv (Basis.span hb) (Equiv.refl _) (Basis.span ha i) = _
    rw [Basis.equiv_apply]
    exact Basis.span_apply hb i
  simp [LinearEquiv.trans_apply, s, t]

lemma carryGL {k : ℕ} (a b : Fin k → Fin n → F) (ha : LinearIndependent F a)
    (hb : LinearIndependent F b) : ∃ g : GL (Fin n) F, ∀ i, g.val *ᵥ a i = b i := by
  obtain ⟨f, hf⟩ := carry a b ha hb
  let g : GL (Fin n) F := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv f)
  refine ⟨g, fun i => ?_⟩
  have : act g = f := by
    apply LinearEquiv.ext
    intro v
    change (GeneralLinearGroup.toLin g).val v = f v
    simp [g]
  have h : g.val *ᵥ a i = act g (a i) := rfl
  rw [h, this, hf]

lemma stabiliser_moves (hn : 3 ≤ n) (x : Point n F) (W : Hyper n F) :
    ∃ g ∈ stabilizer (GL (Fin n) F) x, g • W ≠ W := by
  have dimW : 2 ≤ finrank F W.val := by have := W.property; omega
  have v0 := x.rep_ne_zero
  obtain ⟨w, hw, nw⟩ : ∃ w ∈ W.val, w ∉ Submodule.span F {x.rep} := by
    by_contra! all
    have := Submodule.finrank_mono (show W.val ≤ Submodule.span F {x.rep} from all)
    rw [finrank_span_singleton v0] at this
    omega
  have li : ∀ y : Fin n → F, y ∉ Submodule.span F {x.rep} →
      LinearIndependent F ![x.rep, y] := by
    intro y hy
    rw [LinearIndependent.pair_iff' v0]
    intro a ha
    exact hy (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)
  have ltop : W.val ≠ ⊤ := by
    intro h
    have := W.property
    rw [h, finrank_top, finrank_fin_fun] at this
    omega
  obtain ⟨u, nu, nuv⟩ : ∃ u, u ∉ W.val ∧ u ∉ Submodule.span F {x.rep} := by
    by_cases h : x.rep ∈ W.val
    · obtain ⟨u, _, hu⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr ltop)
      exact ⟨u, hu, fun m => hu ((Submodule.span_singleton_le_iff_mem _ _).mpr h m)⟩
    · refine ⟨w + x.rep, fun m => h ?_, fun m => nw ?_⟩
      · have := W.val.sub_mem m hw
        rwa [add_sub_cancel_left] at this
      · have := (Submodule.span F {x.rep}).sub_mem m (Submodule.mem_span_singleton_self x.rep)
        rwa [add_sub_cancel_right] at this
  obtain ⟨g, hg⟩ := carryGL _ _ (li w nw) (li u nuv)
  have g0 : g.val *ᵥ x.rep = x.rep := hg 0
  have g1 : g.val *ᵥ w = u := hg 1
  refine ⟨g, ?_, fun h => nu ?_⟩
  · rw [mem_stabilizer_iff]
    conv_lhs => rw [← x.mk_rep]
    conv_rhs => rw [← x.mk_rep]
    rw [smul_mk, mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul]; exact g0.symm⟩
  · have m : u ∈ (g • W).val := ⟨w, hw, g1⟩
    rwa [h] at m

/-! The witness in the Fano plane. -/

abbrev K2 := ZMod 2
abbrev v100 : Fin 3 → K2 := ![1, 0, 0]
lemma v100_ne : v100 ≠ 0 := by decide
noncomputable abbrev x0 : Point 3 K2 := Projectivization.mk K2 v100 v100_ne
noncomputable abbrev H0 : Subgroup (GL (Fin 3) K2) := stabilizer _ x0

lemma mem_H0 (g : GL (Fin 3) K2) : g ∈ H0 ↔ g.val *ᵥ v100 = v100 := by
  rw [mem_stabilizer_iff, smul_mk, mk_eq_mk_iff]
  have one : ∀ a : K2ˣ, a = 1 := by decide
  constructor
  · rintro ⟨a, ha⟩
    rw [one a, one_smul] at ha
    exact ha.symm
  · intro h
    exact ⟨1, by rw [one_smul]; exact h.symm⟩

lemma triple {y z : Fin 3 → K2} (hy : y ≠ 0) (hy' : y ≠ v100)
    (hz : z ∉ Submodule.span K2 {v100, y}) : LinearIndependent K2 ![v100, y, z] := by
  have two : LinearIndependent K2 ![v100, y] := by
    rw [LinearIndependent.pair_iff' v100_ne]
    intro a ha
    have : ∀ a : K2, a = 0 ∨ a = 1 := by decide
    rcases this a with rfl | rfl
    · exact hy (by rw [← ha, zero_smul])
    · exact hy' (by rw [← ha, one_smul])
  have e : (![v100, y, z] : Fin 3 → Fin 3 → K2) = Fin.snoc ![v100, y] z := by
    funext i; fin_cases i <;> rfl
  rw [e, linearIndependent_finSnoc]
  refine ⟨two, ?_⟩
  rwa [show Set.range ![v100, y] = {v100, y} by simp [Matrix.range_cons, Set.pair_comm]]

lemma outside {y : Fin 3 → K2} : ∃ z, z ∉ Submodule.span K2 {v100, y} := by
  by_contra! all
  have top : Submodule.span K2 ({v100, y} : Set (Fin 3 → K2)) = ⊤ := top_unique fun z _ => all z
  have := finrank_span_le_card (R := K2) ({v100, y} : Set (Fin 3 → K2))
  rw [top, finrank_top, finrank_fin_fun] at this
  have c : ({v100, y} : Set (Fin 3 → K2)).toFinset.card ≤ 2 := by
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact Finset.card_le_two
  omega

lemma points_orbit (y : Point 3 K2) (hy : y ≠ x0) : orbit H0 y = {z | z ≠ x0} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨g, hg⟩, rfl⟩ e
    apply hy
    change g • y = x0 at e
    have : g • x0 = x0 := hg
    exact MulAction.injective g (e.trans this.symm)
  · intro z hz
    have rep : ∀ p : Point 3 K2, p ≠ x0 → p.rep ≠ v100 := by
      intro p hp h
      apply hp
      rw [← p.mk_rep]
      simp only [x0, h]
    obtain ⟨a, ha⟩ := outside (y := y.rep)
    obtain ⟨b, hb⟩ := outside (y := z.rep)
    obtain ⟨g, hg⟩ := carryGL _ _ (triple y.rep_ne_zero (rep y hy) ha)
      (triple z.rep_ne_zero (rep z hz) hb)
    have g0 : g.val *ᵥ v100 = v100 := hg 0
    have g1 : g.val *ᵥ y.rep = z.rep := hg 1
    refine ⟨⟨g, (mem_H0 g).mpr g0⟩, ?_⟩
    change g • y = z
    conv_lhs => rw [← y.mk_rep]
    conv_rhs => rw [← z.mk_rep]
    rw [smul_mk, mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul]; exact g1.symm⟩

lemma plane_span (W : Hyper 3 K2) {a b : Fin 3 → K2} (ha : a ∈ W.val) (hb : b ∈ W.val)
    (li : LinearIndependent K2 ![a, b]) : Submodule.span K2 {a, b} = W.val := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (by rintro x (rfl | rfl); exacts [ha, hb])
  · have c := finrank_span_eq_card li
    rw [show Set.range ![a, b] = {a, b} by simp [Matrix.range_cons, Set.pair_comm]] at c
    have := W.property
    simp at c
    exact c.trans (Nat.add_right_cancel (show 2 + 1 = finrank K2 W.val + 1 from this.symm))

lemma move_span (g : GL (Fin 3) K2) (W W' : Hyper 3 K2) (a b a' b' : Fin 3 → K2)
    (hW : Submodule.span K2 {a, b} = W.val) (hW' : Submodule.span K2 {a', b'} = W'.val)
    (ha : g.val *ᵥ a = a') (hb : g.val *ᵥ b = b') : g • W = W' := by
  apply Subtype.ext
  rw [hyper_val, ← hW, ← hW', Submodule.map_span, Set.image_pair, mulVecLin_apply,
    mulVecLin_apply, ha, hb]

lemma containing (W : Hyper 3 K2) (h : v100 ∈ W.val) :
    ∃ a b : Fin 3 → K2, Submodule.span K2 {v100, a} = W.val ∧
      LinearIndependent K2 ![v100, a, b] := by
  have dim : finrank K2 W.val = 2 := by have := W.property; omega
  obtain ⟨a, ha, na⟩ : ∃ a ∈ W.val, a ∉ Submodule.span K2 {v100} := by
    by_contra! all
    have := Submodule.finrank_mono (show W.val ≤ Submodule.span K2 {v100} from all)
    rw [finrank_span_singleton v100_ne] at this
    omega
  have a0 : a ≠ 0 := fun z => na (z ▸ zero_mem _)
  have a1 : a ≠ v100 := fun z => na (z ▸ Submodule.mem_span_singleton_self _)
  obtain ⟨b, hb⟩ := outside (y := a)
  refine ⟨a, b, plane_span W h ha ?_, triple a0 a1 hb⟩
  rw [LinearIndependent.pair_iff' v100_ne]
  intro c hc
  exact na (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)

lemma avoiding (W : Hyper 3 K2) (h : v100 ∉ W.val) :
    ∃ a b : Fin 3 → K2, Submodule.span K2 {a, b} = W.val ∧
      LinearIndependent K2 ![v100, a, b] := by
  have dim : finrank K2 W.val = 2 := by have := W.property; omega
  let bas := finBasisOfFinrankEq K2 W.val dim
  have li : LinearIndependent K2 (W.val.subtype ∘ bas) :=
    bas.linearIndependent.map' _ (Submodule.ker_subtype _)
  have li' : LinearIndependent K2 ![(bas 0 : Fin 3 → K2), bas 1] := by
    have e : (W.val.subtype ∘ bas) = ![(bas 0 : Fin 3 → K2), bas 1] := by
      funext i; fin_cases i <;> rfl
    rwa [e] at li
  have sp := plane_span W (bas 0).property (bas 1).property li'
  refine ⟨bas 0, bas 1, sp, ?_⟩
  have e : (![v100, (bas 0 : Fin 3 → K2), bas 1] : Fin 3 → Fin 3 → K2)
      = Fin.cons v100 ![(bas 0 : Fin 3 → K2), bas 1] := by
    funext i; fin_cases i <;> rfl
  rw [e, linearIndependent_finCons]
  refine ⟨li', ?_⟩
  rw [show Set.range ![(bas 0 : Fin 3 → K2), bas 1] = {(bas 0 : Fin 3 → K2), (bas 1 : Fin 3 → K2)}
    by simp [Matrix.range_cons, Set.pair_comm], sp]
  exact h

lemma H0_keeps (g : H0) (W : Hyper 3 K2) : v100 ∈ (g • W).val ↔ v100 ∈ W.val := by
  have g0 : (g : GL (Fin 3) K2).val *ᵥ v100 = v100 := (mem_H0 _).mp g.property
  change v100 ∈ W.val.map (g : GL (Fin 3) K2).val.mulVecLin ↔ _
  constructor
  · rintro ⟨u, hu, e⟩
    have : u = v100 := by
      have inj : Function.Injective (g : GL (Fin 3) K2).val.mulVecLin :=
        (act (g : GL (Fin 3) K2)).injective
      exact inj (e.trans g0.symm)
    exact this ▸ hu
  · intro h
    exact ⟨v100, h, g0⟩

lemma hyper_orbit_in (W : Hyper 3 K2) (h : v100 ∈ W.val) :
    orbit H0 W = {U | v100 ∈ U.val} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨g, rfl⟩
    exact (H0_keeps g W).mpr h
  · intro U hU
    obtain ⟨a, b, s, li⟩ := containing W h
    obtain ⟨a', b', s', li'⟩ := containing U hU
    obtain ⟨g, hg⟩ := carryGL _ _ li li'
    have g0 : g.val *ᵥ v100 = v100 := hg 0
    exact ⟨⟨g, (mem_H0 g).mpr g0⟩, move_span g W U _ _ _ _ s s' g0 (hg 1)⟩

lemma hyper_orbit_out (W : Hyper 3 K2) (h : v100 ∉ W.val) :
    orbit H0 W = {U | v100 ∉ U.val} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨g, rfl⟩
    exact fun m => h ((H0_keeps g W).mp m)
  · intro U hU
    obtain ⟨a, b, s, li⟩ := avoiding W h
    obtain ⟨a', b', s', li'⟩ := avoiding U hU
    obtain ⟨g, hg⟩ := carryGL _ _ li li'
    have g0 : g.val *ᵥ v100 = v100 := hg 0
    exact ⟨⟨g, (mem_H0 g).mpr g0⟩, move_span g W U _ _ _ _ s s' (hg 1) (hg 2)⟩

noncomputable def rows : Hyper 3 K2 ≃ Arche.Lessons.Astra.LinearProjectiveSpace2.Plane.P :=
  delta.trans Arche.Lessons.Astra.LinearProjectiveSpace2.Plane.point.symm

lemma rows_mem (W : Hyper 3 K2) (u : Fin 3 → K2) :
    u ∈ W.val ↔ (rows W).val ⬝ᵥ u = 0 := by
  obtain ⟨p, rfl⟩ := rows.symm.surjective W
  rw [Equiv.apply_symm_apply]
  have : rows.symm p = kernel p.val p.property := by
    apply rows.injective
    rw [Equiv.apply_symm_apply]
    change p = Arche.Lessons.Astra.LinearProjectiveSpace2.Plane.point.symm
      (delta (kernel p.val p.property))
    rw [delta_kernel, Equiv.eq_symm_apply]
    rfl
  rw [this]
  rfl

lemma hyper_count :
    {U : Hyper 3 K2 | v100 ∈ U.val}.ncard = 3 ∧ {U : Hyper 3 K2 | v100 ∉ U.val}.ncard = 4 := by
  have a : Nat.card {U : Hyper 3 K2 // v100 ∈ U.val} =
      Nat.card {p : Arche.Lessons.Astra.LinearProjectiveSpace2.Plane.P // p.val ⬝ᵥ v100 = 0} :=
    Nat.card_congr (rows.subtypeEquiv fun U => rows_mem U v100)
  have b : Nat.card {U : Hyper 3 K2 // v100 ∉ U.val} =
      Nat.card {p : Arche.Lessons.Astra.LinearProjectiveSpace2.Plane.P // ¬ p.val ⬝ᵥ v100 = 0} :=
    Nat.card_congr (rows.subtypeEquiv fun U => not_congr (rows_mem U v100))
  constructor
  · rw [← Nat.card_coe_set_eq]
    refine a.trans ?_
    rw [Nat.card_eq_fintype_card]; decide
  · rw [← Nat.card_coe_set_eq]
    refine b.trans ?_
    rw [Nat.card_eq_fintype_card]; decide

/-- `x.grp.linear.projective-space.17.solution`. -/
theorem orbitsOnHyperplanes :
    (∀ (F : Type) [Field F] [Finite F] (n : ℕ), 3 ≤ n → ∀ H : Subgroup (GL (Fin n) F),
      Nat.card (orbitRel.Quotient H (Hyper n F)) =
        Nat.card (orbitRel.Quotient H (Point n F))) ∧
    (∀ (F : Type) [Field F] (n : ℕ), 3 ≤ n → ∀ x : Point n F,
      (∀ h ∈ stabilizer (GL (Fin n) F) x, h • x = x) ∧
      ∀ W : Hyper n F, ∃ h ∈ stabilizer (GL (Fin n) F) x, h • W ≠ W) ∧
    (¬ ∀ H : Subgroup (GL (Fin 3) K2),
      ∃ f : orbitRel.Quotient H (Point 3 K2) ≃ orbitRel.Quotient H (Hyper 3 K2),
        ∀ o, (f o).orbit.ncard = o.orbit.ncard) ∧
    (¬ ∀ H : Subgroup (GL (Fin 3) K2), (∃ x : Point 3 K2, ∀ h ∈ H, h • x = x) →
      ∃ W : Hyper 3 K2, ∀ h ∈ H, h • W = W) ∧
    (orbit H0 x0 = {x0} ∧
      (∀ y, y ≠ x0 → orbit H0 y = {z | z ≠ x0} ∧ (orbit H0 y).ncard = 6) ∧
      (∀ W : Hyper 3 K2, v100 ∈ W.val →
        orbit H0 W = {U | v100 ∈ U.val} ∧ (orbit H0 W).ncard = 3) ∧
      (∀ W : Hyper 3 K2, v100 ∉ W.val →
        orbit H0 W = {U | v100 ∉ U.val} ∧ (orbit H0 W).ncard = 4)) := by
  have orb : orbit H0 x0 = {x0} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g, rfl⟩
      exact g.property
    · rintro _ rfl
      exact mem_orbit_self _
  refine ⟨fun F _ _ n _ H => orbit_numbers F n H,
    fun F _ n hn x => ⟨fun h hh => hh, stabiliser_moves hn x⟩, ?_, ?_, orb, ?_, ?_, ?_⟩
  · intro all
    obtain ⟨f, hf⟩ := all H0
    have h := hf (Quotient.mk'' x0)
    rw [orbitRel.Quotient.orbit_mk, orb, Set.ncard_singleton] at h
    obtain ⟨W, hW⟩ := Quotient.exists_rep (f (Quotient.mk'' x0))
    rw [← hW] at h
    change (orbit H0 W).ncard = 1 at h
    obtain ⟨U, hU⟩ := Set.ncard_eq_one.mp h
    obtain ⟨g, hg, ne⟩ := stabiliser_moves (by norm_num) x0 W
    apply ne
    have a : g • W ∈ orbit H0 W := ⟨⟨g, hg⟩, rfl⟩
    have b : W ∈ orbit H0 W := mem_orbit_self _
    rw [hU] at a b
    exact a.trans b.symm
  · intro all
    obtain ⟨W, hW⟩ := all H0 ⟨x0, fun h hh => hh⟩
    obtain ⟨g, hg, ne⟩ := stabiliser_moves (by norm_num) x0 W
    exact ne (hW g hg)
  · intro y hy
    refine ⟨points_orbit y hy, ?_⟩
    rw [points_orbit y hy, ← Nat.card_coe_set_eq]
    change Nat.card {z : Point 3 K2 // z ≠ x0} = 6
    have : Finite (Point 3 K2) := Hyperplanes.finite_point
    rw [Space.card_ne, ← Nat.card_congr Arche.Lessons.Astra.LinearProjectiveSpace2.Plane.point,
      Arche.Lessons.Astra.LinearProjectiveSpace2.Plane.points]
  · intro W hW
    refine ⟨hyper_orbit_in W hW, ?_⟩
    rw [hyper_orbit_in W hW]; exact hyper_count.1
  · intro W hW
    refine ⟨hyper_orbit_out W hW, ?_⟩
    rw [hyper_orbit_out W hW]; exact hyper_count.2

end Seventeen

/-! ### Exercise 18 -/

section Eighteen

abbrev G3 := GL (Fin 3) (ZMod 2)

/-- Stabiliser of the point `100` and of the line `{100, 010, 110}`. -/
def D : Subgroup G3 where
  carrier := {g | g.val *ᵥ ![1, 0, 0] = ![1, 0, 0] ∧
    ∀ v : Fin 3 → ZMod 2, v 2 = 0 → (g.val *ᵥ v) 2 = 0}
  one_mem' := by
    refine ⟨one_mulVec _, fun v h => ?_⟩
    rw [Units.val_one, one_mulVec]; exact h
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨?_, fun v h => ?_⟩
    · rw [Units.val_mul, ← mulVec_mulVec, hb, ha]
    · rw [Units.val_mul, ← mulVec_mulVec]; exact ha' _ (hb' v h)
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    have back : ∀ v : Fin 3 → ZMod 2, (a⁻¹).val *ᵥ (a.val *ᵥ v) = v := fun v => by
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    refine ⟨?_, fun v h => ?_⟩
    · conv_lhs => rw [← ha]
      exact back _
    · have fin : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 2),
          (∀ v : Fin 3 → ZMod 2, v 2 = 0 → (M *ᵥ v) 2 = 0) → M.det ≠ 0 →
          ∀ v : Fin 3 → ZMod 2, (M *ᵥ v) 2 = 0 → v 2 = 0 := by decide +kernel
      apply fin a.val ha' ((Matrix.isUnit_iff_isUnit_det _).mp a.isUnit).ne_zero
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec]; exact h

def A : G3 := ⟨!![1, 1, 0; 0, 1, 1; 0, 0, 1], !![1, 1, 1; 0, 1, 1; 0, 0, 1],
  by decide, by decide⟩
def B : G3 := ⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], !![1, 1, 0; 0, 1, 0; 0, 0, 1],
  by decide, by decide⟩

def φ : DihedralGroup 4 → G3
  | .r i => A ^ i.val
  | .sr i => B * A ^ i.val

lemma φ_mul : ∀ x y, φ (x * y) = φ x * φ y := by
  intro x y
  apply Units.ext
  revert x y
  decide +kernel

lemma φ_inj : Function.Injective φ := by
  intro x y h
  have key : ∀ x y : DihedralGroup 4, (φ x).val = (φ y).val → x = y := by decide +kernel
  exact key x y (congrArg Units.val h)

lemma φ_mem : ∀ x, (φ x).val *ᵥ ![1, 0, 0] = ![1, 0, 0] ∧
    ∀ v : Fin 3 → ZMod 2, v 2 = 0 → ((φ x).val *ᵥ v) 2 = 0 := by decide +kernel

lemma φ_onto : ∀ g ∈ D, ∃ x, φ x = g := by
  intro g hg
  have fin : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 2), M.det ≠ 0 → M *ᵥ ![1, 0, 0] = ![1, 0, 0] →
      (∀ v : Fin 3 → ZMod 2, v 2 = 0 → (M *ᵥ v) 2 = 0) → ∃ x, (φ x).val = M := by decide +kernel
  obtain ⟨x, hx⟩ := fin g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero hg.1 hg.2
  exact ⟨x, Units.ext hx⟩

noncomputable def iso : DihedralGroup 4 ≃* D :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun x => (⟨φ x, φ_mem x⟩ : D)) (fun x y => Subtype.ext (φ_mul x y)))
    ⟨fun x y h => φ_inj (congrArg Subtype.val h), fun g => by
      obtain ⟨x, hx⟩ := φ_onto g.val g.property
      exact ⟨x, Subtype.ext hx⟩⟩

lemma cardD : Nat.card D = 8 := by
  rw [← Nat.card_congr iso.toEquiv, DihedralGroup.nat_card]

lemma fixed_points : ∀ v : Fin 3 → ZMod 2, v ≠ 0 →
    ((∀ x, (φ x).val *ᵥ v = v) ↔ v = ![1, 0, 0]) := by decide +kernel

lemma fixed_lines : ∀ a : Fin 3 → ZMod 2, a ≠ 0 →
    ((∀ x, ∀ v : Fin 3 → ZMod 2, a ⬝ᵥ v = 0 → a ⬝ᵥ ((φ x).val *ᵥ v) = 0) ↔ a = ![0, 0, 1]) := by
  decide +kernel

lemma forall_D (p : G3 → Prop) : (∀ g ∈ D, p g) ↔ ∀ x, p (φ x) :=
  ⟨fun h x => h _ (φ_mem x), fun h g hg => by
    obtain ⟨x, rfl⟩ := φ_onto g hg
    exact h x⟩

lemma normaliserD : Subgroup.normalizer (D : Set G3) = D := by
  refine le_antisymm (fun g hg => ?_) Subgroup.le_normalizer
  have key : ∀ d ∈ D, g⁻¹ * d * g ∈ D := by
    intro d hd
    have := (Subgroup.mem_normalizer_iff.mp hg (g⁻¹ * d * g)).mpr (by
      have e : g * (g⁻¹ * d * g) * g⁻¹ = d := by group
      rw [e]; exact hd)
    exact this
  have gi : ∀ v : Fin 3 → ZMod 2, g.val *ᵥ ((g⁻¹).val *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have ig : ∀ v : Fin 3 → ZMod 2, (g⁻¹).val *ᵥ (g.val *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have p : g.val *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
    have nz : g.val *ᵥ ![1, 0, 0] ≠ 0 := by
      intro h
      have := ig ![1, 0, 0]
      rw [h, mulVec_zero] at this
      exact absurd this.symm (by decide)
    refine (fixed_points _ nz).mp ((forall_D (fun d => d.val *ᵥ (g.val *ᵥ ![1, 0, 0]) =
      g.val *ᵥ ![1, 0, 0])).mp (fun d hd => ?_))
    have h := (key d hd).1
    have := congrArg (g.val *ᵥ ·) h
    simp only [Units.val_mul, ← mulVec_mulVec, gi] at this
    exact this
  refine ⟨p, fun v hv => ?_⟩
  -- the fixed line is moved to a fixed line
  let a : Fin 3 → ZMod 2 := (g⁻¹).val 2
  have av : ∀ u, a ⬝ᵥ u = ((g⁻¹).val *ᵥ u) 2 := fun u => rfl
  have nz : a ≠ 0 := by
    intro h
    have : ((g⁻¹).val *ᵥ (g.val *ᵥ ![0, 0, 1])) 2 = 0 := by rw [← av, h, zero_dotProduct]
    rw [ig] at this
    exact absurd this (by decide)
  have a1 : a = ![0, 0, 1] := by
    refine (fixed_lines a nz).mp ((forall_D (fun d => ∀ u : Fin 3 → ZMod 2, a ⬝ᵥ u = 0 →
      a ⬝ᵥ (d.val *ᵥ u) = 0)).mp (fun d hd u hu => ?_))
    rw [av] at hu ⊢
    have h := (key d hd).2 _ hu
    simp only [Units.val_mul, ← mulVec_mulVec, gi] at h
    exact h
  have := av (g.val *ᵥ v)
  rw [ig, a1] at this
  have h2 : ![0, 0, 1] ⬝ᵥ (g.val *ᵥ v) = (g.val *ᵥ v) 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [← h2, this]; exact hv

/-- `x.grp.linear.projective-space.18.solution`. -/
theorem flagStabiliser :
    Nat.card D = 8 ∧ Nonempty (D ≃* DihedralGroup 4) ∧
    (∀ v : Fin 3 → ZMod 2, v ≠ 0 → ((∀ g ∈ D, g.val *ᵥ v = v) ↔ v = ![1, 0, 0])) ∧
    (∀ a : Fin 3 → ZMod 2, a ≠ 0 →
      ((∀ g ∈ D, ∀ v : Fin 3 → ZMod 2, a ⬝ᵥ v = 0 → a ⬝ᵥ (g.val *ᵥ v) = 0) ↔
        a = ![0, 0, 1])) ∧
    Nat.card (Sylow 2 G3) = 21 := by
  refine ⟨cardD, ⟨iso.symm⟩, fun v hv => ?_, fun a ha => ?_, ?_⟩
  · rw [forall_D (fun g => g.val *ᵥ v = v)]
    exact fixed_points v hv
  · rw [forall_D (fun g => ∀ v : Fin 3 → ZMod 2, a ⬝ᵥ v = 0 → a ⬝ᵥ (g.val *ᵥ v) = 0)]
    exact fixed_lines a ha
  · have cG : Nat.card G3 = 168 := Arche.Lessons.Astra.LinearProjectiveSpace2.Shared.order
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have f : (Nat.card G3).factorization 2 = 3 := by
      rw [cG, show (168 : ℕ) = 2 ^ 3 * 21 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 21)]
    let P : Sylow 2 G3 := Sylow.ofCard D (by rw [cardD, f]; rfl)
    have hP : (P : Subgroup G3) = D := Sylow.coe_ofCard _ _
    rw [P.card_eq_index_normalizer]
    change (Subgroup.normalizer ((P : Subgroup G3) : Set G3)).index = 21
    rw [hP, normaliserD]
    have := D.card_mul_index
    rw [cardD, cG] at this
    omega

end Eighteen

/-! ### Exercise 19 -/

section Nineteen
open Arche.Lessons.Astra.LinearProjectiveSpace2

/-- Seven triples, any two different elements in exactly one of them. -/
def IsPlane {X : Type*} (L : Finset (Finset X)) : Prop :=
  L.card = 7 ∧ (∀ l ∈ L, l.card = 3) ∧ ∀ a b : X, a ≠ b → ∃! l, l ∈ L ∧ a ∈ l ∧ b ∈ l

def std : Finset (Finset (Fin 7)) :=
  {{0, 1, 3}, {0, 2, 4}, {1, 2, 5}, {0, 5, 6}, {1, 4, 6}, {2, 3, 6}, {3, 4, 5}}

lemma structure19 {X : Type*} [Fintype X] [DecidableEq X] (hX : Fintype.card X = 7)
    (L : Finset (Finset X)) (hL : IsPlane L) :
    ∃ σ : Fin 7 ≃ X, L = std.image (Finset.map σ.toEmbedding) := by
  obtain ⟨c7, c3, uniq⟩ := hL
  have same : ∀ l ∈ L, ∀ m ∈ L, ∀ x y : X, x ≠ y → x ∈ l → y ∈ l → x ∈ m → y ∈ m → l = m := by
    intro l hl m hm x y h a b c d
    exact (uniq x y h).unique ⟨hl, a, b⟩ ⟨hm, c, d⟩
  have third : ∀ x y : X, x ≠ y → ∃ z, z ≠ x ∧ z ≠ y ∧ ({x, y, z} : Finset X) ∈ L := by
    intro x y h
    obtain ⟨l, ⟨hl, hx, hy⟩, _⟩ := uniq x y h
    have c : ((l.erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.symm, hy⟩),
        Finset.card_erase_of_mem hx, c3 l hl]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp c
    have m : z ∈ (l.erase x).erase y := by rw [hz]; simp
    simp only [Finset.mem_erase] at m
    refine ⟨z, m.2.1, m.1, ?_⟩
    have : ({x, y, z} : Finset X) = l := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        exacts [hx, hy, m.2.2]
      · rw [c3 l hl, Finset.card_insert_of_notMem (by simp [h, m.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [m.1.symm]), Finset.card_singleton]
    exact this ▸ hl
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card X by omega)
  obtain ⟨d, da, db, abd⟩ := third a b hab
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ({a, b, d} : Finset X) := by
    by_contra! all
    have e : ({a, b, d} : Finset X) = Finset.univ := Finset.eq_univ_of_forall all
    have := c3 _ abd
    rw [e, Finset.card_univ] at this
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have ca : c ≠ a := hc.1
  have cb : c ≠ b := hc.2.1
  have cd : c ≠ d := hc.2.2
  obtain ⟨e, ea, ec, ace⟩ := third a c ca.symm
  obtain ⟨f, fb, fc, bcf⟩ := third b c cb.symm
  -- `c` lies off the line `abd`
  have offc : ∀ x y : X, x ≠ y → x ∈ ({a, b, d} : Finset X) → y ∈ ({a, b, d} : Finset X) →
      ∀ l ∈ L, x ∈ l → y ∈ l → c ∉ l := by
    intro x y h hx hy l hl xl yl cl
    rw [same l hl _ abd x y h xl yl hx hy] at cl
    simp [ca, cb, cd] at cl
  have eb : e ≠ b := fun h => offc a b hab (by simp) (by simp) _ ace (by simp) (by simp [h]) (by simp)
  have ed : e ≠ d := fun h =>
    offc a d da.symm (by simp) (by simp) _ ace (by simp) (by simp [h]) (by simp)
  have fa : f ≠ a := fun h => offc b a hab.symm (by simp) (by simp) _ bcf (by simp) (by simp [h]) (by simp)
  have fd : f ≠ d := fun h =>
    offc b d db.symm (by simp) (by simp) _ bcf (by simp) (by simp [h]) (by simp)
  have ef : e ≠ f := by
    intro h
    have eq := same _ ace _ bcf c e ec.symm (by simp) (by simp) (by simp) (by simp [h])
    have : a ∈ ({b, c, f} : Finset X) := eq ▸ (by simp)
    simp [hab, ca.symm, fa.symm] at this
  obtain ⟨g, hg⟩ : ∃ g, g ∉ ({a, b, c, d, e, f} : Finset X) := by
    by_contra! all
    have u : ({a, b, c, d, e, f} : Finset X) = Finset.univ := Finset.eq_univ_of_forall all
    have l : ({a, b, c, d, e, f} : Finset X).card ≤ 6 := Finset.card_le_six
    rw [u, Finset.card_univ] at l
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
  have ga : g ≠ a := hg.1
  have gb : g ≠ b := hg.2.1
  have gc : g ≠ c := hg.2.2.1
  have gd : g ≠ d := hg.2.2.2.1
  have ge : g ≠ e := hg.2.2.2.2.1
  have gf : g ≠ f := hg.2.2.2.2.2
  have nodup : [a, b, c, d, e, f, g].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hab, ca.symm, da.symm, ea.symm, fa.symm, ga.symm⟩,
      ⟨cb.symm, db.symm, eb.symm, fb.symm, gb.symm⟩, ⟨cd, ec.symm, fc.symm, gc.symm⟩,
      ⟨ed.symm, fd.symm, gd.symm⟩, ⟨ef, ge.symm⟩, gf.symm⟩
  let s : Fin 7 → X := ![a, b, c, d, e, f, g]
  have sinj : Function.Injective s := by
    have : List.ofFn s = [a, b, c, d, e, f, g] := by simp [s]
    exact List.nodup_ofFn.mp (this ▸ nodup)
  have sbij : Function.Bijective s :=
    (Fintype.bijective_iff_injective_and_card s).mpr ⟨sinj, by simp [hX]⟩
  have only : ∀ x : X, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f ∨ x = g := by
    intro x
    obtain ⟨i, rfl⟩ := sbij.2 x
    fin_cases i <;> simp [s]
  -- the other lines are forced
  have force : ∀ x y z : X, x ≠ y →
      (∀ w, w ≠ x → w ≠ y → ({x, y, w} : Finset X) ∈ L → w = z) → ({x, y, z} : Finset X) ∈ L := by
    intro x y z h k
    obtain ⟨w, wx, wy, m⟩ := third x y h
    exact k w wx wy m ▸ m
  have meet : ∀ l ∈ L, ∀ m ∈ L, ∀ x y : X, x ≠ y → x ∈ l → y ∈ l → x ∈ m → y ∈ m →
      ∀ t, t ∈ l → t ∈ m := fun l hl m hm x y h p q r s' t ht => same l hl m hm x y h p q r s' ▸ ht
  have afg : ({a, f, g} : Finset X) ∈ L := by
    refine force a f g fa.symm (fun w wa wf m => ?_)
    have hb : w ≠ b := fun h => by
      have := meet _ m _ abd a b hab (by simp) (by simp [h]) (by simp) (by simp) f (by simp)
      simp [fa, fb, fd] at this
    have hd : w ≠ d := fun h => by
      have := meet _ m _ abd a d da.symm (by simp) (by simp [h]) (by simp) (by simp) f (by simp)
      simp [fa, fb, fd] at this
    have hc' : w ≠ c := fun h => by
      have := meet _ m _ ace a c ca.symm (by simp) (by simp [h]) (by simp) (by simp) f (by simp)
      simp [fa, fc, ef.symm] at this
    have he : w ≠ e := fun h => by
      have := meet _ m _ ace a e ea.symm (by simp) (by simp [h]) (by simp) (by simp) f (by simp)
      simp [fa, fc, ef.symm] at this
    rcases only w with h | h | h | h | h | h | h
    exacts [(wa h).elim, (hb h).elim, (hc' h).elim, (hd h).elim, (he h).elim, (wf h).elim, h]
  have beg : ({b, e, g} : Finset X) ∈ L := by
    refine force b e g eb.symm (fun w wb we m => ?_)
    have ha : w ≠ a := fun h => by
      have := meet _ m _ abd b a hab.symm (by simp) (by simp [h]) (by simp) (by simp) e (by simp)
      simp [ea, eb, ed] at this
    have hd : w ≠ d := fun h => by
      have := meet _ m _ abd b d db.symm (by simp) (by simp [h]) (by simp) (by simp) e (by simp)
      simp [ea, eb, ed] at this
    have hc' : w ≠ c := fun h => by
      have := meet _ m _ bcf b c cb.symm (by simp) (by simp [h]) (by simp) (by simp) e (by simp)
      simp [eb, ec, ef] at this
    have hf : w ≠ f := fun h => by
      have := meet _ m _ bcf b f fb.symm (by simp) (by simp [h]) (by simp) (by simp) e (by simp)
      simp [eb, ec, ef] at this
    rcases only w with h | h | h | h | h | h | h
    exacts [(ha h).elim, (wb h).elim, (hc' h).elim, (hd h).elim, (we h).elim, (hf h).elim, h]
  have cdg : ({c, d, g} : Finset X) ∈ L := by
    refine force c d g cd (fun w wc wd m => ?_)
    have ha : w ≠ a := fun h => by
      have := meet _ m _ ace c a ca (by simp) (by simp [h]) (by simp) (by simp) d (by simp)
      simp [da, cd.symm, ed.symm] at this
    have he : w ≠ e := fun h => by
      have := meet _ m _ ace c e ec.symm (by simp) (by simp [h]) (by simp) (by simp) d (by simp)
      simp [da, cd.symm, ed.symm] at this
    have hb : w ≠ b := fun h => by
      have := meet _ m _ bcf c b cb (by simp) (by simp [h]) (by simp) (by simp) d (by simp)
      simp [db, cd.symm, fd.symm] at this
    have hf : w ≠ f := fun h => by
      have := meet _ m _ bcf c f fc.symm (by simp) (by simp [h]) (by simp) (by simp) d (by simp)
      simp [db, cd.symm, fd.symm] at this
    rcases only w with h | h | h | h | h | h | h
    exacts [(ha h).elim, (hb h).elim, (wc h).elim, (wd h).elim, (he h).elim, (hf h).elim, h]
  have def' : ({d, e, f} : Finset X) ∈ L := by
    refine force d e f ed.symm (fun w wd we m => ?_)
    have ha : w ≠ a := fun h => by
      have := meet _ m _ abd d a da (by simp) (by simp [h]) (by simp) (by simp) e (by simp)
      simp [ea, eb, ed] at this
    have hb : w ≠ b := fun h => by
      have := meet _ m _ abd d b db (by simp) (by simp [h]) (by simp) (by simp) e (by simp)
      simp [ea, eb, ed] at this
    have hc' : w ≠ c := fun h => by
      have := meet _ m _ cdg d c cd.symm (by simp) (by simp [h]) (by simp) (by simp) e (by simp)
      simp [ec, ed, ge.symm] at this
    have hg' : w ≠ g := fun h => by
      have := meet _ m _ cdg d g gd.symm (by simp) (by simp [h]) (by simp) (by simp) e (by simp)
      simp [ec, ed, ge.symm] at this
    rcases only w with h | h | h | h | h | h | h
    exacts [(ha h).elim, (hb h).elim, (hc' h).elim, (wd h).elim, (we h).elim, h, (hg' h).elim]
  let σ : Fin 7 ≃ X := Equiv.ofBijective s sbij
  refine ⟨σ, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro l hl
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hl
    simp only [std, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply, σ,
        Equiv.ofBijective_apply] <;> assumption
  · rw [c7, Finset.card_image_of_injective _ (Finset.map_injective _)]
    decide

/-- The labelling of the Fano plane used for `std`. -/
def τf : Fin 7 → Plane.P :=
  ![⟨![1, 0, 0], by decide⟩, ⟨![0, 1, 0], by decide⟩, ⟨![0, 0, 1], by decide⟩,
    ⟨![1, 1, 0], by decide⟩, ⟨![1, 0, 1], by decide⟩, ⟨![0, 1, 1], by decide⟩,
    ⟨![1, 1, 1], by decide⟩]

noncomputable def τ : Fin 7 ≃ Plane.P :=
  Equiv.ofBijective τf ((Fintype.bijective_iff_injective_and_card τf).mpr
    ⟨by decide, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Plane.points]⟩)

lemma τ_apply (i) : τ i = τf i := rfl

set_option maxRecDepth 100000 in
lemma line_iff (s : Finset (Fin 7)) : s ∈ std ↔ Plane.Line (τ '' (s : Set (Fin 7))) := by
  have key : ∀ s : Finset (Fin 7), s ∈ std ↔ ∃ a b c : Fin 7, a ≠ b ∧
      (τf c).val = (τf a).val + (τf b).val ∧ s = {a, b, c} := by decide +kernel
  rw [key]
  constructor
  · rintro ⟨a, b, c, h, hc, rfl⟩
    refine ⟨τ a, τ b, τ c, τ.injective.ne h, hc, ?_⟩
    simp [Set.image_insert_eq]
  · rintro ⟨a, b, c, h, hc, e⟩
    obtain ⟨a, rfl⟩ := τ.surjective a
    obtain ⟨b, rfl⟩ := τ.surjective b
    obtain ⟨c, rfl⟩ := τ.surjective c
    refine ⟨a, b, c, fun q => h (congrArg τ q), hc, ?_⟩
    apply Finset.coe_injective
    apply Set.image_injective.mpr τ.injective
    rw [e]
    simp [Set.image_insert_eq]

lemma to_fano {X : Type*} [Fintype X] [DecidableEq X] (hX : Fintype.card X = 7)
    (L : Finset (Finset X)) (hL : IsPlane L) :
    ∃ β : X ≃ Plane.P, ∀ s : Finset X, s ∈ L ↔ Plane.Line (β '' (s : Set X)) := by
  obtain ⟨σ, e⟩ := structure19 hX L hL
  refine ⟨σ.symm.trans τ, fun s => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t : Finset (Fin 7), s = t.map σ.toEmbedding := by
    refine ⟨s.map σ.symm.toEmbedding, ?_⟩
    rw [Finset.map_map]
    conv_lhs => rw [← Finset.map_refl (s := s)]
    congr 1
    ext x
    simp
  have img : (σ.symm.trans τ) '' ((t.map σ.toEmbedding : Finset X) : Set X)
      = τ '' (t : Set (Fin 7)) := by
    rw [Finset.coe_map, Set.image_image]
    apply Set.image_congr
    intro x _
    simp
  rw [img, ← line_iff, e, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, h⟩
    rwa [Finset.map_injective _ h] at hu
  · exact fun h => ⟨t, h, rfl⟩

abbrev S7 := Equiv.Perm (Fin 7)

set_option maxRecDepth 100000 in
lemma std_plane : IsPlane std := by
  refine ⟨by decide, by decide, ?_⟩
  have key : ∀ a b : Fin 7, a ≠ b →
      (std.filter (fun l => a ∈ l ∧ b ∈ l)).card = 1 := by decide +kernel
  intro a b h
  obtain ⟨l, hl⟩ := Finset.card_eq_one.mp (key a b h)
  refine ⟨l, ?_, fun m hm => ?_⟩
  · have : l ∈ std.filter (fun l => a ∈ l ∧ b ∈ l) := by rw [hl]; simp
    exact Finset.mem_filter.mp this
  · have : m ∈ std.filter (fun l => a ∈ l ∧ b ∈ l) := Finset.mem_filter.mpr hm
    rwa [hl, Finset.mem_singleton] at this

lemma smul_line (g : S7) (l : Finset (Fin 7)) : g • l = l.map g.toEmbedding := by
  rw [Finset.map_eq_image]; rfl

lemma smul_plane (g : S7) (L : Finset (Finset (Fin 7))) :
    g • L = L.image (Finset.map g.toEmbedding) := by
  change L.image (fun l => g • l) = _
  exact Finset.image_congr (fun l _ => smul_line g l)

lemma plane_smul (g : S7) {L : Finset (Finset (Fin 7))} (h : IsPlane L) : IsPlane (g • L) := by
  obtain ⟨c7, c3, u⟩ := h
  refine ⟨by rw [Finset.card_smul_finset, c7], fun l hl => ?_, fun a b hab => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_smul_finset.mp hl
    rw [Finset.card_smul_finset, c3 m hm]
  · obtain ⟨m, ⟨hm, ha, hb⟩, only⟩ := u (g⁻¹ • a) (g⁻¹ • b) ((MulAction.injective g⁻¹).ne hab)
    refine ⟨g • m, ⟨Finset.smul_mem_smul_finset hm, ?_, ?_⟩, ?_⟩
    · exact Finset.inv_smul_mem_iff.mp ha
    · exact Finset.inv_smul_mem_iff.mp hb
    · rintro l ⟨hl, al, bl⟩
      obtain ⟨k, hk, rfl⟩ := Finset.mem_smul_finset.mp hl
      rw [only k ⟨hk, Finset.inv_smul_mem_iff.mpr al, Finset.inv_smul_mem_iff.mpr bl⟩]

lemma planes_orbit (L : Finset (Finset (Fin 7))) : IsPlane L ↔ L ∈ orbit S7 std := by
  constructor
  · intro h
    obtain ⟨σ, e⟩ := structure19 (by simp) L h
    exact ⟨σ, (smul_plane σ std).trans e.symm⟩
  · rintro ⟨g, rfl⟩
    exact plane_smul g std_plane

noncomputable abbrev K0 : Subgroup S7 := stabilizer S7 std

lemma mem_K0 (g : S7) : g ∈ K0 ↔ τ.permCongr g ∈ Shared.col := by
  have img : ∀ t : Finset (Fin 7), (τ.permCongr g) '' (τ '' (t : Set (Fin 7)))
      = τ '' ((g • t : Finset (Fin 7)) : Set (Fin 7)) := by
    intro t
    rw [Finset.coe_smul_finset, ← Set.image_smul, Set.image_image, Set.image_image]
    apply Set.image_congr
    intro x _
    simp [Equiv.permCongr_apply, Equiv.Perm.smul_def]
  rw [mem_stabilizer_iff, Shared.mem_col]
  constructor
  · intro h s hs
    obtain ⟨t, rfl⟩ : ∃ t : Finset (Fin 7), s = τ '' (t : Set (Fin 7)) := by
      refine ⟨(Set.toFinite (τ ⁻¹' s)).toFinset, ?_⟩
      rw [Set.Finite.coe_toFinset, Set.image_preimage_eq _ τ.surjective]
    rw [img, ← line_iff]
    rw [← line_iff] at hs
    rw [← h]
    exact Finset.smul_mem_smul_finset hs
  · intro h
    apply Finset.eq_of_subset_of_card_le
    · intro l hl
      obtain ⟨t, ht, rfl⟩ := Finset.mem_smul_finset.mp hl
      rw [line_iff, ← img]
      exact h _ ((line_iff t).mp ht)
    · rw [Finset.card_smul_finset]

noncomputable def K0col : K0 ≃* Shared.col where
  toFun g := ⟨τ.permCongr g.val, (mem_K0 _).mp g.property⟩
  invFun f := ⟨τ.symm.permCongr f.val, (mem_K0 _).mpr (by
    have : τ.permCongr (τ.symm.permCongr f.val) = f.val := by
      apply Equiv.ext; intro x; simp [Equiv.permCongr_apply]
    rw [this]; exact f.property)⟩
  left_inv g := by
    apply Subtype.ext
    apply Equiv.ext; intro x; simp [Equiv.permCongr_apply]
  right_inv f := by
    apply Subtype.ext
    apply Equiv.ext; intro x; simp [Equiv.permCongr_apply]
  map_mul' g h := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change τ (g.val (h.val (τ.symm x))) = τ (g.val (τ.symm (τ (h.val (τ.symm x)))))
    rw [Equiv.symm_apply_apply]

lemma colGL : Nonempty (Shared.col ≃* Shared.G) ∧ Nat.card Shared.col = 168 := by
  have r := Additive.certificate.2
  obtain ⟨e⟩ := r.2.2.1
  exact ⟨⟨e.symm⟩, r.2.2.2.1⟩

lemma cardK0 : Nat.card K0 = 168 :=
  (Nat.card_congr K0col.toEquiv).trans colGL.2

lemma planes_count : Nat.card {L : Finset (Finset (Fin 7)) // IsPlane L} = 30 := by
  have e : Nat.card {L : Finset (Finset (Fin 7)) // IsPlane L} = Nat.card (orbit S7 std) :=
    Nat.card_congr (Equiv.subtypeEquivRight planes_orbit)
  have i : (orbit S7 std).ncard = K0.index := (index_stabilizer S7 std).symm
  have m := K0.card_mul_index
  rw [cardK0, Nat.card_perm, Nat.card_fin, show Nat.factorial 7 = 5040 by decide] at m
  rw [e, Nat.card_coe_set_eq, i]
  omega

def c3 : S7 := ⟨![1, 2, 0, 5, 3, 4, 6], ![2, 0, 1, 4, 5, 3, 6], by decide, by decide⟩
def t2 : S7 := ⟨![0, 3, 2, 1, 4, 6, 5], ![0, 3, 2, 1, 4, 6, 5], by decide, by decide⟩
def c7 : S7 := ⟨![1, 2, 3, 5, 0, 6, 4], ![4, 0, 1, 2, 6, 3, 5], by decide, by decide⟩

def gens : List S7 := [1, c3, t2, c7]
def words : List S7 :=
  gens.flatMap fun a => gens.flatMap fun b => gens.flatMap fun c =>
    gens.map fun d => a * b * c * d

set_option maxRecDepth 100000 in
lemma gens_fix : ∀ g ∈ gens, g • std = std := by
  have key : ∀ g ∈ gens, std.image (Finset.map g.toEmbedding) = std := by decide +kernel
  intro g hg
  rw [smul_plane]; exact key g hg

lemma words_fix (g : S7) (hg : g ∈ words) : g ∈ K0 := by
  simp only [words, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := hg
  have m : ∀ x ∈ gens, x ∈ K0 := gens_fix
  exact K0.mul_mem (K0.mul_mem (K0.mul_mem (m a ha) (m b hb)) (m c hc)) (m d hd)

set_option maxRecDepth 100000 in
lemma big_orbit : ∀ t ∈ (Finset.univ : Finset (Fin 7)).powersetCard 3, t ∉ std →
    7 < (words.map fun g => t.map g.toEmbedding).toFinset.card := by decide +kernel

/-- The only plane structure fixed by all of `K0` is `std`. -/
lemma only_std (L : Finset (Finset (Fin 7))) (hL : IsPlane L) (h : ∀ k ∈ K0, k • L = L) :
    L = std := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    by_contra nt
    have big := big_orbit t (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL.2.1 t ht⟩) nt
    have sub : (words.map fun g => t.map g.toEmbedding).toFinset ⊆ L := by
      intro u hu
      simp only [List.mem_toFinset, List.mem_map] at hu
      obtain ⟨g, hg, rfl⟩ := hu
      rw [← smul_line, ← h g (words_fix g hg)]
      exact Finset.smul_mem_smul_finset ht
    have := Finset.card_le_card sub
    rw [hL.1] at this
    omega
  · rw [hL.1, std_plane.1]

lemma normaliserK0 : Subgroup.normalizer (K0 : Set S7) = K0 := by
  refine le_antisymm (fun s hs => ?_) Subgroup.le_normalizer
  refine mem_stabilizer_iff.mpr (only_std _ (plane_smul s std_plane) (fun k hk => ?_))
  have m : s⁻¹ * k * s ∈ K0 := by
    have := (Subgroup.mem_normalizer_iff.mp hs (s⁻¹ * k * s)).mpr (by
      have e : s * (s⁻¹ * k * s) * s⁻¹ = k := by group
      rw [e]; exact hk)
    exact this
  calc k • s • std = s • (s⁻¹ * k * s) • std := by
          rw [← mul_smul, ← mul_smul]; congr 1; group
    _ = s • std := by rw [mem_stabilizer_iff.mp m]

lemma K0_even : K0 ≤ alternatingGroup (Fin 7) := by
  intro g hg
  have perfect : commutator SL(3, ZMod 2) = ⊤ :=
    Arche.Lessons.Astra.LinearPslSimple1.Shared.perfect (F := ZMod 2) (n := 3) (by norm_num)
      (fun h => by norm_num at h)
  obtain ⟨e⟩ := colGL.1
  have sl : Function.Bijective (Matrix.SpecialLinearGroup.toGL : SL(3, ZMod 2) →* Shared.G) :=
    Additive.certificate.2.2.2.2.2.2.1
  let i : K0 ≃* SL(3, ZMod 2) := (K0col.trans e).trans (MulEquiv.ofBijective _ sl).symm
  have top : commutator K0 = ⊤ := by
    have h := congrArg (Subgroup.map i.symm.toMonoidHom) perfect
    rw [commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ i.symm.surjective] at h
    rwa [commutator_def]
  have ker : commutator K0 ≤ (Equiv.Perm.sign.comp K0.subtype).ker :=
    Abelianization.commutator_subset_ker _
  rw [top] at ker
  exact Equiv.Perm.mem_alternatingGroup.mpr (ker (Subgroup.mem_top (⟨g, hg⟩ : K0)))

abbrev A7 := alternatingGroup (Fin 7)

lemma stab_conj (g : S7) : stabilizer S7 (g • std) = K0.map (MulAut.conj g).toMonoidHom :=
  stabilizer_smul_eq_stabilizer_map_conj g std

lemma conj_even (g : S7) : K0.map (MulAut.conj g).toMonoidHom ≤ A7 := by
  rintro _ ⟨k, hk, rfl⟩
  have := K0_even hk
  rw [Equiv.Perm.mem_alternatingGroup] at this ⊢
  change Equiv.Perm.sign (g * k * g⁻¹) = 1
  rw [map_mul, map_mul, map_inv, this, mul_one, mul_inv_cancel]

lemma cardA7 : Nat.card A7 = 2520 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; decide

lemma orbitA7 (L : Finset (Finset (Fin 7))) (hL : IsPlane L) : (orbit A7 L).ncard = 15 := by
  obtain ⟨g, rfl⟩ := (planes_orbit L).mp hL
  have s : stabilizer A7 (g • std) =
      (K0.map (MulAut.conj g).toMonoidHom).subgroupOf A7 := by
    rw [← stab_conj]; rfl
  have c : Nat.card (stabilizer A7 (g • std)) = 168 := by
    rw [s, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (conj_even g)).toEquiv]
    exact (Nat.card_congr ((MulAut.conj g).subgroupMap K0).toEquiv).symm.trans cardK0
  have m := (stabilizer A7 (g • std)).card_mul_index
  rw [c, cardA7, index_stabilizer] at m
  change (orbit A7 (g • std)).ncard = 15
  omega

/-- Conjugates of `K0` by elements of `S7`, and their classes under `A7`. -/
noncomputable def conjK (g : S7) : Subgroup S7 := K0.map (MulAut.conj g).toMonoidHom

lemma conjK_mul (a b : S7) : (conjK b).map (MulAut.conj a).toMonoidHom = conjK (a * b) := by
  unfold conjK
  rw [Subgroup.map_map]
  congr 1

lemma conjK_eq (a b : S7) : conjK a = conjK b ↔ a⁻¹ * b ∈ K0 := by
  have one : conjK 1 = K0 := by
    unfold conjK
    rw [map_one]
    exact K0.map_id
  have nz : ∀ g : S7, g ∈ Subgroup.normalizer (K0 : Set S7) → conjK g = K0 := by
    intro g hg
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact (Subgroup.mem_normalizer_iff.mp hg k).mp hk
    · intro hx
      refine ⟨g⁻¹ * x * g, ?_, ?_⟩
      · exact (Subgroup.mem_normalizer_iff.mp hg (g⁻¹ * x * g)).mpr (by
          have e : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
          rw [e]; exact hx)
      · change g * (g⁻¹ * x * g) * g⁻¹ = x
        group
  have norm : ∀ g : S7, conjK g = K0 → g ∈ K0 := by
    intro g hg
    have : g ∈ Subgroup.normalizer (K0 : Set S7) := by
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        rw [← hg]
        exact ⟨x, hx, rfl⟩
      · intro hx
        rw [← hg] at hx
        obtain ⟨k, hk, e⟩ := hx
        have : k = x := (MulAut.conj g).injective e
        exact this ▸ hk
    rwa [normaliserK0] at this
  constructor
  · intro h
    apply norm
    rw [← conjK_mul, ← h, conjK_mul, inv_mul_cancel, one]
  · intro h
    have := nz _ (Subgroup.le_normalizer h)
    have c := congrArg (fun H => H.map (MulAut.conj a).toMonoidHom) this
    simp only [conjK_mul, mul_inv_cancel_left] at c
    rw [c]
    rfl

lemma conjugates_count : Nat.card {H : Subgroup S7 // ∃ g, H = conjK g} = 30 := by
  have e : {H : Subgroup S7 // ∃ g, H = conjK g} ≃ (S7 ⧸ K0) :=
    (Equiv.ofBijective (fun q : S7 ⧸ K0 => (⟨Quotient.liftOn' q conjK (fun a b h =>
        (conjK_eq a b).mpr (QuotientGroup.leftRel_apply.mp h)), by
          induction q using Quotient.inductionOn' with
          | h a => exact ⟨a, rfl⟩⟩ : {H : Subgroup S7 // ∃ g, H = conjK g}))
      (by
        constructor
        · intro p q h
          induction p using Quotient.inductionOn' with
          | h a =>
            induction q using Quotient.inductionOn' with
            | h b =>
              exact QuotientGroup.eq.mpr ((conjK_eq a b).mp (congrArg Subtype.val h))
        · rintro ⟨H, g, rfl⟩
          exact ⟨QuotientGroup.mk g, rfl⟩)).symm
  rw [Nat.card_congr e]
  change K0.index = 30
  have m := K0.card_mul_index
  rw [cardK0, Nat.card_perm, Nat.card_fin, show Nat.factorial 7 = 5040 by decide] at m
  omega

lemma classA7 (g : S7) :
    Nat.card {H : Subgroup S7 // ∃ a ∈ A7, H = (conjK g).map (MulAut.conj a).toMonoidHom} = 15 := by
  have m : ∀ a : A7, stabilizer A7 (g • std) =
      (conjK g).subgroupOf A7 := by
    intro _
    unfold conjK
    rw [← stab_conj]; rfl
  have f : {H : Subgroup S7 // ∃ a ∈ A7, H = (conjK g).map (MulAut.conj a).toMonoidHom} ≃
      orbit A7 (g • std) := by
    refine (Equiv.ofBijective (fun L : orbit A7 (g • std) =>
      (⟨stabilizer S7 L.val, by
        obtain ⟨a, ha⟩ := L.property
        refine ⟨a.val, a.property, ?_⟩
        rw [← ha, conjK_mul]
        change stabilizer S7 (a.val • g • std) = _
        rw [← mul_smul, stab_conj]
        rfl⟩ : {H : Subgroup S7 // ∃ a ∈ A7, H = (conjK g).map (MulAut.conj a).toMonoidHom}))
      ⟨?_, ?_⟩).symm
    · rintro ⟨L, a, rfl⟩ ⟨M, b, rfl⟩ h
      apply Subtype.ext
      have h' : stabilizer S7 (a.val • g • std) = stabilizer S7 (b.val • g • std) :=
        congrArg Subtype.val h
      rw [← mul_smul, ← mul_smul, stab_conj, stab_conj] at h'
      have k := (conjK_eq _ _).mp h'
      change a.val • g • std = b.val • g • std
      rw [← mul_smul, ← mul_smul]
      have := mem_stabilizer_iff.mp k
      rw [mul_smul, inv_smul_eq_iff] at this
      exact this.symm
    · rintro ⟨H, a, ha, rfl⟩
      refine ⟨⟨a • g • std, ⟨⟨a, ha⟩, rfl⟩⟩, Subtype.ext ?_⟩
      change stabilizer S7 (a • g • std) = _
      rw [← mul_smul, stab_conj]
      exact (conjK_mul a g).symm
  rw [Nat.card_congr f, Nat.card_coe_set_eq]
  exact orbitA7 _ (plane_smul g std_plane)

/-- `x.grp.linear.projective-space.19.solution`. -/
theorem planeStructures :
    (∀ (X : Type) [Fintype X] [DecidableEq X], Fintype.card X = 7 →
      ∀ L : Finset (Finset X), IsPlane L →
        ∃ β : X ≃ Plane.P, ∀ s : Finset X, s ∈ L ↔ Plane.Line (β '' (s : Set X))) ∧
    Nat.card {L : Finset (Finset (Fin 7)) // IsPlane L} = 30 ∧
    (∀ L0 : Finset (Finset (Fin 7)), IsPlane L0 →
      let K := stabilizer S7 L0
      Subgroup.normalizer (K : Set S7) = K ∧
      Nat.card {H : Subgroup S7 // ∃ g : S7, H = K.map (MulAut.conj g).toMonoidHom} = 30 ∧
      Nat.card K = 168 ∧ K ≤ alternatingGroup (Fin 7) ∧
      (∀ g : S7, Nat.card {H : Subgroup S7 //
        ∃ a ∈ alternatingGroup (Fin 7),
          H = (K.map (MulAut.conj g).toMonoidHom).map (MulAut.conj a).toMonoidHom} = 15) ∧
      (∃ s : S7, ∀ a ∈ alternatingGroup (Fin 7),
        K.map (MulAut.conj s).toMonoidHom ≠ K.map (MulAut.conj a).toMonoidHom) ∧
      ∀ L : Finset (Finset (Fin 7)), IsPlane L → (orbit (alternatingGroup (Fin 7)) L).ncard = 15) := by
  refine ⟨fun X _ _ h L hL => to_fano h L hL, planes_count, fun L0 hL0 => ?_⟩
  intro K
  obtain ⟨g0, hg0⟩ := (planes_orbit L0).mp hL0
  have KK : K = conjK g0 := by
    change stabilizer S7 L0 = _
    rw [← hg0]; exact stab_conj g0
  have map : ∀ g : S7, K.map (MulAut.conj g).toMonoidHom = conjK (g * g0) := by
    intro g; rw [KK, conjK_mul]
  have even : K ≤ A7 := KK ▸ conj_even g0
  have card : Nat.card K = 168 := by
    rw [KK]
    exact (Nat.card_congr ((MulAut.conj g0).subgroupMap K0).toEquiv).symm.trans cardK0
  refine ⟨?_, ?_, card, even, ?_, ?_, orbitA7⟩
  · refine le_antisymm (fun s hs => ?_) Subgroup.le_normalizer
    have e : conjK (s * g0) = conjK g0 := by
      rw [← map, ← KK]
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact (Subgroup.mem_normalizer_iff.mp hs k).mp hk
      · intro hx
        refine ⟨s⁻¹ * x * s, ?_, ?_⟩
        · exact (Subgroup.mem_normalizer_iff.mp hs (s⁻¹ * x * s)).mpr (by
            have e : s * (s⁻¹ * x * s) * s⁻¹ = x := by group
            rw [e]; exact hx)
        · change s * (s⁻¹ * x * s) * s⁻¹ = x
          group
    have k := (conjK_eq _ _).mp e.symm
    rw [KK]
    refine ⟨g0⁻¹ * s * g0, by rwa [mul_assoc], ?_⟩
    change g0 * (g0⁻¹ * s * g0) * g0⁻¹ = s
    group
  · have : ∀ H : Subgroup S7, (∃ g : S7, H = K.map (MulAut.conj g).toMonoidHom) ↔
        ∃ g, H = conjK g := by
      intro H
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨_, map g⟩
      · rintro ⟨g, rfl⟩
        exact ⟨g * g0⁻¹, by rw [map, inv_mul_cancel_right]⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight this)]
    exact conjugates_count
  · intro g
    rw [map]
    exact classA7 _
  · let t : S7 := Equiv.swap 0 1
    have odd : t ∉ A7 := by
      rw [Equiv.Perm.mem_alternatingGroup]
      decide
    refine ⟨g0 * t * g0⁻¹, fun a ha h => odd ?_⟩
    rw [map, map] at h
    have k := K0_even ((conjK_eq _ _).mp h)
    have s1 : Equiv.Perm.sign a = 1 := ha
    rw [Equiv.Perm.mem_alternatingGroup] at k ⊢
    simp only [map_mul, map_inv, s1, one_mul, inv_mul_cancel_right] at k
    have key : ∀ u v : ℤˣ, (u * v)⁻¹ * u = 1 → v = 1 := by decide
    exact key _ _ k

end Nineteen

/-! ### Simple groups `PSL` of small order -/

open Arche.Lessons.Astra.LinearPslSimple1.Orders in
/-- `x.grp.linear.psl-simple.01.solution`. -/
theorem smallPsl :
    (∀ (F : Type) [Field F] [Finite F],
      (Nat.card F = 4 → Nat.card PSL(2, F) = 60) ∧
      (Nat.card F = 5 → Nat.card PSL(2, F) = 60) ∧
      (Nat.card F = 7 → Nat.card PSL(2, F) = 168) ∧
      (Nat.card F = 8 → Nat.card PSL(2, F) = 504) ∧
      (Nat.card F = 9 → Nat.card PSL(2, F) = 360) ∧
      (Nat.card F = 11 → Nat.card PSL(2, F) = 660) ∧
      (Nat.card F = 13 → Nat.card PSL(2, F) = 1092) ∧
      (Nat.card F = 16 → Nat.card PSL(2, F) = 4080) ∧
      (Nat.card F = 17 → Nat.card PSL(2, F) = 2448) ∧
      (Nat.card F = 2 → Nat.card PSL(3, F) = 168) ∧
      (Nat.card F = 3 → Nat.card PSL(3, F) = 5616)) ∧
    (∀ (n : ℕ) (F : Type) [Field F] [Finite F], 2 ≤ n →
      ((IsSimpleGroup PSL(n, F) ∧ Nat.card PSL(n, F) < 2000) ↔
        (n, Nat.card F) ∈
          [(2, 4), (2, 5), (2, 7), (2, 8), (2, 9), (2, 11), (2, 13), (3, 2)])) ∧
    ([(2, 4), (2, 5), (2, 7), (2, 8), (2, 9), (2, 11), (2, 13), (3, 2)].map
      (fun p : ℕ × ℕ => ord p.1 p.2) = [60, 60, 168, 504, 360, 660, 1092, 168]) := by
  refine ⟨fun F _ _ => ?_, fun n F _ _ hn => ?_, by decide +kernel⟩
  · have two : ∀ q m : ℕ, ord 2 q = m → Nat.card F = q → Nat.card PSL(2, F) = m :=
      fun q m h hq => (formula F (le_refl 2)).2.trans (hq ▸ h)
    have three : ∀ q m : ℕ, ord 3 q = m → Nat.card F = q → Nat.card PSL(3, F) = m :=
      fun q m h hq => (formula F (by norm_num : 2 ≤ 3)).2.trans (hq ▸ h)
    exact ⟨two 4 _ (by decide +kernel), two 5 _ (by decide +kernel), two 7 _ (by decide +kernel),
      two 8 _ (by decide +kernel), two 9 _ (by decide +kernel), two 11 _ (by decide +kernel),
      two 13 _ (by decide +kernel), two 16 _ (by decide +kernel), two 17 _ (by decide +kernel),
      three 2 _ (by decide +kernel), three 3 _ (by decide +kernel)⟩
  · rw [and_comm, classify F hn]
    simp only [below, List.mem_cons, List.not_mem_nil, or_false]
    tauto

end Arche.Lessons.Sol.L4.B35
