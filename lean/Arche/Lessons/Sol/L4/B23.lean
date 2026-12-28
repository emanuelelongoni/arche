import Mathlib

/-! Certificates for the worked solutions of exercises 5 to 12 on `GL` and `SL`. -/

namespace Arche.Lessons.Sol.L4.B23

noncomputable section

open Matrix

/-- x.grp.linear.gl-and-sl.05.solution -/
theorem solution05 :
    (∀ n : ℕ, 1 ≤ n →
      (∃ N : Subgroup (GL (Fin n) ℝ), N.Normal ∧
        ∀ A, A ∈ N ↔ A.val.det = 1 ∨ A.val.det = -1) ∧
      (∃ P : Subgroup (GL (Fin n) ℝ), P.Normal ∧ (∀ A, A ∈ P ↔ 0 < A.val.det) ∧ P.index = 2)) ∧
    ¬ (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)).range.Normal := by
  constructor
  · intro n hn
    constructor
    · let f : GL (Fin n) ℝ →* ℝ :=
        (absHom.toMonoidHom).comp ((Units.coeHom ℝ).comp GeneralLinearGroup.det)
      refine ⟨f.ker, inferInstance, fun A => ?_⟩
      change |A.val.det| = 1 ↔ _
      exact abs_eq zero_le_one
    · let P : Subgroup (GL (Fin n) ℝ) := (Units.posSubgroup ℝ).comap GeneralLinearGroup.det
      have hmem : ∀ A, A ∈ P ↔ 0 < A.val.det := fun A => Iff.rfl
      refine ⟨P, inferInstance, hmem, ?_⟩
      haveI : NeZero n := ⟨by omega⟩
      let d : Fin n → ℝ := Function.update (fun _ => 1) 0 (-1)
      have hd : (diagonal d).det = -1 := by
        rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
        simp
      let a : GL (Fin n) ℝ := GeneralLinearGroup.mkOfDetNeZero (diagonal d) (by rw [hd]; norm_num)
      have ha : a.val.det = -1 := hd
      rw [Subgroup.index_eq_two_iff]
      refine ⟨a, fun b => ?_⟩
      have hb : b.val.det ≠ 0 := (GeneralLinearGroup.det b).ne_zero
      have hm : (b * a).val.det = -b.val.det := by
        rw [Units.val_mul, det_mul, ha, mul_neg_one]
      rw [hmem, hmem, hm, neg_pos]
      rcases lt_or_gt_of_ne hb with h | h
      · exact Or.inl ⟨h, not_lt.mpr h.le⟩
      · exact Or.inr ⟨h, not_lt.mpr h.le⟩
  · intro hN
    let h : SpecialLinearGroup (Fin 2) ℝ := ⟨!![1/2, 0; 0, 2], by simp [det_fin_two]⟩
    let e : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩
    obtain ⟨c, hc⟩ := hN.conj_mem _ ⟨e, rfl⟩ h
    have hc' : SpecialLinearGroup.map (Int.castRingHom ℝ) c * h =
        h * SpecialLinearGroup.map (Int.castRingHom ℝ) e := by
      rw [hc]; group
    have := congrArg (fun M : SpecialLinearGroup (Fin 2) ℝ => M.val 0 1) hc'
    have e1 : ∀ a b : SpecialLinearGroup (Fin 2) ℝ, (a * b).val = a.val * b.val :=
      fun _ _ => rfl
    have e2 : (SpecialLinearGroup.map (Int.castRingHom ℝ) c).val =
        (Int.castRingHom ℝ).mapMatrix c.val := rfl
    have e3 : (SpecialLinearGroup.map (Int.castRingHom ℝ) e).val = !![1, 1; 0, 1] := by
      change (Int.castRingHom ℝ).mapMatrix !![1, 1; 0, 1] = _
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have e4 : h.val = !![1/2, 0; 0, 2] := rfl
    rw [e1, e1, e2, e3, e4] at this
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    have h4 : (4 * c.val 0 1 : ℤ) = 1 := by
      have : (4 : ℝ) * (c.val 0 1 : ℝ) = 1 := by linarith
      exact_mod_cast this
    omega

/-! ### Exercise 6 -/

lemma mem_centralizer_diagonal {F : Type*} [Field F] {n : ℕ} (d : Fin n → F)
    (Δ : GL (Fin n) F) (hΔ : Δ.val = diagonal d) (A : GL (Fin n) F) :
    A ∈ Subgroup.centralizer {Δ} ↔ ∀ i j, A.val i j * (d j - d i) = 0 := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  change A * Δ = Δ * A ↔ _
  rw [Units.ext_iff, Units.val_mul, Units.val_mul, hΔ,
    ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [mul_diagonal, diagonal_mul, mul_sub, sub_eq_zero, mul_comm (d i)]

section Blocks

variable {F : Type*} [Field F]

/-- The block diagonal matrix with blocks of sizes `a` and `b`. -/
def bl {a b : ℕ} : Matrix (Fin a) (Fin a) F × Matrix (Fin b) (Fin b) F →*
    Matrix (Fin (a + b)) (Fin (a + b)) F where
  toFun p := reindex finSumFinEquiv finSumFinEquiv (fromBlocks p.1 0 0 p.2)
  map_one' := by simp [fromBlocks_one]
  map_mul' p q := by
    simp only [reindex_apply, Prod.fst_mul, Prod.snd_mul]
    rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp

lemma bl_det {a b : ℕ} (p : Matrix (Fin a) (Fin a) F × Matrix (Fin b) (Fin b) F) :
    (bl p).det = p.1.det * p.2.det := by
  change (reindex finSumFinEquiv finSumFinEquiv (fromBlocks p.1 0 0 p.2)).det = _
  rw [det_reindex_self, det_fromBlocks_zero₂₁]

lemma bl_injective {a b : ℕ} : Function.Injective (bl (F := F) (a := a) (b := b)) := by
  intro p q h
  have h' := (reindex finSumFinEquiv finSumFinEquiv).injective h
  rw [fromBlocks_inj] at h'
  exact Prod.ext h'.1 h'.2.2.2

end Blocks

/-- The centraliser of `diag(1,1,c)` is `GL_2 × GL_1`. -/
lemma centraliser_blocks {F : Type*} [Field F] (c : F) (hc : c ≠ 1) (Δ : GL (Fin 3) F)
    (hΔ : Δ.val = diagonal ![1, 1, c]) :
    (∀ A : GL (Fin 3) F, A ∈ Subgroup.centralizer {Δ} ↔
      A.val 0 2 = 0 ∧ A.val 1 2 = 0 ∧ A.val 2 0 = 0 ∧ A.val 2 1 = 0) ∧
    Nonempty (GL (Fin 2) F × Fˣ ≃* Subgroup.centralizer {Δ}) := by
  have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr hc
  have hc2 : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  have mem : ∀ A : GL (Fin 3) F, A ∈ Subgroup.centralizer {Δ} ↔
      A.val 0 2 = 0 ∧ A.val 1 2 = 0 ∧ A.val 2 0 = 0 ∧ A.val 2 1 = 0 := by
    intro A
    rw [mem_centralizer_diagonal _ Δ hΔ]
    simp [Fin.forall_fin_succ, hc1, hc2]
  refine ⟨mem, ?_⟩
  let u : Fˣ →* GL (Fin 1) F := Units.map (scalar (Fin 1)).toMonoidHom
  let f : GL (Fin 2) F × Fˣ →* GL (Fin 3) F :=
    (Units.map (bl (F := F) (a := 2) (b := 1))).comp
      (MulEquiv.prodUnits.symm.toMonoidHom.comp
        ((MonoidHom.id (GL (Fin 2) F)).prodMap u))
  have fval : ∀ p, (f p).val = bl (p.1.val, scalar (Fin 1) (p.2 : F)) := fun p => rfl
  have e00 : (finSumFinEquiv.symm (0 : Fin (2+1))) = Sum.inl 0 := by decide
  have e01 : (finSumFinEquiv.symm (1 : Fin (2+1))) = Sum.inl 1 := by decide
  have e02 : (finSumFinEquiv.symm (2 : Fin (2+1))) = Sum.inr 0 := by decide
  have finj : Function.Injective f := by
    intro p q h
    have h1 : bl (p.1.val, scalar (Fin 1) (p.2 : F)) = bl (q.1.val, scalar (Fin 1) (q.2 : F)) := by
      rw [← fval, ← fval, h]
    have h2 := bl_injective h1
    rw [Prod.mk.injEq] at h2
    refine Prod.ext (Units.ext h2.1) (Units.ext ?_)
    have := congrFun (congrFun h2.2 0) 0
    simpa using this
  have frange : f.range = Subgroup.centralizer {Δ} := by
    ext A
    constructor
    · rintro ⟨p, rfl⟩
      rw [mem]
      have key : ∀ i j : Fin (2+1), (f p).val i j =
          fromBlocks p.1.val 0 0 (scalar (Fin 1) (p.2 : F))
            (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := fun i j => rfl
      refine ⟨(key 0 2).trans ?_, (key 1 2).trans ?_, (key 2 0).trans ?_, (key 2 1).trans ?_⟩ <;>
        simp only [e00, e01, e02] <;> rfl
    · intro hA
      obtain ⟨h02, h12, h20, h21⟩ := (mem A).1 hA
      let B : Matrix (Fin 2) (Fin 2) F := !![A.val 0 0, A.val 0 1; A.val 1 0, A.val 1 1]
      let d : F := A.val 2 2
      have hA' : A.val = bl (B, scalar (Fin 1) d) := by
        ext i j
        have key : ∀ i j : Fin (2+1), bl (B, scalar (Fin 1) d) i j =
            fromBlocks B 0 0 (scalar (Fin 1) d)
              (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := fun i j => rfl
        refine Eq.trans ?_ (key i j).symm
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e00, e01, e02] <;>
          simp [B, d, h02, h12, h20, h21]
      have hdet : B.det * d ≠ 0 := by
        have := (GeneralLinearGroup.det A).ne_zero
        change A.val.det ≠ 0 at this
        rw [hA', bl_det] at this
        simpa [det_fin_one] using this
      obtain ⟨hB, hd⟩ := mul_ne_zero_iff.1 hdet
      refine ⟨(GeneralLinearGroup.mkOfDetNeZero B hB, Units.mk0 d hd), ?_⟩
      apply Units.ext
      rw [fval, hA']
      rfl
  exact ⟨(MonoidHom.ofInjective finj).trans (MulEquiv.subgroupCongr frange)⟩

/-- x.grp.linear.gl-and-sl.06.solution -/
theorem solution06 :
    (∀ (F : Type*) [Field F] (n : ℕ) (d : Fin n → F), Function.Injective d →
      ∀ Δ : GL (Fin n) F, Δ.val = diagonal d → ∀ A : GL (Fin n) F,
        A ∈ Subgroup.centralizer {Δ} ↔ ∀ i j, i ≠ j → A.val i j = 0) ∧
    (∀ Δ : GL (Fin 3) ℝ, Δ.val = diagonal ![1, 1, 2] →
      (∀ A : GL (Fin 3) ℝ, A ∈ Subgroup.centralizer {Δ} ↔
        A.val 0 2 = 0 ∧ A.val 1 2 = 0 ∧ A.val 2 0 = 0 ∧ A.val 2 1 = 0) ∧
      Nonempty (Subgroup.centralizer {Δ} ≃* GL (Fin 2) ℝ × ℝˣ)) ∧
    (∀ Δ : GL (Fin 3) (ZMod 3), Δ.val = diagonal ![1, 1, 2] →
      Nat.card (Subgroup.centralizer {Δ}) = 96) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ n d hd Δ hΔ A
    rw [mem_centralizer_diagonal d Δ hΔ]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    constructor
    · intro h hij
      exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.mpr fun e => hij (hd e).symm)
    · intro h
      by_cases hij : i = j
      · simp [hij]
      · simp [h hij]
  · intro Δ hΔ
    obtain ⟨h1, ⟨e⟩⟩ := centraliser_blocks (2 : ℝ) (by norm_num) Δ hΔ
    exact ⟨h1, ⟨e.symm⟩⟩
  · intro Δ hΔ
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    obtain ⟨_, ⟨e⟩⟩ := centraliser_blocks (2 : ZMod 3) h21 Δ hΔ
    rw [← Nat.card_congr e.toEquiv, Nat.card_prod, card_GL_field, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
    simp [Fin.prod_univ_two]
    decide

/-! ### Exercise 7 -/

/-- `SL_n(F)` inside `GL_n(F)`. -/
def S (n : ℕ) (F : Type*) [Field F] : Subgroup (GL (Fin n) F) :=
  (SpecialLinearGroup.toGL (n := Fin n) (R := F)).range

/-- The group of non-zero scalar matrices. -/
def Z (n : ℕ) (F : Type*) [Field F] : Subgroup (GL (Fin n) F) :=
  (Units.map (scalar (Fin n) : F →+* Matrix (Fin n) (Fin n) F).toMonoidHom).range

lemma mem_S {n : ℕ} {F : Type*} [Field F] (A : GL (Fin n) F) : A ∈ S n F ↔ A.val.det = 1 := by
  constructor
  · rintro ⟨B, rfl⟩; exact B.2
  · intro h; exact ⟨⟨A.val, h⟩, Units.ext rfl⟩

lemma mem_Z {n : ℕ} {F : Type*} [Field F] (A : GL (Fin n) F) :
    A ∈ Z n F ↔ ∃ c : Fˣ, A.val = scalar (Fin n) (c : F) := by
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, h⟩; exact ⟨c, Units.ext h.symm⟩

lemma normal_S (n : ℕ) (F : Type*) [Field F] : (S n F).Normal := by
  have : S n F = (GeneralLinearGroup.det (n := Fin n) (R := F)).ker := by
    ext A
    rw [mem_S, MonoidHom.mem_ker, Units.ext_iff]
    rfl
  rw [this]; infer_instance

lemma normal_Z (n : ℕ) (F : Type*) [Field F] : (Z n F).Normal := by
  constructor
  intro z hz g
  have : g * z * g⁻¹ = z := by
    obtain ⟨c, hc⟩ := (mem_Z z).1 hz
    have h : g * z = z * g := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hc]
      exact (scalar_commute (c : F) (fun _ => Commute.all _ _) g.val).eq.symm
    rw [h, mul_inv_cancel_right]
  rw [this]; exact hz

lemma det_scalar_fin {n : ℕ} {F : Type*} [Field F] (c : F) :
    (scalar (Fin n) c).det = c ^ n := by
  simp [scalar_apply, det_diagonal]

/-- The two conditions in terms of `n`-th roots and `n`-th powers. -/
lemma product_iff (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    (S n F ⊓ Z n F = ⊥ ∧ ∀ g : GL (Fin n) F, ∃ s ∈ S n F, ∃ z ∈ Z n F, g = s * z) ↔
      (∀ c : Fˣ, c ^ n = 1 → c = 1) ∧ (∀ d : Fˣ, ∃ c : Fˣ, c ^ n = d) := by
  haveI : NeZero n := ⟨by omega⟩
  let sc : Fˣ →* GL (Fin n) F :=
    Units.map (scalar (Fin n) : F →+* Matrix (Fin n) (Fin n) F).toMonoidHom
  have scZ : ∀ c, sc c ∈ Z n F := fun c => ⟨c, rfl⟩
  have scdet : ∀ c : Fˣ, (sc c).val.det = (c : F) ^ n := fun c => det_scalar_fin (c : F)
  have key : (∀ g : GL (Fin n) F, ∃ s ∈ S n F, ∃ z ∈ Z n F, g = s * z) ↔
      (∀ d : Fˣ, ∃ c : Fˣ, c ^ n = d) := by
    constructor
    · intro h d
      let e : Fin n → F := Function.update (fun _ => 1) 0 (d : F)
      have he : (diagonal e).det = d := by
        rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
        simp
      obtain ⟨s, hs, z, ⟨c, rfl⟩, hg⟩ :=
        h (GeneralLinearGroup.mkOfDetNeZero (diagonal e) (by rw [he]; exact d.ne_zero))
      refine ⟨c, Units.ext ?_⟩
      have := congrArg (fun A : GL (Fin n) F => A.val.det) hg
      simp only [Units.val_mul, det_mul, (mem_S s).1 hs, one_mul] at this
      rw [Units.val_pow_eq_pow_val, ← scdet c, ← he]
      exact this.symm
    · intro h g
      obtain ⟨c, hc⟩ := h (GeneralLinearGroup.det g)
      refine ⟨g * (sc c)⁻¹, ?_, sc c, scZ c, (inv_mul_cancel_right _ _).symm⟩
      rw [mem_S]
      have h1 : (g * (sc c)⁻¹).val.det * (sc c).val.det = g.val.det := by
        rw [← det_mul, ← Units.val_mul, inv_mul_cancel_right]
      have h2 : (sc c).val.det = g.val.det := by
        rw [scdet, ← Units.val_pow_eq_pow_val, hc]; rfl
      rw [h2] at h1
      have h3 : g.val.det ≠ 0 := (GeneralLinearGroup.det g).ne_zero
      exact mul_right_cancel₀ h3 (h1.trans (one_mul _).symm)
  have inj : ∀ c : Fˣ, sc c = 1 → c = 1 := by
    intro c h
    apply Units.ext
    have := congrArg (fun A : GL (Fin n) F => A.val 0 0) h
    simpa [sc, scalar_apply] using this
  have dis : S n F ⊓ Z n F = ⊥ ↔ ∀ c : Fˣ, c ^ n = 1 → c = 1 := by
    rw [Subgroup.eq_bot_iff_forall]
    constructor
    · intro h c hc
      refine inj c (h _ ⟨(mem_S _).2 ?_, scZ c⟩)
      rw [scdet, ← Units.val_pow_eq_pow_val, hc, Units.val_one]
    · rintro h x ⟨hx, c, rfl⟩
      have : c ^ n = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one, ← scdet c]
        exact (mem_S _).1 hx
      rw [h c this, map_one]
  rw [dis, key]

/-- x.grp.linear.gl-and-sl.07.solution -/
theorem solution07 :
    (¬ ∀ (F : Type) [Field F] (n : ℕ), 1 ≤ n → (S n F).Normal ∧ (Z n F).Normal ∧
      S n F ⊓ Z n F = ⊥ ∧ ∀ g : GL (Fin n) F, ∃ s ∈ S n F, ∃ z ∈ Z n F, g = s * z) ∧
    (∀ (F : Type*) [Field F] (n : ℕ), (S n F).Normal ∧ (Z n F).Normal) ∧
    (∃ m d : GL (Fin 2) (ZMod 3), m.val = -1 ∧ m ∈ S 2 (ZMod 3) ⊓ Z 2 (ZMod 3) ∧ m ≠ 1 ∧
      d.val = diagonal ![2, 1] ∧ ¬ ∃ s ∈ S 2 (ZMod 3), ∃ z ∈ Z 2 (ZMod 3), d = s * z) ∧
    (∃ m d : GL (Fin 2) ℝ, m.val = -1 ∧ m ∈ S 2 ℝ ⊓ Z 2 ℝ ∧ m ≠ 1 ∧
      d.val = diagonal ![-1, 1] ∧ ¬ ∃ s ∈ S 2 ℝ, ∃ z ∈ Z 2 ℝ, d = s * z) ∧
    (∀ (F : Type*) [Field F], S 1 F = ⊥ ∧ Z 1 F = ⊤ ∧ S 1 F ⊓ Z 1 F = ⊥ ∧
      ∀ g : GL (Fin 1) F, ∃ s ∈ S 1 F, ∃ z ∈ Z 1 F, g = s * z) ∧
    (S 3 ℝ ⊓ Z 3 ℝ = ⊥ ∧ ∀ g : GL (Fin 3) ℝ, ∃ s ∈ S 3 ℝ, ∃ z ∈ Z 3 ℝ, g = s * z) ∧
    (∀ (F : Type*) [Field F] (n : ℕ), 1 ≤ n →
      ((S n F ⊓ Z n F = ⊥ ∧ ∀ g : GL (Fin n) F, ∃ s ∈ S n F, ∃ z ∈ Z n F, g = s * z) ↔
        (∀ c : Fˣ, c ^ n = 1 → c = 1) ∧ (∀ d : Fˣ, ∃ c : Fˣ, c ^ n = d))) := by
  have witness : ∀ (F : Type) [Field F] (a : F), a ≠ 0 → (-1 : F) ≠ 1 → (∀ c : F, c ^ 2 ≠ a) →
      ∃ m d : GL (Fin 2) F, m.val = -1 ∧ m ∈ S 2 F ⊓ Z 2 F ∧ m ≠ 1 ∧
      d.val = diagonal ![a, 1] ∧ ¬ ∃ s ∈ S 2 F, ∃ z ∈ Z 2 F, d = s * z := by
    intro F _ a ha h1 hsq
    have hd : (diagonal ![a, 1]).det = a := by simp [det_diagonal, Fin.prod_univ_two]
    refine ⟨-1, GeneralLinearGroup.mkOfDetNeZero (diagonal ![a, 1]) (by rw [hd]; exact ha),
      by simp, ⟨?_, ?_⟩, ?_, rfl, ?_⟩
    · exact (mem_S _).2 (by simp [det_neg])
    · exact (mem_Z _).2 ⟨-1, by
        ext i j
        by_cases h : i = j <;> simp [h, scalar_apply]⟩
    · intro h
      have := congrArg (fun A : GL (Fin 2) F => A.val 0 0) h
      exact h1 (by simpa using this)
    · rintro ⟨s, hs, z, hz, h⟩
      obtain ⟨c, hc⟩ := (mem_Z z).1 hz
      have := congrArg (fun A : GL (Fin 2) F => A.val.det) h
      simp only [Units.val_mul, det_mul, (mem_S s).1 hs, one_mul] at this
      rw [hc, det_scalar_fin] at this
      exact hsq _ (this.symm.trans hd)
  have c1 : (2 : ZMod 3) ≠ 0 := by decide
  have c2 : (-1 : ZMod 3) ≠ 1 := by decide
  have c3 : ∀ c : ZMod 3, c ^ 2 ≠ 2 := by decide
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have w3 := witness (ZMod 3) 2 c1 c2 c3
  have wR := witness ℝ (-1) (by norm_num) (by norm_num)
    (fun c h => by nlinarith [sq_nonneg c])
  refine ⟨?_, fun F _ n => ⟨normal_S n F, normal_Z n F⟩, w3, wR, ?_, ?_,
    fun F _ n hn => product_iff F n hn⟩
  · intro h
    obtain ⟨_, _, h3, _⟩ := h (ZMod 3) 2 (by norm_num)
    obtain ⟨m, _, _, hm, hm1, _⟩ := w3
    rw [h3, Subgroup.mem_bot] at hm
    exact hm1 hm
  · intro F _
    have h := (product_iff F 1 le_rfl).2
      ⟨fun c hc => by simpa using hc, fun d => ⟨d, pow_one d⟩⟩
    refine ⟨?_, ?_, h.1, h.2⟩
    · rw [Subgroup.eq_bot_iff_forall]
      intro x hx
      rw [mem_S, det_fin_one] at hx
      apply Units.ext
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hx]
      simp
    · rw [eq_top_iff]
      intro x _
      rw [mem_Z]
      have hx : x.val.det ≠ 0 := (GeneralLinearGroup.det x).ne_zero
      rw [det_fin_one] at hx
      refine ⟨Units.mk0 _ hx, ?_⟩
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [scalar_apply]
  · have odd3 : Odd 3 := by decide
    refine (product_iff ℝ 3 (by norm_num)).2 ⟨fun c hc => ?_, fun d => ?_⟩
    · apply Units.ext
      have : (c : ℝ) ^ 3 = 1 ^ 3 := by
        rw [one_pow, ← Units.val_pow_eq_pow_val, hc, Units.val_one]
      exact odd3.pow_injective this
    · have : ∃ r : ℝ, r ^ 3 = d := by
        have hr : ∀ x : ℝ, 0 ≤ x → (x ^ ((3 : ℕ) : ℝ)⁻¹) ^ 3 = x := fun x hx =>
          Real.rpow_inv_natCast_pow hx (by norm_num)
        rcases le_total 0 (d : ℝ) with h | h
        · exact ⟨_, hr _ h⟩
        · refine ⟨-((-(d : ℝ)) ^ ((3 : ℕ) : ℝ)⁻¹), ?_⟩
          rw [odd3.neg_pow, hr _ (neg_nonneg.2 h), neg_neg]
      obtain ⟨r, hr⟩ := this
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact d.ne_zero (by rw [← hr]; norm_num)
      exact ⟨Units.mk0 r hr0, Units.ext (by simpa using hr)⟩

/-! ### Exercise 8 -/

section Flags

variable (F : Type*) [Field F] (n : ℕ)

/-- Complete flags `W_1 ⊂ ... ⊂ W_{n-1}`, indexed from `0`. -/
def Flag8 : Type _ :=
  {W : Fin (n - 1) → Submodule F (Fin n → F) //
    Monotone W ∧ ∀ k, Module.finrank F (W k) = k.val + 1}

variable {F n}

/-- The image of a subspace under an invertible matrix. -/
def img (g : GL (Fin n) F) (W : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  W.map (toLinearEquiv' g.val g.invertible).toLinearMap

lemma img_apply (g : GL (Fin n) F) (v : Fin n → F) :
    (toLinearEquiv' g.val g.invertible).toLinearMap v = g.val *ᵥ v := rfl

lemma img_finrank (g : GL (Fin n) F) (W : Submodule F (Fin n → F)) :
    Module.finrank F (img g W) = Module.finrank F W :=
  LinearEquiv.finrank_map_eq _ _

lemma img_one (W : Submodule F (Fin n → F)) : img 1 W = W := by
  ext v
  simp [img, Submodule.mem_map, img_apply]

lemma img_mul (g h : GL (Fin n) F) (W : Submodule F (Fin n → F)) :
    img (g * h) W = img g (img h W) := by
  unfold img
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro v
  change (g * h).val *ᵥ v = g.val *ᵥ (h.val *ᵥ v)
  rw [Units.val_mul, mulVec_mulVec]

instance : MulAction (GL (Fin n) F) (Flag8 F n) where
  smul g W := ⟨fun k => img g (W.1 k), fun _ _ h => Submodule.map_mono (W.2.1 h),
    fun k => (img_finrank g _).trans (W.2.2 k)⟩
  one_smul W := Subtype.ext (funext fun k => img_one _)
  mul_smul g h W := Subtype.ext (funext fun k => img_mul g h _)

/-- The span of the standard basis vectors with index in `s`. -/
def E (s : Set (Fin n)) : Submodule F (Fin n → F) :=
  Submodule.span F (Pi.basisFun F (Fin n) '' s)

lemma mem_E (s : Set (Fin n)) (v : Fin n → F) : v ∈ E s ↔ ∀ i, v i ≠ 0 → i ∈ s := by
  rw [E, Module.Basis.mem_span_image]
  simp [Set.subset_def]

lemma finrank_E (s : Finset (Fin n)) :
    Module.finrank F (E (F := F) (s : Set (Fin n))) = s.card := by
  have h := finrank_span_eq_card (R := F)
    ((Pi.basisFun F (Fin n)).linearIndependent.comp ((↑) : s → Fin n) Subtype.val_injective)
  rw [Fintype.card_coe, Set.range_comp, Subtype.range_coe_subtype] at h
  exact h

lemma img_E_le (g : GL (Fin n) F) (s : Set (Fin n)) :
    img g (E s) ≤ E s ↔ ∀ j ∈ s, ∀ i ∉ s, g.val i j = 0 := by
  have col : ∀ j, g.val *ᵥ (Pi.basisFun F (Fin n) j) = fun i => g.val i j := fun j => by
    rw [Pi.basisFun_apply, mulVec_single_one]; rfl
  unfold img
  conv_lhs => arg 1; rw [E, Submodule.map_span]
  rw [Submodule.span_le]
  simp only [Set.subset_def, Set.forall_mem_image, SetLike.mem_coe, img_apply, col, mem_E]
  refine forall₂_congr fun j _ => forall_congr' fun i => ?_
  exact ⟨fun h hi => by_contra fun hne => hi (h hne), fun h hne => by_contra fun hi => hne (h hi)⟩

/-- The `k`-th index set of the standard flag. -/
def low (k : Fin (n - 1)) : Finset (Fin n) := Finset.Iic ⟨k.val, by omega⟩

/-- The `k`-th index set of the opposite flag. -/
def high (k : Fin (n - 1)) : Finset (Fin n) := (low k).map Fin.revPerm.toEmbedding

lemma mem_low (k : Fin (n - 1)) (j : Fin n) : j ∈ low k ↔ j.val ≤ k.val := by
  simp [low, Fin.le_def]

lemma mem_high (k : Fin (n - 1)) (j : Fin n) : j ∈ high k ↔ j.rev.val ≤ k.val := by
  rw [← mem_low]
  simp [high, Finset.mem_map_equiv]

lemma card_low (k : Fin (n - 1)) : (low k).card = k.val + 1 := by simp [low]

lemma card_high (k : Fin (n - 1)) : (high k).card = k.val + 1 := by
  rw [high, Finset.card_map, card_low]

lemma E_mono {s t : Finset (Fin n)} (h : s ⊆ t) :
    E (F := F) (s : Set (Fin n)) ≤ E (t : Set (Fin n)) :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 h))

lemma low_mono {a b : Fin (n - 1)} (h : a ≤ b) : low a ⊆ low b := fun j hj => by
  have h' : a.val ≤ b.val := h
  rw [mem_low] at hj ⊢
  omega

lemma high_mono {a b : Fin (n - 1)} (h : a ≤ b) : high a ⊆ high b :=
  Finset.map_subset_map.2 (low_mono h)

def std : Flag8 F n :=
  ⟨fun k => E (low k : Set (Fin n)), fun _ _ h => E_mono (low_mono h),
    fun k => (finrank_E (low k)).trans (card_low k)⟩

def opp : Flag8 F n :=
  ⟨fun k => E (high k : Set (Fin n)), fun _ _ h => E_mono (high_mono h),
    fun k => (finrank_E (high k)).trans (card_high k)⟩

lemma std_val (k : Fin (n - 1)) :
    (std : Flag8 F n).1 k = E (F := F) (low k : Set (Fin n)) := rfl

lemma opp_val (k : Fin (n - 1)) :
    (opp : Flag8 F n).1 k = E (F := F) (high k : Set (Fin n)) := rfl

lemma mem_stab (g : GL (Fin n) F) (W : Flag8 F n) :
    g ∈ MulAction.stabilizer (GL (Fin n) F) W ↔ ∀ k, img g (W.1 k) ≤ W.1 k := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h k
    have := congrArg (fun V : Flag8 F n => V.1 k) h
    exact le_of_eq this
  · intro h
    refine Subtype.ext (funext fun k => ?_)
    exact Submodule.eq_of_le_of_finrank_eq (h k) (img_finrank g _)

lemma stab_std (g : GL (Fin n) F) :
    g ∈ MulAction.stabilizer (GL (Fin n) F) (std (F := F) (n := n)) ↔
      ∀ i j : Fin n, j < i → g.val i j = 0 := by
  rw [mem_stab]
  simp only [std_val, img_E_le, Finset.mem_coe, mem_low]
  constructor
  · intro h i j hij
    have hij' : j.val < i.val := hij
    exact h ⟨j.val, by omega⟩ j le_rfl i (by simp only; omega)
  · intro h k j hj i hi
    exact h i j (Fin.lt_def.2 (by omega))

lemma stab_opp (g : GL (Fin n) F) :
    g ∈ MulAction.stabilizer (GL (Fin n) F) (opp (F := F) (n := n)) ↔
      ∀ i j : Fin n, i < j → g.val i j = 0 := by
  rw [mem_stab]
  simp only [opp_val, img_E_le, Finset.mem_coe, mem_high]
  constructor
  · intro h i j hij
    have hij' : j.rev.val < i.rev.val := Fin.rev_lt_rev.2 hij
    exact h ⟨j.rev.val, by omega⟩ j le_rfl i (by simp only; omega)
  · intro h k j hj i hi
    exact h i j (Fin.rev_lt_rev.1 (Fin.lt_def.2 (by omega)))

end Flags

/-- x.grp.linear.gl-and-sl.08.solution -/
theorem solution08 (F : Type*) [Field F] (n : ℕ) :
    ∃ (_ : MulAction (GL (Fin n) F) (Flag8 F n)) (V V' : Flag8 F n),
      (∀ (g : GL (Fin n) F) (W : Flag8 F n) (k),
        (g • W).1 k = (W.1 k).map (Matrix.toLin' g.val)) ∧
      (∀ k : Fin (n - 1), V.1 k = Submodule.span F
        ((fun j : Fin n => Pi.single j (1 : F)) '' {j | j.val ≤ k.val})) ∧
      (∀ k : Fin (n - 1), V'.1 k = Submodule.span F
        ((fun j : Fin n => Pi.single j (1 : F)) '' {j | j.rev.val ≤ k.val})) ∧
      (∀ g, g ∈ MulAction.stabilizer (GL (Fin n) F) V ↔
        ∀ i j : Fin n, j < i → g.val i j = 0) ∧
      (∀ g, g ∈ MulAction.stabilizer (GL (Fin n) F) V' ↔
        ∀ i j : Fin n, i < j → g.val i j = 0) ∧
      ∃ w₀ : GL (Fin n) F, (∀ j, w₀.val *ᵥ Pi.single j 1 = Pi.single j.rev 1) ∧
        w₀ • V = V' ∧
        MulAction.stabilizer (GL (Fin n) F) V' =
          (MulAction.stabilizer (GL (Fin n) F) V).map (MulAut.conj w₀).toMonoidHom := by
  have basis : (fun j : Fin n => Pi.single j (1 : F)) = Pi.basisFun F (Fin n) := by
    funext j; rw [Pi.basisFun_apply]
  let P : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => if i = j.rev then 1 else 0
  have hP : ∀ j, P *ᵥ Pi.single j 1 = Pi.single j.rev 1 := by
    intro j
    rw [mulVec_single_one]
    funext i
    simp [P, Pi.single_apply]
  have hPP : P * P = 1 := by
    apply Matrix.toLin'.injective
    apply (Pi.basisFun F (Fin n)).ext
    intro j
    rw [Pi.basisFun_apply, toLin'_apply, toLin'_apply, ← mulVec_mulVec, hP, hP,
      Fin.rev_rev, one_mulVec]
  let w : GL (Fin n) F := ⟨P, P, hPP, hPP⟩
  have hw : w • (std (F := F) (n := n)) = opp := by
    refine Subtype.ext (funext fun k => ?_)
    change img w (E (low k : Set (Fin n))) = E (high k : Set (Fin n))
    unfold img E
    rw [Submodule.map_span, ← Set.image_comp]
    congr 1
    have : ∀ j, ((toLinearEquiv' w.val w.invertible).toLinearMap ∘ Pi.basisFun F (Fin n)) j =
        Pi.basisFun F (Fin n) j.rev := fun j => by
      rw [Function.comp_apply, img_apply, Pi.basisFun_apply, Pi.basisFun_apply]
      exact hP j
    rw [funext this]
    have hs : ((high k : Finset (Fin n)) : Set (Fin n)) = Fin.rev '' (low k : Set (Fin n)) := by
      rw [high, Finset.coe_map]; rfl
    rw [hs, Set.image_image]
  refine ⟨inferInstance, std, opp, fun g W k => rfl, fun k => ?_, fun k => ?_, stab_std, stab_opp,
    w, hP, hw, ?_⟩
  · change E (F := F) (low k : Set (Fin n)) = _
    rw [basis, E]
    congr 2
    ext j
    exact mem_low k j
  · change E (F := F) (high k : Set (Fin n)) = _
    rw [basis, E]
    congr 2
    ext j
    exact mem_high k j
  · rw [← hw]
    exact MulAction.stabilizer_smul_eq_stabilizer_map_conj w std

/-! ### Exercise 9 -/

/-- x.grp.linear.gl-and-sl.09.solution -/
theorem solution09 (F : Type*) [Field F] (n : ℕ) :
    (∀ c : GL (Fin n) F →* Fˣ, ∃ f : GL (Fin n) F →* GL (Fin (n + 1)) F,
      Function.Injective f ∧ ∀ A, (f A).val =
        reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks A.val 0 0 (scalar (Fin 1) (c A : F)))) ∧
    (∃ κ : GL (Fin n) F →* SpecialLinearGroup (Fin (n + 1)) F,
      Function.Injective κ ∧ ∀ A, (κ A).val =
        reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks A.val 0 0 (scalar (Fin 1) (A.val.det)⁻¹))) ∧
    (∃ κ : GL (Fin n) F →* SpecialLinearGroup (Fin (1 + n)) F,
      Function.Injective κ ∧ ∀ A, (κ A).val =
        reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks (scalar (Fin 1) (A.val.det)⁻¹) 0 0 A.val)) ∧
    (∀ (H : Type*) [Group H] (f : GL (Fin n) F →* H) (h : H), Function.Injective f →
      Function.Injective ((MulAut.conj h).toMonoidHom.comp f)) := by
  have hdet : ∀ A : GL (Fin n) F, A.val.det ≠ 0 := fun A => (GeneralLinearGroup.det A).ne_zero
  let sc : Fˣ →* Matrix (Fin 1) (Fin 1) F :=
    ((scalar (Fin 1) : F →+* Matrix (Fin 1) (Fin 1) F).toMonoidHom).comp (Units.coeHom F)
  let inc : GL (Fin n) F →* Matrix (Fin n) (Fin n) F := Units.coeHom _
  let di : GL (Fin n) F →* Fˣ := (invMonoidHom (α := Fˣ)).comp GeneralLinearGroup.det
  have di_val : ∀ A, ((di A : Fˣ) : F) = (A.val.det)⁻¹ := fun A => by
    change (((GeneralLinearGroup.det A)⁻¹ : Fˣ) : F) = _
    rw [Units.val_inv_eq_inv_val]; rfl
  refine ⟨fun c => ?_, ?_, ?_, fun H _ f h hf => (MulAut.conj h).injective.comp hf⟩
  · let m : GL (Fin n) F →* Matrix (Fin (n+1)) (Fin (n+1)) F := bl.comp (inc.prod (sc.comp c))
    refine ⟨m.toHomUnits, fun A B h => ?_, fun A => rfl⟩
    have h' : m A = m B := congrArg Units.val h
    exact Units.ext (congrArg Prod.fst (bl_injective h'))
  · let m : GL (Fin n) F →* Matrix (Fin (n+1)) (Fin (n+1)) F := bl.comp (inc.prod (sc.comp di))
    have md : ∀ A, (m A).det = 1 := fun A => by
      change (bl (A.val, scalar (Fin 1) (di A : F))).det = 1
      rw [bl_det, det_scalar_fin, pow_one, di_val, mul_inv_cancel₀ (hdet A)]
    refine ⟨⟨⟨fun A => ⟨m A, md A⟩, Subtype.ext (map_one m)⟩,
      fun A B => Subtype.ext (map_mul m A B)⟩, fun A B h => ?_, fun A => ?_⟩
    · have h' : m A = m B := congrArg Subtype.val h
      exact Units.ext (congrArg Prod.fst (bl_injective h'))
    · change bl (A.val, scalar (Fin 1) (di A : F)) = _
      rw [di_val]; rfl
  · let m : GL (Fin n) F →* Matrix (Fin (1+n)) (Fin (1+n)) F := bl.comp ((sc.comp di).prod inc)
    have md : ∀ A, (m A).det = 1 := fun A => by
      change (bl (scalar (Fin 1) (di A : F), A.val)).det = 1
      rw [bl_det, det_scalar_fin, pow_one, di_val, inv_mul_cancel₀ (hdet A)]
    refine ⟨⟨⟨fun A => ⟨m A, md A⟩, Subtype.ext (map_one m)⟩,
      fun A B => Subtype.ext (map_mul m A B)⟩, fun A B h => ?_, fun A => ?_⟩
    · have h' : m A = m B := congrArg Subtype.val h
      exact Units.ext (congrArg Prod.snd (bl_injective h'))
    · change bl (scalar (Fin 1) (di A : F), A.val) = _
      rw [di_val]; rfl

/-! ### Exercise 10 -/

/-- The matrix with `P_w e_j = e_{w j}`. -/
def Pm (F : Type*) [Field F] {n : ℕ} (w : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if i = w j then 1 else 0

lemma Pm_single (F : Type*) [Field F] {n : ℕ} (w : Equiv.Perm (Fin n)) (j : Fin n) :
    Pm F w *ᵥ Pi.single j 1 = Pi.single (w j) 1 := by
  rw [mulVec_single_one]
  funext i
  simp [Pm, Pi.single_apply]

def Phom (F : Type*) [Field F] (n : ℕ) : Equiv.Perm (Fin n) →* Matrix (Fin n) (Fin n) F where
  toFun := Pm F
  map_one' := by
    ext i j
    simp only [Pm, of_apply, Equiv.Perm.one_apply]
    exact (Matrix.one_apply).symm
  map_mul' w v := by
    apply Matrix.toLin'.injective
    apply (Pi.basisFun F (Fin n)).ext
    intro j
    rw [Pi.basisFun_apply, toLin'_apply, toLin'_apply, ← mulVec_mulVec, Pm_single, Pm_single,
      Pm_single, Equiv.Perm.mul_apply]

lemma Pm_det (F : Type*) [Field F] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (Pm F w).det = ((Equiv.Perm.sign w : ℤ) : F) := by
  have : Pm F w = (w.permMatrix F)ᵀ := by
    ext i j
    simp [Pm, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
  rw [this, det_transpose, det_permutation]

/-- x.grp.linear.gl-and-sl.10.solution -/
theorem solution10 (F : Type*) [Field F] :
    (∀ n : ℕ, ∃ f : Equiv.Perm (Fin n) →* GL (Fin n) F, Function.Injective f ∧
      ∀ w j, (f w).val *ᵥ Pi.single j 1 = Pi.single (w j) 1) ∧
    (∀ (G : Type*) [Group G] [Finite G] (m : ℕ), Nat.card G = m →
      ∃ H : Subgroup (GL (Fin m) F), Nonempty (G ≃* H)) ∧
    (∀ (n : ℕ) (f : Equiv.Perm (Fin n) →* GL (Fin n) F),
      (∀ w j, (f w).val *ᵥ Pi.single j 1 = Pi.single (w j) 1) →
      ∀ w, (f w).val.det = ((Equiv.Perm.sign w : ℤ) : F) ∧
        ((2 : F) = 0 → f w ∈ S n F) ∧
        ((2 : F) ≠ 0 → (f w ∈ S n F ↔ Equiv.Perm.sign w = 1))) := by
  have part_a : ∀ n : ℕ, ∃ f : Equiv.Perm (Fin n) →* GL (Fin n) F, Function.Injective f ∧
      ∀ w j, (f w).val *ᵥ Pi.single j 1 = Pi.single (w j) 1 := by
    intro n
    refine ⟨(Phom F n).toHomUnits, fun w v h => ?_, fun w j => Pm_single F w j⟩
    have h' : Pm F w = Pm F v := congrArg Units.val h
    refine Equiv.ext fun j => ?_
    have := congrArg (fun M => M (w j) j) h'
    by_contra hne
    simp [Pm, hne] at this
  refine ⟨part_a, fun G _ _ m hm => ?_, fun n f hf w => ?_⟩
  · obtain ⟨f, hf, _⟩ := part_a m
    let e : G ≃ Fin m := Finite.equivFinOfCardEq hm
    let g : G →* Equiv.Perm (Fin m) := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G)
    have hg : Function.Injective g :=
      e.permCongrHom.injective.comp MulAction.toPerm_injective
    exact ⟨(f.comp g).range, ⟨MonoidHom.ofInjective (hf.comp hg)⟩⟩
  · have hP : (f w).val = Pm F w := by
      apply Matrix.toLin'.injective
      apply (Pi.basisFun F (Fin n)).ext
      intro j
      rw [Pi.basisFun_apply, toLin'_apply, toLin'_apply, hf, Pm_single]
    have hd : (f w).val.det = ((Equiv.Perm.sign w : ℤ) : F) := by rw [hP, Pm_det]
    refine ⟨hd, fun h2 => ?_, fun h2 => ?_⟩
    · rw [mem_S, hd]
      have hneg : (-1 : F) = 1 := by linear_combination -h2
      rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h <;> simp [h, hneg]
    · rw [mem_S, hd]
      have hneg : (-1 : F) ≠ 1 := fun h => h2 (by linear_combination -h)
      rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h
      · simp [h]
      · rw [h]
        simp [hneg]

/-! ### Exercise 11 -/

/-- x.grp.linear.gl-and-sl.11.solution -/
theorem solution11 :
    ∃ μ : ℂˣ →* GL (Fin 2) ℝ, Function.Injective μ ∧
      (∀ z : ℂˣ, (μ z).val = !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re]) ∧
      (∀ A : GL (Fin 2) ℝ, A ∈ μ.range ↔
        ∃ x y : ℝ, (x, y) ≠ (0, 0) ∧ A.val = !![x, -y; y, x]) ∧
      Nonempty (ℂˣ ≃* μ.range) ∧
      (∀ a ∈ μ.range, ∀ b ∈ μ.range, a * b = b * a) ∧
      (∃ a b : GL (Fin 2) ℝ, a * b ≠ b * a) ∧
      (∀ z : ℂˣ, (μ z).val.det = ‖(z : ℂ)‖ ^ 2 ∧ (μ z ∈ S 2 ℝ ↔ ‖(z : ℂ)‖ = 1)) ∧
      (∀ A : GL (Fin 2) ℝ, A ∈ μ.range ⊓ S 2 ℝ ↔
        ∃ θ : ℝ, A.val = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]) ∧
      Nonempty (Circle ≃* (μ.range ⊓ S 2 ℝ : Subgroup (GL (Fin 2) ℝ))) ∧
      (∀ g : GL (Fin 2) ℝ, Function.Injective ((MulAut.conj g).toMonoidHom.comp μ) ∧
        ∀ A : GL (Fin 2) ℝ, (g * A * g⁻¹).val.det = A.val.det) := by
  let m : ℂ →* Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun z => !![z.re, -z.im; z.im, z.re]
      map_one' := by simp [one_fin_two]
      map_mul' := fun z w => by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring }
  let μ : ℂˣ →* GL (Fin 2) ℝ := Units.map m
  have val : ∀ z : ℂˣ, (μ z).val = !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] :=
    fun z => rfl
  have inj : Function.Injective μ := by
    intro z w h
    have h' := congrArg Units.val h
    rw [val, val] at h'
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h'
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) h'
    simp at h0 h1
    exact Units.ext (Complex.ext h0 h1)
  have det : ∀ z : ℂˣ, (μ z).val.det = ‖(z : ℂ)‖ ^ 2 := fun z => by
    rw [val, det_fin_two_of, Complex.sq_norm, Complex.normSq_apply]; ring
  have inS : ∀ z : ℂˣ, μ z ∈ S 2 ℝ ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    rw [mem_S, det, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  refine ⟨μ, inj, val, ?_, ⟨MonoidHom.ofInjective inj⟩, ?_, ?_, fun z => ⟨det z, inS z⟩, ?_, ?_,
    fun g => ⟨(MulAut.conj g).injective.comp inj, fun A => ?_⟩⟩
  · intro A
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨_, _, ?_, val z⟩
      intro h
      rw [Prod.mk.injEq] at h
      exact z.ne_zero (Complex.ext h.1 h.2)
    · rintro ⟨x, y, h, hA⟩
      have hz : (⟨x, y⟩ : ℂ) ≠ 0 := fun e => h (by
        have h1 := congrArg Complex.re e
        have h2 := congrArg Complex.im e
        simp at h1 h2
        simp [h1, h2])
      refine ⟨Units.mk0 _ hz, Units.ext ?_⟩
      rw [val, hA]; rfl
  · rintro a ⟨z, rfl⟩ b ⟨w, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [det_fin_two]),
      GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp [det_fin_two]), fun h => ?_⟩
    have := congrArg (fun A : GL (Fin 2) ℝ => A.val 0 0) h
    simp [GeneralLinearGroup.mkOfDetNeZero, mul_apply, Fin.sum_univ_two] at this
  · intro A
    constructor
    · rintro ⟨⟨z, rfl⟩, hS⟩
      have h1 := (inS z).1 hS
      refine ⟨Complex.arg z, ?_⟩
      have h2 := Complex.norm_mul_cos_arg (z : ℂ)
      have h3 := Complex.norm_mul_sin_arg (z : ℂ)
      rw [h1, one_mul] at h2 h3
      rw [val, h2, h3]
    · rintro ⟨θ, hA⟩
      let z : Circle := Circle.exp θ
      have hz : μ (Circle.toUnits z) = A := by
        apply Units.ext
        rw [val, hA]
        have : ((Circle.toUnits z : ℂˣ) : ℂ) = Complex.exp (θ * Complex.I) := rfl
        rw [this, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      refine ⟨⟨_, hz⟩, ?_⟩
      rw [← hz]
      exact (inS _).2 (Circle.norm_coe z)
  · let f : Circle →* GL (Fin 2) ℝ := μ.comp Circle.toUnits
    have finj : Function.Injective f := inj.comp fun a b h => Circle.ext (congrArg Units.val h)
    have fr : f.range = μ.range ⊓ S 2 ℝ := by
      ext A
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨⟨_, rfl⟩, (inS _).2 (Circle.norm_coe z)⟩
      · rintro ⟨⟨z, rfl⟩, hS⟩
        refine ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 ((inS z).1 hS)⟩, ?_⟩
        change μ _ = μ z
        congr 1
        exact Units.ext rfl
    exact ⟨(MonoidHom.ofInjective finj).trans (MulEquiv.subgroupCongr fr)⟩
  · simp only [Units.val_mul, det_mul]
    have : g.val.det * (g⁻¹).val.det = 1 := by
      rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
    linear_combination A.val.det * this

/-! ### Exercise 12 -/

/-- Upper unitriangular. -/
def Uni {F : Type*} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i j, j < i → M i j = 0) ∧ ∀ i, M i i = 1

/-- x.grp.linear.gl-and-sl.12.solution -/
theorem solution12 (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) :
    (∀ u : GL (Fin n) F, Uni u.val → (u.val - 1) ^ n = 0) ∧
    (∀ g u : GL (Fin n) F,
      (g * u * g⁻¹).val - 1 = g.val * (u.val - 1) * (g⁻¹).val ∧
      ((g * u * g⁻¹).val - 1) ^ n = g.val * (u.val - 1) ^ n * (g⁻¹).val) ∧
    (∃ N : Matrix (Fin n) (Fin n) F, N ^ 2 = 0 ∧ N ^ n = 0 ∧
      ¬ ∀ i j, j < i → N i j = 0) ∧
    (¬ ∀ N : Matrix (Fin n) (Fin n) F, N ^ n = 0 → ∀ i j, j ≤ i → N i j = 0) ∧
    (∃ i₀ i₁ : Fin n, i₀.val = 0 ∧ i₁.val = 1 ∧ ∃ s e : GL (Fin n) F,
      e.val = transvection i₀ i₁ 1 ∧ Uni e.val ∧ s⁻¹ = s ∧
      (∀ j, s.val *ᵥ Pi.single j 1 = Pi.single (Equiv.swap i₀ i₁ j) 1) ∧
      (s * e * s⁻¹).val = transvection i₁ i₀ 1 ∧ ¬ Uni (s * e * s⁻¹).val) ∧
    (∀ g u : GL (Fin n) F, Uni u.val → IsNilpotent ((g * u * g⁻¹).val - 1)) ∧
    ((∀ N : Matrix (Fin n) (Fin n) F, N ^ n = 0 → ∀ i j, j ≤ i → N i j = 0) →
      ∀ g u : GL (Fin n) F, Uni u.val → Uni (g * u * g⁻¹).val) := by
  have step1 : ∀ u : GL (Fin n) F, Uni u.val → (u.val - 1) ^ n = 0 := by
    intro u hu
    have tri : (u.val - 1).BlockTriangular id := by
      intro i j h
      have h' : j < i := h
      simp [hu.1 i j h', one_apply_ne h'.ne']
    have cp := Matrix.charpoly_of_upperTriangular _ tri
    have d0 : ∀ i, (u.val - 1) i i = 0 := fun i => by simp [hu.2 i]
    simp only [d0, map_zero, sub_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at cp
    have := Matrix.aeval_self_charpoly (u.val - 1)
    rwa [cp, map_pow, Polynomial.aeval_X] at this
  have step2 : ∀ g u : GL (Fin n) F,
      (g * u * g⁻¹).val - 1 = g.val * (u.val - 1) * (g⁻¹).val ∧
      ((g * u * g⁻¹).val - 1) ^ n = g.val * (u.val - 1) ^ n * (g⁻¹).val := by
    intro g u
    have h : (g * u * g⁻¹).val - 1 = g.val * (u.val - 1) * (g⁻¹).val := by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]
    exact ⟨h, by rw [h, Units.conj_pow]⟩
  obtain ⟨i₀, i₁, h0, h1⟩ : ∃ i₀ i₁ : Fin n, i₀.val = 0 ∧ i₁.val = 1 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, rfl, rfl⟩
  have h01 : i₀ < i₁ := Fin.lt_def.2 (by omega)
  have ne : i₀ ≠ i₁ := h01.ne
  have nil2 : (Matrix.single i₁ i₀ (1 : F)) ^ 2 = 0 := by
    rw [sq, single_mul_single_of_ne _ _ _ _ ne]
  have niln : (Matrix.single i₁ i₀ (1 : F)) ^ n = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
    rw [pow_add, nil2, zero_mul]
  have notU : ¬ ∀ i j, j < i → Matrix.single i₁ i₀ (1 : F) i j = 0 := fun h => by
    have := h i₁ i₀ h01
    simp at this
  refine ⟨step1, step2, ⟨_, nil2, niln, notU⟩,
    fun h => notU fun i j hij => h _ niln i j hij.le, ?_,
    fun g u hu => ⟨n, by rw [(step2 g u).2, step1 u hu, mul_zero, zero_mul]⟩, ?step4⟩
  case step4 =>
    intro step3 g u hu
    have nil : ((g * u * g⁻¹).val - 1) ^ n = 0 := by
      rw [(step2 g u).2, step1 u hu, mul_zero, zero_mul]
    have z := step3 _ nil
    constructor
    · intro i j hij
      have := z i j hij.le
      rwa [Matrix.sub_apply, one_apply_ne hij.ne', sub_zero] at this
    · intro i
      have := z i i le_rfl
      rwa [Matrix.sub_apply, one_apply_eq, sub_eq_zero] at this
  obtain ⟨f, hf⟩ : ∃ f : Equiv.Perm (Fin n) →* GL (Fin n) F,
      ∀ w j, (f w).val *ᵥ Pi.single j 1 = Pi.single (w j) 1 := by
    obtain ⟨f, _, hf⟩ := (solution10.{_, 0} F).1 n
    exact ⟨f, hf⟩
  let s := f (Equiv.swap i₀ i₁)
  have hsinv : s⁻¹ = s := by
    refine inv_eq_of_mul_eq_one_left ?_
    change f _ * f _ = 1
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  let e : GL (Fin n) F := GeneralLinearGroup.mkOfDetNeZero (transvection i₀ i₁ 1)
    (by rw [det_transvection_of_ne _ _ ne]; exact one_ne_zero)
  have eU : Uni e.val := by
    change Uni (transvection i₀ i₁ (1 : F))
    constructor
    · intro i j hij
      have : ¬ (i₀ = i ∧ i₁ = j) := by
        rintro ⟨rfl, rfl⟩
        exact lt_asymm h01 hij
      simp [transvection, one_apply_ne hij.ne', single_apply_of_ne _ _ _ _ _ this]
    · intro i
      have : ¬ (i₀ = i ∧ i₁ = i) := by
        rintro ⟨rfl, h⟩
        exact ne h.symm
      simp [transvection, single_apply_of_ne _ _ _ _ _ this]
  have hs : s.val = (Equiv.swap i₀ i₁).permMatrix F := by
    apply Matrix.toLin'.injective
    apply (Pi.basisFun F (Fin n)).ext
    intro j
    rw [Pi.basisFun_apply, toLin'_apply, toLin'_apply, hf, mulVec_single_one]
    funext i
    simp only [Matrix.col_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_some_iff, Pi.single_apply]
    refine if_congr ?_ rfl rfl
    rw [Equiv.swap_apply_eq_iff]
  have conj : (s * e * s⁻¹).val = transvection i₁ i₀ 1 := by
    rw [hsinv, Units.val_mul, Units.val_mul, hs]
    change _ * transvection i₀ i₁ (1 : F) * _ = _
    rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
      submatrix_submatrix]
    ext i j
    simp only [transvection, submatrix_apply, Equiv.symm_swap, Function.comp_id, Function.id_comp,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, (Equiv.swap i₀ i₁).injective.eq_iff]
    congr 1
    refine if_congr (and_congr ?_ ?_) rfl rfl
    · rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm]
    · rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, eq_comm]
  refine ⟨i₀, i₁, h0, h1, s, e, rfl, eU, hsinv, fun j => hf _ j, conj, fun h => ?_⟩
  have := h.1 i₁ i₀ h01
  rw [conj] at this
  simp [transvection, one_apply_ne ne.symm] at this

end

end Arche.Lessons.Sol.L4.B23
