import Arche.Lessons.CertFour.LinBasics.LinesFixed
import Arche.Lessons.CertFour.LinBasics.RegularAction

namespace Arche.Lessons.CertFour.LinBasics.Centre

open Matrix Module Shared

variable {F : Type*} [Field F] {n : ℕ}

/-- What the theorem on centres says: the centre of `GL_n(F)` is the group of matrices `aI`,
`a ∈ F^*`, and `aI ↦ a` is an isomorphism onto `F^*`; the centre of `SL_n(F)` consists of the `aI`
with `a^n = 1`, which are the elements of `SL_n(F)` in the centre of `GL_n(F)`; over a field with
`q` elements it is cyclic of order `gcd(n, q - 1)`. -/
def Centres (F : Type*) [Field F] (n : ℕ) : Prop :=
  ((∀ A : GL (Fin n) F, A ∈ Subgroup.center (GL (Fin n) F) ↔ ∃ a : Fˣ, A.val = a.val • 1) ∧
    ∃ e : Subgroup.center (GL (Fin n) F) ≃* Fˣ, ∀ A, A.1.val = (e A).val • 1) ∧
  ((∀ M : Matrix (Fin n) (Fin n) F,
      (∃ A ∈ Subgroup.center (SpecialLinearGroup (Fin n) F), A.val = M) ↔
        ∃ a : F, a ^ n = 1 ∧ M = a • 1) ∧
    ∀ A : SpecialLinearGroup (Fin n) F, A ∈ Subgroup.center (SpecialLinearGroup (Fin n) F) ↔
      SpecialLinearGroup.toGL A ∈ Subgroup.center (GL (Fin n) F)) ∧
  (Finite F → IsCyclic (Subgroup.center (SpecialLinearGroup (Fin n) F)) ∧
    Nat.card (Subgroup.center (SpecialLinearGroup (Fin n) F)) = Nat.gcd n (Nat.card F - 1))

/-- In a cyclic group of order `dm`, `d = gcd(n, dm)`, with generator `γ`, the solutions of
`x^n = 1` are the powers of `γ^m`. -/
theorem roots {G : Type*} [CommGroup G] [Finite G] [IsCyclic G] (n : ℕ) :
    IsCyclic (powMonoidHom n : G →* G).ker ∧
      Nat.card (powMonoidHom n : G →* G).ker = Nat.gcd n (Nat.card G) := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := G)
  have order : orderOf γ = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hγ
  have pos : 0 < Nat.card G := Nat.card_pos
  have dpos : 0 < Nat.gcd n (Nat.card G) := Nat.gcd_pos_of_pos_right _ pos
  obtain ⟨n', hn'⟩ := Nat.gcd_dvd_left n (Nat.card G)
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_right n (Nat.card G)
  have coprime : Nat.Coprime m n' := by
    have h := Nat.gcd_mul_left (Nat.gcd n (Nat.card G)) n' m
    rw [← hn', ← hm] at h
    exact (Nat.gcd_comm m n').trans (Nat.eq_of_mul_eq_mul_left dpos (h.symm.trans (mul_one _).symm))
  have ker : (powMonoidHom n : G →* G).ker = Subgroup.zpowers (γ ^ m) := by
    ext x
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    constructor
    · intro hx
      obtain ⟨j, rfl⟩ := (mem_powers_iff_mem_zpowers.mpr (hγ x) : x ∈ Submonoid.powers γ)
      dsimp only at hx ⊢
      rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, order] at hx
      have h : Nat.gcd n (Nat.card G) * m ∣ Nat.gcd n (Nat.card G) * (j * n') := by
        rw [← hm, mul_left_comm, ← hn']
        exact hx
      obtain ⟨i, rfl⟩ := coprime.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left dpos h)
      exact ⟨i, (zpow_natCast _ i).trans (pow_mul γ m i).symm⟩
    · rintro ⟨i, rfl⟩
      have one : (γ ^ m) ^ n = 1 := by
        rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, order]
        exact ⟨n', by
          calc m * n = m * (Nat.gcd n (Nat.card G) * n') := by rw [← hn']
            _ = Nat.gcd n (Nat.card G) * m * n' := by ring
            _ = Nat.card G * n' := by rw [← hm]⟩
      change ((γ ^ m) ^ i) ^ n = 1
      rw [← zpow_natCast, zpow_comm, zpow_natCast, one, _root_.one_zpow]
  have mpos : m ≠ 0 := by rintro rfl; omega
  rw [ker]
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd mpos (order ▸ ⟨_, hm.trans (mul_comm _ _)⟩), order]
  exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero mpos) hm

/-- Which scalars lie in each group, once a matrix that commutes with `SL_n(F)` is scalar. -/
theorem finish (hn : 1 ≤ n)
    (key : ∀ z : GL (Fin n) F, (∀ S : SpecialLinearGroup (Fin n) F, z.val * S.val = S.val * z.val) →
      ∃ a : F, z.val = a • 1) : Centres F n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have inj : ∀ a b : F, a • (1 : Matrix (Fin n) (Fin n) F) = b • 1 → a = b := by
    intro a b h
    have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    simpa using this
  have det : ∀ a : F, (a • (1 : Matrix (Fin n) (Fin n) F)).det = a ^ n := by
    intro a
    rw [det_smul, det_one, mul_one, Fintype.card_fin]
  -- the matrix `aI` as an element of `GL_n(F)`
  let sc : Fˣ →* GL (Fin n) F :=
    { toFun := fun a => ⟨a.val • 1, a⁻¹.val • 1, by simp [smul_smul], by simp [smul_smul]⟩
      map_one' := Units.ext (one_smul _ _)
      map_mul' := fun a b => Units.ext (by
        change (a.val * b.val) • (1 : Matrix (Fin n) (Fin n) F) = a.val • 1 * b.val • 1
        rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]) }
  have central : ∀ a, sc a ∈ Subgroup.center (GL (Fin n) F) := by
    intro a
    rw [Subgroup.mem_center_iff]
    intro B
    apply Units.ext
    change B.val * a.val • 1 = a.val • 1 * B.val
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  have gl : ∀ A : GL (Fin n) F, A ∈ Subgroup.center (GL (Fin n) F) ↔ ∃ a : Fˣ, A.val = a.val • 1 := by
    intro A
    constructor
    · intro h
      obtain ⟨a, ha⟩ := key A fun S =>
        (congrArg Units.val (Subgroup.mem_center_iff.mp h (SpecialLinearGroup.toGL S))).symm
      have ne : a ≠ 0 := by
        rintro rfl
        have := A.det_ne_zero
        rw [ha, det, zero_pow (by omega)] at this
        exact this rfl
      exact ⟨Units.mk0 a ne, ha⟩
    · rintro ⟨a, ha⟩
      rw [show A = sc a from Units.ext ha]
      exact central a
  have sl : ∀ A : SpecialLinearGroup (Fin n) F,
      A ∈ Subgroup.center (SpecialLinearGroup (Fin n) F) ↔ ∃ a : F, a ^ n = 1 ∧ A.val = a • 1 := by
    intro A
    constructor
    · intro h
      obtain ⟨a, ha⟩ := key (SpecialLinearGroup.toGL A) fun S =>
        (congrArg Subtype.val (Subgroup.mem_center_iff.mp h S)).symm
      have ha' : A.val = a • 1 := ha
      exact ⟨a, by rw [← det, ← ha', A.det_coe], ha'⟩
    · rintro ⟨a, _, ha⟩
      rw [Subgroup.mem_center_iff]
      intro B
      apply Subtype.ext
      change B.val * A.val = A.val * B.val
      rw [ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  refine ⟨⟨gl, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- `aI ↦ a`
    let f : Fˣ →* Subgroup.center (GL (Fin n) F) := sc.codRestrict _ central
    have bij : Function.Bijective f := by
      constructor
      · intro a b h
        exact Units.ext (inj _ _ (congrArg (fun A => A.1.val) h))
      · rintro ⟨A, hA⟩
        obtain ⟨a, ha⟩ := (gl A).mp hA
        exact ⟨a, Subtype.ext (Units.ext ha.symm)⟩
    let e := MulEquiv.ofBijective f bij
    refine ⟨e.symm, fun A => ?_⟩
    have : f (e.symm A) = A := e.apply_symm_apply A
    exact (congrArg (fun A => A.1.val) this).symm
  · intro M
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact (sl A).mp hA
    · rintro ⟨a, ha, rfl⟩
      let A : SpecialLinearGroup (Fin n) F := ⟨a • 1, (det a).trans ha⟩
      exact ⟨A, (sl A).mpr ⟨a, ha, rfl⟩, rfl⟩
  · intro A
    rw [sl, gl]
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨Units.mk0 a (by rintro rfl; rw [zero_pow (by omega)] at ha; exact zero_ne_one ha), h⟩
    · rintro ⟨a, h⟩
      have h' : A.val = a.val • 1 := h
      exact ⟨a, by rw [← det, ← h', A.det_coe], h'⟩
  · intro fin
    -- the special linear scalars are the solutions of `a^n = 1` in the cyclic group `F^*`
    let f : (powMonoidHom n : Fˣ →* Fˣ).ker → Subgroup.center (SpecialLinearGroup (Fin n) F) :=
      fun a =>
        have ha : a.1.val ^ n = 1 := congrArg Units.val a.2
        ⟨⟨a.1.val • 1, (det _).trans ha⟩, (sl _).mpr ⟨a.1.val, ha, rfl⟩⟩
    have mul : ∀ a b, f (a * b) = f a * f b := fun a b => Subtype.ext (Subtype.ext (by
      change (a.1.val * b.1.val) • (1 : Matrix (Fin n) (Fin n) F) = a.1.val • 1 * b.1.val • 1
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]))
    have bij : Function.Bijective f := by
      constructor
      · intro a b h
        exact Subtype.ext (Units.ext (inj _ _ (congrArg (fun A => A.1.val) h)))
      · rintro ⟨A, hA⟩
        obtain ⟨a, ha, h⟩ := (sl A).mp hA
        have ne : a ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at ha; exact zero_ne_one ha
        exact ⟨⟨Units.mk0 a ne, Units.ext ha⟩, Subtype.ext (Subtype.ext h.symm)⟩
    let e := MulEquiv.mk' (Equiv.ofBijective f bij) mul
    obtain ⟨cyc, card⟩ := roots (G := Fˣ) n
    refine ⟨e.isCyclic.mp cyc, ?_⟩
    rw [← Nat.card_congr e.toEquiv, card, Nat.card_units]

/-- grp.linear.centre-of-gl.proof-commute-with-elementary-matrices.

The statement `Centres F n` for every field and `n ≥ 1`. -/
theorem byTransvections (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) : Centres F n := by
  refine finish hn fun z hz => ?_
  -- `z` commutes with each elementary transvection, which has determinant 1
  obtain ⟨a, ha⟩ := mem_range_scalar_of_commute_transvectionStruct (M := z.val) fun t =>
    (hz ⟨t.toMatrix, t.det⟩).symm
  exact ⟨a, by rw [← ha, scalar_apply, smul_one_eq_diagonal]⟩

/-- The matrix of `v₁ ↦ v₁`, `v_k ↦ v_k + v_{k-1}` in the basis `v₁, …, v_n`. -/
def shift (F : Type*) [Field F] (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  of fun i j => if i = j then 1 else if i.val + 1 = j.val then 1 else 0

theorem det_shift : (shift F n).det = 1 := by
  rw [det_of_isUpperTriangular]
  · simp [shift]
  · intro i j h
    have h : j < i := h
    have h1 : i ≠ j := h.ne'
    have h2 : ¬ i.val + 1 = j.val := by have : j.val < i.val := h; omega
    simp [shift, h1, h2]

/-- The coordinates after the first of a fixed vector vanish. -/
theorem shift_fixed (y : Fin n → F) (h : shift F n *ᵥ y = y) (k : Fin n) (hk : k.val ≠ 0) :
    y k = 0 := by
  let i : Fin n := ⟨k.val - 1, by omega⟩
  have ik : i ≠ k := fun e => by have := congrArg Fin.val e; simp only [i] at this; omega
  have row : (shift F n *ᵥ y) i = y i + y k := by
    rw [mulVec, dotProduct, Finset.sum_eq_add i k ik]
    · have : i.val + 1 = k.val := by simp only [i]; omega
      simp [shift, ik, this]
    · intro j _ ⟨h1, h2⟩
      have : ¬ i.val + 1 = j.val := fun e => h2 (Fin.ext (by simp only [i] at e; omega))
      simp [shift, h1.symm, this]
    · simp
    · simp
  rw [h] at row
  exact left_eq_add.mp row

theorem shift_first (hn : 1 ≤ n) : shift F n *ᵥ Pi.single ⟨0, hn⟩ 1 = Pi.single ⟨0, hn⟩ 1 := by
  rw [mulVec_single_one]
  ext i
  by_cases h : i = ⟨0, hn⟩
  · subst h; simp [shift]
  · simp [shift, h]

/-- Every line is the set of vectors fixed by some element of `SL_n(F)`. -/
theorem line_is_fixed_set (hn : 1 ≤ n) (v : Fin n → F) (hv : v ≠ 0) :
    ∃ g : SpecialLinearGroup (Fin n) F, ∀ x, g.val *ᵥ x = x ↔ ∃ c : F, x = c • v := by
  -- extend `v` to a basis
  obtain ⟨b, hb⟩ := RegularAction.extends_to_basis hn
    (⟨fun _ => v, LinearIndependent.of_subsingleton 0 hv⟩ : Tuples F n 1)
  let P := RegularAction.M b
  have first : P.val *ᵥ Pi.single ⟨0, hn⟩ 1 = v :=
    (congrFun (congrArg Subtype.val (RegularAction.M_e b)) ⟨0, hn⟩).trans (hb 0)
  have l : (P⁻¹).val * P.val = 1 := P.inv_mul
  have r : P.val * (P⁻¹).val = 1 := P.mul_inv
  have det : (P.val * shift F n * (P⁻¹).val).det = 1 := by
    rw [det_mul, det_mul, det_shift, mul_one, ← det_mul, r, det_one]
  refine ⟨⟨_, det⟩, fun x => ?_⟩
  change (P.val * shift F n * (P⁻¹).val) *ᵥ x = x ↔ _
  constructor
  · intro h
    let y := (P⁻¹).val *ᵥ x
    have hy : shift F n *ᵥ y = y := by
      have := congrArg (fun w => (P⁻¹).val *ᵥ w) h
      simp only [mulVec_mulVec] at this
      rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.one_mul, ← mulVec_mulVec] at this
    have single : y = y ⟨0, hn⟩ • Pi.single ⟨0, hn⟩ (1 : F) := by
      ext k
      by_cases hk : k.val = 0
      · have : k = ⟨0, hn⟩ := Fin.ext hk
        subst this
        simp
      · have : k ≠ ⟨0, hn⟩ := fun e => hk (congrArg Fin.val e)
        simp [shift_fixed y hy k hk, this]
    refine ⟨y ⟨0, hn⟩, ?_⟩
    calc x = P.val *ᵥ y := by rw [mulVec_mulVec, r, one_mulVec]
      _ = _ := by rw [single, mulVec_smul, first]; simp
  · rintro ⟨c, rfl⟩
    have : (P⁻¹).val *ᵥ v = Pi.single ⟨0, hn⟩ 1 := by rw [← first, mulVec_mulVec, l, one_mulVec]
    rw [mulVec_smul, ← mulVec_mulVec, this, ← mulVec_mulVec, shift_first, first]

/-- grp.linear.centre-of-gl.proof-a-central-matrix-preserves-every-line.

The same statement `Centres F n`, by the lines that a central matrix preserves. -/
theorem byLines (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) : Centres F n := by
  refine finish hn fun z hz => ?_
  obtain ⟨a, ha⟩ := LinesFixed.scalar_of_lines hn z.val.mulVecLin fun v hv => by
    obtain ⟨g, hg⟩ := line_is_fixed_set hn v hv
    -- `g(zv) = z(gv) = zv`, so `zv` lies on the line of `v`
    apply (hg _).mp
    change g.val *ᵥ z.val *ᵥ v = z.val *ᵥ v
    rw [mulVec_mulVec, ← hz g, ← mulVec_mulVec, (hg v).mpr ⟨1, (one_smul F v).symm⟩]
  refine ⟨a, Matrix.ext fun i j => ?_⟩
  have := congrFun (ha (Pi.single j 1)) i
  rw [mulVecLin_apply, mulVec_single_one] at this
  refine this.trans ?_
  exact congrArg (a * ·) ((Pi.single_apply j (1 : F) i).trans Matrix.one_apply.symm)

end Arche.Lessons.CertFour.LinBasics.Centre
