import Arche.Lessons.MissingAlgebra.Descent.VectorSpaces
import Mathlib.Algebra.QuaternionBasis
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-! Conjugations on complex spaces and the real spaces inside them. -/

open scoped TensorProduct ComplexConjugate Quaternion
open Module Complex

namespace Arche.Lessons.MissingAlgebra.Descent.EgConjugation

open VectorSpaces

instance galois : IsGalois ℝ ℂ :=
  haveI : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  { to_normal := IsAlgClosure.normal ℝ ℂ
    to_isSeparable := inferInstance }

theorem conj_ne_one : conjAe ≠ 1 := fun h => by
  have := congrArg Complex.im (DFunLike.congr_fun h I)
  norm_num at this

/-- The group has two elements. -/
theorem one_or_conj (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = 1 ∨ σ = conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj (σ : ℂ →ₐ[ℝ] ℂ) with h | h
  · exact Or.inl (AlgEquiv.ext fun z => DFunLike.congr_fun h z)
  · exact Or.inr (AlgEquiv.ext fun z => DFunLike.congr_fun h z)

theorem card_group : Nat.card (ℂ ≃ₐ[ℝ] ℂ) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, Complex.finrank_real_complex]

section Spaces
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

open Classical in
/-- The action given by a conjugation. -/
noncomputable def action (τ : V →+ V) (h : ∀ v, τ (τ v) = v) : (ℂ ≃ₐ[ℝ] ℂ) →* AddMonoid.End V where
  toFun σ := if σ = 1 then 1 else τ
  map_one' := by simp
  map_mul' σ σ' := by
    have hc : conjAe * conjAe = 1 := AlgEquiv.ext fun z => Complex.conj_conj z
    have hτ : (1 : AddMonoid.End V) = τ.comp τ := AddMonoidHom.ext fun v => (h v).symm
    rcases one_or_conj σ with rfl | rfl
    · simp
    · rcases one_or_conj σ' with rfl | rfl
      · simp
      · rw [hc]; simp only [conj_ne_one]; exact hτ

omit [Module ℂ V] in
theorem action_conj (τ : V →+ V) (h : ∀ v, τ (τ v) = v) : action τ h conjAe = τ := by
  exact ite_eq_right conj_ne_one

theorem semi_action (τ : V →+ V) (h : ∀ v, τ (τ v) = v) (hs : ∀ (a : ℂ) v, τ (a • v) = conj a • τ v) :
    Semi (action τ h) := fun σ a v => by
  rcases one_or_conj σ with rfl | rfl
  · simp
  · rw [action_conj]; exact hs a v

/-- A semilinear action is the same as an additive map `τ` with `τ(av) = ā τ(v)` and `ττ = 1`. -/
theorem actions : Function.Bijective
    (fun ρ : {ρ : (ℂ ≃ₐ[ℝ] ℂ) →* AddMonoid.End V // Semi ρ} =>
      (⟨ρ.1 conjAe, ρ.2 conjAe, fun v => by
        have hc : conjAe * conjAe = 1 := AlgEquiv.ext fun z => Complex.conj_conj z
        have := congrArg (fun f : AddMonoid.End V => f v) (ρ.1.map_mul conjAe conjAe)
        rw [hc, map_one] at this
        exact this.symm⟩ :
        {τ : V →+ V // (∀ (a : ℂ) v, τ (a • v) = conj a • τ v) ∧ ∀ v, τ (τ v) = v})) := by
  constructor
  · intro ρ ρ' h
    refine Subtype.ext (MonoidHom.ext fun σ => ?_)
    rcases one_or_conj σ with rfl | rfl
    · rw [map_one, map_one]
    · exact congrArg Subtype.val h
  · exact fun τ => ⟨⟨action τ.1 τ.2.2, semi_action τ.1 τ.2.2 τ.2.1⟩, Subtype.ext (action_conj τ.1 τ.2.2)⟩

/-- A map `j` with `j(av) = ā j(v)` and `jj = -1` makes a complex space a module over the quaternions. -/
theorem quaternions [Module ℝ V] [IsScalarTower ℝ ℂ V] (j : V →+ V)
    (hs : ∀ (a : ℂ) v, j (a • v) = conj a • j v) (hj : ∀ v, j (j v) = -v) :
    ∃ f : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V, (∀ v, f ⟨0, 1, 0, 0⟩ v = I • v) ∧
      ∀ v, f ⟨0, 0, 1, 0⟩ v = j v := by
  let J : Module.End ℝ V := { j with
    map_smul' := fun r v => by
      change j (r • v) = r • j v
      rw [← algebraMap_smul ℂ r v, hs, ← algebraMap_smul ℂ r (j v)]
      simp }
  let T : Module.End ℝ V := { toFun := fun v => I • v
                              map_add' := smul_add I
                              map_smul' := fun r v => smul_comm I r v }
  let q : QuaternionAlgebra.Basis (Module.End ℝ V) (-1 : ℝ) (0 : ℝ) (-1 : ℝ) :=
    { i := T
      j := J
      k := T * J
      i_mul_i := LinearMap.ext fun v => by
        change I • I • v = ((-1 : ℝ) • (1 : Module.End ℝ V) + (0 : ℝ) • T) v
        rw [smul_smul, I_mul_I]; simp
      j_mul_j := LinearMap.ext fun v => by
        change j (j v) = ((-1 : ℝ) • (1 : Module.End ℝ V)) v
        rw [hj]; simp
      i_mul_j := rfl
      j_mul_i := LinearMap.ext fun v => by
        change j (I • v) = ((0 : ℝ) • J - T * J) v
        rw [hs]; simp; rfl }
  refine ⟨q.liftHom, fun v => ?_, fun v => ?_⟩
  · change q.lift _ v = _
    simp [QuaternionAlgebra.Basis.lift]; rfl
  · change q.lift _ v = _
    simp [QuaternionAlgebra.Basis.lift]; rfl

end Spaces

/-! ### Two conjugations on the plane -/

/-- `τ(x, y) = (x̄, ȳ)`. -/
def tau : ℂ × ℂ →+ ℂ × ℂ where
  toFun p := (conj p.1, conj p.2)
  map_zero' := by simp
  map_add' _ _ := by simp

/-- `τ'(x, y) = (ȳ, x̄)`. -/
def tau' : ℂ × ℂ →+ ℂ × ℂ where
  toFun p := (conj p.2, conj p.1)
  map_zero' := by simp
  map_add' _ _ := by simp

theorem tau_tau (p : ℂ × ℂ) : tau (tau p) = p := by simp [tau]
theorem tau'_tau' (p : ℂ × ℂ) : tau' (tau' p) = p := by simp [tau']
theorem tau_smul (a : ℂ) (p : ℂ × ℂ) : tau (a • p) = conj a • tau p := by simp [tau]
theorem tau'_smul (a : ℂ) (p : ℂ × ℂ) : tau' (a • p) = conj a • tau' p := by simp [tau']

/-- The fixed ring of a conjugation that respects products. -/
def ring (τ : ℂ × ℂ →+ ℂ × ℂ) (hs : ∀ (a : ℂ) p, τ (a • p) = conj a • τ p)
    (hm : ∀ p q, τ (p * q) = τ p * τ q) (h1 : τ 1 = 1) : Subalgebra ℝ (ℂ × ℂ) where
  carrier := {p | τ p = p}
  mul_mem' hp hq := by rw [Set.mem_ofPred_eq, hm, hp, hq]
  add_mem' hp hq := by rw [Set.mem_ofPred_eq, map_add, hp, hq]
  algebraMap_mem' r := by
    have : algebraMap ℝ (ℂ × ℂ) r = (r : ℂ) • 1 := by ext <;> simp
    rw [Set.mem_ofPred_eq, this, hs, h1, Complex.conj_ofReal]

def R : Subalgebra ℝ (ℂ × ℂ) := ring tau tau_smul (fun _ _ => by simp [tau]) (by simp [tau])
def R' : Subalgebra ℝ (ℂ × ℂ) := ring tau' tau'_smul (fun _ _ => by simp [tau']) (by simp [tau'])

/-- By descent the fixed ring is a real form of `ℂ × ℂ`. -/
theorem form (τ : ℂ × ℂ →+ ℂ × ℂ) (hs : ∀ (a : ℂ) p, τ (a • p) = conj a • τ p)
    (hm : ∀ p q, τ (p * q) = τ p * τ q) (h1 : τ 1 = 1) (h : ∀ p, τ (τ p) = p) :
    Nonempty (ℂ ⊗[ℝ] ring τ hs hm h1 ≃ₐ[ℂ] ℂ × ℂ) := by
  have hf : ∀ p, p ∈ fixed (semi_action τ h hs) ↔ p ∈ ring τ hs hm h1 := fun p => by
    constructor
    · intro hp
      have := hp conjAe
      rwa [action_conj] at this
    · intro hp σ
      rcases one_or_conj σ with rfl | rfl
      · simp
      · rw [action_conj]; exact hp
  let e : ring τ hs hm h1 ≃ₗ[ℝ] fixed (semi_action τ h hs) :=
    { toFun := fun p => ⟨p.1, (hf _).2 p.2⟩
      invFun := fun p => ⟨p.1, (hf _).1 p.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨AlgEquiv.ofBijective (Algebra.TensorProduct.lift (Algebra.ofId ℂ (ℂ × ℂ))
    (ring τ hs hm h1).val fun _ _ => Commute.all _ _) ?_⟩
  have h2 := (extend_bijective (semi_action τ h hs)).comp (e.baseChange ℝ ℂ _ _).bijective
  convert h2 using 1
  funext t
  induction t with
  | tmul c f =>
    rw [Algebra.TensorProduct.lift_tmul]
    simp [Algebra.ofId_apply, e, Algebra.smul_def]
  | add s t hs ht => rw [map_add, hs, ht]; simp only [Function.comp_apply, map_add]

theorem mem_R (p : ℂ × ℂ) : p ∈ R ↔ ∃ a b : ℝ, p = ((a : ℂ), (b : ℂ)) := by
  change ((conj p.1, conj p.2) : ℂ × ℂ) = p ↔ _
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Complex.conj_eq_iff_real.1 (congrArg Prod.fst h)
    obtain ⟨b, hb⟩ := Complex.conj_eq_iff_real.1 (congrArg Prod.snd h)
    exact ⟨a, b, Prod.ext ha hb⟩
  · rintro ⟨a, b, rfl⟩
    simp

theorem mem_R' (p : ℂ × ℂ) : p ∈ R' ↔ ∃ z : ℂ, p = (z, conj z) := by
  change ((conj p.2, conj p.1) : ℂ × ℂ) = p ↔ _
  constructor
  · intro h
    exact ⟨p.1, Prod.ext rfl (congrArg Prod.snd h).symm⟩
  · rintro ⟨z, rfl⟩
    simp

/-- The first fixed ring is `ℝ × ℝ`. -/
noncomputable def equivR : (ℝ × ℝ) ≃ₐ[ℝ] R :=
  AlgEquiv.ofBijective
    { toFun := fun p => ⟨((p.1 : ℂ), (p.2 : ℂ)), (mem_R _).2 ⟨_, _, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp)
      commutes' := fun _ => rfl }
    ⟨fun p q h => by
      have h1 := congrArg Subtype.val h
      exact Prod.ext (Complex.ofReal_injective (congrArg Prod.fst h1))
        (Complex.ofReal_injective (congrArg Prod.snd h1)),
    fun p => by
      obtain ⟨a, b, h⟩ := (mem_R _).1 p.2
      exact ⟨(a, b), Subtype.ext h.symm⟩⟩

/-- The second fixed ring is `ℂ`. -/
noncomputable def equivR' : ℂ ≃ₐ[ℝ] R' :=
  AlgEquiv.ofBijective
    { toFun := fun z => ⟨(z, conj z), (mem_R' _).2 ⟨_, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp)
      commutes' := fun r => Subtype.ext (Prod.ext rfl (Complex.conj_ofReal r)) }
    ⟨fun p q h => congrArg Prod.fst (congrArg Subtype.val h),
    fun p => by
      obtain ⟨z, h⟩ := (mem_R' _).1 p.2
      exact ⟨z, Subtype.ext h.symm⟩⟩

/-- `ℝ × ℝ` and `ℂ` are not isomorphic, even as rings. -/
theorem not_iso : ¬ Nonempty (R ≃+* R') := by
  rintro ⟨e⟩
  let f : ℝ × ℝ ≃+* ℂ := (equivR.toRingEquiv.trans e).trans equivR'.toRingEquiv.symm
  have h : f (1, 0) * f (0, 1) = 0 := by rw [← map_mul]; simp
  rcases mul_eq_zero.1 h with h | h
  · have := f.injective (h.trans (map_zero f).symm)
    simp at this
  · have := f.injective (h.trans (map_zero f).symm)
    simp at this

/-- The vectors `(1, 1)` and `(i, -i)` are a basis of the fixed space of `τ'` and of `ℂ²`. -/
theorem basis' :
    (∃ b : Basis (Fin 2) ℝ R', ((b 0 : R') : ℂ × ℂ) = (1, 1) ∧ ((b 1 : R') : ℂ × ℂ) = (I, -I)) ∧
    ∃ c : Basis (Fin 2) ℂ (ℂ × ℂ), c 0 = (1, 1) ∧ c 1 = (I, -I) := by
  have hs : ∀ v, v ∈ fixed (semi_action tau' tau'_tau' tau'_smul) ↔ v ∈ R' := fun p => by
    constructor
    · intro hp
      have := hp conjAe
      rwa [action_conj] at this
    · intro hp σ
      rcases one_or_conj σ with rfl | rfl
      · simp
      · rw [action_conj]; exact hp
  let e : R' ≃ₗ[ℝ] fixed (semi_action tau' tau'_tau' tau'_smul) :=
    { toFun := fun p => ⟨p.1, (hs _).2 p.2⟩
      invFun := fun p => ⟨p.1, (hs _).1 p.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b := Complex.basisOneI.map equivR'.toLinearEquiv
  have h0 : ((b 0 : R') : ℂ × ℂ) = (1, 1) := by
    simp only [b, Basis.map_apply, Complex.coe_basisOneI, Matrix.cons_val_zero]
    exact Prod.ext rfl (map_one _)
  have h1 : ((b 1 : R') : ℂ × ℂ) = (I, -I) := by
    simp only [b, Basis.map_apply, Complex.coe_basisOneI, Matrix.cons_val_one]
    exact Prod.ext rfl Complex.conj_I
  let c := VectorSpaces.basis (semi_action tau' tau'_tau' tau'_smul) (b.map e)
  have hc : ∀ i, c i = b i := fun i => basis_apply _ _ i
  exact ⟨⟨b, h0, h1⟩, c, by rw [hc]; exact h0, by rw [hc]; exact h1⟩

/-! ### A map that does not work -/

/-- `j(x, y) = (-ȳ, x̄)`. -/
def jay : ℂ × ℂ →+ ℂ × ℂ where
  toFun p := (-conj p.2, conj p.1)
  map_zero' := by simp
  map_add' _ _ := by
    refine Prod.ext ?_ ?_
    · simp; ring
    · simp

theorem jay_smul (a : ℂ) (p : ℂ × ℂ) : jay (a • p) = conj a • jay p := by simp [jay]
theorem jay_jay (p : ℂ × ℂ) : jay (jay p) = -p := by ext <;> simp [jay]

theorem jay_fixed (p : ℂ × ℂ) (h : jay p = p) : p = 0 := by
  have h1 : -conj p.2 = p.1 := congrArg Prod.fst h
  have h2 : conj p.1 = p.2 := congrArg Prod.snd h
  have h3 : p.1 = 0 := by
    rw [← h2, Complex.conj_conj] at h1
    exact self_eq_neg.1 h1.symm
  exact Prod.ext h3 (by rw [← h2, h3, map_zero]; rfl)

/-- `fld.descent.eg-conjugation`. The opening description of the actions is `actions`, and the closing
remark on the quaternions is `quaternions`. -/
theorem egConjugation :
    Nat.card (ℂ ≃ₐ[ℝ] ℂ) = 2 ∧
    -- the two conjugations and their fixed vectors
    (∀ p : ℂ × ℂ, tau p = p ↔ ∃ a b : ℝ, p = ((a : ℂ), (b : ℂ))) ∧
    (∀ p : ℂ × ℂ, tau' p = p ↔ ∃ z : ℂ, p = (z, conj z)) ∧
    ((∃ b : Basis (Fin 2) ℝ R', ((b 0 : R') : ℂ × ℂ) = (1, 1) ∧ ((b 1 : R') : ℂ × ℂ) = (I, -I)) ∧
      ∃ c : Basis (Fin 2) ℂ (ℂ × ℂ), c 0 = (1, 1) ∧ c 1 = (I, -I)) ∧
    -- the same space, different algebras
    Nonempty (R ≃ₗ[ℝ] R') ∧ Nonempty (R ≃ₐ[ℝ] ℝ × ℝ) ∧ Nonempty (R' ≃ₐ[ℝ] ℂ) ∧
    ¬ Nonempty (R ≃+* R') ∧
    Nonempty (ℂ ⊗[ℝ] R ≃ₐ[ℂ] ℂ × ℂ) ∧ Nonempty (ℂ ⊗[ℝ] R' ≃ₐ[ℂ] ℂ × ℂ) ∧
    -- the map that does not work
    (∀ (a : ℂ) p, jay (a • p) = conj a • jay p) ∧ (∀ p, jay (jay p) = -p) ∧
    ∀ p, jay p = p ↔ p = 0 :=
  ⟨card_group, mem_R, mem_R', basis',
    ⟨(equivR.symm.toLinearEquiv.trans ((LinearEquiv.finTwoArrow ℝ ℝ).symm.trans
      Complex.basisOneI.equivFun.symm)).trans equivR'.toLinearEquiv⟩,
    ⟨equivR.symm⟩, ⟨equivR'.symm⟩, not_iso, form _ _ _ _ tau_tau, form _ _ _ _ tau'_tau',
    jay_smul, jay_jay, fun p => ⟨jay_fixed p, fun h => by rw [h, map_zero]⟩⟩

end Arche.Lessons.MissingAlgebra.Descent.EgConjugation
