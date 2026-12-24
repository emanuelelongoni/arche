import Mathlib
import Arche.Lessons.Linear.GeneralLinearOverRing
import Arche.Lessons.Linear.ConjugacyInGL2

namespace Arche.Lessons.Linear.NonsplitTorus

open Matrix
noncomputable section

variable {F : Type*} [Field F]
local notation "M" => Matrix (Fin 2) (Fin 2) F
local notation "G" => (Matrix (Fin 2) (Fin 2) F)ˣ

def NoRoot (g : M) := ∀ t : F, t ^ 2 - g.trace * t + g.det ≠ 0

def pair (g : M) (p : F × F) : M := p.1 • (1 : M) + p.2 • g

-- quoted result: grp.linear.two-by-two-trace-determinant-identity
theorem traceDet {R : Type*} [CommRing R] (x : Matrix (Fin 2) (Fin 2) R) :
    x * x = x.trace • x - x.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring

-- quoted result: grp.zoo.two-by-two-normal-form, part 3
theorem detPair (g : M) (a b : F) :
    (pair g (a,b)).det = a^2 + g.trace * a * b + g.det * b^2 := by
  simp [pair, det_fin_two, trace_fin_two]
  ring

-- quoted result: grp.zoo.two-by-two-normal-form, part 2.
-- The upper pivot calculation is the one in ConjugacyInGL2.
private theorem commutingWithUpperPivot {F : Type*} [Field F]
    (g x : Matrix (Fin 2) (Fin 2) F) (hp : g 0 1 ≠ 0) (h : x * g = g * x) :
    ∃ a b : F, x = a • (1 : Matrix (Fin 2) (Fin 2) F) + b • g := by
  let b := x 0 1 / g 0 1
  let a := x 0 0 - b * g 0 0
  have hb : b * g 0 1 = x 0 1 := div_mul_cancel₀ _ hp
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) F => X 0 0) h
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) F => X 0 1) h
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  have h10 : x 1 0 = b * g 1 0 := by
    apply mul_left_cancel₀ hp
    linear_combination -h00 - g 1 0 * hb
  have h11 : x 1 1 = a + b * g 1 1 := by
    apply mul_left_cancel₀ hp
    dsimp only [a]
    linear_combination -h01 - (g 1 1 - g 0 0) * hb
  refine ⟨a, b, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a, ← hb, h10, h11]

theorem normalForm (g x : M) (ns : ∀ a : F, g ≠ a • (1 : M)) :
    x * g = g * x ↔ ∃ p, pair g p = x := by
  constructor
  · intro h
    by_cases h01 : g 0 1 = 0
    · by_cases h10 : g 1 0 = 0
      · have hd : g = diagonal ![g 0 0,g 1 1] := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [h01,h10]
        have ne : g 0 0 ≠ g 1 1 := by
          intro e
          apply ns (g 1 1)
          ext i j
          fin_cases i <;> fin_cases j <;> simp [h01,h10,e]
        rw [hd] at h
        obtain ⟨d,rfl⟩ :=
          (ConjugacyInGL2.commuteWithDistinctDiagonal x _ _ ne).mp h
        let b := (d 0 - d 1) / (g 0 0 - g 1 1)
        have eq : b * (g 0 0 - g 1 1) = d 0 - d 1 :=
          div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
        refine ⟨(d 1 - b * g 1 1,b), ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [pair,h01,h10]
        linear_combination eq
      · have ht : xᵀ * gᵀ = gᵀ * xᵀ := by
          simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h.symm
        obtain ⟨a,b,e⟩ := commutingWithUpperPivot gᵀ xᵀ h10 ht
        exact ⟨(a,b), by simpa [pair] using congrArg Matrix.transpose e.symm⟩
    · obtain ⟨a,b,e⟩ := commutingWithUpperPivot g x h01 h
      exact ⟨(a,b),e.symm⟩
  · rintro ⟨p,rfl⟩
    simp [pair,add_mul,mul_add]

-- invertible-not-scalar
theorem invertibleNotScalar (g : M) (h : NoRoot g) :
    IsUnit g ∧ ∀ a : F, g ≠ a • (1 : M) := by
  constructor
  · apply (GeneralLinearOverRing.invertWithAdjugate g).1.mpr
    exact isUnit_iff_ne_zero.mpr (by simpa using h 0)
  · rintro a rfl
    apply h a
    simp
    ring

theorem pairInjective (g : M) (ns : ∀ a : F, g ≠ a • (1 : M)) :
    Function.Injective (pair g) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change a • (1 : M) + b • g = c • (1 : M) + d • g at h
  have e : b = d := by
    by_contra ne
    have eq : (b - d) • g = (c - a) • (1 : M) := by
      rw [sub_smul, sub_smul]
      linear_combination (norm := abel) h
    apply ns ((c - a) / (b - d))
    rw [div_eq_inv_mul, ← smul_smul, ← eq, inv_smul_smul₀ (sub_ne_zero.mpr ne)]
  subst d
  have ha := congrArg (fun A : M => A 0 0) (add_right_cancel h)
  simp at ha
  exact Prod.ext ha rfl

-- closed
theorem product (g : M) (a b c d : F) :
    pair g (a,b) * pair g (c,d) =
      pair g (a*c - g.det*b*d, a*d+c*b+g.trace*b*d) := by
  simp only [pair, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    traceDet g, smul_sub, smul_smul, add_smul, sub_smul]
  module

def K (g : M) : Subalgebra F M where
  carrier := Set.range (pair g)
  algebraMap_mem' a := ⟨(a,0), by simp [pair, Algebra.algebraMap_eq_smul_one]⟩
  zero_mem' := ⟨(0,0), by simp [pair]⟩
  one_mem' := ⟨(1,0), by simp [pair]⟩
  add_mem' := by
    rintro _ _ ⟨⟨a,b⟩,rfl⟩ ⟨⟨c,d⟩,rfl⟩
    exact ⟨(a+c,b+d), by simp [pair,add_smul,add_add_add_comm]⟩
  mul_mem' := by
    rintro _ _ ⟨⟨a,b⟩,rfl⟩ ⟨⟨c,d⟩,rfl⟩
    exact ⟨_,(product g a b c d).symm⟩

theorem comm (g : M) (x y : K g) : x * y = y * x := by
  obtain ⟨⟨a,b⟩,hx⟩ := x.property
  obtain ⟨⟨c,d⟩,hy⟩ := y.property
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  rw [← hx, ← hy, product, product]
  congr 2 <;> ring

def coordinates (g : M) (h : NoRoot g) : (F × F) ≃ₗ[F] K g :=
  LinearEquiv.ofBijective
    { toFun := fun p => ⟨pair g p, p, rfl⟩
      map_add' := by
        intro p q
        apply Subtype.ext
        change pair g (p+q) = pair g p + pair g q
        simp [pair,add_smul,add_add_add_comm]
      map_smul' := by
        intro c p
        apply Subtype.ext
        change pair g (c • p) = c • pair g p
        simp [pair,smul_add,smul_smul] }
    ⟨fun _ _ e => pairInjective g (invertibleNotScalar g h).2 (congrArg Subtype.val e),
      fun x => by obtain ⟨p,hp⟩ := x.property; exact ⟨p,Subtype.ext hp⟩⟩

theorem dimension (g : M) (h : NoRoot g) : Module.finrank F (K g) = 2 := by
  rw [← (coordinates g h).finrank_eq, Module.finrank_prod]
  simp

-- determinant-form
theorem determinantForm (g : M) (h : NoRoot g) (k : K g) (hk : k ≠ 0) :
    k.val.det ≠ 0 := by
  obtain ⟨⟨a,b⟩,e⟩ := k.property
  rw [← e, detPair]
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      intro hz
      apply hk
      apply Subtype.ext
      rw [← e]
      simp [pair,hz,hb]
    simpa [hb] using pow_ne_zero 2 ha
  · have factor : a^2 + g.trace*a*b + g.det*b^2 =
        b^2 * ((-a/b)^2 - g.trace * (-a/b) + g.det) := by
      field_simp
      ring
    rw [factor]
    exact mul_ne_zero (pow_ne_zero 2 hb) (h _)

-- inverse
def inverseInK (g : M) (k : K g) : K g :=
  k.val.det⁻¹ • (k.val.trace • (1 : K g) - k)

theorem inverseFormula (g : M) (h : NoRoot g) (k : K g) (hk : k ≠ 0) :
    k * inverseInK g k = 1 := by
  apply Subtype.ext
  change k.val * (k.val.det⁻¹ • (k.val.trace • (1 : M) - k.val)) = 1
  rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul, mul_one, traceDet,
    sub_sub_cancel, inv_smul_smul₀ (determinantForm g h k hk)]

theorem fieldK (g : M) (h : NoRoot g) : IsField (K g) :=
  ⟨⟨0,1,zero_ne_one⟩, comm g, fun {k} hk => ⟨_, inverseFormula g h k hk⟩⟩

def asGL (g : M) (h : NoRoot g) : G := (invertibleNotScalar g h).1.unit

abbrev C (g : M) (h : NoRoot g) := Subgroup.centralizer ({asGL g h} : Set G)

-- centraliser
theorem centraliser (g : M) (h : NoRoot g) (x : G) :
    x ∈ C g h ↔ x.val ∈ K g := by
  rw [C, Subgroup.mem_centralizer_singleton_iff]
  change x * asGL g h = asGL g h * x ↔ _
  rw [Units.ext_iff, Units.val_mul, Units.val_mul]
  exact normalForm g x.val (invertibleNotScalar g h).2

theorem unitCriterion (g : M) (h : NoRoot g) (k : K g) :
    IsUnit k.val ↔ k ≠ 0 := by
  constructor
  · rintro u rfl
    exact u.ne_zero rfl
  · intro hk
    exact (GeneralLinearOverRing.invertWithAdjugate _).1.mpr
      (isUnit_iff_ne_zero.mpr (determinantForm g h k hk))

def unitsEquiv (g : M) (h : NoRoot g) : (K g)ˣ ≃* C g h := by
  let f : (K g)ˣ →* G := Units.map (K g).val.toMonoidHom
  let j := f.codRestrict (C g h) (fun u => (centraliser g h _).mpr u.val.property)
  apply MulEquiv.ofBijective j
  constructor
  · intro u v e
    exact Units.ext (Subtype.ext (congrArg (fun z : C g h => z.val.val) e))
  · intro x
    let k : K g := ⟨x.val.val,(centraliser g h _).mp x.property⟩
    have hk : k ≠ 0 := (unitCriterion g h k).mp x.val.isUnit
    have e := inverseFormula g h k hk
    exact ⟨⟨k,_,e,(comm g _ _).trans e⟩,Subtype.ext (Units.ext rfl)⟩

-- cyclic: Mathlib's IsCyclic instance on finite field units (RingTheory.IntegralDomain).
theorem cyclic (g : M) (h : NoRoot g) [Finite F] :
    Nat.card (K g) = Nat.card F ^ 2 ∧ Nat.card (C g h) = Nat.card F ^ 2 - 1 ∧
    IsCyclic (C g h) := by
  have count : Nat.card (K g) = Nat.card F ^ 2 := by
    rw [← Nat.card_congr (coordinates g h).toEquiv, Nat.card_prod, pow_two]
  let : Finite (K g) := Finite.of_equiv _ (coordinates g h).toEquiv
  let : Field (K g) := (fieldK g h).toField
  let e := unitsEquiv g h
  refine ⟨count, ?_, isCyclic_of_surjective e.toMonoidHom e.surjective⟩
  rw [← Nat.card_congr e.toEquiv, Nat.card_units, count]

-- regular: restrict the matrix action to nonzero columns.
abbrev V (F : Type*) [Field F] := {v : Fin 2 → F // v ≠ 0}

@[instance_reducible] def action (g : M) (h : NoRoot g) : MulAction (C g h) (V F) where
  smul x v := ⟨x.val.val *ᵥ v.val, fun hz =>
    v.property (mulVec_injective_of_isUnit x.val.isUnit (hz.trans (mulVec_zero _).symm))⟩
  one_smul v := Subtype.ext (one_mulVec v.val)
  mul_smul x y v := Subtype.ext (mulVec_mulVec v.val x.val.val y.val.val).symm

theorem fixed (g : M) (h : NoRoot g) (v : V F) (x : C g h)
    (e : x.val.val *ᵥ v.val = v.val) : x = 1 := by
  let k : K g := ⟨x.val.val, (centraliser g h _).mp x.property⟩
  have hz : (k - 1 : K g).val *ᵥ v.val = 0 := by
    change (x.val.val - 1) *ᵥ v.val = 0
    rw [sub_mulVec, one_mulVec, e, sub_self]
  have eq : k - 1 = 0 := by
    by_contra ne
    have u := (unitCriterion g h _).mpr ne
    exact v.property (mulVec_injective_of_isUnit u (hz.trans (mulVec_zero _).symm))
  exact Subtype.ext (Units.ext (congrArg Subtype.val (sub_eq_zero.mp eq)))

theorem vectorCount (F : Type*) [Field F] [Finite F] :
    Nat.card (V F) = Nat.card F ^ 2 - 1 := by
  classical
  let := Fintype.ofFinite F
  change Nat.card {v : Fin 2 → F // ¬v = 0} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]

theorem regular (g : M) (h : NoRoot g) [Finite F] :
    (∀ v : V F, ∀ x : C g h, x.val.val *ᵥ v.val = v.val → x = 1) ∧
    (∀ v w : V F, ∃ x : C g h, x.val.val *ᵥ v.val = w.val) := by
  refine ⟨fixed g h, ?_⟩
  let := action g h
  intro v w
  have hs : Nat.card (MulAction.stabilizer (C g h) v) = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨1,fun x => Subtype.ext ?_⟩
    exact fixed g h v x.val (congrArg Subtype.val
      (show x.val • v = v from x.property))
  -- grp.actions.orbit-stabiliser-finite-count, via Mathlib's orbit-stabiliser equivalence.
  have ho := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (C g h) v)
  rw [Nat.card_prod, hs, mul_one, (cyclic g h).2.1, ← vectorCount F] at ho
  have onto := ((Nat.bijective_iff_injective_and_card
    (Subtype.val : MulAction.orbit (C g h) v → V F)).mpr
      ⟨Subtype.val_injective,ho⟩).2
  obtain ⟨u,hu⟩ := onto w
  obtain ⟨x,hx⟩ := MulAction.mem_orbit_iff.mp u.property
  exact ⟨x, congrArg Subtype.val (hx.trans hu)⟩

-- existence: coefficients of (X-a)(X-b), indexed by unordered pairs including doubles.
def rooted (F : Type*) [Field F] : Set (F × F) :=
  {p | ∃ a : F, a^2 - p.1*a + p.2 = 0}

def rootsToCoeffs : Sym2 F → F × F :=
  Sym2.lift ⟨fun a b => (a+b,a*b), fun a b => Prod.ext (add_comm a b) (mul_comm a b)⟩

theorem rootRange (F : Type*) [Field F] :
    Set.range (rootsToCoeffs (F := F)) = rooted F := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    induction t using Sym2.inductionOn with
    | _ a b =>
      exact ⟨a,show a^2 - (a+b)*a + a*b = 0 by ring⟩
  · rintro ⟨a,ha⟩
    refine ⟨s(a,p.1-a), ?_⟩
    change (a+(p.1-a),a*(p.1-a)) = p
    exact Prod.ext (by dsimp; ring) (by dsimp; linear_combination -ha)

theorem rootCount (F : Type*) [Field F] [Finite F] :
    Nat.card (rooted F) = Nat.card F * (Nat.card F + 1) / 2 := by
  have inj : Function.Injective (rootsToCoeffs (F := F)) := by
    intro x y
    induction x, y using Sym2.inductionOn₂ with
    | _ a b c d =>
      change (a+b,a*b) = (c+d,c*d) → _
      rw [Prod.mk.injEq, Sym2.eq_iff]
      rintro ⟨hs,hp⟩
      have e : (a-c)*(a-d) = 0 := by linear_combination a*hs - hp
      rcases mul_eq_zero.mp e with he | he
      · exact Or.inl ⟨sub_eq_zero.mp he, by linear_combination hs - he⟩
      · exact Or.inr ⟨sub_eq_zero.mp he, by linear_combination hs - he⟩
  let := Fintype.ofFinite F
  rw [← rootRange, Nat.card_congr (Equiv.ofInjective _ inj).symm,
    Nat.card_eq_fintype_card, Sym2.card, Nat.choose_two_right, Nat.add_sub_cancel,
    mul_comm, Nat.card_eq_fintype_card]

variable (F) in
theorem existence [Finite F] : ∃ g : G, NoRoot g.val := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have lt : Nat.card (rooted F) < Nat.card (F × F) := by
    rw [rootCount, Nat.card_prod, Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
    nlinarith
  obtain ⟨⟨s,d⟩,hp⟩ : ∃ p, p ∉ rooted F := by
    by_contra! h
    have e : rooted F = Set.univ := Set.eq_univ_of_forall h
    rw [e, Nat.card_congr (Equiv.Set.univ _)] at lt
    exact (lt_irrefl _ lt)
  let g : M := !![0,-d;1,s]
  have h : NoRoot g := by
    intro t ht
    apply hp
    exact ⟨t,by simpa [g,trace_fin_two,det_fin_two] using ht⟩
  exact ⟨asGL g h,h⟩

/-- Parts 1–3 of grp.linear.nonsplit-torus-of-gl2, for a given rootless matrix. -/
structure Torus (g : M) (h : NoRoot g) : Prop where
  unit : IsUnit g
  nonscalar : ∀ a : F, g ≠ a • (1 : M)
  independent : Function.Injective (pair g)
  dimension : Module.finrank F (K g) = 2
  field : IsField (K g)
  inverse : ∀ k : K g, k ≠ 0 → k * inverseInK g k = 1
  membership : ∀ x : G, x ∈ C g h ↔ x.val ∈ K g
  nonzero : ∀ k : K g, IsUnit k.val ↔ k ≠ 0
  units : Nonempty ((K g)ˣ ≃* C g h)
  finite : Finite F → Nat.card (K g) = Nat.card F ^ 2 ∧
    Nat.card (C g h) = Nat.card F ^ 2 - 1 ∧ IsCyclic (C g h)
  vectors : Finite F → Nat.card (V F) = Nat.card F ^ 2 - 1
  regular : Finite F →
    (∀ v : V F, ∀ x : C g h, x.val.val *ᵥ v.val = v.val → x = 1) ∧
    (∀ v w : V F, ∃ x : C g h, x.val.val *ᵥ v.val = w.val)

/-- grp.linear.nonsplit-torus-of-gl2.proof-the-commuting-matrices-form-a-field.
The existence clause is independent of the choice of a matrix in the first clause. -/
theorem nonsplitTorus (F : Type*) [Field F] :
    (∀ g : Matrix (Fin 2) (Fin 2) F, ∀ h : NoRoot g, Torus g h) ∧
    (Finite F → ∃ g : (Matrix (Fin 2) (Fin 2) F)ˣ, NoRoot g.val) := by
  constructor
  · intro g h
    obtain ⟨u,ns⟩ := invertibleNotScalar g h
    exact ⟨u, ns, pairInjective g ns, dimension g h, fieldK g h, inverseFormula g h,
      centraliser g h, unitCriterion g h, ⟨unitsEquiv g h⟩, fun _ => cyclic g h,
      fun _ => vectorCount F, fun _ => regular g h⟩
  · exact fun _ => existence F

end
end Arche.Lessons.Linear.NonsplitTorus
