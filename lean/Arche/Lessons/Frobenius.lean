import Arche.Lessons.Category.CofinalStages
import Arche.Lessons.Rings.Residues
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Topology.Instances.ZMod

/-! M075. Read exponents on the actual finite subfields and glue them back.
The index type need not be linearly ordered. -/

noncomputable section
namespace Arche.Frobenius
open Arche.FiniteTowers Arche.Residues FiniteField
open scoped Topology

structure Degrees (I : Type) where
  d : I → ℕ
  pos : ∀ i, 0 < d i
  rel : I → I → Prop
  dvd : ∀ {i j}, rel i j → d i ∣ d j
  upper : ∀ i j, ∃ k, rel i k ∧ rel j k

variable {I : Type} (s : Degrees I)

abbrev Degrees.reduce (i j : I) (h : s.rel i j) : ZMod (s.d j) →+* ZMod (s.d i) :=
  ZMod.castHom (s.dvd h) _

abbrev Limit := families s.reduce

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]

/-- These are properties of the fields, with no automorphisms in the hypotheses. -/
structure Tower : Prop where
  finite : ∀ i, Finite (K F E (s.d i))
  degree : ∀ i, Module.finrank F (K F E (s.d i)) = s.d i
  cover : ∀ x : E, ∃ i, x ∈ K F E (s.d i)

abbrev phi [Algebra.IsAlgebraic F E] := frobeniusAlgEquivOfAlgebraic F E

variable {s F E} [Algebra.IsAlgebraic F E]

theorem turns (n : ℕ) (x : E) : (phi F E ^ n) x = x ^ (Fintype.card F ^ n) := by
  rw [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate]

omit [Algebra.IsAlgebraic F E] in
theorem stable {d : ℕ} (σ : Gal(E/F)) {x : E} (hx : x ∈ K F E d) :
    σ x ∈ K F E d := by
  rw [fixed] at hx ⊢
  rw [← map_pow, hx]

namespace Tower
variable (T : Tower s F E)

include T in
theorem powerTest (i : I) (a b : ℕ) :
    (∀ x ∈ K F E (s.d i), (phi F E ^ a) x = (phi F E ^ b) x) ↔
      (a : ZMod (s.d i)) = b := by
  let L := K F E (s.d i)
  let : Finite L := T.finite i
  have period : (a : ZMod (s.d i)) = b ↔ phi F L ^ a = phi F L ^ b := by
    rw [ZMod.natCast_eq_natCast_iff, pow_eq_pow_iff_modEq,
      show orderOf (phi F L) = s.d i from
        (orderOf_frobeniusAlgEquivOfAlgebraic F L).trans (T.degree i)]
  rw [period]
  constructor
  · intro h
    ext x
    simpa only [turns, IntermediateField.coe_pow] using h x x.property
  · intro h x hx
    have e := congrArg (fun σ : Gal(L/F) => (σ ⟨x, hx⟩ : E)) h
    simpa only [turns, IntermediateField.coe_pow] using e

include T in
theorem readStage (σ : Gal(E/F)) (i : I) :
    ∃ a : ℕ, ∀ x ∈ K F E (s.d i), σ x = (phi F E ^ a) x := by
  let L := K F E (s.d i)
  let : Finite L := T.finite i
  let f : Gal(L/F) :=
    { toFun := fun x => ⟨σ x, stable σ x.property⟩
      invFun := fun x => ⟨σ.symm x, stable σ.symm x.property⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x)
      map_mul' := fun x y => Subtype.ext (map_mul σ x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add σ x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul σ c x.val) }
  obtain ⟨a, ha⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow F L).surjective f
  refine ⟨a.val, fun x hx => ?_⟩
  have e := congrArg (fun g : Gal(L/F) => (g ⟨x, hx⟩ : E)) ha.symm
  change σ x = ((phi F L ^ a.val) ⟨x, hx⟩ : E) at e
  simpa only [turns, IntermediateField.coe_pow] using e

def exponent (σ : Gal(E/F)) (i : I) : ℕ := (T.readStage σ i).choose

theorem readAt (σ : Gal(E/F)) (i : I) {x : E} (hx : x ∈ K F E (s.d i)) :
    σ x = (phi F E ^ T.exponent σ i) x := (T.readStage σ i).choose_spec x hx

def record (σ : Gal(E/F)) : Limit s :=
  ⟨fun i => (T.exponent σ i : ZMod (s.d i)), by
    intro i j h
    rw [map_natCast]
    exact (T.powerTest i _ _).mp fun x hx =>
      (T.readAt σ j (repeatBlock F E (s.dvd h) hx)).symm.trans (T.readAt σ i hx)⟩

theorem sameStage (σ τ : Gal(E/F)) (i : I) :
    (T.record σ).val i = (T.record τ).val i ↔
      ∀ x ∈ K F E (s.d i), σ x = τ x := by
  rw [show (T.record σ).val i = (T.exponent σ i : ZMod (s.d i)) from rfl,
      show (T.record τ).val i = (T.exponent τ i : ZMod (s.d i)) from rfl,
      ← T.powerTest]
  exact forall_congr' fun x => forall_congr' fun hx => by
    rw [T.readAt σ i hx, T.readAt τ i hx]

def index (x : E) : I := (T.cover x).choose

def act (a : Limit s) (x : E) : E :=
  (phi F E ^ (a.val (T.index x)).val) x

theorem reduceAt (a : Limit s) {i j : I} (h : s.rel i j) :
    ((a.val j).val : ZMod (s.d i)) = a.val i := by
  let : NeZero (s.d j) := ⟨(s.pos j).ne'⟩
  have e := a.property i j h
  rwa [← ZMod.natCast_zmod_val (a.val j), map_natCast] at e

/-- Either choice agrees with the power at a common stage, even off a chain. -/
theorem actAt (a : Limit s) (i : I) {x : E} (hx : x ∈ K F E (s.d i)) (n : ℕ)
    (hn : (n : ZMod (s.d i)) = a.val i) : T.act a x = (phi F E ^ n) x := by
  obtain ⟨k, hk, hi⟩ := s.upper (T.index x) i
  have h : x ∈ K F E (s.d (T.index x)) := (T.cover x).choose_spec
  let : NeZero (s.d (T.index x)) := ⟨(s.pos _).ne'⟩
  exact ((T.powerTest _ _ _).mpr
    ((reduceAt a hk).trans (ZMod.natCast_zmod_val _).symm) x h).symm.trans
      ((T.powerTest i _ _).mpr ((reduceAt a hi).trans hn.symm) x hx)

theorem atStage (a : Limit s) (i : I) {x : E} (hx : x ∈ K F E (s.d i)) :
    T.act a x = (phi F E ^ (a.val i).val) x := by
  let : NeZero (s.d i) := ⟨(s.pos i).ne'⟩
  exact T.actAt a i hx _ (ZMod.natCast_zmod_val _)

theorem add (a b : Limit s) (x : E) : T.act (a+b) x = T.act a (T.act b x) := by
  obtain ⟨i, hi⟩ := T.cover x
  let : NeZero (s.d i) := ⟨(s.pos i).ne'⟩
  rw [T.actAt (a+b) i hi ((a.val i).val + (b.val i).val)
    (by rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; rfl),
    pow_add, AlgEquiv.mul_apply, T.atStage b i hi, T.atStage a i (stable _ hi)]

theorem zero (x : E) : T.act 0 x = x := by
  obtain ⟨i, hi⟩ := T.cover x
  rw [T.actAt 0 i hi 0 (by rw [Nat.cast_zero]; rfl), pow_zero, AlgEquiv.one_apply]

omit [Algebra.IsAlgebraic F E] in
include T in
theorem together (x y : E) : ∃ i, x ∈ K F E (s.d i) ∧ y ∈ K F E (s.d i) := by
  obtain ⟨i, hi⟩ := T.cover x
  obtain ⟨j, hj⟩ := T.cover y
  obtain ⟨k, hik, hjk⟩ := s.upper i j
  exact ⟨k, repeatBlock F E (s.dvd hik) hi, repeatBlock F E (s.dvd hjk) hj⟩

def glue (a : Limit s) : Gal(E/F) where
  toFun := T.act a
  invFun := T.act (-a)
  left_inv x := by rw [← T.add, neg_add_cancel, T.zero]
  right_inv x := by rw [← T.add, add_neg_cancel, T.zero]
  map_add' x y := by
    obtain ⟨i, hx, hy⟩ := T.together x y
    rw [T.atStage a i (add_mem hx hy), map_add, T.atStage a i hx, T.atStage a i hy]
  map_mul' x y := by
    obtain ⟨i, hx, hy⟩ := T.together x y
    rw [T.atStage a i (mul_mem hx hy), map_mul, T.atStage a i hx, T.atStage a i hy]
  map_smul' c x := by
    obtain ⟨i, hx⟩ := T.cover x
    rw [T.atStage a i (show c • x ∈ K F E (s.d i) from (K F E _).smul_mem hx), map_smul, T.atStage a i hx]

theorem record_glue (a : Limit s) : T.record (T.glue a) = a := by
  apply Subtype.ext
  funext i
  let : NeZero (s.d i) := ⟨(s.pos i).ne'⟩
  exact ((T.powerTest i (T.exponent (T.glue a) i) (a.val i).val).mp fun _ hx =>
    (T.readAt (T.glue a) i hx).symm.trans (T.atStage a i hx)).trans (ZMod.natCast_zmod_val _)

theorem glue_record (σ : Gal(E/F)) : T.glue (T.record σ) = σ := by
  ext x
  obtain ⟨i, hi⟩ := T.cover x
  exact (T.actAt (T.record σ) i hi _ (show (T.exponent σ i : ZMod (s.d i)) = _ from rfl)).trans
    (T.readAt σ i hi).symm

def comparison : Multiplicative (Limit s) ≃* Gal(E/F) where
  toFun a := T.glue a.toAdd
  invFun σ := Multiplicative.ofAdd (T.record σ)
  left_inv a := congrArg Multiplicative.ofAdd (T.record_glue a.toAdd)
  right_inv := T.glue_record
  map_mul' a b := AlgEquiv.ext (T.add a.toAdd b.toAdd)


omit [Algebra.IsAlgebraic F E] in
include T in
theorem finiteTest {X : Set E} (h : X.Finite) : ∃ i, X ⊆ K F E (s.d i) := by
  induction X, h using Set.Finite.induction_on with
  | empty => exact ⟨(T.cover 0).choose, Set.empty_subset _⟩
  | @insert x X _ _ ih =>
    obtain ⟨i, hi⟩ := T.cover x
    obtain ⟨j, hj⟩ := ih
    obtain ⟨k, hik, hjk⟩ := s.upper i j
    exact ⟨k, Set.insert_subset (repeatBlock F E (s.dvd hik) hi)
      (fun _ hx => repeatBlock F E (s.dvd hjk) (hj hx))⟩

omit [Algebra.IsAlgebraic F E] in
include T in
theorem krull (σ : Gal(E/F)) (V : Set Gal(E/F)) :
    V ∈ 𝓝 σ ↔ ∃ i, ∀ τ : Gal(E/F), (∀ x ∈ K F E (s.d i), τ x = σ x) → τ ∈ V := by
  rw [← map_mul_left_nhds_one σ, Filter.mem_map, krullTopology_mem_nhds_one_iff]
  constructor
  · rintro ⟨L, hL, h⟩
    let : Finite L := Module.finite_of_finite F
    obtain ⟨i, hi⟩ := T.finiteTest (Set.toFinite (L : Set E))
    refine ⟨i, fun τ ht => ?_⟩
    have mem : σ⁻¹ * τ ∈ L.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      rw [AlgEquiv.mul_apply, ht x (hi hx), ← AlgEquiv.mul_apply, inv_mul_cancel,
        AlgEquiv.one_apply]
    have hv : σ * (σ⁻¹ * τ) ∈ V := h mem
    rwa [mul_inv_cancel_left] at hv
  · rintro ⟨i, hi⟩
    let := T.finite i
    refine ⟨K F E (s.d i), inferInstance, fun τ hτ => hi (σ * τ) ?_⟩
    intro x hx
    rw [AlgEquiv.mul_apply, (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ x hx]

theorem continuous_record : Continuous T.record := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro σ
  rw [ContinuousAt, nhds_discrete (ZMod (s.d i)), Filter.tendsto_pure]
  exact (T.krull σ _).mpr ⟨i, fun τ h => (T.sameStage τ σ i).mpr h⟩

theorem continuous_glue : Continuous T.glue := by
  apply continuous_iff_continuousAt.mpr
  intro a V hV
  obtain ⟨i, hi⟩ := (T.krull _ _).mp hV
  have H : Continuous (fun b : Limit s => b.val i) :=
    (continuous_apply i).comp continuous_subtypeVal
  have h := H.tendsto a
  rw [nhds_discrete (ZMod (s.d i)), Filter.tendsto_pure] at h
  rw [Filter.mem_map]
  exact Filter.mem_of_superset h fun b hb => hi (T.glue b) ((T.sameStage _ _ i).mp
    (by rw [T.record_glue, T.record_glue]; exact hb))

def homeomorphism : Limit s ≃ₜ Gal(E/F) where
  toFun := T.glue
  invFun := T.record
  left_inv := T.record_glue
  right_inv := T.glue_record
  continuous_toFun := T.continuous_glue
  continuous_invFun := T.continuous_record

include T in
theorem imitate (σ : Gal(E/F)) (V : Set Gal(E/F)) (hV : V ∈ 𝓝 σ) :
    ∃ n : ℕ, phi F E ^ n ∈ V := by
  obtain ⟨i, hi⟩ := (T.krull σ V).mp hV
  exact ⟨T.exponent σ i, hi _ fun _ hx => (T.readAt σ i hx).symm⟩

include T in
theorem dense : Dense (Subgroup.zpowers (phi F E) : Set Gal(E/F)) := by
  intro σ
  apply mem_closure_iff_nhds.mpr
  intro V hV
  obtain ⟨n, hn⟩ := T.imitate σ V hV
  exact ⟨_, hn, Subgroup.npow_mem_zpowers _ _⟩

include T in
theorem fixedField (i : I) (hi : s.d i = 1) (x : E) :
    ((∀ σ ∈ Subgroup.zpowers (phi F E), σ x = x) ↔ x ∈ Set.range (algebraMap F E)) ∧
    ((∀ σ : Gal(E/F), σ x = x) ↔ x ∈ Set.range (algebraMap F E)) := by
  have base : K F E 1 = ⊥ := by
    have h := T.degree i
    rw [hi] at h
    exact IntermediateField.finrank_eq_one_iff.mp h
  have fwd (hx : phi F E x = x) : x ∈ Set.range (algebraMap F E) := by
    rw [← IntermediateField.mem_bot, ← base, fixed, pow_one]
    exact hx
  have back (hx : x ∈ Set.range (algebraMap F E)) (σ : Gal(E/F)) : σ x = x := by
    obtain ⟨c, rfl⟩ := hx
    exact σ.commutes c
  exact ⟨⟨fun h => fwd (h _ (Subgroup.mem_zpowers _)), fun h σ _ => back h σ⟩,
    ⟨fun h => fwd (h _), back⟩⟩

end Tower

namespace Tower
variable (T : Tower s F E)

theorem oneTurn : T.record (phi F E) = 1 := by
  apply Subtype.ext
  funext i
  exact ((T.powerTest i (T.exponent (phi F E) i) 1).mp fun x hx => by
    rw [pow_one]
    exact (T.readAt _ i hx).symm).trans Nat.cast_one

theorem integer (z : ℤ) (i : I) :
    (T.record (phi F E ^ z)).val i = (z : ZMod (s.d i)) := by
  have e : T.record (phi F E ^ z) = z • T.record (phi F E) :=
    congrArg Multiplicative.toAdd (map_zpow T.comparison.symm (phi F E) z)
  rw [e, T.oneTurn, zsmul_one]
  exact map_intCast (project s.reduce i) z

theorem triple (σ : Gal(E/F)) : T.record (σ ^ 3) = 3 * T.record σ := by
  have e : T.record (σ ^ 3) = 3 • T.record σ :=
    congrArg Multiplicative.toAdd (map_pow T.comparison.symm σ 3)
  rw [e, nsmul_eq_mul, Nat.cast_ofNat]

theorem cube (σ : Gal(E/F)) :
    σ ^ 3 = phi F E ↔ ∀ i, 3 * (T.record σ).val i = 1 := by
  rw [← T.homeomorphism.symm.injective.eq_iff]
  change T.record (σ ^ 3) = T.record (phi F E) ↔ _
  rw [T.triple, T.oneTurn]
  constructor
  · intro h i
    exact congrArg (fun a : Limit s => a.val i) h
  · intro h
    apply Subtype.ext
    funext i
    have := h i
    exact this
end Tower

abbrev allDegrees : Degrees Modulus where
  d := Subtype.val
  pos := Subtype.property
  rel i j := i.val ∣ j.val
  dvd h := h
  upper := common

abbrev doubles : Degrees ℕ where
  d i := 2 ^ i
  pos i := pow_pos (by decide) i
  rel := (· ≤ ·)
  dvd h := pow_dvd_pow _ h
  upper i j := ⟨max i j, le_max_left _ _, le_max_right _ _⟩

abbrev Full := Limit allDegrees
abbrev Binary := Limit doubles
abbrev forgetOdd : Full →+* Binary := restrict (by decide : 0 < 2)

section Actual
variable (F Ω : Type*) [Field F] [Fintype F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

theorem full : Tower allDegrees F Ω where
  finite i := finiteStage F Ω i.property
  degree i := stageDegree F Ω i.property
  cover x := by
    obtain ⟨i, hi⟩ := (show x ∈ stages F Ω Nat.succ by rw [allPositive]; trivial)
    exact ⟨⟨_, i.succ_pos⟩, hi⟩

def U : IntermediateField F Ω :=
  (unionField F Ω _ (fun n => pow_pos (by decide : 0 < 2) n) (powerDirected 2)).choose

theorem memU (x : Ω) : x ∈ U F Ω ↔ ∃ n : ℕ, x ∈ K F Ω (2 ^ n) :=
  (unionField F Ω _ (fun n => pow_pos (by decide : 0 < 2) n) (powerDirected 2)).choose_spec x

omit [IsAlgClosure F Ω] in
theorem inStage {V : IntermediateField F Ω} (x : V) (d : ℕ) :
    x ∈ K F V d ↔ x.val ∈ K F Ω d := by
  rw [fixed, fixed, ← IntermediateField.coe_pow]
  exact Subtype.val_injective.eq_iff.symm

omit [IsAlgClosure F Ω] in
theorem sameField {V : IntermediateField F Ω} {d : ℕ} (h : K F Ω d ≤ V) :
    IntermediateField.lift (K F V d) = K F Ω d := by
  apply SetLike.ext
  intro x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (inStage F Ω y _).mp hy
  · intro hx
    let y : V := ⟨x, h hx⟩
    exact ⟨y, (inStage F Ω y _).mpr hx, rfl⟩

/-- Recover the finite stages inside any intermediate field that is this union. -/
theorem ofUnion (V : IntermediateField F Ω)
    (h : ∀ x : Ω, x ∈ V ↔ ∃ i, x ∈ K F Ω (s.d i)) : Tower s F V := by
  have eq (i : I) := sameField F Ω (V := V) (d := s.d i)
    (fun x hx => (h x).mpr ⟨i, hx⟩)
  constructor
  · intro i
    have : Finite (IntermediateField.lift (K F V (s.d i))) := by
      rw [eq]
      exact finiteStage F Ω (s.pos i)
    exact Finite.of_injective _ (IntermediateField.liftAlgEquiv _).injective
  · intro i
    rw [(IntermediateField.liftAlgEquiv _).toLinearEquiv.finrank_eq, eq]
    exact stageDegree F Ω (s.pos i)
  · intro x
    obtain ⟨i, hi⟩ := (h _).mp x.property
    exact ⟨i, (inStage F Ω x _).mpr hi⟩

theorem binary : Tower doubles F (U F Ω) := ofUnion F Ω _ (memU F Ω)

/-- The selected coordinates give the restriction of the actual map. -/
theorem square (a : Full) (x : U F Ω) :
    ((binary F Ω).glue (forgetOdd a) x : Ω) = (full F Ω).glue a x.val := by
  obtain ⟨i, h⟩ := (binary F Ω).cover x
  let m : Modulus := ⟨_, doubles.pos i⟩
  have hx : x.val ∈ K F Ω (allDegrees.d m) := (inStage F Ω x _).mp h
  change ((binary F Ω).act _ x : Ω) = (full F Ω).act _ _
  rw [(binary F Ω).atStage _ i h, (full F Ω).atStage _ m hx, turns, turns,
    IntermediateField.coe_pow]
  rfl

theorem onto (F Ω : Type*) [Field F] [Fintype F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] : Function.Surjective forgetOdd := by
  intro b
  let σ := (binary F Ω).glue b
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  let : Algebra.IsAlgebraic (U F Ω) Ω := Algebra.IsAlgebraic.tower_top (K := F) _
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (E := Ω) ((U F Ω).val.comp σ.toAlgHom)
  let τ := (Algebra.IsAlgebraic.algEquivEquivAlgHom F Ω).symm f
  refine ⟨(full F Ω).record τ, (binary F Ω).homeomorphism.injective ?_⟩
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  change ((binary F Ω).glue _ x : Ω) = (σ x : Ω)
  rw [square, (full F Ω).glue_record]
  exact DFunLike.congr_fun hf x

theorem noRoot (σ : Gal(Ω/F)) : σ ^ 3 ≠ phi F Ω := by
  intro h
  have e : 3 * ((full F Ω).record σ).val ⟨3, by decide⟩ = 1 :=
    ((full F Ω).cube σ).mp h _
  exact (by decide : ∀ a : ZMod 3, 3 * a ≠ 1) _ e

end Actual

theorem divideThree (r : ℕ) : ∃! a : ZMod (2 ^ r), 3 * a = 1 := by
  let u := ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right r)
  have e : (u : ZMod (2^r)) = 3 := by rw [show (u : ZMod (2^r)) = ↑(3:ℕ) from rfl, Nat.cast_ofNat]
  rw [← e]
  refine ⟨↑u⁻¹, u.mul_inv, fun a ha => ?_⟩
  rw [← u.inv_mul_cancel_left a, ha, mul_one]

def third : Binary :=
  ⟨fun r => (divideThree r).choose, by
    intro i j h
    apply (divideThree i).unique _ (divideThree i).choose_spec.1
    have e := congrArg (doubles.reduce i j h) (divideThree j).choose_spec.1
    rwa [map_mul, map_ofNat, map_one] at e⟩

theorem third_eq (r : ℕ) : 3 * third.val r = 1 := (divideThree r).choose_spec.1

theorem noInteger (z : ℤ) : ¬ ∀ r : ℕ, 3 * (z : ZMod (2^r)) = 1 := by
  intro h
  let n := 3 * z - 1
  have hn : n ≠ 0 := by unfold n; omega
  have hd : ((2 ^ n.natAbs : ℕ) : ℤ) ∣ n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [n, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one, h, sub_self]
  exact n.natAbs.lt_two_pow_self.not_ge (by
    simpa using Int.natAbs_le_of_dvd_ne_zero hd hn)

section Answers
variable (F Ω : Type*) [Field F] [Fintype F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

theorem root : ∃! σ : Gal((U F Ω)/F), σ ^ 3 = phi F (U F Ω) := by
  let T := binary F Ω
  refine ⟨T.glue third, (T.cube _).mpr (by rw [T.record_glue]; exact third_eq), ?_⟩
  intro σ h
  apply T.homeomorphism.symm.injective
  change T.record σ = T.record (T.glue third)
  rw [T.record_glue]
  exact Subtype.ext (funext fun r => (divideThree r).unique ((T.cube _).mp h r) (third_eq r))

theorem outside : (binary F Ω).glue third ∉ Subgroup.zpowers (phi F (U F Ω)) := by
  rintro ⟨z, hz⟩
  dsimp only at hz
  let T := binary F Ω
  apply noInteger z
  intro r
  change 3 * (z : ZMod (doubles.d r)) = 1
  rw [← T.integer z r, hz, T.record_glue]
  exact third_eq r

theorem fullOutside : ∃ σ : Gal(Ω/F), σ ∉ Subgroup.zpowers (phi F Ω) := by
  obtain ⟨a, ha⟩ := onto F Ω third
  refine ⟨(full F Ω).glue a, ?_⟩
  rintro ⟨z, hz⟩
  dsimp only at hz
  apply noInteger z
  intro r
  let i : Modulus := ⟨_, doubles.pos r⟩
  change 3 * (z : ZMod (allDegrees.d i)) = 1
  rw [← (full F Ω).integer z i, hz, (full F Ω).record_glue]
  change 3 * (forgetOdd a).val r = 1
  rw [ha]
  exact third_eq r

theorem lost (F Ω : Type*) [Field F] [Fintype F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] :
    ∃ a b : Full, forgetOdd a = forgetOdd b ∧ a.val ⟨3, by decide⟩ ≠ b.val ⟨3, by decide⟩ := by
  obtain ⟨a, ha⟩ := onto F Ω third
  refine ⟨3*a, 1, ?_, ?_⟩
  · rw [map_mul, map_ofNat, ha, map_one]
    exact Subtype.ext (funext third_eq)
  · exact (by decide : ∀ a : ZMod 3, 3 * a ≠ 1) _

/-- Apply the actual cocone theorem of M076 to the two systems of functions. -/
def legs (σ : Gal(Ω/F)) :
    CofinalStages.Family (CofinalStages.fields F Ω) Set.univ Ω where
  leg _ _ := TypeCat.ofHom fun x => σ x.val
  agree _ _ _ := rfl

theorem factorialTest (σ τ : Gal(Ω/F)) :
    σ = τ ↔ ∀ n : ℕ, 0 < n → ∀ x ∈ K F Ω n.factorial, σ x = τ x := by
  refine ⟨by rintro rfl; exact fun _ _ _ _ => rfl, fun h => ?_⟩
  have e : CofinalStages.restrict CofinalStages.factorials (legs F Ω σ) =
      CofinalStages.restrict CofinalStages.factorials (legs F Ω τ) := by
    apply CofinalStages.Family.ext
    funext d hd
    obtain ⟨n, hn, rfl⟩ := hd
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    exact funext fun x => h n hn x.val x.property
  have eql : legs F Ω σ = legs F Ω τ := ((CofinalStages.fieldReturn F Ω Ω).1 _).unique e rfl
  apply AlgEquiv.ext
  intro x
  obtain ⟨d, hx⟩ := (full F Ω).cover x
  let i : CofinalStages.Degree := ⟨d.val, d.property⟩
  exact congrArg (fun b : CofinalStages.Family (CofinalStages.fields F Ω) Set.univ Ω =>
    b.leg i trivial ⟨x, hx⟩) eql

end Answers

theorem solves : 3 * third = 1 := Subtype.ext (funext third_eq)

theorem divideFamily (a : Binary) : 3 * (third * a) = a := by
  rw [← mul_assoc, solves, one_mul]

section Test
variable (F Ω : Type*) [Field F] [Fintype F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

theorem cubeRootOf (σ : Gal((U F Ω)/F)) :
    ((binary F Ω).glue (third * (binary F Ω).record σ)) ^ 3 = σ := by
  let T := binary F Ω
  apply T.homeomorphism.symm.injective
  change T.record ((T.glue (third * T.record σ)) ^ 3) = T.record σ
  rw [T.triple, T.record_glue, divideFamily]

theorem distinguish : ¬ Nonempty (Gal(Ω/F) ≃* Gal((U F Ω)/F)) := by
  rintro ⟨e⟩
  let σ := e (phi F Ω)
  let τ := (binary F Ω).glue (third * (binary F Ω).record σ)
  have h : τ ^ 3 = σ := cubeRootOf F Ω σ
  exact noRoot F Ω (e.symm τ) (by rw [← map_pow, h]; exact e.symm_apply_apply _)

theorem twoTests :
    (∀ x ∈ K F Ω 2, phi F Ω x = (phi F Ω ^ 3) x) ∧
    ¬ (∀ x ∈ K F Ω 4, phi F Ω x = (phi F Ω ^ 3) x) := by
  have test (d : ℕ) (hd : 0 < d) :
      (∀ x ∈ K F Ω d, phi F Ω x = (phi F Ω ^ 3) x) ↔ 1 % d = 3 % d := by
    have e := ((full F Ω).powerTest ⟨d,hd⟩ 1 3).trans (ZMod.natCast_eq_natCast_iff' _ _ _)
    rw [pow_one] at e
    exact e
  rw [test 2 (by decide), test 4 (by decide)]
  decide

theorem practice :
    let agree := fun (d : ℕ) (σ τ : Gal(Ω/F)) => ∀ x ∈ K F Ω d, σ x = τ x
    let φ := phi F Ω
    agree 8 (φ ^ 3) (φ ^ 11) ∧ ¬ agree 16 (φ ^ 3) (φ ^ 11) ∧
    ¬ agree 6 (φ ^ 3) (φ ^ 11) ∧
    agree 8 ((φ ^ 3) ^ 3) φ ∧ agree 8 ((φ ^ 11) ^ 3) φ ∧
    ¬ agree 16 ((φ ^ 3) ^ 3) φ ∧ agree 16 ((φ ^ 11) ^ 3) φ := by
  have test (d : ℕ) (hd : 0 < d) (a b : ℕ) :
      (∀ x ∈ K F Ω d, (phi F Ω ^ a) x = (phi F Ω ^ b) x) ↔ a % d = b % d :=
    ((full F Ω).powerTest ⟨d,hd⟩ _ _).trans (ZMod.natCast_eq_natCast_iff' _ _ _)
  have turn (d : ℕ) (hd : 0 < d) (a : ℕ) :
      (∀ x ∈ K F Ω d, ((phi F Ω ^ a) ^ 3) x = phi F Ω x) ↔ (a*3) % d = 1 % d := by
    rw [← test d hd, ← pow_mul, pow_one]
  dsimp only
  rw [test 8 (by decide), test 16 (by decide), test 6 (by decide),
    turn 8 (by decide), turn 8 (by decide), turn 16 (by decide), turn 16 (by decide)]
  decide


/-- The two automorphisms agree on the whole smaller field yet differ on K(3). -/
theorem witness :
    ∃ τ : Gal(Ω/F), (∀ x ∈ U F Ω, (τ ^ 3) x = phi F Ω x) ∧
      ¬ ∀ x ∈ K F Ω 3, (τ ^ 3) x = phi F Ω x := by
  obtain ⟨a, ha⟩ := onto F Ω third
  let T := full F Ω
  let τ := T.glue a
  have e : T.record (τ ^ 3) = 3 * a := by
    rw [T.triple, show τ = T.glue a from rfl, T.record_glue]
  refine ⟨τ, fun x hx => ?_, fun h => ?_⟩
  · obtain ⟨r, hr⟩ := (memU F Ω x).mp hx
    apply (T.sameStage _ _ ⟨_, doubles.pos r⟩).mp _ x hr
    rw [e, T.oneTurn]
    change 3 * (forgetOdd a).val r = 1
    rw [ha]
    exact third_eq r
  · have f := (T.sameStage _ _ ⟨3, by decide⟩).mpr h
    rw [e, T.oneTurn] at f
    exact (by decide : ∀ b : ZMod 3, 3 * b ≠ 1) _ f

/-- The whole question, including what observations can and cannot distinguish. -/
theorem answer :
    (∀ σ : Gal(Ω/F), σ ^ 3 ≠ phi F Ω) ∧
    (∃! σ : Gal((U F Ω)/F), σ ^ 3 = phi F (U F Ω)) ∧
    Dense (Subgroup.zpowers (phi F Ω) : Set Gal(Ω/F)) ∧
    Dense (Subgroup.zpowers (phi F (U F Ω)) : Set Gal((U F Ω)/F)) ∧
    (∃ σ : Gal(Ω/F), σ ∉ Subgroup.zpowers (phi F Ω)) ∧
    (∃ σ : Gal((U F Ω)/F), σ ∉ Subgroup.zpowers (phi F (U F Ω))) ∧
    (∀ x : Ω, (∀ σ ∈ Subgroup.zpowers (phi F Ω), σ x = x) ↔ x ∈ Set.range (algebraMap F Ω)) ∧
    (∀ x : U F Ω, (∀ σ ∈ Subgroup.zpowers (phi F (U F Ω)), σ x = x) ↔
      x ∈ Set.range (algebraMap F (U F Ω))) :=
  ⟨noRoot F Ω, root F Ω, (full F Ω).dense, (binary F Ω).dense, fullOutside F Ω, ⟨_, outside F Ω⟩,
    fun x => ((full F Ω).fixedField ⟨1,by decide⟩ rfl x).1,
    fun x => ((binary F Ω).fixedField 0 rfl x).1⟩

end Test
end Arche.Frobenius
