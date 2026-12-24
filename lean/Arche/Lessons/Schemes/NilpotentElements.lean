import Arche.Lessons.Schemes.Nilpotent
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Field.ULift

/-!
There is no scheme of nilpotent elements, for the atom `x.geo.schemes.nilpotent-elements.solution`.
-/

namespace Arche.Lessons.Schemes.NilpotentElements

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Nilpotent

universe u

/-- The scheme `X` represents the rule `R ↦ N(R)`: there are bijections `X(R) → N(R)` for all rings
that commute with the maps of ring maps. -/
def Represents (X : Scheme.{u}) : Prop :=
  ∃ b : ∀ R : CommRingCat.{u}, (Spec R ⟶ X) ≃ {r : R // IsNilpotent r},
    ∀ (R R' : CommRingCat.{u}) (f : R ⟶ R') (v : Spec R ⟶ X),
      (b R' (Spec.map f ≫ v) : R') = f (b R v : R)

section Truncated

open Polynomial

variable (K : Type u) [Field K]

/-- The ring `K[t]/(tⁿ⁺¹)`. -/
abbrev T (n : ℕ) : Type u := K[X] ⧸ Ideal.span {(X : K[X]) ^ (n + 1)}

variable {K}

theorem mk_eq_iff (n : ℕ) (p q : K[X]) :
    (Ideal.Quotient.mk _ p : T K n) = Ideal.Quotient.mk _ q ↔
      ∀ i ≤ n, p.coeff i = q.coeff i := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, X_pow_dvd_iff]
  constructor
  · intro h i hi
    exact sub_eq_zero.mp (by simpa using h i (by omega))
  · intro h i hi
    rw [coeff_sub, h i (by omega), sub_self]

/-- The map `K⟦t⟧ → K[t]/(tⁿ⁺¹)`. -/
noncomputable def proj (n : ℕ) : PowerSeries K →+* T K n where
  toFun f := Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) f)
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk _), mk_eq_iff]
    intro i hi
    rw [PowerSeries.coeff_trunc, ite_eq_left (by omega), PowerSeries.coeff_one, coeff_one]
  map_zero' := by rw [map_zero, map_zero]
  map_add' f g := by rw [map_add, map_add]
  map_mul' f g := by
    rw [← map_mul, mk_eq_iff]
    intro i hi
    rw [PowerSeries.coeff_trunc, ite_eq_left (by omega), PowerSeries.coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    have := Finset.mem_antidiagonal.mp hq
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left (by omega), ite_eq_left (by omega)]

theorem proj_eq_iff (n : ℕ) (f : PowerSeries K) (p : K[X]) :
    proj n f = Ideal.Quotient.mk _ p ↔ ∀ i ≤ n, PowerSeries.coeff i f = p.coeff i := by
  refine (mk_eq_iff n _ p).trans (forall₂_congr fun i hi => ?_)
  rw [PowerSeries.coeff_trunc, ite_eq_left (by omega)]

theorem proj_surjective (n : ℕ) : Function.Surjective (proj (K := K) n) := by
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨p, (proj_eq_iff n _ p).mpr fun i _ => coeff_coe p i⟩

/-- The map `K[t]/(tⁿ⁺¹) → K[t]/(tᵐ⁺¹)` for `m ≤ n`. -/
noncomputable def step {m n : ℕ} (h : m ≤ n) : T K n →+* T K m :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow X (by omega)))

theorem step_surjective {m n : ℕ} (h : m ≤ n) : Function.Surjective (step (K := K) h) :=
  Ideal.Quotient.factor_surjective _

/-- A power series is known by its images in all truncated rings. -/
theorem series_ext {f g : PowerSeries K} (h : ∀ n, proj n f = proj n g) : f = g := by
  ext n
  exact (((proj_eq_iff n f _).mp (h n)) n le_rfl).trans
    (((proj_eq_iff n g _).mp rfl) n le_rfl).symm

/-- A compatible sequence of elements of the truncated rings is a power series. -/
theorem exists_series (a : ∀ n, T K n) (h : ∀ m n (l : m ≤ n), step l (a n) = a m) :
    ∃ f : PowerSeries K, ∀ n, proj n f = a n := by
  choose p hp using fun n => Ideal.Quotient.mk_surjective (a n)
  refine ⟨PowerSeries.mk fun i => (p i).coeff i, fun n => ?_⟩
  rw [← hp n, proj_eq_iff]
  intro i hi
  rw [PowerSeries.coeff_mk]
  have : (Ideal.Quotient.mk _ (p n) : T K i) = Ideal.Quotient.mk _ (p i) := by
    rw [hp i, ← h i n hi, ← hp n]; rfl
  exact ((mk_eq_iff i _ _).mp this i le_rfl).symm

/-- Compatible ring maps to the truncated rings give one ring map to `K⟦t⟧`. -/
theorem exists_ringHom {O : Type u} [CommRing O] (ψ : ∀ n, O →+* T K n)
    (h : ∀ m n (l : m ≤ n), (step l).comp (ψ n) = ψ m) :
    ∃ Ψ : O →+* PowerSeries K, ∀ n, (proj n).comp Ψ = ψ n := by
  choose s hs using fun f : O => exists_series (fun n => ψ n f) fun m n l => congr($(h m n l) f)
  refine ⟨{ toFun := s, map_one' := ?_, map_zero' := ?_, map_add' := ?_, map_mul' := ?_ },
    fun n => RingHom.ext fun f => hs f n⟩
  · exact series_ext fun n => by rw [hs, map_one, map_one]
  · exact fun f g => series_ext fun n => by rw [map_mul, hs, hs, hs, map_mul]
  · exact series_ext fun n => by rw [hs, map_zero, map_zero]
  · exact fun f g => series_ext fun n => by rw [map_add, hs, hs, hs, map_add]

instance (n : ℕ) : Nontrivial (T K n) := by
  refine ⟨1, 0, fun h => ?_⟩
  rw [← map_one (Ideal.Quotient.mk _), ← map_zero (Ideal.Quotient.mk _), mk_eq_iff] at h
  simpa using h 0 (by omega)

/-- The truncated rings are local. -/
instance (n : ℕ) : IsLocalRing (T K n) := IsLocalRing.of_surjective' (proj n) (proj_surjective n)

/-- The class of `t`. -/
noncomputable def t (n : ℕ) : T K n := Ideal.Quotient.mk _ X

theorem t_nilpotent (n : ℕ) : IsNilpotent (t n : T K n) :=
  ⟨n + 1, by
    rw [t, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)⟩

theorem step_t {m n : ℕ} (h : m ≤ n) : step h (t n : T K n) = t m := rfl

theorem t_ne_zero : (t 1 : T K 1) ≠ 0 := by
  intro h
  rw [t, ← map_zero (Ideal.Quotient.mk _), mk_eq_iff] at h
  simpa using h 1 le_rfl

end Truncated

/-- A surjective ring map of local rings sends the closed point to the closed point. -/
theorem closed_to_closed {R S : CommRingCat.{u}} [IsLocalRing R] [IsLocalRing S] (f : R ⟶ S)
    (h : Function.Surjective f) : Spec.map f (closedPoint S) = closedPoint R := by
  apply PrimeSpectrum.ext
  have : (closedPoint S).asIdeal.IsMaximal := maximalIdeal.isMaximal S
  exact IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f.hom h)

set_option backward.isDefEq.respectTransparency.types false in
/-- The map of stalks of the composite `Spec S ⟶ Spec R ⟶ X`. -/
theorem stalkTo_comp {X : Scheme.{u}} {x : X} {R S : CommRingCat.{u}} [IsLocalRing R]
    [IsLocalRing S] (f : R ⟶ S) (F : Spec R ⟶ X) (h : F (closedPoint R) = x)
    (h' : (Spec.map f ≫ F) (closedPoint S) = x) :
    stalkTo (Spec.map f ≫ F) h' = stalkTo F h ≫ f := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U xU => ?_
  have top : ⊤ ≤ F ⁻¹ᵁ U := (open_eq_top _ (show F (closedPoint R) ∈ U from h ▸ xU)).ge
  rw [stalkTo_germ (Spec.map f ≫ F) h' U xU (fun p _ => top (trivial : Spec.map f p ∈ ⊤)),
    ← Category.assoc, stalkTo_germ F h U xU top,
    ← Scheme.Hom.appLE_comp_appLE (Spec.map f) F U ⊤ ⊤ top le_top, Category.assoc, Category.assoc,
    show (Spec.map f).appLE ⊤ ⊤ le_top = (Spec.map f).appTop from (Spec.map f).appLE_eq_app,
    Scheme.ΓSpecIso_naturality]

/-- Step 1. Equal morphisms have equal maps of stalks. -/
theorem stalkTo_congr {X : Scheme.{u}} {x : X} {R : CommRingCat.{u}} [IsLocalRing R]
    {F G : Spec R ⟶ X} (e : F = G) (h : F (closedPoint R) = x) (h' : G (closedPoint R) = x) :
    stalkTo F h = stalkTo G h' := by subst e; rfl

/-- Step 1. Compatible points with values in local rings `R 0, R 1, …` come from one point with
values in the local ring `S`, if compatible ring maps to the rings `R n` come from one ring map to
`S`. This is used for `R n = K[t]/(tⁿ⁺¹)` and `S = K⟦t⟧`. -/
theorem glue_points {X : Scheme.{u}} {R : ℕ → CommRingCat.{u}} {S : CommRingCat.{u}}
    [∀ n, IsLocalRing (R n)] [IsLocalRing S] (π : ∀ n, S ⟶ R n)
    (πs : ∀ n, Function.Surjective (π n)) (st : ∀ {m n : ℕ}, m ≤ n → (R n ⟶ R m))
    (sts : ∀ {m n : ℕ} (l : m ≤ n), Function.Surjective (st l))
    (lift : ∀ (O : CommRingCat.{u}) (ψ : ∀ n, O ⟶ R n), (∀ m n (l : m ≤ n), ψ n ≫ st l = ψ m) →
      ∃ Ψ : O ⟶ S, ∀ n, Ψ ≫ π n = ψ n)
    (w : ∀ n, Spec (R n) ⟶ X) (comp : ∀ m n (l : m ≤ n), Spec.map (st l) ≫ w n = w m) :
    ∃ v : Spec S ⟶ X, ∀ n, Spec.map (π n) ≫ v = w n := by
  -- all `w n` send the closed point to the same point `x`
  obtain ⟨x, hx⟩ : ∃ x : X, ∀ n, w n (closedPoint (R n)) = x := by
    refine ⟨w 0 (closedPoint (R 0)), fun n => ?_⟩
    have c := closed_to_closed (st (Nat.zero_le n)) (sts _)
    have e : w 0 (closedPoint (R 0)) = (Spec.map (st (Nat.zero_le n)) ≫ w n) (closedPoint (R 0)) := by
      rw [comp]
    exact (e.trans (congrArg (w n) c)).symm
  let ψ (n : ℕ) : X.presheaf.stalk x ⟶ R n := stalkTo (w n) (hx n)
  have hψ (m n : ℕ) (l : m ≤ n) : ψ n ≫ st l = ψ m := by
    have h' : (Spec.map (st l) ≫ w n) (closedPoint (R m)) = x := by
      rw [comp]; exact hx m
    exact (stalkTo_comp (st l) (w n) (hx n) h').symm.trans (stalkTo_congr (comp m n l) h' (hx m))
  -- the ring maps `ψ n` give one ring map `Ψ`, and it is local
  obtain ⟨Ψ, hΨ⟩ := lift _ ψ hψ
  have loc : IsLocalHom Ψ.hom := by
    refine ⟨fun f hf => ?_⟩
    have unit : IsUnit (ψ 0 f) := by
      rw [← hΨ 0]; exact hf.map (π 0).hom
    exact (stalkTo_local (w 0) (hx 0)).map_nonunit f unit
  obtain ⟨⟨v, hv⟩, e⟩ := (partA (R := S) x).2 ⟨Ψ, loc⟩
  have e : stalkTo v hv = Ψ := congrArg Subtype.val e
  refine ⟨v, fun n => ?_⟩
  -- the image of `v` is `w n`, because the maps of stalks are equal
  have h' : (Spec.map (π n) ≫ v) (closedPoint (R n)) = x :=
    (congrArg v (closed_to_closed (π n) (πs n))).trans hv
  have same : stalkTo (Spec.map (π n) ≫ v) h' = stalkTo (w n) (hx n) := by
    rw [stalkTo_comp _ v hv, e]; exact hΨ n
  have eq := (partA (R := R n) x).1 (a₁ := ⟨_, h'⟩) (a₂ := ⟨_, hx n⟩) (Subtype.ext same)
  exact congrArg Subtype.val eq

/-- Step 1. There is `v ∈ X(K⟦t⟧)` whose image in `X(K[t]/(tⁿ⁺¹))` corresponds to the class of `t`,
for every `n`. -/
theorem one_point_for_all {X : Scheme.{u}} (K : Type u) [Field K]
    (b : ∀ R : CommRingCat.{u}, (Spec R ⟶ X) ≃ {r : R // IsNilpotent r})
    (nat : ∀ (R R' : CommRingCat.{u}) (f : R ⟶ R') (v : Spec R ⟶ X),
      (b R' (Spec.map f ≫ v) : R') = f (b R v : R)) :
    ∃ v : Spec (.of (PowerSeries K)) ⟶ X, ∀ n,
      (b (.of (T K n)) (Spec.map (CommRingCat.ofHom (proj n)) ≫ v) : T K n) = t n := by
  -- `w n` corresponds to the class of `t`
  have ex (n : ℕ) : ∃ w : Spec (.of (T K n)) ⟶ X, (b (.of (T K n)) w : T K n) = t n :=
    ⟨(b (.of (T K n))).symm ⟨t n, t_nilpotent n⟩, by rw [Equiv.apply_symm_apply]⟩
  choose w hw using ex
  have : ∀ n, IsLocalRing (CommRingCat.of (T K n)) := fun n => inferInstanceAs (IsLocalRing (T K n))
  have : IsLocalRing (CommRingCat.of (PowerSeries K)) :=
    inferInstanceAs (IsLocalRing (PowerSeries K))
  obtain ⟨v, hv⟩ := glue_points (R := fun n => .of (T K n)) (S := .of (PowerSeries K))
    (fun n => CommRingCat.ofHom (proj n)) proj_surjective (fun l => CommRingCat.ofHom (step l))
    step_surjective (fun O ψ h => by
      obtain ⟨Ψ, hΨ⟩ := exists_ringHom (fun n => (ψ n).hom) fun m n l =>
        congrArg CommRingCat.Hom.hom (h m n l)
      exact ⟨CommRingCat.ofHom Ψ, fun n => CommRingCat.hom_ext (hΨ n)⟩) w
    fun m n l => (b _).injective (Subtype.ext
    ((nat _ _ (CommRingCat.ofHom (step l)) (w n)).trans
      ((congrArg (step l) (hw n)).trans ((step_t l).trans (hw m).symm))))
  exact ⟨v, fun n => by rw [hv]; exact hw n⟩

/-- Step 2. There is no such scheme. -/
theorem contradiction (K : Type u) [Field K] (X : Scheme.{u}) : ¬ Represents X := by
  rintro ⟨b, nat⟩
  obtain ⟨v, hv⟩ := one_point_for_all K b nat
  -- `K⟦t⟧` has no zero divisors, so the nilpotent element `z` is `0`
  obtain ⟨z, hz⟩ : ∃ z, b (.of (PowerSeries K)) v = z := ⟨_, rfl⟩
  have zero : (z : PowerSeries K) = 0 := by
    obtain ⟨n, hn⟩ := z.2
    exact eq_zero_of_pow_eq_zero hn
  have h := hv 1
  rw [nat, hz] at h
  have h : proj 1 (z : PowerSeries K) = t 1 := h
  rw [zero, map_zero] at h
  exact t_ne_zero h.symm

/-- x.geo.schemes.nilpotent-elements.solution. There is no scheme `X` with bijections
`X(R) → N(R)`, for all rings of the universe, that commute with the maps of ring maps. -/
theorem nilpotent_elements : ¬ ∃ X : Scheme.{u}, Represents X :=
  fun ⟨X, h⟩ => contradiction (ULift.{u} ℚ) X h

end Arche.Lessons.Schemes.NilpotentElements
