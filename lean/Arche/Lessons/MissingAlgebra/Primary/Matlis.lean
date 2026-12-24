import Arche.Lessons.MissingAlgebra.Primary.MatlisBasic
import Arche.Lessons.ExactSequences.Five
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Matlis duality, Steps 4 to 7 and the statement (`ring.primary.matlis.proof`) -/

namespace Arche.Lessons.MissingAlgebra.Primary.Matlis

open IsLocalRing Function InjectiveHull MatlisBasic

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
variable {E : Type u} [AddCommGroup E] [Module R E]
variable {i : (R ⧸ maximalIdeal R) →ₗ[R] E}

/-- `R` is complete: the map from `R` to the sequences `(aₙ)` with `aₙ ∈ R/𝔪ⁿ` and `aₙ₊₁ ↦ aₙ` is
bijective. -/
def Complete (R : Type u) [CommRing R] [IsLocalRing R] : Prop :=
  ∀ a : (n : ℕ) → R ⧸ maximalIdeal R ^ n,
    (∀ n, Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) (a (n + 1)) = a n) →
    ∃! r : R, ∀ n, Ideal.Quotient.mk (maximalIdeal R ^ n) r = a n

/-! ### Step 4 -/

/-- `Eₙ`, the elements killed by `𝔪ⁿ`. -/
def T (R : Type u) [CommRing R] [IsLocalRing R] (E : Type*) [AddCommGroup E] [Module R E] (n : ℕ) :
    Submodule R E where
  carrier := {e | ∀ a ∈ maximalIdeal R ^ n, a • e = 0}
  zero_mem' := fun a _ => smul_zero a
  add_mem' := fun h h' a ha => by rw [smul_add, h a ha, h' a ha, add_zero]
  smul_mem' := fun r e h a ha => by rw [smul_comm, h a ha, smul_zero]

lemma mem_T {n : ℕ} {e : E} : e ∈ T R E n ↔ ∀ a ∈ maximalIdeal R ^ n, a • e = 0 := Iff.rfl

/-- The map `R/𝔪ⁿ → E` with `1 ↦ e`, for `e ∈ Eₙ`. -/
def toE (n : ℕ) (e : T R E n) : (R ⧸ maximalIdeal R ^ n) →ₗ[R] E :=
  Submodule.liftQ _ (LinearMap.toSpanSingleton R E e) fun a ha => e.2 a ha

lemma toE_mk (n : ℕ) (e : T R E n) (a : R) : toE n e (Submodule.Quotient.mk a) = a • (e : E) := rfl

/-- An element of `R` that kills `Eₙ` lies in `𝔪ⁿ`. -/
lemma mem_pow (hi : IsHull i) {n : ℕ} {a : R} (h : ∀ e ∈ T R E n, a • e = 0) :
    a ∈ maximalIdeal R ^ n := by
  by_contra ha
  have h0 : (Submodule.Quotient.mk a : R ⧸ maximalIdeal R ^ n) ≠ 0 := fun h' =>
    ha ((Submodule.Quotient.mk_eq_zero _).1 h')
  obtain ⟨f, hf⟩ := separates hi h0
  have hs : ∀ b : R, f (Submodule.Quotient.mk b) = b • f (Submodule.Quotient.mk 1) := fun b => by
    rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  refine hf ((hs a).trans (h _ fun b hb => ?_))
  rw [← hs, (Submodule.Quotient.mk_eq_zero _).2 hb, map_zero]

/-- A linear map `Eₙ → E` is the multiplication by an element of `R`, since the evaluation of
`R/𝔪ⁿ` is an isomorphism. -/
lemma mul_on_T [IsNoetherianRing R] (hi : IsHull i) (n : ℕ) (ψ : T R E n →ₗ[R] E) :
    ∃ a : R, ∀ e : T R E n, ψ e = a • (e : E) := by
  let q : ((R ⧸ maximalIdeal R ^ n) →ₗ[R] E) →ₗ[R] T R E n :=
    (LinearMap.applyₗ (1 : R ⧸ maximalIdeal R ^ n)).codRestrict (T R E n) fun f a ha => by
      change a • f (Submodule.Quotient.mk 1) = 0
      rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
        (Submodule.Quotient.mk_eq_zero _).2 ha, map_zero]
  obtain ⟨x, hx⟩ := (ev_bijective_of_finite hi (finite_quotient (R := R) n)).2 (ψ.comp q)
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨a, fun e => ?_⟩
  have h1 := DFunLike.congr_fun hx (toE n e)
  have h2 : q (toE n e) = e := Subtype.ext (one_smul R (e : E))
  have h3 : toE n e (Submodule.Quotient.mk a) = ψ (q (toE n e)) := h1
  rw [h2, toE_mk] at h3
  exact h3.symm

section Ring

variable [IsNoetherianRing R] (hi : IsHull i) (hc : Complete R)
include hi hc

omit [IsNoetherianRing R] in
/-- Two elements of `R` with the same multiplication on `E` agree. -/
lemma smul_unique {r s : R} (h : ∀ e : E, r • e = s • e) : r = s := by
  obtain ⟨t, -, ht⟩ := hc (fun n => Ideal.Quotient.mk _ r) fun n => rfl
  refine (ht r fun n => rfl).trans (ht s fun n => ?_).symm
  refine (Ideal.Quotient.eq.2 (mem_pow hi fun e _ => ?_))
  rw [sub_smul, h e, sub_self]

/-- Step 4. Every linear map `E → E` is the multiplication by exactly one element of `R`. -/
theorem endomorphism (φ : E →ₗ[R] E) : ∃! r : R, ∀ e, φ e = r • e := by
  choose a ha using fun n => mul_on_T hi n (φ.comp (T R E n).subtype)
  have ha' : ∀ n, ∀ e ∈ T R E n, φ e = a n • e := fun n e he => ha n ⟨e, he⟩
  have hle : ∀ n, T R E n ≤ T R E (n + 1) := fun n e he b hb =>
    he b (Ideal.pow_le_pow_right n.le_succ hb)
  obtain ⟨r, hr, -⟩ := hc (fun n => Ideal.Quotient.mk _ (a n)) fun n => by
    refine Ideal.Quotient.eq.2 (mem_pow hi fun e he => ?_)
    rw [sub_smul, ← ha' n e he, ← ha' (n + 1) e (hle n he), sub_self]
  have hφ : ∀ e, φ e = r • e := fun e => by
    obtain ⟨n, hn⟩ := killed_by_power hi e
    have h1 := hn _ (Ideal.Quotient.eq.1 (hr n))
    rw [ha' n e hn]
    rw [sub_smul, sub_eq_zero] at h1
    exact h1.symm
  exact ⟨r, hφ, fun s hs => smul_unique hi hc fun e => (hs e).symm.trans (hφ e)⟩

/-- `Eᵛ ≅ R`. -/
theorem dual_E : Nonempty ((E →ₗ[R] E) ≃ₗ[R] R) := by
  refine ⟨(LinearEquiv.ofBijective (LinearMap.lsmul R E) ⟨fun r s h => ?_, fun φ => ?_⟩).symm⟩
  · exact smul_unique hi hc fun e => DFunLike.congr_fun h e
  · obtain ⟨r, hr, -⟩ := endomorphism hi hc φ
    exact ⟨r, LinearMap.ext fun e => (hr e).symm⟩

/-- `ε` is an isomorphism for `R`. -/
theorem ev_R : Bijective (ev (R := R) E R) := by
  refine ⟨ev_injective hi, fun Φ => ?_⟩
  obtain ⟨r, hr, -⟩ := endomorphism hi hc
    (Φ.comp (LinearMap.ringLmapEquivSelf R R E).symm.toLinearMap)
  refine ⟨r, LinearMap.ext fun f => ?_⟩
  have h1 := hr (f 1)
  have h2 : (LinearMap.ringLmapEquivSelf R R E).symm (f 1) = f :=
    (LinearMap.ringLmapEquivSelf R R E).symm_apply_apply f
  change Φ ((LinearMap.ringLmapEquivSelf R R E).symm (f 1)) = _ at h1
  rw [h2] at h1
  rw [h1]
  change f r = r • f 1
  rw [← map_smul, smul_eq_mul, mul_one]

/-- `ε` is an isomorphism for `E`. -/
theorem ev_E : Bijective (ev (R := R) E E) := by
  refine ⟨ev_injective hi, fun Φ => ⟨Φ LinearMap.id, LinearMap.ext fun f => ?_⟩⟩
  obtain ⟨r, hr, -⟩ := endomorphism hi hc f
  have h : f = r • LinearMap.id := LinearMap.ext hr
  rw [h]
  change r • Φ LinearMap.id = Φ (r • LinearMap.id)
  rw [map_smul]

/-! ### Step 5 -/

/-- Step 5. `E` is Artinian: for a descending sequence `Nₙ` the ideals `(E/Nₙ)ᵛ` of all `a` with
`a Nₙ = 0` ascend. -/
theorem artinian_E : IsArtinian R E := by
  refine monotone_stabilizes_iff_artinian.1 fun N => ?_
  have hN : ∀ {n m}, n ≤ m → (OrderDual.ofDual (N m)) ≤ OrderDual.ofDual (N n) := fun h => N.mono h
  let I : ℕ →o Ideal R :=
    { toFun := fun n =>
        { carrier := {a | ∀ e ∈ OrderDual.ofDual (N n), a • e = 0}
          zero_mem' := fun e _ => zero_smul R e
          add_mem' := fun h h' e he => by rw [add_smul, h e he, h' e he, add_zero]
          smul_mem' := fun r a h e he => by rw [smul_assoc, h e he, smul_zero] }
      monotone' := fun n m h a ha e he => ha e (hN h he) }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherianRing R› I
  refine ⟨n, fun m hm => ?_⟩
  -- an element of `Nₙ` outside `Nₘ` is seen by a map `E/Nₘ → E`
  refine le_antisymm (N.mono hm) (show OrderDual.ofDual (N n) ≤ OrderDual.ofDual (N m) from ?_)
  intro e he
  by_contra hem
  have h0 : (OrderDual.ofDual (N m)).mkQ e ≠ 0 := fun h =>
    hem ((Submodule.Quotient.mk_eq_zero _).1 h)
  obtain ⟨f, hf⟩ := separates hi h0
  obtain ⟨a, ha, -⟩ := endomorphism hi hc (f.comp (OrderDual.ofDual (N m)).mkQ)
  have haI : a ∈ I m := fun x hx => by
    rw [← ha x, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 hx, map_zero]
  rw [← hn m hm] at haI
  exact hf ((ha e).trans (haI e he))

end Ring

/-! ### Step 6 -/

omit [IsLocalRing R] in
/-- `ε` commutes with linear maps. -/
lemma ev_natural (f : A →ₗ[R] B) (x : A) : ev E B (f x) = dual E (dual E f) (ev E A x) := rfl

omit [IsLocalRing R] in
/-- `ε` is an isomorphism for a finite power if it is one for the module. -/
theorem ev_pi (hA : Bijective (ev (R := R) E A)) (s : ℕ) :
    Bijective (ev (R := R) E (Fin s → A)) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => funext fun j => ?_
    refine (injective_iff_map_eq_zero _).1 hA.1 (x j) (LinearMap.ext fun f => ?_)
    exact DFunLike.congr_fun hx (f.comp (LinearMap.proj j))
  · intro Φ
    choose x hx using fun j => hA.2 (Φ.comp (dual E (LinearMap.proj (R := R) (φ := fun _ => A) j)))
    refine ⟨x, LinearMap.ext fun F => ?_⟩
    have hF : F = ∑ j, dual E (LinearMap.proj (R := R) (φ := fun _ => A) j)
        (F.comp (LinearMap.single R (fun _ => A) j)) := by
      refine LinearMap.ext fun y => ?_
      rw [LinearMap.sum_apply]
      change F y = ∑ j, F (Pi.single j (y j))
      rw [← map_sum, Finset.univ_sum_single]
    have h1 : ∀ j, F (Pi.single j (x j)) = Φ (dual E (LinearMap.proj (R := R) (φ := fun _ => A) j)
        (F.comp (LinearMap.single R (fun _ => A) j))) := fun j =>
      DFunLike.congr_fun (hx j) (F.comp (LinearMap.single R (fun _ => A) j))
    change F x = Φ F
    conv_rhs => rw [hF]
    rw [map_sum, ← Finset.sum_congr rfl fun j _ => h1 j, ← map_sum, Finset.univ_sum_single]

omit [IsLocalRing R] in
lemma ev_subsingleton [Subsingleton A] : Bijective (ev (R := R) E A) := by
  refine ⟨injective_of_subsingleton _, fun Φ => ⟨0, LinearMap.ext fun f => ?_⟩⟩
  rw [Subsingleton.elim f 0, map_zero, map_zero]

omit [IsLocalRing R] in
/-- The five lemma for `A → B → C → 0`. -/
theorem ev_right (hE : Module.Injective R E) {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Exact f g)
    (hg : Surjective g) (hA : Bijective (ev (R := R) E A)) (hB : Bijective (ev (R := R) E B)) :
    Bijective (ev (R := R) E C) := by
  have h2 : Exact g (0 : C →ₗ[R] PUnit.{1}) := fun x => ⟨fun _ => hg x, fun _ => rfl⟩
  have h3 : Exact (0 : C →ₗ[R] PUnit.{1}) (0 : PUnit.{1} →ₗ[R] PUnit.{1}) :=
    fun x => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact ExactSequences.Five.chase f g 0 0 _ _ _ _ (ev E A) (ev E B) (ev E C) (ev E PUnit.{1})
    (ev E PUnit.{1}) h h2 h3 (dual_exact hE (dual_exact hE h)) (dual_exact hE (dual_exact hE h2))
    (dual_exact hE (dual_exact hE h3)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hA.2 hB ev_subsingleton ev_subsingleton.1

omit [IsLocalRing R] in
/-- The five lemma for `0 → A → B → C`. -/
theorem ev_left (hE : Module.Injective R E) {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hf : Injective f)
    (h : Exact f g) (hB : Bijective (ev (R := R) E B)) (hC : Bijective (ev (R := R) E C)) :
    Bijective (ev (R := R) E A) := by
  have h2 : Exact (0 : PUnit.{1} →ₗ[R] A) f := fun x =>
    ⟨fun hx => ⟨0, ((injective_iff_map_eq_zero f).1 hf x hx).symm⟩, by rintro ⟨_, rfl⟩; exact map_zero f⟩
  have h3 : Exact (0 : PUnit.{1} →ₗ[R] PUnit.{1}) (0 : PUnit.{1} →ₗ[R] A) :=
    fun x => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact ExactSequences.Five.chase 0 0 f g _ _ _ _ (ev E PUnit.{1}) (ev E PUnit.{1}) (ev E A)
    (ev E B) (ev E C) h3 h2 h (dual_exact hE (dual_exact hE h3)) (dual_exact hE (dual_exact hE h2))
    (dual_exact hE (dual_exact hE h)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    ev_subsingleton.2 ev_subsingleton hB hC.1

section Modules

variable [IsNoetherianRing R] (hi : IsHull i) (hc : Complete R)
include hi hc

/-- Step 6. For a finitely generated module the dual is Artinian and `ε` is an isomorphism. -/
theorem finite_module [Module.Finite R A] :
    IsArtinian R (A →ₗ[R] E) ∧ Bijective (ev (R := R) E A) := by
  classical
  -- a presentation `Rᵃ → Rᵇ → A → 0`
  obtain ⟨b, g, hg⟩ := Module.Finite.exists_fin' R A
  obtain ⟨a, f, hf⟩ := Module.Finite.exists_fin' R (LinearMap.ker g)
  have hex : Exact ((LinearMap.ker g).subtype.comp f) g := fun x => by
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hf ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact (f y).2
  refine ⟨?_, ev_right hi.injective hex hg (ev_pi (ev_R hi hc) a) (ev_pi (ev_R hi hc) b)⟩
  have := artinian_E hi hc
  -- `Aᵛ ⊆ (Rᵇ)ᵛ ≅ Eᵇ`
  let θ : (A →ₗ[R] E) →ₗ[R] (Fin b → E) :=
    LinearMap.pi fun j => LinearMap.applyₗ (g (Pi.single j 1))
  refine isArtinian_of_injective θ fun φ ψ h => LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := hg x
  have h2 : φ.comp g = ψ.comp g := by
    refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
    exact congrFun h j
  exact DFunLike.congr_fun h2 y

omit hc in
/-- Step 7, first part. An Artinian module embeds in a finite power of `E`. -/
theorem exists_embedding [IsArtinian R A] :
    ∃ (s : ℕ) (g : A →ₗ[R] (Fin s → E)), Injective g := by
  -- the elements killed by `𝔪` form a vector space over `k` of finite dimension
  let S : Submodule R A := T R A 1
  have hS : ∀ a ∈ maximalIdeal R, ∀ x : S, a • x = 0 := fun a ha x =>
    Subtype.ext (x.2 a (by rwa [pow_one]))
  obtain ⟨s, j, hj⟩ : ∃ (s : ℕ) (j : S →ₗ[R] (Fin s → E)), Injective j := by
    have ht : Module.IsTorsionBySet R S (maximalIdeal R) := fun x a => hS a a.2 x
    let _ := ht.module
    have := ht.isScalarTower (S := R)
    let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
    have : IsArtinian (R ⧸ maximalIdeal R) S := isArtinian_of_tower R inferInstance
    have : Module.Finite (R ⧸ maximalIdeal R) S :=
      ((IsSemisimpleModule.finite_tfae (R := R ⧸ maximalIdeal R) (M := S)).out 1 3).2 this
    let b := Module.finBasis (R ⧸ maximalIdeal R) S
    let e : S →ₗ[R] (Fin _ → R ⧸ maximalIdeal R) := b.equivFun.toLinearMap.restrictScalars R
    refine ⟨_, (LinearMap.pi fun l => i.comp (LinearMap.proj l)).comp e, fun x y h => ?_⟩
    exact b.equivFun.injective (funext fun l => hi.embedding (congrFun h l))
  -- extend to `A`
  choose g hg using fun l => (Module.Baer.of_injective hi.injective).extension_property
    S.subtype S.injective_subtype ((LinearMap.proj l).comp j)
  refine ⟨s, LinearMap.pi g, ?_⟩
  have hgS : ∀ x : S, LinearMap.pi g (x : A) = j x := fun x => funext fun l =>
    DFunLike.congr_fun (hg l) x
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  by_contra hx0
  -- the sequence `𝔪ⁿ x` becomes constant, so it reaches `0` by Nakayama's lemma
  let N : ℕ → Submodule R A := fun n => maximalIdeal R ^ n • Submodule.span R {x}
  have hanti : ∀ {n m}, n ≤ m → N m ≤ N n := fun h =>
    Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  have hsucc : ∀ n, N (n + 1) = maximalIdeal R • N n := fun n => by
    change maximalIdeal R ^ (n + 1) • _ = _
    rw [pow_succ', mul_smul]
  have hex : ∃ n, N n = ⊥ := by
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_artinian.2 ‹IsArtinian R A›
      ⟨fun n => OrderDual.toDual (N n), fun n m h => hanti h⟩
    have e : N n = N (n + 1) := hn (n + 1) n.le_succ
    refine ⟨n, Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) (N n) ?_
      (e.trans (hsucc n)).le ?_⟩
    · exact Submodule.FG.smul (IsNoetherian.noetherian _) (Submodule.fg_span_singleton x)
    · rw [← Ideal.jacobson_bot]
      exact maximalIdeal_le_jacobson _
  have h0 : Nat.find hex ≠ 0 := fun h => by
    have h1 := Nat.find_spec hex
    rw [h] at h1
    change maximalIdeal R ^ 0 • Submodule.span R {x} = ⊥ at h1
    rw [pow_zero, one_smul, Submodule.span_singleton_eq_bot] at h1
    exact hx0 h1
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  -- a nonzero element of `𝔪ⁿ⁻¹ x` lies in `S` and in the kernel
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 (Nat.find_min hex (m := n) (by omega))
  have hyS : y ∈ S := fun a ha => by
    rw [pow_one] at ha
    have : a • y ∈ N (n + 1) := hsucc n ▸ Submodule.smul_mem_smul ha hy
    rw [← Nat.succ_eq_add_one, ← hn, Nat.find_spec hex] at this
    exact this
  have hyk : LinearMap.pi g y = 0 := by
    have : N n ≤ LinearMap.ker (LinearMap.pi g) :=
      Submodule.smul_le_right.trans ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
    exact this hy
  rw [show LinearMap.pi g y = j ⟨y, hyS⟩ from hgS ⟨y, hyS⟩] at hyk
  exact hy0 (congrArg Subtype.val ((injective_iff_map_eq_zero j).1 hj _ hyk))

/-- Step 7. For an Artinian module the dual is finitely generated and `ε` is an isomorphism. -/
theorem artinian_module [IsArtinian R A] :
    Module.Finite R (A →ₗ[R] E) ∧ Bijective (ev (R := R) E A) := by
  classical
  have := artinian_E hi hc
  -- an exact sequence `0 → A → Eˢ → Eᵗ`
  obtain ⟨s, g, hg⟩ := exists_embedding hi (A := A)
  obtain ⟨t, h, hh⟩ := exists_embedding hi (A := (Fin s → E) ⧸ LinearMap.range g)
  have hex : Exact g (h.comp (LinearMap.range g).mkQ) := fun x => by
    rw [LinearMap.comp_apply, map_eq_zero_iff h hh]
    exact LinearMap.exact_map_mkQ_range g x
  refine ⟨?_, ev_left hi.injective hg hex (ev_pi (ev_E hi hc) s) (ev_pi (ev_E hi hc) t)⟩
  -- `Aᵛ` is a quotient of `(Eˢ)ᵛ ≅ Rˢ`
  let θ : (Fin s → R) →ₗ[R] (A →ₗ[R] E) :=
    ∑ j, (LinearMap.toSpanSingleton R (A →ₗ[R] E) ((LinearMap.proj j).comp g)).comp
      (LinearMap.proj j)
  refine Module.Finite.of_surjective θ fun f => ?_
  obtain ⟨F, rfl⟩ := dual_surjective hi.injective hg f
  choose r hr _ using fun j => endomorphism hi hc (F.comp (LinearMap.single R (fun _ => E) j))
  refine ⟨r, LinearMap.ext fun x => ?_⟩
  have h1 : θ r x = ∑ j, r j • g x j := by simp [θ, LinearMap.sum_apply]
  rw [h1]
  change _ = F (g x)
  conv_rhs => rw [← Finset.univ_sum_single (g x), map_sum]
  exact Finset.sum_congr rfl fun j _ => (hr j (g x j)).symm

end Modules

/-- `ring.primary.matlis.proof`. Matlis duality over a complete Noetherian local ring `R` with the
injective hull `E` of the residue field, for `Mᵛ = Hom(M, E)` and the evaluation `ε`. -/
theorem matlis (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (hc : Complete R)
    (E : Type u) [AddCommGroup E] [Module R E] (i : (R ⧸ maximalIdeal R) →ₗ[R] E) (hi : IsHull i) :
    -- (a)
    ((∀ φ : E →ₗ[R] E, ∃! r : R, ∀ e, φ e = r • e) ∧ Nonempty ((E →ₗ[R] E) ≃ₗ[R] R) ∧
      Nonempty ((R →ₗ[R] E) ≃ₗ[R] E)) ∧
    -- (b)
    (∀ (M : Type*) [AddCommGroup M] [Module R M], Module.Finite R M →
      IsArtinian R (M →ₗ[R] E) ∧ Bijective (ev (R := R) E M)) ∧
    -- (c)
    (∀ (M : Type*) [AddCommGroup M] [Module R M], IsArtinian R M →
      Module.Finite R (M →ₗ[R] E) ∧ Bijective (ev (R := R) E M)) ∧
    -- (d)
    (∀ (M : Type*) [AddCommGroup M] [Module R M] (s : CompositionSeries (Submodule R M)),
      s.head = ⊥ → s.last = ⊤ → ∃ t : CompositionSeries (Submodule R (M →ₗ[R] E)),
        t.head = ⊥ ∧ t.last = ⊤ ∧ t.length = s.length) ∧
    -- exact sequences stay exact, with the arrows reversed
    (∀ (A B C : Type*) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C), Exact f g →
      Exact (dual E g) (dual E f)) := by
  refine ⟨⟨endomorphism hi hc, dual_E hi hc, ⟨LinearMap.ringLmapEquivSelf R R E⟩⟩,
    fun M _ _ _ => finite_module hi hc, fun M _ _ _ => artinian_module hi hc,
    fun M _ _ s h1 h2 => ?_, fun A B C _ _ _ _ _ _ f g => dual_exact hi.injective⟩
  have hM : IsFiniteLength R M := isFiniteLength_iff_exists_compositionSeries.2 ⟨s, h1, h2⟩
  have hl := length_dual hi hM
  have hD : IsFiniteLength R (M →ₗ[R] E) :=
    Module.length_ne_top_iff.1 (hl ▸ Module.length_ne_top_iff.2 hM)
  obtain ⟨t, h3, h4⟩ := isFiniteLength_iff_exists_compositionSeries.1 hD
  refine ⟨t, h3, h4, ?_⟩
  rw [← Module.length_compositionSeries t h3 h4, ← Module.length_compositionSeries s h1 h2] at hl
  exact_mod_cast hl

end Arche.Lessons.MissingAlgebra.Primary.Matlis
