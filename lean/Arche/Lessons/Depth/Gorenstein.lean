import Arche.Lessons.Depth.Embedded
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace Arche.Lessons.Depth.Gorenstein

open Arche.Lessons.Depth.Shared IsLocalRing Submodule

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R]

section Chains
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Adding one element `w` with `{a : a w ∈ N} = m` to `N` gives a quotient `R/m`. -/
lemma oneMore (N : Submodule R M) (w : M) (h : ∀ a : R, a • w ∈ N ↔ a ∈ maximalIdeal R) :
    Nonempty ((↥(N ⊔ span R {w}) ⧸ N.submoduleOf (N ⊔ span R {w})) ≃ₗ[R] R ⧸ maximalIdeal R) := by
  let S := N ⊔ span R {w}
  let w' : S := ⟨w, mem_sup_right (mem_span_singleton_self w)⟩
  let f : R →ₗ[R] S ⧸ N.submoduleOf S := (N.submoduleOf S).mkQ ∘ₗ LinearMap.toSpanSingleton R S w'
  have ker : LinearMap.ker f = maximalIdeal R := by
    ext a
    rw [← h a, LinearMap.mem_ker]
    exact Submodule.Quotient.mk_eq_zero _
  have sur : Function.Surjective f := by
    intro v
    obtain ⟨⟨v, hv⟩, rfl⟩ := (N.submoduleOf S).mkQ_surjective v
    obtain ⟨n, hn, y, hy, rfl⟩ := mem_sup.mp hv
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hy
    refine ⟨a, (Submodule.Quotient.eq _).mpr ?_⟩
    change a • w - (n + a • w) ∈ N
    simpa using hn
  exact ⟨((quotEquivOfEq _ _ ker.symm).trans (f.quotKerEquivOfSurjective sur)).symm⟩

lemma length_residue : Module.length R (R ⧸ maximalIdeal R) = 1 :=
  Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr
    (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal R)))

/-- A finite chain from `0` to `M` of length `r` with quotients `R/m`. -/
def IsChainOf (r : ℕ) (N : ℕ → Submodule R M) : Prop :=
  N 0 = ⊥ ∧ N r = ⊤ ∧ ∀ i < r, N i ≤ N (i+1) ∧
    Nonempty ((↥(N (i+1)) ⧸ (N i).submoduleOf (N (i+1))) ≃ₗ[R] R ⧸ maximalIdeal R)

/-- Step 1. The number of steps of such a chain is the length of `M`. -/
lemma chain_length {r : ℕ} {N : ℕ → Submodule R M} (h : IsChainOf r N) :
    Module.length R M = r := by
  obtain ⟨h0, hr, step⟩ := h
  have all : ∀ i ≤ r, Module.length R (N i) = i := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; simp
    | succ i ih =>
      intro hi
      obtain ⟨le, ⟨e⟩⟩ := step i hi
      rw [Module.length_eq_add_of_exact ((N i).submoduleOf (N (i+1))).subtype
        ((N i).submoduleOf (N (i+1))).mkQ (subtype_injective _) (mkQ_surjective _)
        (LinearMap.exact_subtype_mkQ _), (submoduleOfEquivOfLe le).length_eq, ih (by omega),
        e.length_eq, length_residue]
      norm_cast
  rw [← Module.length_top, ← hr, all r le_rfl]

end Chains

variable [IsNoetherianRing R] (dim0 : ringKrullDim R = 0)

include dim0

omit [IsNoetherianRing R] in
lemma prime_eq {P : Ideal R} (pr : P.IsPrime) : P = maximalIdeal R := by
  have : Ring.KrullDimLE 0 R := (Order.krullDimLE_iff 0 _).mpr dim0.le
  exact Ring.KrullDimLE.eq_maximalIdeal_of_isPrime P

section Finite
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- Step 1. Every finitely generated module has a finite chain with quotients `R/m`. -/
lemma chains [Module.Finite R M] : ∃ r N, IsChainOf (R := R) (M := M) r N := by
  obtain ⟨r, N, P, h0, hr, h⟩ := Associated.chain (R := R) (M := M)
  refine ⟨r, N, h0, hr, fun i hi => ?_⟩
  obtain ⟨pr, w, -, step, mem⟩ := h i hi
  rw [prime_eq dim0 pr] at mem
  rw [step]
  exact ⟨le_sup_left, oneMore (N i) w mem⟩

lemma length_nat [Module.Finite R M] : ∃ r : ℕ, Module.length R M = r := by
  obtain ⟨r, N, h⟩ := chains dim0 M
  exact ⟨r, chain_length h⟩

/-- Step 1. A module that is not zero contains `z ≠ 0` with `mz = 0`. -/
lemma killed [Nontrivial M] : ∃ z : M, z ≠ 0 ∧ ∀ a ∈ maximalIdeal R, a • z = 0 := by
  obtain ⟨y, hy⟩ := exists_ne (0 : M)
  obtain ⟨P, ⟨pr, z, rfl⟩, -⟩ := Associated.largest (R := R) hy
  refine ⟨z, ?_, fun a ha => mem_ann.mp ((prime_eq dim0 pr).ge ha)⟩
  rintro rfl
  exact pr.ne_top ((Ideal.eq_top_iff_one _).mpr (by simp))

end Finite

omit dim0 [IsNoetherianRing R] in
/-- Outside zero, an element killed by `m` has the annihilator `m`. -/
lemma ann_eq {M : Type*} [AddCommGroup M] [Module R M] {z : M} (hz : z ≠ 0)
    (h : ∀ a ∈ maximalIdeal R, a • z = 0) (a : R) : a • z = 0 ↔ a ∈ maximalIdeal R := by
  refine ⟨fun e => ?_, h a⟩
  by_contra no
  exact hz ((IsUnit.smul_eq_zero (notMem_maximalIdeal.mp no)).mp e)

omit dim0 [IsNoetherianRing R]

variable (R) in
/-- The socle of `R`, the elements killed by `m`. It is a vector space over `k = R/m`. -/
abbrev socle : Submodule R R := torsionBySet R R (maximalIdeal R : Set R)

lemma mem_socle {s : R} : s ∈ socle R ↔ ∀ a ∈ maximalIdeal R, a * s = 0 := by
  simp [socle, mem_torsionBySet_iff]

noncomputable instance : Module (ResidueField R) (socle R) :=
  inferInstanceAs (Module (R ⧸ maximalIdeal R) (torsionBySet R R (maximalIdeal R : Set R)))

/-- The socle has dimension one if and only if it is `Rs` for some `s ≠ 0` in it. -/
lemma line_iff : Module.finrank (ResidueField R) (socle R) = 1 ↔
    ∃ s ∈ socle R, s ≠ 0 ∧ ∀ t ∈ socle R, ∃ a : R, a * s = t := by
  rw [finrank_eq_one_iff']
  constructor
  · rintro ⟨⟨s, hs⟩, ne, h⟩
    refine ⟨s, hs, fun e => ne (Subtype.ext e), fun t ht => ?_⟩
    obtain ⟨c, hc⟩ := h ⟨t, ht⟩
    obtain ⟨a, rfl⟩ := residue_surjective c
    exact ⟨a, congrArg Subtype.val hc⟩
  · rintro ⟨s, hs, ne, h⟩
    refine ⟨⟨s, hs⟩, fun e => ne (congrArg Subtype.val e), fun ⟨t, ht⟩ => ?_⟩
    obtain ⟨a, ha⟩ := h t ht
    exact ⟨residue R a, Subtype.ext ha⟩

variable [IsNoetherianRing R]
include dim0

/-- Step 1 for ideals: a nonzero ideal contains a nonzero element of the socle. -/
lemma meets (I : Ideal R) (hI : I ≠ ⊥) : ∃ s ∈ I, s ∈ socle R ∧ s ≠ 0 := by
  have : Nontrivial I := (nontrivial_iff_ne_bot).mpr hI
  obtain ⟨⟨s, hs⟩, ne, h⟩ := killed dim0 I
  exact ⟨s, hs, mem_socle.mpr fun a ha => congrArg Subtype.val (h a ha),
    fun e => ne (Subtype.ext e)⟩

/-- Step 2. (a) and (d) are equivalent. -/
lemma a_iff_d : Module.finrank (ResidueField R) (socle R) = 1 ↔
    ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥ := by
  rw [line_iff]
  constructor
  · rintro ⟨s, hs, ne, h⟩ I J hI hJ
    -- The line `Rs` is contained in every nonzero ideal.
    have inside (I : Ideal R) (hI : I ≠ ⊥) : s ∈ I := by
      obtain ⟨t, tI, ht, t0⟩ := meets dim0 I hI
      obtain ⟨a, rfl⟩ := h t ht
      have ha : IsUnit a := by
        by_contra no
        exact t0 (mem_socle.mp hs a ((mem_maximalIdeal a).mpr no))
      exact (Ideal.unit_mul_mem_iff_mem I ha).mp tI
    intro e
    exact ne ((Submodule.mem_bot R).mp (e ▸ ⟨inside I hI, inside J hJ⟩))
  · intro d
    obtain ⟨s, -, hs, ne⟩ := meets dim0 ⊤ top_ne_bot
    refine ⟨s, hs, ne, fun t ht => ?_⟩
    by_contra! no
    -- Otherwise `Rs` and `Rt` are two different lines of the socle.
    have t0 : t ≠ 0 := fun e => no 0 (by rw [e, zero_mul])
    refine d (Ideal.span {s}) (Ideal.span {t}) (by simpa using ne) (by simpa using t0) ?_
    rw [eq_bot_iff]
    rintro y ⟨h1, h2⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨b, e⟩ := Ideal.mem_span_singleton'.mp h2
    by_cases hb : IsUnit b
    · obtain ⟨c, rfl⟩ := hb
      refine (no (↑c⁻¹ * a) ?_).elim
      rw [mul_assoc, ← e, Units.inv_mul_cancel_left]
    · rw [← e, mem_socle.mp ht b ((mem_maximalIdeal b).mpr hb)]
      exact zero_mem _

/-- Step 3. If the socle is a line, then `ℓ(Hom(M, R)) ≤ ℓ(M)`, by induction on `ℓ(M)`. -/
lemma counting (a : Module.finrank (ResidueField R) (socle R) = 1) (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      Module.length R M = n → Module.length R (M →ₗ[R] R) ≤ n := by
  obtain ⟨s, hs, s0, hline⟩ := line_iff.mp a
  -- The socle, which is `Hom(k, R)`, has length one.
  have one : Module.length R (socle R) ≤ 1 := by
    let f : (R ⧸ maximalIdeal R) →ₗ[R] socle R :=
      (maximalIdeal R).liftQ (LinearMap.toSpanSingleton R (socle R) ⟨s, hs⟩) fun a ha =>
        Subtype.ext (mem_socle.mp hs a ha)
    rw [← length_residue (R := R)]
    refine Module.length_le_of_surjective f fun ⟨t, ht⟩ => ?_
    obtain ⟨a, rfl⟩ := hline t ht
    exact ⟨Submodule.Quotient.mk a, rfl⟩
  induction n with
  | zero =>
    intro M _ _ _ h
    have := Module.length_eq_zero_iff.mp (by simpa using h : Module.length R M = 0)
    simp
  | succ n ih =>
    intro M _ _ _ h
    have : Nontrivial M := Module.length_pos_iff.mp (by rw [h]; simp)
    obtain ⟨z, hz, kill⟩ := killed dim0 M
    -- The exact sequence `0 → k → M → M'' → 0`.
    let i : (R ⧸ maximalIdeal R) →ₗ[R] M :=
      (maximalIdeal R).liftQ (LinearMap.toSpanSingleton R M z) fun a ha => kill a ha
    have inj : Function.Injective i := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro v hv
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((ann_eq hz kill a).mp hv)
    have less : Module.length R (M ⧸ LinearMap.range i) = n := by
      obtain ⟨r, hr⟩ := length_nat dim0 (M ⧸ LinearMap.range i)
      have := Module.length_eq_add_of_exact i (LinearMap.range i).mkQ inj (mkQ_surjective _)
        (LinearMap.exact_map_mkQ_range i)
      rw [h, length_residue, hr] at this
      rw [hr]
      have : n + 1 = 1 + r := by exact_mod_cast this
      exact_mod_cast (by omega : r = n)
    -- Its image `0 → Hom(M'', R) → Hom(M, R) → Hom(k, R)`, with `Hom(k, R)` in the socle.
    let p : ((M ⧸ LinearMap.range i) →ₗ[R] R) →ₗ[R] (M →ₗ[R] R) :=
      LinearMap.lcomp R R (LinearMap.range i).mkQ
    let e : (M →ₗ[R] R) →ₗ[R] socle R := (LinearMap.applyₗ (R := R) z).codRestrict _ fun f =>
      mem_socle.mpr fun a ha => by
        change a • f z = 0
        rw [← map_smul, kill a ha, map_zero]
    have pinj : Function.Injective p := fun f g h => LinearMap.ext fun v => by
      obtain ⟨m, rfl⟩ := mkQ_surjective _ v
      exact LinearMap.congr_fun h m
    have ex : Function.Exact p e.rangeRestrict := by
      intro f
      constructor
      · intro hf
        have fz : f z = 0 := congrArg (fun v => (v.1.1 : R)) hf
        refine ⟨(LinearMap.range i).liftQ f ?_, LinearMap.ext fun m => rfl⟩
        rintro _ ⟨v, rfl⟩
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        change f (a • z) = 0
        rw [map_smul, fz, smul_zero]
      · rintro ⟨g, rfl⟩
        refine Subtype.ext (Subtype.ext ?_)
        have hz : z ∈ LinearMap.range i := ⟨Submodule.Quotient.mk 1, one_smul R z⟩
        change g ((LinearMap.range i).mkQ z) = 0
        rw [mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hz, map_zero]
    rw [Module.length_eq_add_of_exact p e.rangeRestrict pinj e.surjective_rangeRestrict ex]
    push_cast
    exact add_le_add (ih _ less)
      ((Module.length_le_of_injective _ (LinearMap.range e).subtype_injective).trans one)

/-- Step 4, the count for one ideal `I`: every map `I → R` is a multiplication, and
`ℓ(ann I) + ℓ(I) = ℓ(R)`. -/
lemma count (a : Module.finrank (ResidueField R) (socle R) = 1) (I : Ideal R) :
    (∀ g : I →ₗ[R] R, ∃ c : R, ∀ x : I, g x = c * x) ∧
      Module.length R I.annihilator + Module.length R I = Module.length R R := by
  -- `ρ` sends `c` to the multiplication by `c` on `I`; its kernel is `ann I = Hom(R/I, R)`.
  let ρ : R →ₗ[R] (I →ₗ[R] R) := (LinearMap.lcomp R R I.subtype) ∘ₗ (LinearMap.lsmul R R : R →ₗ[R] _)
  have hρ (c : R) (x : I) : ρ c x = c * x := rfl
  have ker : LinearMap.ker ρ = I.annihilator := by
    ext c
    rw [LinearMap.mem_ker, Submodule.mem_annihilator]
    exact ⟨fun h x hx => LinearMap.congr_fun h ⟨x, hx⟩, fun h => LinearMap.ext fun x => h x x.2⟩
  let j : I.annihilator →ₗ[R] ((R ⧸ I) →ₗ[R] R) :=
    { toFun c := I.liftQ (LinearMap.toSpanSingleton R R c.1) fun x hx => by
        change x * c.1 = 0
        rw [mul_comm]
        exact Submodule.mem_annihilator.mp c.2 x hx
      map_add' c d := by ext; change 1 * (c.1 + d.1) = 1 * c.1 + 1 * d.1; ring
      map_smul' b c := by ext; change 1 * (b * c.1) = b * (1 * c.1); ring }
  have jinj : Function.Injective j := fun c d h => Subtype.ext (by
    have := LinearMap.congr_fun h (Submodule.Quotient.mk 1)
    change (1 : R) * c.1 = 1 * d.1 at this
    simpa using this)
  obtain ⟨r, hr⟩ := length_nat dim0 R
  obtain ⟨p, hp⟩ := length_nat dim0 I
  obtain ⟨q, hq⟩ := length_nat dim0 (R ⧸ I)
  obtain ⟨t, ht⟩ := length_nat dim0 I.annihilator
  have split : Module.length R R = Module.length R I + Module.length R (R ⧸ I) :=
    Module.length_eq_add_of_exact I.subtype I.mkQ I.subtype_injective I.mkQ_surjective
      (LinearMap.exact_subtype_mkQ I)
  have image : Module.length R R =
      Module.length R I.annihilator + Module.length R (LinearMap.range ρ) := by
    rw [← ker]
    exact Module.length_eq_add_of_exact (LinearMap.ker ρ).subtype ρ.rangeRestrict
      (subtype_injective _) ρ.surjective_rangeRestrict (fun x =>
        ⟨fun h => ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact Subtype.ext y.2⟩)
  have b1 : Module.length R I.annihilator ≤ q :=
    (Module.length_le_of_injective j jinj).trans (counting dim0 a q _ hq)
  have b2 := counting dim0 a p I hp
  have cut : Module.length R (I →ₗ[R] R) = Module.length R (LinearMap.range ρ) +
      Module.length R ((I →ₗ[R] R) ⧸ LinearMap.range ρ) :=
    Module.length_eq_add_of_exact (LinearMap.range ρ).subtype (LinearMap.range ρ).mkQ
    (subtype_injective _) (mkQ_surjective _) (LinearMap.exact_subtype_mkQ (LinearMap.range ρ))
  rw [cut] at b2
  rw [hr, hp, hq] at split
  rw [hr, ht] at image
  rw [ht] at b1
  generalize Module.length R (LinearMap.range ρ) = v at image b2
  -- Equality holds everywhere.
  have fin : ∃ v' : ℕ, v = v' := ENat.ne_top_iff_exists.mp (by rintro rfl; simp at image) |>.imp
    fun _ h => h.symm
  obtain ⟨v, rfl⟩ := fin
  have fin : ∃ w : ℕ, Module.length R ((I →ₗ[R] R) ⧸ LinearMap.range ρ) = w :=
    ENat.ne_top_iff_exists.mp (by intro e; rw [e] at b2; simp at b2) |>.imp fun _ h => h.symm
  obtain ⟨w, hw⟩ := fin
  rw [hw] at b2
  norm_cast at split image b1 b2
  constructor
  · have : Subsingleton ((I →ₗ[R] R) ⧸ LinearMap.range ρ) :=
      Module.length_eq_zero_iff.mp (by rw [hw]; exact_mod_cast (by omega : w = 0))
    intro g
    obtain ⟨c, rfl⟩ : g ∈ LinearMap.range ρ := by
      rw [Submodule.Quotient.subsingleton_iff.mp this]; trivial
    exact ⟨c, hρ c⟩
  · rw [ht, hp, hr]
    exact_mod_cast (by omega : t + p = r)

/-- Step 4. (a) implies (b), by Baer's criterion. -/
lemma a_to_b (a : Module.finrank (ResidueField R) (socle R) = 1) : Module.Injective R R := by
  refine Module.Baer.injective fun I g => ?_
  obtain ⟨c, hc⟩ := (count dim0 a I).1 g
  exact ⟨LinearMap.lsmul R R c, fun x hx => (hc ⟨x, hx⟩).symm⟩

/-- Step 4. (a) implies (c), by counting twice. -/
lemma a_to_c (a : Module.finrank (ResidueField R) (socle R) = 1) (I : Ideal R) :
    I.annihilator.annihilator = I := by
  have le : I ≤ I.annihilator.annihilator := fun x hx => Submodule.mem_annihilator.mpr
    fun c hc => by
      rw [smul_eq_mul, mul_comm]
      exact Submodule.mem_annihilator.mp hc x hx
  have h1 := (count dim0 a I).2
  have h2 := (count dim0 a I.annihilator).2
  obtain ⟨p, hp⟩ := length_nat dim0 I
  obtain ⟨q, hq⟩ := length_nat dim0 I.annihilator
  obtain ⟨t, ht⟩ := length_nat dim0 I.annihilator.annihilator
  rw [← h1, hp, hq, ht] at h2
  have same : t = p := by
    have : t + q = q + p := by exact_mod_cast h2
    omega
  have cut := Module.length_eq_add_of_exact (I.submoduleOf I.annihilator.annihilator).subtype
    (I.submoduleOf I.annihilator.annihilator).mkQ
    (subtype_injective _) (mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [(submoduleOfEquivOfLe le).length_eq, ht, hp, same] at cut
  have zero : Module.length R (↥I.annihilator.annihilator ⧸
      I.submoduleOf I.annihilator.annihilator) = 0 := by
    obtain ⟨w, hw⟩ := length_nat dim0 (↥I.annihilator.annihilator ⧸
      I.submoduleOf I.annihilator.annihilator)
    rw [hw] at cut ⊢
    have : p = p + w := by exact_mod_cast cut
    exact_mod_cast (by omega : w = 0)
  have full := Submodule.Quotient.subsingleton_iff.mp (Module.length_eq_zero_iff.mp zero)
  refine le_antisymm (fun x hx => ?_) le
  have : (⟨x, hx⟩ : ↥I.annihilator.annihilator) ∈ I.submoduleOf I.annihilator.annihilator := by
    rw [full]; trivial
  exact this

/-- Step 5. (b) implies (a): the map `Rs → R`, `s ↦ t`, extends to a multiplication. -/
lemma b_to_a (b : Module.Injective R R) : Module.finrank (ResidueField R) (socle R) = 1 := by
  obtain ⟨s, -, hs, ne⟩ := meets dim0 ⊤ top_ne_bot
  refine line_iff.mpr ⟨s, hs, ne, fun t ht => ?_⟩
  let toR (y : R) (hy : y ∈ socle R) : (R ⧸ maximalIdeal R) →ₗ[R] R :=
    (maximalIdeal R).liftQ (LinearMap.toSpanSingleton R R y) fun a ha => mem_socle.mp hy a ha
  have inj : Function.Injective (toR s hs) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((ann_eq ne (mem_socle.mp hs) a).mp hv)
  obtain ⟨h, e⟩ := b.out (toR s hs) inj (toR t ht)
  have e1 : h ((1 : R) * s) = 1 * t := e (Submodule.Quotient.mk 1)
  refine ⟨h 1, ?_⟩
  rw [one_mul, one_mul] at e1
  rw [← e1, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- Step 5. (c) implies (a): a line `V` in the socle is `ann (ann V) = ann m`. -/
lemma c_to_a (c : ∀ I : Ideal R, I.annihilator.annihilator = I) :
    Module.finrank (ResidueField R) (socle R) = 1 := by
  obtain ⟨s, -, hs, ne⟩ := meets dim0 ⊤ top_ne_bot
  refine line_iff.mpr ⟨s, hs, ne, fun t ht => ?_⟩
  have annV : (Ideal.span {s}).annihilator = maximalIdeal R := by
    ext a
    rw [Submodule.mem_annihilator, ← ann_eq ne (mem_socle.mp hs)]
    refine ⟨fun h => h s (Ideal.mem_span_singleton_self s), fun h x hx => ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [smul_eq_mul, mul_left_comm, ← smul_eq_mul a s, h, mul_zero]
  have mem : t ∈ Ideal.span {s} := by
    rw [← c (Ideal.span {s}), annV, Submodule.mem_annihilator]
    intro a ha
    rw [smul_eq_mul, mul_comm]
    exact mem_socle.mp ht a ha
  exact Ideal.mem_span_singleton'.mp mem

/-- ring.depth.gorenstein.proof: the four conditions are equivalent for a Noetherian local ring
of dimension zero. -/
theorem gorenstein : List.TFAE [
    Module.finrank (ResidueField R) (socle R) = 1,
    Module.Injective R R,
    ∀ I : Ideal R, I.annihilator.annihilator = I,
    ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥] := by
  tfae_have 1 ↔ 4 := a_iff_d dim0
  tfae_have 1 → 2 := a_to_b dim0
  tfae_have 1 → 3 := a_to_c dim0
  tfae_have 2 → 1 := b_to_a dim0
  tfae_have 3 → 1 := c_to_a dim0
  tfae_finish

/-! The two examples of the statement. -/

omit dim0 [IsLocalRing R] [IsNoetherianRing R] in
/-- A ring with a nilpotent maximal ideal `N` has no other prime ideal. -/
lemma nilpotentMax (N : Ideal R) (hN : N.IsMaximal) (n : ℕ) (h : N ^ n = ⊥) :
    ∃ _ : IsLocalRing R, maximalIdeal R = N ∧ ringKrullDim R = 0 := by
  have only (P : Ideal R) (pr : P.IsPrime) : P = N :=
    (hN.eq_of_le pr.ne_top (pr.le_of_pow_le (n := n) (h.le.trans bot_le))).symm
  have : Nontrivial R := ⟨⟨0, 1, fun e => hN.ne_top ((Ideal.eq_top_iff_one _).mpr
    (e ▸ N.zero_mem))⟩⟩
  have loc : IsLocalRing R := .of_unique_max_ideal ⟨N, hN, fun P hP => only P hP.isPrime⟩
  have : Ring.KrullDimLE 0 R := .mk₀ fun P pr => only P pr ▸ hN
  exact ⟨loc, only _ inferInstance, le_antisymm ((Order.krullDimLE_iff 0 _).mp this)
    ringKrullDim_nonneg_of_nontrivial⟩

section Examples
omit dim0 [IsLocalRing R] [IsNoetherianRing R]
open Polynomial in
/-- `K[x]/(x^n)` for `n ≥ 1` is a local ring of dimension zero, and its socle is the line of
`x^(n-1)`; so it is Gorenstein. -/
theorem truncated (K : Type u) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    ∃ _ : IsLocalRing (K[X] ⧸ Ideal.span {(X : K[X]) ^ n}),
      ringKrullDim (K[X] ⧸ Ideal.span {(X : K[X]) ^ n}) = 0 ∧
      Module.finrank (ResidueField (K[X] ⧸ Ideal.span {(X : K[X]) ^ n}))
        (socle (K[X] ⧸ Ideal.span {(X : K[X]) ^ n})) = 1 := by
  let π := Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ n})
  have sur : Function.Surjective π := Ideal.Quotient.mk_surjective
  have zero (p : K[X]) : π p = 0 ↔ X ^ n ∣ p :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have mx : (Ideal.span {(X : K[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  have hN : (Ideal.span {π X}).IsMaximal := by
    have e : Ideal.span {π X} = (Ideal.span {(X : K[X])}).map π := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [e]
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective π sur mx).resolve_left fun top => ?_
    have := Ideal.comap_map_of_surjective π sur (Ideal.span {(X : K[X])})
    rw [top, Ideal.comap_top, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr] at this
    · exact mx.ne_top this.symm
    · exact (Ideal.span_singleton_le_span_singleton).mpr (dvd_pow_self X (by omega))
  obtain ⟨loc, eq, dim⟩ := nilpotentMax (Ideal.span {π X}) hN n (by
    rw [Ideal.span_singleton_pow, ← map_pow, (zero _).mpr dvd_rfl]; simp)
  refine ⟨loc, dim, line_iff.mpr ⟨π (X ^ (n-1)), mem_socle.mpr fun a ha => ?_, fun h => ?_,
    fun t ht => ?_⟩⟩
  · rw [eq] at ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [mul_assoc, ← map_mul, ← pow_succ', Nat.sub_add_cancel hn, (zero _).mpr dvd_rfl, mul_zero]
  · have := (pow_dvd_pow_iff (X_ne_zero (R := K)) not_isUnit_X).mp ((zero _).mp h)
    omega
  · obtain ⟨p, rfl⟩ := sur t
    have h := mem_socle.mp ht (π X) (eq ▸ Ideal.mem_span_singleton_self _)
    rw [← map_mul, zero, ← Nat.sub_add_cancel hn, pow_succ',
      mul_dvd_mul_iff_left (X_ne_zero (R := K))] at h
    obtain ⟨q, rfl⟩ := h
    exact ⟨π q, by rw [← map_mul, mul_comm]⟩

open MvPolynomial in
/-- `K[x,y]/(x², xy, y²)` is a local ring of dimension zero whose socle has the basis `x, y`; so
it is not Gorenstein. -/
theorem fatPoint (K : Type u) [Field K] :
    let J : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 2}
    ∃ _ : IsLocalRing (MvPolynomial (Fin 2) K ⧸ J),
      ringKrullDim (MvPolynomial (Fin 2) K ⧸ J) = 0 ∧
      (∃ b : Module.Basis (Fin 2) (ResidueField (MvPolynomial (Fin 2) K ⧸ J))
          (socle (MvPolynomial (Fin 2) K ⧸ J)),
        ∀ i, (b i : MvPolynomial (Fin 2) K ⧸ J) = Ideal.Quotient.mk J (X i)) ∧
      Module.finrank (ResidueField (MvPolynomial (Fin 2) K ⧸ J))
        (socle (MvPolynomial (Fin 2) K ⧸ J)) ≠ 1 := by
  intro J
  let π := Ideal.Quotient.mk J
  have sur : Function.Surjective π := Ideal.Quotient.mk_surjective
  have quad (i j : Fin 2) : π (X i) * π (X j) = 0 := by
    rw [← map_mul]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ?_)
    fin_cases i <;> fin_cases j <;> simp [pow_two, mul_comm]
  -- No element of `J` has a linear term.
  have term (a : MvPolynomial (Fin 2) K) (j i : Fin 2) :
      (a * X j).coeff (Finsupp.single i 1) = if j = i then constantCoeff a else 0 := by
    classical
    rw [coeff_mul_X']
    by_cases h : j = i
    · subst h
      simp [constantCoeff_eq]
    · rw [ite_eq_right h, ite_eq_right]
      simpa using h
  have add (p q : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ) :
      (p + q).coeff m = p.coeff m + q.coeff m := by simp
  have linear (i : Fin 2) : ∀ p ∈ J, p.coeff (Finsupp.single i 1) = 0 := by
    have basic (a : MvPolynomial (Fin 2) K) (j k : Fin 2) :
        (a * (X j * X k)).coeff (Finsupp.single i 1) = 0 := by
      rw [← mul_assoc, term]
      simp
    intro p hp
    obtain ⟨a, q, hq, rfl⟩ := Ideal.mem_span_insert.mp hp
    obtain ⟨b, c, rfl⟩ := Ideal.mem_span_pair.mp hq
    rw [add, add, pow_two, pow_two, basic, basic, basic]
    simp
  have origin_eq : (Embedded.origin K).map π = Ideal.span {π (X 0), π (X 1)} := by
    rw [Embedded.origin, Ideal.map_span, Set.image_pair]
  have JO : J ≤ Embedded.origin K := Ideal.span_le.mpr (by
    rintro _ (rfl | rfl | rfl) <;> exact (Embedded.mem_origin K _).mpr (by simp))
  have memN (p : MvPolynomial (Fin 2) K) :
      π p ∈ (Embedded.origin K).map π ↔ constantCoeff p = 0 := by
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective π sur, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr JO, Embedded.mem_origin]
  have mx : (Embedded.origin K).IsMaximal := by
    have : Embedded.origin K = RingHom.ker (constantCoeff (R := K) (σ := Fin 2)) :=
      Ideal.ext fun p => Embedded.mem_origin K p
    rw [this]
    exact RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c, by simp⟩
  have hN : ((Embedded.origin K).map π).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective π sur mx).resolve_left fun top => ?_
    have := (memN 1).mp (by rw [top]; trivial)
    simp at this
  obtain ⟨loc, eq, dim⟩ := nilpotentMax _ hN 2 (by
    rw [origin_eq, pow_two, Ideal.span_pair_mul_span_pair]
    simp [quad])
  have res (p : MvPolynomial (Fin 2) K) : residue _ (π p) = 0 ↔ constantCoeff p = 0 := by
    rw [residue_eq_zero_iff, eq, memN]
  have inSocle (i : Fin 2) : π (X i) ∈ socle (MvPolynomial (Fin 2) K ⧸ J) := by
    refine mem_socle.mpr fun a ha => ?_
    rw [eq, origin_eq] at ha
    obtain ⟨b, c, rfl⟩ := Ideal.mem_span_pair.mp ha
    rw [add_mul, mul_assoc, mul_assoc, quad, quad, mul_zero, mul_zero, add_zero]
  let v (i : Fin 2) : socle (MvPolynomial (Fin 2) K ⧸ J) := ⟨π (X i), inSocle i⟩
  have act (p : MvPolynomial (Fin 2) K) (i : Fin 2) :
      ((residue _ (π p) • v i : socle (MvPolynomial (Fin 2) K ⧸ J)) :
        MvPolynomial (Fin 2) K ⧸ J) = π (p * X i) := (map_mul π p (X i)).symm
  have ind : LinearIndependent (ResidueField (MvPolynomial (Fin 2) K ⧸ J)) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hp (j : Fin 2) : ∃ p, residue _ (π p) = g j := by
      obtain ⟨a, ha⟩ := residue_surjective (g j)
      obtain ⟨p, rfl⟩ := sur a
      exact ⟨p, ha⟩
    choose p hp using hp
    rw [← hp i, res]
    simp only [← hp, Fin.sum_univ_two] at hg
    have mem : π (p 0 * X 0 + p 1 * X 1) = 0 := by
      rw [map_add, ← act, ← act]
      exact congrArg Subtype.val hg
    have := linear i _ (Ideal.Quotient.eq_zero_iff_mem.mp mem)
    rw [add, term, term] at this
    fin_cases i <;> simpa using this
  have gen : ⊤ ≤ span (ResidueField (MvPolynomial (Fin 2) K ⧸ J)) (Set.range v) := by
    rintro ⟨t, ht⟩ -
    have hx0 : π (X 0) ≠ 0 := fun h => by
      have := linear 0 _ (Ideal.Quotient.eq_zero_iff_mem.mp h)
      simp at this
    have htN : t ∈ maximalIdeal (MvPolynomial (Fin 2) K ⧸ J) := by
      refine (mem_maximalIdeal t).mpr fun u => hx0 ((IsUnit.mul_left_eq_zero u).mp ?_)
      exact mem_socle.mp ht _ (eq ▸ Ideal.mem_map_of_mem π (Ideal.subset_span (by simp)))
    rw [eq, origin_eq] at htN
    obtain ⟨a, c, rfl⟩ := Ideal.mem_span_pair.mp htN
    have : (⟨a * π (X 0) + c * π (X 1), ht⟩ : socle (MvPolynomial (Fin 2) K ⧸ J)) =
        residue _ a • v 0 + residue _ c • v 1 := Subtype.ext rfl
    rw [this]
    exact add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩)) (smul_mem _ _ (subset_span ⟨1, rfl⟩))
  let b := Module.Basis.mk ind gen
  refine ⟨loc, dim, ⟨b, fun i => by simp [b, v, π]⟩, ?_⟩
  rw [Module.finrank_eq_card_basis b]
  simp

end Examples

end Arche.Lessons.Depth.Gorenstein
