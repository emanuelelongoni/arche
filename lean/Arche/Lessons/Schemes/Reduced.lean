import Arche.Lessons.Schemes.SharedB
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Tactic

/-!
Reduced, irreducible and integral schemes, for the atom `geo.schemes.reduced.proof`.
-/

namespace Arche.Lessons.Schemes.Reduced

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite SharedB

universe u

variable (X : Scheme.{u})

/-- Step 1. The stalks of a reduced scheme are reduced. -/
theorem stalks_of_reduced (red : Reduced X) (x : X) (g : X.presheaf.stalk x)
    (hg : IsNilpotent g) : g = 0 := by
  obtain ⟨n, e⟩ := hg
  obtain ⟨U, xU, s, rfl⟩ := X.presheaf.exists_germ_eq g
  -- `s ^ n = 0` on a neighbourhood `V`
  rw [← map_pow, ← map_zero (X.presheaf.germ U x xU).hom] at e
  obtain ⟨V, xV, i, j, e'⟩ := X.presheaf.germ_eq x xU xU (s ^ n) 0 e
  rw [map_zero] at e'
  have zero : X.presheaf.map i.op s = 0 := red V _ ⟨n, by rw [← map_pow]; exact e'⟩
  rw [← X.presheaf.germ_res_apply i x xV s]
  exact (congrArg _ zero).trans (map_zero _)

/-- A section is zero if all its germs are zero. -/
theorem eq_zero_of_germs {U : X.Opens} (s : Γ(X, U))
    (h : ∀ x (hx : x ∈ U), X.presheaf.germ U x hx s = 0) : s = 0 := by
  apply TopCat.Presheaf.section_ext X.sheaf U s 0
  intro x hx
  exact (h x hx).trans (map_zero (X.presheaf.germ U x hx).hom).symm

/-- Step 1. If all stalks are reduced, the scheme is reduced. -/
theorem reduced_of_stalks (h : ∀ (x : X) (g : X.presheaf.stalk x), IsNilpotent g → g = 0) :
    Reduced X := fun U s hs =>
  eq_zero_of_germs X s fun x hx => h x _ (hs.map (X.presheaf.germ U x hx).hom)

/-- Step 1. The computation in `A_P` for a reduced ring `A`. -/
theorem fraction_eq_zero {A S : Type u} [CommRing A] [CommRing S] [Algebra A S] (P : Ideal A)
    [P.IsPrime] [IsLocalization.AtPrime S P] (red : ∀ a : A, IsNilpotent a → a = 0)
    (g : S) (hg : IsNilpotent g) : g = 0 := by
  obtain ⟨n, e⟩ := hg
  have e : g ^ (n + 1) = 0 := by rw [pow_succ, e, zero_mul]
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl g
  rw [← IsLocalization.mk'_pow, IsLocalization.mk'_eq_zero_iff] at e
  obtain ⟨r, hr⟩ := e
  -- `(r a) ^ (n + 1) = 0`, so `r a = 0`
  have ra : (r : A) * a = 0 := red _ ⟨n + 1, by
    rw [mul_pow, pow_succ (r : A), mul_assoc, hr, mul_zero]⟩
  exact (IsLocalization.mk'_eq_zero_iff a s).mpr ⟨r, ra⟩

/-- Step 1. Reduced rings on an affine cover give reduced stalks. -/
theorem stalks_of_cover (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
    ∀ s : Γ(X, U), IsNilpotent s → s = 0) (x : X) (g : X.presheaf.stalk x)
    (hg : IsNilpotent g) : g = 0 := by
  obtain ⟨U, xU, hU, red⟩ := h x
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x xU).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨x, xU⟩
  exact fraction_eq_zero (hU.primeIdealOf ⟨x, xU⟩).asIdeal red g hg

/-- Part (a). -/
theorem partA :
    (Reduced X ↔ ∀ (x : X) (g : X.presheaf.stalk x), IsNilpotent g → g = 0) ∧
    (Reduced X ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
      ∀ s : Γ(X, U), IsNilpotent s → s = 0) := by
  refine ⟨⟨stalks_of_reduced X, reduced_of_stalks X⟩, fun red x => ?_, fun h =>
    reduced_of_stalks X (stalks_of_cover X h)⟩
  obtain ⟨U, hU, xU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := x) trivial
  exact ⟨U, xU, hU, red U⟩

/-- Step 2. The sections over two disjoint open sets are the pairs of sections. -/
noncomputable def sectionsOfDisjoint (U V : X.Opens) (h : U ⊓ V = ⊥) :
    Γ(X, U ⊔ V) ≃+* Γ(X, U) × Γ(X, V) :=
  ((X.sheaf.isProductOfDisjoint U V h).conePointUniqueUpToIso
    (CommRingCat.prodFanIsLimit Γ(X, U) Γ(X, V))).commRingCatIsoToRingEquiv

/-- Step 2, from integral to reduced and irreducible. -/
theorem of_integral (h : Integral X) : Reduced X ∧ Irreducible X := by
  obtain ⟨ne, dom⟩ := h
  constructor
  · intro U s hs
    by_cases hU : ∃ x, x ∈ U
    · have := dom U hU
      obtain ⟨n, e⟩ := hs
      exact eq_zero_of_pow_eq_zero e
    · -- `𝒪(∅) = 0`
      exact eq_zero_of_germs X s fun x hx => (hU ⟨x, hx⟩).elim
  · refine ⟨ne, fun U V hU hV => ?_⟩
    by_contra no
    have disj : U ⊓ V = ⊥ := by
      ext x
      exact ⟨fun hx => no ⟨x, hx⟩, fun hx => hx.elim⟩
    let e := sectionsOfDisjoint X U V disj
    have := dom (U ⊔ V) ⟨hU.choose, Or.inl hU.choose_spec⟩
    have oneU : (1 : Γ(X, U)) ≠ 0 := (dom U hU).toNontrivial.exists_pair_ne.elim
      fun a ⟨b, ab⟩ h => ab (by rw [← one_mul a, ← one_mul b, h, zero_mul, zero_mul])
    have oneV : (1 : Γ(X, V)) ≠ 0 := (dom V hV).toNontrivial.exists_pair_ne.elim
      fun a ⟨b, ab⟩ h => ab (by rw [← one_mul a, ← one_mul b, h, zero_mul, zero_mul])
    -- `(1,0) (0,1) = 0`
    have zero : e.symm (1, 0) * e.symm (0, 1) = 0 := by
      rw [← map_mul]; simp
    rcases mul_eq_zero.mp zero with z | z
    · have := (map_eq_zero_iff e.symm e.symm.injective).mp z
      exact oneU (congrArg Prod.fst this)
    · have := (map_eq_zero_iff e.symm e.symm.injective).mp z
      exact oneV (congrArg Prod.snd this)

/-- Step 2. On a reduced scheme a section that is invertible nowhere is zero. -/
theorem eq_zero_of_nowhere_unit (red : Reduced X) {U : X.Opens} (f : Γ(X, U))
    (h : ∀ x (hx : x ∈ U), ¬ IsUnit (X.presheaf.germ U x hx f)) : f = 0 := by
  apply eq_zero_of_germs
  intro x hx
  obtain ⟨W, hW, xW, WU⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := U) hx
  let f' : Γ(X, W) := X.presheaf.map (homOfLE WU).op f
  -- `f'` lies in every prime ideal of `𝒪(W)`
  have all (p : PrimeSpectrum Γ(X, W)) : f' ∈ p.asIdeal := by
    by_contra hp
    have mem : p ∈ hW.fromSpec ⁻¹ᵁ X.basicOpen f' := by
      rw [hW.fromSpec_preimage_basicOpen]; exact hp
    have yW : hW.fromSpec p ∈ W := X.basicOpen_le f' mem
    have unit := (X.mem_basicOpen f' _ yW).mp mem
    rw [show X.presheaf.germ W _ yW f' = X.presheaf.germ U _ (WU yW) f from
      X.presheaf.germ_res_apply (homOfLE WU) _ yW f] at unit
    exact h _ _ unit
  have nil : IsNilpotent f' := by
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    exact fun {p} hp => all ⟨p, hp⟩
  rw [← X.presheaf.germ_res_apply (homOfLE WU) x xW f]
  exact (congrArg _ (red W f' nil)).trans (map_zero _)

/-- Step 2, from reduced and irreducible to integral. -/
theorem to_integral (red : Reduced X) (irr : Irreducible X) : Integral X := by
  refine ⟨irr.1, fun U hU => ?_⟩
  -- `𝒪(U) ≠ 0`, because the stalks are not `0`
  have nt : Nontrivial Γ(X, U) := by
    obtain ⟨x, hx⟩ := hU
    exact (X.presheaf.germ U x hx).hom.domain_nontrivial
  have nz : NoZeroDivisors Γ(X, U) := by
    refine ⟨fun {f g} fg => ?_⟩
    -- the sets where `f` and `g` are units are open and have no common point
    have one_empty : (¬ ∃ x, x ∈ X.basicOpen f) ∨ ¬ ∃ x, x ∈ X.basicOpen g := by
      by_contra! both
      obtain ⟨x, hf, hg⟩ := irr.2 _ _ both.1 both.2
      have xU := X.basicOpen_le f hf
      have unit := ((X.mem_basicOpen f x xU).mp hf).mul ((X.mem_basicOpen g x xU).mp hg)
      rw [← map_mul, fg, map_zero] at unit
      exact not_isUnit_zero unit
    rcases one_empty with h | h
    · exact .inl (eq_zero_of_nowhere_unit X red f fun x hx u =>
        h ⟨x, (X.mem_basicOpen f x hx).mpr u⟩)
    · exact .inr (eq_zero_of_nowhere_unit X red g fun x hx u =>
        h ⟨x, (X.mem_basicOpen g x hx).mpr u⟩)
  exact NoZeroDivisors.to_isDomain _

/-- Part (b). -/
theorem partB : Integral X ↔ Reduced X ∧ Irreducible X :=
  ⟨of_integral X, fun h => to_integral X h.1 h.2⟩

section Affine

variable (A : CommRingCat.{u})

/-- Step 3. `Spec A` is reduced if and only if `A` is. -/
theorem spec_reduced : Reduced (Spec A) ↔ IsReduced A := by
  constructor
  · intro red
    refine ⟨fun a ha => ?_⟩
    exact (map_eq_zero_iff (globalSections A).symm (globalSections A).symm.injective).mp
      (red ⊤ _ (ha.map (globalSections A).symm))
  · intro red
    refine (partA (Spec A)).2.mpr fun x => ⟨⊤, trivial, isAffineOpen_top _, fun s hs => ?_⟩
    exact (map_eq_zero_iff (globalSections A) (globalSections A).injective).mp
      (red.eq_zero _ (hs.map (globalSections A)))

/-- Step 3. `D(a)` is empty if and only if `a` is nilpotent. -/
theorem basicOpen_empty (a : A) :
    (¬ ∃ p : PrimeSpectrum A, p ∈ PrimeSpectrum.basicOpen a) ↔ a ∈ nilradical A := by
  rw [nilradical_eq_sInf, Ideal.mem_sInf]
  constructor
  · intro h p hp
    by_contra n
    exact h ⟨⟨p, hp⟩, n⟩
  · rintro h ⟨p, hp⟩
    exact hp (h p.isPrime)

/-- Step 3. `Spec A` is irreducible if and only if the nilpotent elements form a prime ideal. -/
theorem spec_irreducible : Irreducible (Spec A) ↔ (nilradical A).IsPrime := by
  have inter (a b : A) (p : PrimeSpectrum A) : p ∈ PrimeSpectrum.basicOpen (a * b) ↔
      p ∈ PrimeSpectrum.basicOpen a ∧ p ∈ PrimeSpectrum.basicOpen b := by
    rw [PrimeSpectrum.basicOpen_mul]; rfl
  constructor
  · rintro ⟨⟨p⟩, irr⟩
    refine ⟨fun top => ?_, fun {a b} ab => ?_⟩
    · -- if `1` is nilpotent there is no point
      have one : (1 : A) ∈ nilradical A := top ▸ Submodule.mem_top
      exact (basicOpen_empty A 1).mpr one ⟨p, by rw [PrimeSpectrum.basicOpen_one]; trivial⟩
    · by_contra! h
      rw [← basicOpen_empty, ← basicOpen_empty, not_not, not_not] at h
      obtain ⟨q, qa, qb⟩ := irr (PrimeSpectrum.basicOpen a) (PrimeSpectrum.basicOpen b) h.1 h.2
      exact (basicOpen_empty A (a * b)).mpr ab ⟨q, (inter a b q).mpr ⟨qa, qb⟩⟩
  · intro prime
    refine ⟨⟨(⟨nilradical A, prime⟩ : PrimeSpectrum A)⟩, ?_⟩
    rintro U V ⟨x, hx⟩ ⟨y, hy⟩
    -- every nonempty open set contains a nonempty `D(a)`
    obtain ⟨_, ⟨a, rfl⟩, xa, aU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx U.isOpen
    obtain ⟨_, ⟨b, rfl⟩, yb, bV⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hy V.isOpen
    have na : a ∉ nilradical A := fun h => (basicOpen_empty A a).mpr h ⟨x, xa⟩
    have nb : b ∉ nilradical A := fun h => (basicOpen_empty A b).mpr h ⟨y, yb⟩
    have nab : a * b ∉ nilradical A := fun h => (prime.mem_or_mem h).elim na nb
    rw [← basicOpen_empty, not_not] at nab
    obtain ⟨q, hq⟩ := nab
    exact ⟨q, aU ((inter a b q).mp hq).1, bV ((inter a b q).mp hq).2⟩

/-- Step 3. `Spec A` is integral if and only if `A` is a domain. -/
theorem spec_integral : Integral (Spec A) ↔ IsDomain A := by
  rw [partB, spec_reduced, spec_irreducible]
  constructor
  · rintro ⟨red, prime⟩
    -- `0` is the only nilpotent element, and `{0}` is a prime ideal
    have zero : nilradical A = ⊥ := nilradical_eq_zero A
    rw [zero] at prime
    have : Nontrivial A := ⟨1, 0, fun h => prime.ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩
    have : NoZeroDivisors A := ⟨fun {a b} ab => prime.mem_or_mem (x := a) (y := b) ab⟩
    exact NoZeroDivisors.to_isDomain _
  · intro dom
    have zero : nilradical A = ⊥ := nilradical_eq_zero A
    exact ⟨inferInstance, zero ▸ Ideal.isPrime_bot⟩

end Affine

/-- geo.schemes.reduced.proof, parts (a), (b) and (c). -/
theorem reduced_irreducible_integral :
    (∀ X : Scheme.{u},
      (Reduced X ↔ ∀ (x : X) (g : X.presheaf.stalk x), IsNilpotent g → g = 0) ∧
      (Reduced X ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
        ∀ s : Γ(X, U), IsNilpotent s → s = 0) ∧
      (Integral X ↔ Reduced X ∧ Irreducible X)) ∧
    ∀ A : CommRingCat.{u}, (Reduced (Spec A) ↔ IsReduced A) ∧
      (Irreducible (Spec A) ↔ (nilradical A).IsPrime) ∧ (Integral (Spec A) ↔ IsDomain A) :=
  ⟨fun X => ⟨(partA X).1, (partA X).2, partB X⟩,
    fun A => ⟨spec_reduced A, spec_irreducible A, spec_integral A⟩⟩

end Arche.Lessons.Schemes.Reduced
