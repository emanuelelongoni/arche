import Arche.Lessons.RealClosed.ClosureExists
import Arche.Lessons.RealClosed.Sturm
import Mathlib.FieldTheory.PrimitiveElement

/-! # The real closure (logic.real.closure.proof) -/

open Polynomial IntermediateField
namespace Arche.Lessons.RealClosed.Closure
open Shared Closed ClosureExists

universe u
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The roots in `R` of a polynomial over `K`. -/
def roots (R : Type*) [Field R] [Algebra K R] (f : K[X]) : Set R := {c | aeval c f = 0}

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma finite_roots {R : Type*} [Field R] [Algebra K R] {f : K[X]} (hf : f ≠ 0) :
    (roots R f).Finite := by
  refine (f.rootSet_finite R).subset fun c hc => ?_
  exact (mem_rootSet_of_ne hf).2 hc

section TwoClosures
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra K R]
  {R' : Type*} [Field R'] [LinearOrder R'] [IsStrictOrderedRing R'] [Algebra K R']

/-! ### Step 2: equal numbers of roots -/

/-- The number of the roots is `Q(f, 1)`, computed in `K`. This holds for each real closed field whose
order extends the one of `K`. -/
lemma ncard_roots [IsRealClosed R] (hR : StrictMono (algebraMap K R)) {f : K[X]} (hf : f ≠ 0) :
    ((roots R f).ncard : ℤ) = SturmChain.Q f 1 := by
  rw [← SturmChain.Q_map (algebraMap K R) hR, Polynomial.map_one,
    Sturm.count_roots ((Polynomial.map_ne_zero_iff (algebraMap K R).injective).2 hf)]
  simp only [roots, eval_map_algebraMap]

lemma ncard_roots_eq [IsRealClosed R] [IsRealClosed R'] (hR : StrictMono (algebraMap K R))
    (hR' : StrictMono (algebraMap K R')) {f : K[X]} (hf : f ≠ 0) :
    (roots R f).ncard = (roots R' f).ncard := by
  exact_mod_cast (ncard_roots hR hf).trans (ncard_roots hR' hf).symm

/-! ### Step 3: finite parts -/

/-- For a finite set `S ⊆ R` there is a homomorphism `ψ` over `K` from a field that contains `S` to `R'`
that keeps the order of `S`. -/
lemma exists_hom [IsRealClosed R] [IsRealClosed R'] [Algebra.IsAlgebraic K R]
    (hR : StrictMono (algebraMap K R)) (hR' : StrictMono (algebraMap K R')) (S : Finset R) :
    ∃ (L : IntermediateField K R) (ψ : L →ₐ[K] R'), (S : Set R) ⊆ L ∧
      ∀ x y : L, (x : R) ∈ S → (y : R) ∈ S → x < y → ψ x < ψ y := by
  classical
  -- Add square roots of the differences.
  have hs : ∀ z : R, ∃ w, 0 ≤ z → w ^ 2 = z := fun z => by
    by_cases h : 0 ≤ z
    · exact ((nonneg_iff z).1 h).imp fun _ hw _ => hw
    · exact ⟨0, fun h' => absurd h' h⟩
  choose s hs using hs
  set T : Finset R := S ∪ (S ×ˢ S).image fun p => s (p.2 - p.1) with hT
  let L : IntermediateField K R := adjoin K (T : Set R)
  have hTL : (T : Set R) ⊆ L := subset_adjoin K _
  have : FiniteDimensional K L :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  -- `L = K(γ)`, and the minimal polynomial of `γ` has a root in `R'`.
  let pb := Field.powerBasisOfFiniteOfSeparable K L
  have hγ : IsIntegral K pb.gen := .of_finite K _
  have hne : minpoly K pb.gen ≠ 0 := minpoly.ne_zero hγ
  have h1 : (roots R (minpoly K pb.gen)).ncard ≠ 0 := by
    refine Set.ncard_ne_zero_of_mem (a := (pb.gen : R)) ?_ (finite_roots hne)
    change aeval (algebraMap L R pb.gen) _ = 0
    rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]
  rw [ncard_roots_eq hR hR' hne] at h1
  obtain ⟨ρ, hρ⟩ := Set.nonempty_of_ncard_ne_zero h1
  let ψ : L →ₐ[K] R' := pb.lift ρ hρ
  refine ⟨L, ψ, fun x hx => hTL (by simp [hT, Finset.mem_coe.1 hx]), fun x y hx hy hxy => ?_⟩
  -- `ψ(y) - ψ(x)` is a nonzero square.
  have hw : s ((y : R) - x) ∈ L := hTL <| by
    rw [Finset.mem_coe, hT, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩
  have hw2 : (⟨_, hw⟩ : L) ^ 2 = y - x := Subtype.ext (hs _ (sub_nonneg.2 (le_of_lt hxy)))
  have h2 : ψ y - ψ x = ψ ⟨_, hw⟩ ^ 2 := by rw [← map_sub, ← hw2, map_pow]
  have h3 : ψ y - ψ x ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => (ne_of_gt hxy) (ψ.toRingHom.injective h)
  exact sub_pos.1 (lt_of_le_of_ne (h2 ▸ sq_nonneg _) h3.symm)

/-! ### Step 4: the isomorphism -/

/-- `y` has among the roots in `R'` of the minimal polynomial of `x` the same place as `x` among the
roots in `R`. -/
def SamePlace (K : Type*) [Field K] {R R' : Type*} [Field R] [LinearOrder R] [Algebra K R] [Field R']
    [LinearOrder R'] [Algebra K R'] (x : R) (y : R') : Prop :=
  y ∈ roots R' (minpoly K x) ∧
    {d ∈ roots R' (minpoly K x) | d < y}.ncard = {c ∈ roots R (minpoly K x) | c < x}.ncard

omit [Field R] [Field R'] [IsStrictOrderedRing R] [IsStrictOrderedRing R'] in
/-- A map that keeps the order of `A` and has the values in `B`, a set with the same number of elements,
sends the `k`-th element to the `k`-th element. -/
lemma ncard_lt_eq {A : Set R} {B : Set R'} (hB : B.Finite)
    (hAB : A.ncard = B.ncard) {ψ : R → R'} (hmaps : ∀ c ∈ A, ψ c ∈ B)
    (hmono : ∀ c ∈ A, ∀ d ∈ A, c < d → ψ c < ψ d) {x : R} (hx : x ∈ A) :
    {d ∈ B | d < ψ x}.ncard = {c ∈ A | c < x}.ncard := by
  have hstrict : StrictMonoOn ψ A := fun c hc d hd h => hmono c hc d hd h
  have hsurj : ψ '' A = B := by
    refine Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.2 hmaps) ?_ hB
    rw [hstrict.injOn.ncard_image, hAB]
  have : {d ∈ B | d < ψ x} = ψ '' {c ∈ A | c < x} := by
    ext d
    constructor
    · rintro ⟨hd, hlt⟩
      rw [← hsurj] at hd
      obtain ⟨c, hc, rfl⟩ := hd
      exact ⟨c, ⟨hc, (hstrict.lt_iff_lt hc hx).1 hlt⟩, rfl⟩
    · rintro ⟨c, ⟨hc, hlt⟩, rfl⟩
      exact ⟨hmaps c hc, hmono c hc x hx hlt⟩
  have hsub : {c ∈ A | c < x} ⊆ A := fun c hc => hc.1
  rw [this, (hstrict.injOn.mono hsub).ncard_image]

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing R] [IsStrictOrderedRing R'] in
/-- There is only one element with this place. -/
lemma SamePlace.unique [Algebra.IsAlgebraic K R] {x : R} {y y' : R'} (h : SamePlace K x y)
    (h' : SamePlace K x y') : y = y' := by
  have hne : minpoly K x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have key : ∀ y y' : R', SamePlace K x y → SamePlace K x y' → ¬ y < y' := by
    intro y y' h h' hlt
    have : {d ∈ roots R' (minpoly K x) | d < y}.ncard <
        {d ∈ roots R' (minpoly K x) | d < y'}.ncard := by
      refine Set.ncard_lt_ncard ⟨fun d hd => ⟨hd.1, hd.2.trans hlt⟩, fun hsub => ?_⟩
        ((finite_roots hne).subset fun d hd => hd.1)
      exact lt_irrefl y (hsub ⟨h.1, hlt⟩).2
    rw [h.2, h'.2] at this
    exact lt_irrefl _ this
  exact le_antisymm (not_lt.1 (key _ _ h' h)) (not_lt.1 (key _ _ h h'))

variable [IsRealClosed R] [IsRealClosed R'] [Algebra.IsAlgebraic K R]

/-- For finitely many elements of `R` a homomorphism as in step 3, defined on all their conjugates,
sends each of them to the element with the same place. -/
lemma exists_hom_samePlace (hR : StrictMono (algebraMap K R)) (hR' : StrictMono (algebraMap K R'))
    (S : Finset R) : ∃ (L : IntermediateField K R) (ψ : L →ₐ[K] R'), (∀ x ∈ S, x ∈ L) ∧
      (∀ x : L, (x : R) ∈ S → SamePlace K (x : R) (ψ x)) ∧
      ∀ x y : L, (x : R) ∈ S → (y : R) ∈ S → x < y → ψ x < ψ y := by
  classical
  have hint : ∀ x : R, IsIntegral K x := fun x => Algebra.IsIntegral.isIntegral x
  have hne : ∀ x : R, minpoly K x ≠ 0 := fun x => minpoly.ne_zero (hint x)
  let S' : Finset R := S.biUnion fun x => (finite_roots (R := R) (hne x)).toFinset
  have hS' : ∀ x ∈ S, ∀ c ∈ roots R (minpoly K x), c ∈ S' := fun x hx c hc =>
    Finset.mem_biUnion.2 ⟨x, hx, (Set.Finite.mem_toFinset _).2 hc⟩
  have hself : ∀ x : R, x ∈ roots R (minpoly K x) := fun x => minpoly.aeval K x
  obtain ⟨L, ψ, hL, hψ⟩ := exists_hom hR hR' S'
  refine ⟨L, ψ, fun x hx => hL (hS' x hx x (hself x)), fun x hx => ?_, fun x y hx hy =>
    hψ x y (hS' _ hx _ (hself _)) (hS' _ hy _ (hself _))⟩
  -- `ψ` as a function on `R`.
  let ψ' : R → R' := fun z => if h : z ∈ L then ψ ⟨z, h⟩ else 0
  have hψ' : ∀ (z : R) (h : z ∈ L), ψ' z = ψ ⟨z, h⟩ := fun z h => dite_eq_left h
  have hmaps : ∀ c ∈ roots R (minpoly K (x : R)), ψ' c ∈ roots R' (minpoly K (x : R)) := by
    intro c hc
    have hcL : c ∈ L := hL (hS' _ hx c hc)
    rw [hψ' c hcL]
    have h1 : aeval (⟨c, hcL⟩ : L) (minpoly K (x : R)) = 0 := by
      apply (algebraMap L R).injective
      rw [← aeval_algebraMap_apply, map_zero]
      exact hc
    change aeval (ψ ⟨c, hcL⟩) _ = 0
    rw [aeval_algHom_apply, h1, map_zero]
  have hmono : ∀ c ∈ roots R (minpoly K (x : R)), ∀ d ∈ roots R (minpoly K (x : R)), c < d →
      ψ' c < ψ' d := by
    intro c hc d hd hcd
    rw [hψ' c (hL (hS' _ hx c hc)), hψ' d (hL (hS' _ hx d hd))]
    exact hψ _ _ (hS' _ hx c hc) (hS' _ hx d hd) hcd
  have hx' : ψ' x = ψ x := hψ' x x.2
  rw [← hx']
  exact ⟨hmaps _ (hself _), ncard_lt_eq (finite_roots (hne _))
    (ncard_roots_eq hR hR' (hne _)) hmaps hmono (hself _)⟩

/-- If `Φ` sends each `x` to the element with the same place, it agrees on each finite set with a
homomorphism as in step 3. -/
lemma exists_hom_eq (hR : StrictMono (algebraMap K R)) (hR' : StrictMono (algebraMap K R'))
    {Φ : R → R'} (hΦ : ∀ x, SamePlace K x (Φ x)) (S : Finset R) :
    ∃ (L : IntermediateField K R) (ψ : L →ₐ[K] R'), (∀ x ∈ S, x ∈ L) ∧
      (∀ x : L, (x : R) ∈ S → Φ x = ψ x) ∧
      ∀ x y : L, (x : R) ∈ S → (y : R) ∈ S → x < y → ψ x < ψ y := by
  obtain ⟨L, ψ, hL, hψ, hmono⟩ := exists_hom_samePlace hR hR' S
  exact ⟨L, ψ, hL, fun x hx => (hΦ x).unique (hψ x hx), hmono⟩

/-- The map `Φ` that sends the `k`-th root of `f` in `R` to the `k`-th root of `f` in `R'` is a
homomorphism over `K` and keeps the order. -/
lemma exists_placeHom (hR : StrictMono (algebraMap K R)) (hR' : StrictMono (algebraMap K R')) :
    ∃ Φ : R →ₐ[K] R', StrictMono Φ ∧ ∀ x, SamePlace K x (Φ x) := by
  classical
  have hex : ∀ x : R, ∃ y : R', SamePlace K x y := fun x => by
    obtain ⟨L, ψ, hL, hψ, -⟩ := exists_hom_samePlace hR hR' {x}
    have hx := hL x (Finset.mem_singleton_self x)
    exact ⟨ψ ⟨x, hx⟩, hψ ⟨x, hx⟩ (Finset.mem_singleton_self x)⟩
  choose Φ hΦ using hex
  have hadd : ∀ x y, Φ (x + y) = Φ x + Φ y := fun x y => by
    obtain ⟨L, ψ, hL, hψ, -⟩ := exists_hom_eq hR hR' hΦ {x, y, x + y}
    have hx := hL x (by simp)
    have hy := hL y (by simp)
    have e1 := hψ ⟨x, hx⟩ (by simp)
    have e2 := hψ ⟨y, hy⟩ (by simp)
    have e3 := hψ (⟨x, hx⟩ + ⟨y, hy⟩) (by simp)
    rw [map_add, ← e1, ← e2] at e3
    exact e3
  have hmul : ∀ x y, Φ (x * y) = Φ x * Φ y := fun x y => by
    obtain ⟨L, ψ, hL, hψ, -⟩ := exists_hom_eq hR hR' hΦ {x, y, x * y}
    have hx := hL x (by simp)
    have hy := hL y (by simp)
    have e1 := hψ ⟨x, hx⟩ (by simp)
    have e2 := hψ ⟨y, hy⟩ (by simp)
    have e3 := hψ (⟨x, hx⟩ * ⟨y, hy⟩) (by simp)
    rw [map_mul, ← e1, ← e2] at e3
    exact e3
  have hbase : ∀ a : K, Φ (algebraMap K R a) = algebraMap K R' a := fun a => by
    obtain ⟨L, ψ, -, hψ, -⟩ := exists_hom_eq hR hR' hΦ {algebraMap K R a}
    have e := hψ (algebraMap K L a) (Finset.mem_singleton_self _)
    rw [ψ.commutes] at e
    exact e
  have hlt : ∀ x y, x < y → Φ x < Φ y := fun x y hxy => by
    obtain ⟨L, ψ, hL, hψ, hmono⟩ := exists_hom_eq hR hR' hΦ {x, y}
    have hx := hL x (by simp)
    have hy := hL y (by simp)
    have h := hmono ⟨x, hx⟩ ⟨y, hy⟩ (by simp) (by simp) hxy
    rw [← hψ ⟨x, hx⟩ (by simp), ← hψ ⟨y, hy⟩ (by simp)] at h
    exact h
  refine ⟨{ toFun := Φ
            map_one' := by simpa using hbase 1
            map_zero' := by simpa using hbase 0
            map_add' := hadd
            map_mul' := hmul
            commutes' := hbase }, fun x y => hlt x y, hΦ⟩

omit [Algebra.IsAlgebraic K R] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed R'] in
/-- A homomorphism over `K` sends squares to squares. So it keeps the order. -/
lemma strictMono_algHom (e : R →ₐ[K] R') : StrictMono e := by
  intro x y hxy
  obtain ⟨z, hz⟩ := exists_sq_eq_sub hxy.le
  have h1 : e x ≤ e y := le_of_sq_eq_sub (z := e z) (by rw [← map_pow, hz, map_sub])
  exact lt_of_le_of_ne h1 fun h => hxy.ne (e.toRingHom.injective h)

/-- So it sends the `k`-th root of each polynomial to the `k`-th root. -/
lemma samePlace_algHom (hR : StrictMono (algebraMap K R)) (hR' : StrictMono (algebraMap K R'))
    (e : R →ₐ[K] R') (x : R) : SamePlace K x (e x) := by
  have hne : minpoly K x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have hmaps : ∀ c ∈ roots R (minpoly K x), e c ∈ roots R' (minpoly K x) := fun c hc => by
    change aeval (e c) _ = 0
    rw [aeval_algHom_apply, show aeval c (minpoly K x) = 0 from hc, map_zero]
  exact ⟨hmaps x (minpoly.aeval K x), ncard_lt_eq (finite_roots hne)
    (ncard_roots_eq hR hR' hne) hmaps (fun c _ d _ h => strictMono_algHom e h) (minpoly.aeval K x)⟩

end TwoClosures

/-- Part (b): the inverse map comes from exchanging `R` and `R'`. -/
theorem existsUnique_algEquiv {R R' : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Algebra K R] [Field R'] [LinearOrder R'] [IsStrictOrderedRing R'] [Algebra K R']
    (hR : IsRealClosure K R) (hR' : IsRealClosure K R') :
    (∃ e₀ : R ≃ₐ[K] R', ∀ e, e = e₀) ∧ ∀ e : R ≃ₐ[K] R', StrictMono e := by
  have := hR.closed
  have := hR'.closed
  have := hR.algebraic
  have := hR'.algebraic
  have h : StrictMono (algebraMap K R) := strictMono_of_le_iff_le fun x y => (hR.le_iff x y).symm
  have h' : StrictMono (algebraMap K R') := strictMono_of_le_iff_le fun x y => (hR'.le_iff x y).symm
  obtain ⟨Φ, -, hΦ⟩ := exists_placeHom h h'
  obtain ⟨Φ', -, -⟩ := exists_placeHom h' h
  have h1 : ∀ x, Φ' (Φ x) = x := fun x =>
    (samePlace_algHom h h (Φ'.comp Φ) x).unique (samePlace_algHom h h (AlgHom.id K R) x)
  have h2 : ∀ x, Φ (Φ' x) = x := fun x =>
    (samePlace_algHom h' h' (Φ.comp Φ') x).unique (samePlace_algHom h' h' (AlgHom.id K R') x)
  refine ⟨⟨AlgEquiv.ofAlgHom Φ Φ' (AlgHom.ext h2) (AlgHom.ext h1), fun e => ?_⟩,
    fun e => strictMono_algHom (e : R →ₐ[K] R')⟩
  exact AlgEquiv.ext fun x => (samePlace_algHom h h' (e : R →ₐ[K] R') x).unique (hΦ x)

/-- logic.real.closure.proof. (a) Each ordered field `K` has a real closure: a real closed field that is
algebraic over `K` and whose order extends the one of `K`. (b) Between two real closures of `K` there is
exactly one isomorphism that is the identity on `K`, and it preserves the order. -/
theorem closure (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∃ (R : Type u) (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R) (_ : Algebra K R),
      IsRealClosure K R) ∧
    ∀ (R R' : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra K R]
      [Field R'] [LinearOrder R'] [IsStrictOrderedRing R'] [Algebra K R'],
      IsRealClosure K R → IsRealClosure K R' →
        (∃ e₀ : R ≃ₐ[K] R', ∀ e, e = e₀) ∧ ∀ (e : R ≃ₐ[K] R') (x y : R), x ≤ y ↔ e x ≤ e y :=
  ⟨exists_realClosure K, fun _ _ _ _ _ _ _ _ _ _ hR hR' =>
    ⟨(existsUnique_algEquiv hR hR').1, fun e _ _ =>
      ((existsUnique_algEquiv hR hR').2 e).le_iff_le.symm⟩⟩

end Arche.Lessons.RealClosed.Closure
