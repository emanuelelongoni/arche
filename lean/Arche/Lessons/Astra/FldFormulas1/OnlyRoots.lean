import Arche.Lessons.Astra.FldFormulas1.DiscField
import Arche.Lessons.Astra.FldFormulas1.Solvable
import Arche.Lessons.Galois.Radicals

/-! Root signs suffice for irreducible equations over the rational function field. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.OnlyRoots
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas1.Shared

open Polynomial IntermediateField DiscField Equation
open Arche.Lessons.Galois.Radicals (Tower radicals)
open scoped IntermediateField

abbrev A := AlgebraicClosure K

variable {F : K[X]} {P : Poly} {a : ℂ} {D : Disc} {M : IntermediateField K A}

/-- The chosen splitting field inside the algebraic closure. -/
def S (F : K[X]) := IntermediateField.adjoin K (F.rootSet A)

lemma splitsS (F : K[X]) : F.IsSplittingField K (S F) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

def ByRadicals (F : K[X]) := ∃ M : IntermediateField K A, Tower M ∧ S F ≤ M

/-- At every parameter in the disc the coefficients are defined and the
last entry of a formula is a root. -/
def OneRoot (P : Poly) :=
  ∃ (D : Disc) (f : Fn), Output False D.set f ∧
    ∀ t ∈ D.set, P.leadingCoeff.eval t ≠ 0 ∧ P.evalEval t (f t) = 0

/-- One common disc and one list per root, using only basic instructions.
The values enumerate the entire fibre without repetitions. -/
def AllRoots (P : Poly) :=
  ∃ (D : Disc) (f : Fin P.natDegree → Fn), (∀ i, Output True D.set (f i)) ∧
    ∀ t ∈ D.set, Regular P t ∧ Function.Injective (fun i => f i t) ∧
      range (fun i => f i t) = {x | P.evalEval t x = 0}

lemma positive (irr : Irreducible F) : F.natDegree ≠ 0 := irr.natDegree_pos.ne'

/-- Jordan and the radicals criterion, at any choice of regular basepoint. -/
lemma criterion (model : Represents F P) (irr : Irreducible F) (ha : Regular P a) :
    Group.IsSolvable (monodromy ha) ↔ ByRadicals F := by
  obtain ⟨spl, _, ⟨e, _⟩, _⟩ := Jordan.for_model model (positive irr) irr.separable ha
  let : F.IsSplittingField K (L ha) := spl
  let : F.IsSplittingField K (S F) := splitsS F
  let φ := (IsSplittingField.algEquiv (L ha) F).trans (IsSplittingField.algEquiv (S F) F).symm
  let iso := e.trans φ.autCongr
  have pos : 0 < F.degree := degree_pos_of_ne_zero_of_nonunit irr.ne_zero irr.not_isUnit
  unfold ByRadicals
  rw [radicals F pos (S F)]
  exact ⟨fun _ => Group.isSolvable_of_surjective (f := iso.toMonoidHom) iso.surjective,
    fun _ => Group.isSolvable_of_isSolvable_injective (f := iso.toMonoidHom) iso.injective⟩

lemma forward (model : Represents F P) (irr : Irreducible F) (one : OneRoot P) :
    ByRadicals F := by
  obtain ⟨D, f, ⟨i, s, u, hu, _, rfl⟩, eq⟩ := one
  have hd : P.natDegree ≠ 0 := by rw [Equation.degree model]; exact positive irr
  obtain ⟨a, _, ha, _, sol⟩ := Solvable.obstruction D.pos hu (fun t ht => (eq t ht).2)
    hd (finiteBad model irr.separable)
    (fun _ ha => (Jordan.for_model model (positive irr) irr.separable ha).2.2.2.mp irr)
  exact (criterion model irr ha).mp sol

/-- All m-th roots are obtained by multiplying the one chosen root by
the m-th roots of unity, already in the constant field. -/
lemma binomial {m : ℕ} (hm : m ≠ 0) {c : E D} (h : ∃ y : E D, y^m = c) :
    (X^m - C c).Splits := by
  classical
  let j := (algebraMap K (E D)).comp (algebraMap ℂ K)
  have ζ := (Complex.isPrimitiveRoot_exp m hm).map_of_injective j.injective
  rw [splits_iff_card_roots, ← nthRoots, ζ.card_nthRoots, ite_eq_left h, natDegree_X_pow_sub_C]

lemma extend (φ : M →ₐ[K] E D) (x : A) (m : ℕ) (hm : m ≠ 0) (hx : x^m ∈ M)
    (root : ∃ y : E D, y^m = φ ⟨x^m, hx⟩) :
    Nonempty (↥(M ⊔ K⟮x⟯) →ₐ[K] E D) := by
  let : Algebra M (E D) := φ.toRingHom.toAlgebra
  let : IsScalarTower K M (E D) := IsScalarTower.of_algebraMap_eq fun t => (φ.commutes t).symm
  let c : M := ⟨x^m, hx⟩
  let g : M[X] := X^m - C c
  have gx : aeval x g = 0 := by
    rw [show g = X^m - C c from rfl, map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have mg : g.Monic := monic_X_pow_sub_C _ hm
  have hi : IsIntegral M x := ⟨g, mg, gx⟩
  have sp : (g.map (algebraMap M (E D))).Splits := by
    simp only [g, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    exact binomial hm root
  have s := sp.of_dvd (Polynomial.map_ne_zero mg.ne_zero)
    (Polynomial.map_dvd _ (minpoly.dvd M x gx))
  obtain ⟨y, eq⟩ := s.exists_eval_eq_zero (by rw [degree_map]; exact (minpoly.degree_pos hi).ne')
  rw [eval_map_algebraMap] at eq
  let ψ := (IntermediateField.adjoin.powerBasis hi).lift y (by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
    exact eq)
  have same : (M⟮x⟯).restrictScalars K = M ⊔ K⟮x⟯ := by
    rw [restrictScalars_adjoin, adjoin_union, adjoin_self]
  rw [← same]
  exact ⟨ψ.restrictScalars K⟩

lemma realize (h : Tower M) : ∃ D : Disc, Nonempty (M →ₐ[K] E D) := by
  induction h with
  | start =>
    let D : Disc := ⟨0, 1, one_pos⟩
    exact ⟨D, ⟨(Algebra.ofId K (E D)).comp (botEquiv K A).toAlgHom⟩⟩
  | @step M h x m hm hx ih =>
    obtain ⟨D, ⟨φ⟩⟩ := ih
    by_cases zero : x = 0
    · have hle : K⟮x⟯ ≤ M := adjoin_simple_le_iff.mpr (zero.symm ▸ M.zero_mem)
      rw [sup_eq_left.mpr hle]
      exact ⟨D, ⟨φ⟩⟩
    have ne : φ ⟨x^m, hx⟩ ≠ 0 :=
      (map_ne_zero φ).mpr (fun e => pow_ne_zero m zero (congrArg Subtype.val e))
    obtain ⟨B, sub, y, pow⟩ := extract _ ne hm
    exact ⟨B, extend ((restrict sub).comp φ) x m hm hx ⟨y, pow⟩⟩

lemma as_functions (r : ByRadicals F) :
    ∃ D, (F.map (algebraMap K (E D))).Splits := by
  obtain ⟨M, h, le⟩ := r
  obtain ⟨D, ⟨φ⟩⟩ := realize h
  let ψ := φ.comp (IntermediateField.inclusion le)
  let : F.IsSplittingField K (S F) := splitsS F
  have sp := (IsSplittingField.splits (S F) F).map ψ.toRingHom
  rw [Polynomial.map_map, show ψ.toRingHom.comp (algebraMap K (S F)) =
    algebraMap K (E D) from ψ.comp_algebraMap] at sp
  exact ⟨D, sp⟩

lemma eval_root {T : Type} [Field T] [Algebra K T] (ne : F ≠ 0) (x : F.rootSet T) :
    aeval x.val F = 0 := (mem_rootSet_of_ne ne).mp x.property

lemma all (model : Represents F P) (irr : Irreducible F) (r : ByRadicals F) :
    AllRoots P := by
  classical
  obtain ⟨D, sp⟩ := as_functions r
  let e : Fin P.natDegree ≃ F.rootSet (E D) :=
    (Fintype.equivFinOfCardEq ((card_rootSet_eq_natDegree irr.separable sp).trans
      (Equation.degree model).symm)).symm
  let u (i : Fin P.natDegree) := (e i).val
  have inj : Function.Injective u := Subtype.val_injective.comp e.injective
  obtain ⟨B, s, reg, outputs⟩ := common u (finiteBad model irr.separable)
  choose f df hf using outputs
  refine ⟨B, f, fun i => (df i).output, fun t ht => ?_⟩
  have ha : Regular P t := not_not.mp (reg t ht)
  let ψ := (centerAt ht).comp (DiscField.restrict s)
  have at_t (i : Fin P.natDegree) :
      ∃ x : Fiber P t, root ha x = ψ (u i) ∧ x.val = f i t := by
    have mem : ψ (u i) ∈ F.rootSet (Mer t) := by
      rw [mem_rootSet_of_ne irr.ne_zero, aeval_algHom_apply]
      exact (congrArg ψ (eval_root irr.ne_zero (e i))).trans (map_zero ψ)
    rw [← rootSet_eq model irr.ne_zero ha] at mem
    obtain ⟨x, ex⟩ := mem
    refine ⟨x, ex, ?_⟩
    change root ha x = centerAt ht (DiscField.restrict s (u i)) at ex
    rw [hf i, centerAt_basic] at ex
    exact (branch_sheet ha x).val.symm.trans (localHol_eq.mp ex).eq_of_nhds
  choose x eq val using at_t
  have distinct : Function.Injective (fun i => f i t) := by
    intro i j h
    have eij : x i = x j := Subtype.ext ((val i).trans (h.trans (val j).symm))
    exact inj (ψ.injective ((eq i).symm.trans (eij ▸ eq j)))
  refine ⟨ha, distinct, Set.eq_of_subset_of_ncard_le ?_ ?_ ?_⟩
  · rintro _ ⟨i, rfl⟩
    change P.evalEval t (f i t) = 0
    rw [← val i]
    exact (x i).property
  · rw [number ha, ncard_range_of_injective distinct, Nat.card_fin]
  · exact Set.finite_of_ncard_ne_zero (by
      rw [number ha, Equation.degree model]; exact positive irr)

lemma forget (hd : P.natDegree ≠ 0) (h : AllRoots P) : OneRoot P := by
  obtain ⟨D, f, hf, root⟩ := h
  let i : Fin P.natDegree := ⟨0, Nat.pos_of_ne_zero hd⟩
  obtain ⟨j, s, u, hu, _, e⟩ := hf i
  refine ⟨D, f i, ⟨j, s, u, hu, fun _ _ h => h.elim, e⟩, fun t ht => ⟨(root t ht).1.1, ?_⟩⟩
  exact (show f i t ∈ {x | P.evalEval t x = 0} by
    rw [← (root t ht).2.2]
    exact mem_range_self i)

theorem equivalence (model : Represents F P) (irr : Irreducible F) (ha : Regular P a) :
    List.TFAE [OneRoot P, AllRoots P, Group.IsSolvable (monodromy ha), ByRadicals F] := by
  tfae_have 1 → 4 := forward model irr
  tfae_have 3 ↔ 4 := criterion model irr ha
  tfae_have 4 → 2 := all model irr
  tfae_have 2 → 1 := forget (by rw [Equation.degree model]; exact positive irr)
  tfae_finish

theorem certificate (F : K[X]) (hm : F.Monic) (irr : Irreducible F) :
    ∃ P : Poly, Represents F P ∧ {a | ¬ Regular P a}.Finite ∧
      ∀ a (ha : Regular P a), List.TFAE [OneRoot P, AllRoots P,
        Group.IsSolvable (monodromy ha), ByRadicals F] := by
  obtain ⟨P, model⟩ := representing hm
  exact ⟨P, model, finiteBad model irr.separable, fun _ => equivalence model irr⟩

end Arche.Lessons.Astra.FldFormulas1.OnlyRoots
