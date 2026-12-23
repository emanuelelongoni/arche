import Mathlib
namespace Arche.Lessons.TruthInStructures.DegreeBound
open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field MvPolynomial
open scoped Classical
noncomputable section

def mons (n m d : ℕ) (_ : Fin m) : Finset (Fin n →₀ ℕ) :=
  (Finsupp.finite_of_degree_le d).toFinset
abbrev Co (n m d : ℕ) := Σ i, ↥(mons n m d i)
abbrev Family (n m : ℕ) (K : Type*) [Field K] := Fin m → MvPolynomial (Fin n) K
variable {n m d r : ℕ} {K : Type*} [Field K]
def Small (f : Family n m K) (d : ℕ) := ∀ i, (f i).totalDegree ≤ d
def Clear (f : Family n m K) := ¬ ∃ x : Fin n → K, ∀ i, eval x (f i) = 0
def Sol (f : Family n m K) (r : ℕ) :=
  ∃ g : Family n m K, Small g r ∧ ∑ i, g i * f i = 1

lemma small_iff (f : Family n m K) :
    Small f d ↔ ∀ i, (f i).support ⊆ mons n m d i := by
  simp only [Small, mons, Finset.subset_iff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    totalDegree, Finset.sup_le_iff]
  rfl

def decode (v : Co n m d → K) : Family n m K :=
  ((mvPolynomialSupportLEEquiv (mons n m d)).symm v).val

lemma encode (f : Family n m K) (hf : Small f d) : ∃ v : Co n m d → K, decode v = f := by
  let a := mvPolynomialSupportLEEquiv (R := K) (mons n m d)
  exact ⟨a ⟨f, (small_iff _).mp hf⟩, congrArg Subtype.val (a.symm_apply_apply _)⟩

def clearFormula (n m d : ℕ) : Language.ring.Formula (Co n m d) :=
  (Formula.iExs (Fin n) (BoundedFormula.iInf fun i : Fin m =>
    (termOfFreeCommRing (genericPolyMap (mons n m d) i)).relabel Sum.inl =' 0)).not

lemma clearMeaning [CompatibleRing K] (v : Co n m d → K) :
    (clearFormula n m d).Realize v ↔ Clear (decode v) := by
  simp [clearFormula, Formula.Realize, Clear, decode, lift_genericPolyMap]

abbrev joint (n m d r : ℕ) := (Co n m d ⊕ Co n m r) ⊕ Fin n
def left (n m d r : ℕ) : Co n m d ⊕ Fin n → joint n m d r := Sum.map Sum.inl id
def right (n m d r : ℕ) : Co n m r ⊕ Fin n → joint n m d r := Sum.map Sum.inr id
def comb (n m d r : ℕ) : FreeCommRing (joint n m d r) :=
  ∑ i : Fin m, FreeCommRing.map (right n m d r) (genericPolyMap (mons n m r) i) *
    FreeCommRing.map (left n m d r) (genericPolyMap (mons n m d) i)

lemma liftMap {A B : Type} (u : A → B) (v : B → K) (p : FreeCommRing A) :
    FreeCommRing.lift v (FreeCommRing.map u p) = FreeCommRing.lift (v ∘ u) p := by
  have h : (FreeCommRing.lift v).comp (FreeCommRing.map u) = FreeCommRing.lift (v ∘ u) := by
    ext; simp
  exact DFunLike.congr_fun h p

def solFormula (n m d r : ℕ) : Language.ring.Formula (Co n m d) :=
  Formula.iExs (Co n m r) (Formula.iAlls (Fin n)
    ((termOfFreeCommRing (comb n m d r)).relabel Sum.inl =' 1))

lemma combMeaning (v : Co n m d → K) (w : Co n m r → K) (x : Fin n → K) :
    FreeCommRing.lift (Sum.elim (Sum.elim v w) x) (comb n m d r) =
    eval x (∑ i, decode w i * decode v i) := by
  simp only [comb, map_sum, map_mul, liftMap, lift_genericPolyMap]
  rfl

lemma solMeaning [CompatibleRing K] [Infinite K] (v : Co n m d → K) :
    (solFormula n m d r).Realize v ↔ Sol (decode v) r := by
  have step : (solFormula n m d r).Realize v ↔
      ∃ w : Co n m r → K, ∀ x : Fin n → K, eval x (∑ i, decode w i * decode v i) = 1 := by
    simp [solFormula, Formula.Realize, combMeaning]
  rw [step]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨decode w, (small_iff _).mpr ((mvPolynomialSupportLEEquiv
      (mons n m r)).symm w).property, MvPolynomial.funext fun x => ?_⟩
    rw [hw, map_one]
  · rintro ⟨g, hg, eq⟩
    obtain ⟨w, rfl⟩ := encode g hg
    exact ⟨w, fun x => by rw [eq, map_one]⟩

lemma oneIn [IsAlgClosed K] (f : Family n m K) (h : Clear f) : ∃ r, Sol f r := by
  let I := Ideal.span (Set.range f)
  have no : zeroLocus K I = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact h ⟨x, fun i => (mem_zeroLocus_iff.mp hx) (f i) (Ideal.subset_span (Set.mem_range_self i))⟩
  have rad : 1 ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) I, no, vanishingIdeal_empty]
    trivial
  obtain ⟨j, hj⟩ := rad
  rw [one_pow] at hj
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp hj
  exact ⟨Finset.univ.sup fun i => (g i).totalDegree, g,
    fun i => Finset.le_sup (f := fun j => (g j).totalDegree) (Finset.mem_univ i), hg⟩

def ac : Language.ring.Theory :=
  Theory.field ∪ genericMonicPolyHasRoot '' {j | 0 < j}

lemma modelAC (K : Type*) [Field K] [CompatibleRing K] [IsAlgClosed K] :
    K ⊨ ac := by
  let p := ringChar K
  have hh : K ⊨ Theory.ACF p := inferInstance
  exact Theory.model_union_iff.mpr ⟨inferInstance, (Theory.model_union_iff.mp hh).2⟩

def clause (n m d r : ℕ) : Language.ring.Formula (Co n m d) :=
  clearFormula n m d ⊓ (solFormula n m d r).not

lemma clauseMeaning [CompatibleRing K] [IsAlgClosed K] (v : Co n m d → K) :
    (clause n m d r).Realize v ↔ Clear (decode v) ∧ ¬ Sol (decode v) r := by
  rw [← clearMeaning, ← solMeaning]
  simp [clause, Formula.Realize]

def stage (n m d r : ℕ) : Language.ring[[Co n m d]].Theory :=
  (Language.ring.lhomWithConstants (Co n m d)).onTheory ac ∪
    {Formula.equivSentence (clause n m d r)}

lemma finitePart (s : Finset ℕ) (f : Family n m K) [IsAlgClosed K] (hf : Small f d)
    (hz : Clear f) (bad : ¬ Sol f (s.sup id)) :
    Theory.IsSatisfiable (⋃ i ∈ s, stage n m d i) := by
  obtain ⟨v, rfl⟩ := encode f hf
  let _ := compatibleRingOfRing K
  let : (constantsOn (Co n m d)).Structure K := constantsOn.structure v
  have base : K ⊨ (Language.ring.lhomWithConstants (Co n m d)).onTheory ac :=
    (LHom.onTheory_model _ _).mpr (modelAC K)
  have each (i : ℕ) (hi : i ∈ s) : K ⊨ stage n m d i := by
    refine Theory.model_union_iff.mpr ⟨base, Theory.model_singleton_iff.mpr ?_⟩
    rw [Formula.realize_equivSentence]
    apply (clauseMeaning v).mpr
    refine ⟨hz, ?_⟩
    rintro ⟨g, hg, eq⟩
    exact bad ⟨g, fun j => (hg j).trans (Finset.le_sup (f := id) hi), eq⟩
  have : K ⊨ (⋃ i ∈ s, stage n m d i) := by
    refine ⟨fun ψ hψ => ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hψ
    obtain ⟨mem, h⟩ := Set.mem_iUnion.mp hi
    have := each i mem
    exact Theory.realize_sentence_of_mem _ h
  exact Theory.Model.isSatisfiable K

/-- x.logic.models.degree-bound.solution. Compactness fixes one coefficient tuple
across all bounds. The radical argument then contradicts its own finite degree. -/
theorem uniform (n m d : ℕ) : ∃ r : ℕ, ∀ (K : Type*) [Field K] [IsAlgClosed K]
    (f : Family n m K), Small f d → Clear f → Sol f r := by
  by_contra! h
  have sat : Theory.IsSatisfiable (⋃ i, stage n m d i) := by
    apply (Theory.isSatisfiable_iUnion_iff_isSatisfiable_iUnion_finset _).mpr
    intro s
    obtain ⟨K, fld, cl, f, hf, hz, bad⟩ := h (s.sup id)
    exact finitePart s f hf hz bad
  let M := sat.some
  let _ := (Language.ring.lhomWithConstants (Co n m d)).reduct M
  have each (i : ℕ) : M ⊨ stage n m d i :=
    Theory.Model.mono M.is_model (Set.subset_iUnion _ i)
  have base : M ⊨ ac := (LHom.onTheory_model _ _).mp (Theory.model_union_iff.mp (each 0)).1
  have := (Theory.model_union_iff.mp base).1
  let _ := fieldOfModelField M
  let _ := compatibleRingOfModelField M
  have : M ⊨ Theory.ACF (ringChar M) :=
    Theory.model_union_iff.mpr ⟨inferInstance, (Theory.model_union_iff.mp base).2⟩
  have := isAlgClosed_of_model_ACF (ringChar M) M
  let v : Co n m d → M := fun a => Language.ring.con a
  have allbad (i : ℕ) : Clear (decode v) ∧ ¬ Sol (decode v) i := by
    have hi := Theory.model_singleton_iff.mp (Theory.model_union_iff.mp (each i)).2
    exact (clauseMeaning v).mp ((Formula.realize_equivSentence _ _).mp hi)
  obtain ⟨r, hr⟩ := oneIn _ (allbad 0).1
  exact (allbad r).2 hr

end
end Arche.Lessons.TruthInStructures.DegreeBound
