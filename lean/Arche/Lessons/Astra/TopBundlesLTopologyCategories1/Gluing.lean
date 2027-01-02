import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Splitting

noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Gluing
open Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Shared.VBundle
open Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.CharacteristicClasses.ProductPS
open Arche.Lessons.CharacteristicClasses.Power
open Function Classes Splitting
variable {R K X Y ι : Type} [CommRing R] [RCLike K] [TopologicalSpace X] [TopologicalSpace Y]
  {d n : ℕ}

lemma two {U : Set X} (hu : IsClopen U) (R : Type) [CommRing R] (n : ℕ) :
    Bijective (fun x : HC R X ∅ n => (pul (val U) n x, pul (val Uᶜ) n x)) := by
  have : IsEmpty ↥(U ∩ Uᶜ) := ⟨fun z => z.2.2 z.2.1⟩
  obtain ⟨D,_,ex,_,ex',inj⟩ := mayerVietoris (R := R) hu.2 hu.1.isOpen_compl (Set.union_compl_self U)
  change Bijective (toBoth R U Uᶜ n)
  constructor
  · cases n with
    | zero => exact inj
    | succ n =>
      refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
      obtain ⟨z,rfl⟩ := (ex' n x).mp hx
      rw [empty_zero z,map_zero]
  intro y
  exact (ex n y).mp (empty_zero _)

lemma sub {U : Set X} {f : C(Y,X)} (h : ∀ y, f y ∈ U) {x : HC R X ∅ n}
    (hx : pul (val U) n x = 0) : pul f n x = 0 := by
  let g : C(Y,U) := ⟨fun y => ⟨f y,h y⟩,by fun_prop⟩
  exact (pul_comp (val U) g x).symm.trans ((congrArg (pul g n) hx).trans (map_zero _))

lemma detect (U : ι → Set X) (cl : ∀ i, IsClopen (U i)) (x : HC R X ∅ n)
    (hx : ∀ i, pul (val (U i)) n x = 0) (s : Finset ι) (f : C(Y,X))
    (cov : ∀ y, ∃ i ∈ s, f y ∈ U i) : pul f n x = 0 := by
  classical
  induction s using Finset.induction_on generalizing Y with
  | empty =>
    have : IsEmpty Y := ⟨by intro y; simpa using cov y⟩
    exact empty_zero _
  | @insert a t _ ih =>
    let W := f ⁻¹' U a
    apply (two ((cl a).preimage f.continuous) R n).1
    refine Prod.ext ?_ ?_
    · change pul (val W) _ (pul f n x) = pul (val W) n 0
      rw [map_zero,pul_comp]
      exact sub (fun y => y.property) (hx a)
    change pul (val Wᶜ) _ (pul f n x) = pul (val Wᶜ) n 0
    rw [map_zero,pul_comp]
    apply ih
    intro y
    obtain ⟨i,hi,hy⟩ := cov y
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact (y.2 hy).elim
    exact ⟨i,hi,hy⟩

variable [CompactSpace X]

lemma glueDegree (U : ι → Set X) (cl : ∀ i, IsClopen (U i)) (cov : ∀ x, ∃ i, x ∈ U i)
    (disj : Pairwise (fun i j => Disjoint (U i) (U j))) (c : ∀ i, HC R (U i) ∅ n) :
    ∃! z : HC R X ∅ n, ∀ i, pul (val (U i)) n z = c i := by
  classical
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun i => (cl i).2)
    (fun x _ => Set.mem_iUnion.mpr (cov x))
  have h (x : X) : ∃ i ∈ s, x ∈ U i := by
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨i,hi,hx⟩
  choose e he using fun i => (two (cl i) R n).2 (c i,0)
  let z := ∑ i ∈ s, e i
  have hz (i) : pul (val (U i)) n z = c i := by
    by_cases hi : i ∈ s
    · unfold z
      rw [map_sum,Finset.sum_eq_single_of_mem i hi]
      · exact congrArg Prod.fst (he i)
      intro j _ hj
      apply sub (U := (U j)ᶜ) _ (congrArg Prod.snd (he j))
      exact fun y hy => Set.disjoint_left.mp (disj hj) hy y.property
    have : IsEmpty (U i) := ⟨fun x => by
      obtain ⟨j,hj,hx⟩ := h x
      exact Set.disjoint_left.mp (disj (show j ≠ i from fun e => hi (e ▸ hj))) hx x.2⟩
    exact (empty_zero _).trans (empty_zero _).symm
  refine ⟨z,hz,fun y hy => sub_eq_zero.mp ?_⟩
  have q := detect U cl (y-z) (fun i => by rw [map_sub,hy,hz,sub_self]) s (ContinuousMap.id X) h
  exact (Arche.Lessons.CharacteristicClasses.Iterate.pull_id (Set.mapsTo_empty (ContinuousMap.id X) ∅) n (y-z)).symm.trans q

theorem glue (U : ι → Set X) (cl : ∀ i, IsClopen (U i)) (cov : ∀ x, ∃ i, x ∈ U i)
    (disj : Pairwise (fun i j => Disjoint (U i) (U j))) (c : ∀ i, Coeff R (U i) d) :
    ∃! z : Coeff R X d, ∀ i, pullCoeff (val (U i)) z = c i := by
  have e (j) := glueDegree U cl cov disj (fun i => c i j)
  refine ⟨fun j => (e j).choose,fun i => funext fun j => (e j).choose_spec.1 i,fun y hy => ?_⟩
  exact funext fun j => (e j).choose_spec.2 _ (fun i => congrFun (hy i) j)

def ranks (E : VBundle.{0,0} K X) (k : ℕ) : Set X := {x | Module.finrank K (E.Fib x) = k}

omit [CompactSpace X] in
lemma rank_clopen (E : VBundle.{0,0} K X) (k : ℕ) : IsClopen (ranks E k) := by
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨W,hw,hxw,n,⟨f⟩⟩ := E.exists_frame x
    refine ⟨W,fun y hy e => hx ((f.finrank_eq hxw).trans ((f.finrank_eq hy).symm.trans e)),hw,hxw⟩
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨W,hw,hxw,n,⟨f⟩⟩ := E.exists_frame x
  exact ⟨W,fun y hy => (f.finrank_eq hy).trans ((f.finrank_eq hxw).symm.trans hx),hw,hxw⟩

omit [CompactSpace X] in
lemma rank_disjoint (E : VBundle.{0,0} K X) : Pairwise (fun i j => Disjoint (ranks E i) (ranks E j)) :=
  fun _ _ hij => Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)

omit [CompactSpace X] in
lemma rank_cover (E : VBundle.{0,0} K X) (x : X) : ∃ i, x ∈ ranks E i := ⟨_,rfl⟩

omit [CompactSpace X] in
lemma rank_piece (E : VBundle.{0,0} K X) (k : ℕ) : (E.pull (val (ranks E k))).HasRank k :=
  fun x => x.2

theorem determineAll [T2Space X] (data : Lines K R d)
    (c c' : Rule K R) (hl : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      (A : VBundle.{0,0} K Y), A.HasRank 1 → c.apply A = c'.apply A)
    (E : VBundle.{0,0} K X) (he : ∀ x, 0 < Module.finrank K (E.Fib x)) :
    c.apply E = c'.apply E := by
  apply (glue (ranks E) (rank_clopen E) (rank_cover E) (rank_disjoint E)
    (fun i => pullCoeff (val (ranks E i)) (c'.apply E))).unique _ (fun _ => rfl)
  intro i
  have : CompactSpace (ranks E i) := isCompact_iff_compactSpace.mp (rank_clopen E i).1.isCompact
  rw [← c.natural,← c'.natural]
  cases i with
  | zero =>
    have : IsEmpty (ranks E 0) := ⟨fun x => (he x).ne' x.property⟩
    exact funext fun n => (empty_zero _).trans (empty_zero _).symm
  | succ i => exact determine data c c' hl _ (rank_piece E (i+1))

theorem finite_ranks (E : VBundle.{0,0} K X) : (Set.range fun x => Module.finrank K (E.Fib x)).Finite := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (ranks E) (fun i => (rank_clopen E i).2)
    (fun x _ => Set.mem_iUnion.mpr (rank_cover E x))
  refine s.finite_toSet.subset ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  change Module.finrank K (E.Fib x) ∈ s
  rw [show Module.finrank K (E.Fib x) = i from hx]; exact hi

end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Gluing
