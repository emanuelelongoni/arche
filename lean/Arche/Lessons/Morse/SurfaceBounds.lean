import Arche.Lessons.Morse.Paths

/-! The lower bounds for closed surfaces (step 4 of top.morse.surfaces.proof): over the field with two
elements the sum of all triangles is a cycle. -/
noncomputable section
namespace Arche.Lessons.Morse.SurfaceBounds
open Matching Finset Paths Module
open Arche.Lessons.Simplicial.Chains Arche.Lessons.Simplicial.Boundary
open Arche.Lessons.Morse.OneSimplex (betti)
open Arche.Lessons.Morse.Inequalities (critical inequalities)

variable {V : Type} [Finite V] {K : Complex V}

/-- The triangles that contain `e`. -/
def around (K : Complex V) (e : Finset V) : Set (Finset V) := {t | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}

variable [LinearOrder V]

local notation "F" => ZMod 2

omit [Finite V] [LinearOrder V] in
lemma negSame (x : E F V) : -x = x := by
  have h : x + x = 0 := by
    rw [← two_smul F x,show (2 : F) = 0 from rfl,zero_smul]
  exact neg_eq_of_add_eq_zero_left h

omit [Finite V] in
/-- Over the field with two elements signs do not matter. -/
lemma join {s : Finset V} {a : V} (h : a ∉ s) : vtx F a * basis F s = basis F (insert a s) := by
  have hn : (a :: ordered s).Nodup := List.nodup_cons.mpr
    ⟨by rwa [← List.mem_toFinset,ordered_set],
      List.nodup_ofFn.mpr (s.orderEmbOfFin rfl).injective⟩
  have := oriented F hn
  rw [negSame,or_self] at this
  simpa only [word,List.toFinset_cons,ordered_set,← canonical] using this

omit [Finite V] in
/-- The boundary of a simplex is the sum of its faces with one vertex less. -/
lemma dBasis (s : Finset V) : d F (basis F s) = ∑ a ∈ s, basis F (s.erase a) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [canonical]
    simp [ordered,word]
  | insert a s h ih =>
    rw [← join h,d_join,ih,sub_eq_add_neg,negSame,sum_insert h,erase_insert h,mul_sum]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    have ne : a ≠ b := by rintro rfl; exact h hb
    rw [join (fun g => h (mem_of_mem_erase g)),erase_insert_of_ne ne]

omit [Finite V] in
/-- The same for a triangle, with its edges. -/
lemma dTriangle {t : Finset V} (h : t.card = 3) : d F (basis F t) = ∑ e ∈ t.powersetCard 2, basis F e := by
  rw [dBasis]
  refine sum_nbij (fun a => t.erase a) (fun a ha => ?_) (fun a ha b hb e => ?_) (fun e he => ?_)
    fun _ _ => rfl
  · rw [mem_powersetCard]
    exact ⟨erase_subset _ _,by rw [card_erase_of_mem ha,h]⟩
  · by_contra ne
    have : b ∈ t.erase a := mem_erase.mpr ⟨Ne.symm ne,hb⟩
    rw [show t.erase a = t.erase b from e] at this
    exact notMem_erase _ _ this
  · obtain ⟨sub,c⟩ := mem_powersetCard.mp he
    obtain ⟨a,ha,rfl⟩ := exists_eq_insert_iff.mpr ⟨sub,by rw [c,h]⟩
    exact ⟨a,mem_insert_self _ _,erase_insert ha⟩

/-- Step 4. If each edge lies in exactly two triangles, the sum of all triangles is a cycle over the
field with two elements. So `b_2 ≥ 1` if `K` has the dimension 2. -/
theorem topClass (dim : ∀ s ∈ K.faces, s.card ≤ 3) (tri : ∃ t ∈ K.faces, t.card = 3)
    (two : ∀ e ∈ K.faces, e.card = 2 → (around K e).ncard = 2) : 1 ≤ betti F K 2 := by
  classical
  let := Fintype.ofFinite V
  let T : Finset (Finset V) := univ.filter fun t => t ∈ K.faces ∧ t.card = 3
  let S : Finset (Finset V) := univ.filter fun e => e ∈ K.faces ∧ e.card = 2
  let x : E F V := ∑ t ∈ T, basis F t
  have mem : x ∈ C F K 3 := by
    refine Submodule.sum_mem _ fun t ht => ?_
    obtain ⟨a,b⟩ := (mem_filter.mp ht).2
    rw [← b]
    exact basis_mem F a
  have cycle : d F x = 0 := by
    calc d F x = ∑ t ∈ T, ∑ e ∈ S.filter (· ⊆ t), basis F e := by
          rw [map_sum]
          refine sum_congr rfl fun t ht => ?_
          obtain ⟨a,b⟩ := (mem_filter.mp ht).2
          rw [dTriangle b]
          refine sum_congr ?_ fun _ _ => rfl
          ext e
          simp only [mem_powersetCard,S,mem_filter,mem_univ,true_and]
          exact ⟨fun h => ⟨⟨K.down a h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
      _ = ∑ e ∈ S, ∑ t ∈ T.filter (e ⊆ ·), basis F e := by
          refine sum_comm' fun t e => ?_
          simp only [mem_filter]
          tauto
      _ = 0 := by
          refine sum_eq_zero fun e he => ?_
          obtain ⟨a,b⟩ := (mem_filter.mp he).2
          have c : (T.filter (e ⊆ ·)).card = 2 := by
            rw [← two e a b,← Set.ncard_coe_finset]
            congr 1
            ext t
            simp [T,around,and_assoc]
          rw [sum_const,c,two_nsmul,← two_smul F,show (2 : F) = 0 from rfl,zero_smul]
  have inZ : x ∈ Z F K false 3 := ⟨mem,by
    change diff F false 3 x = 0
    rw [diff,ite_eq_left (Or.inr (by norm_num)),cycle]⟩
  have ne : x ≠ 0 := by
    obtain ⟨t,ht,c⟩ := tri
    intro e
    have h := congrArg ((FunLike.evalLinearMap F (Finset V →₀ F) t).comp (basis F).repr.toLinearMap) e
    rw [map_sum,map_zero] at h
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,Module.Basis.repr_self,FunLike.evalLinearMap_apply,
      Finsupp.single_apply] at h
    rw [sum_ite_eq,ite_eq_left (by simp [T,ht,c])] at h
    exact one_ne_zero h
  have none : B F K false 3 = ⊥ := by
    have : C F K 4 = ⊥ := by
      rw [← span_faces,Submodule.span_eq_bot]
      rintro _ ⟨⟨s,a,b⟩,_⟩
      have := dim s a
      omega
    unfold B
    rw [this,Submodule.map_bot]
  let := OneSimplex.finiteE (V := V) F
  have c := OneSimplex.cycles (R := F) K 2
  rw [none,finrank_bot,add_zero] at c
  rw [c,Nat.one_le_iff_ne_zero]
  intro z
  rw [Submodule.finrank_eq_zero] at z
  rw [z] at inZ
  exact ne inZ

/-- Step 4. The lower bounds for all acyclic matchings on a connected complex of dimension 2 in which
each edge lies in exactly two triangles. -/
theorem bounds (dim : ∀ s ∈ K.faces, s.card ≤ 3) (tri : ∃ t ∈ K.faces, t.card = 3)
    (conn : Connected K) (two : ∀ e ∈ K.faces, e.card = 2 → (around K e).ncard = 2)
    (M : SimplexMatching K) (hM : M.Acyclic) :
    1 ≤ critical M 0 ∧ 1 ≤ critical M 2 ∧
      (critical M 1 : ℤ) = critical M 0 + critical M 2 - chi K ∧ 2 - chi K ≤ critical M 1 := by
  obtain ⟨_,le,large,_⟩ := inequalities F K M hM
  have a := le 0
  have b := le 2
  rw [(connectedBetti F).mp conn] at a
  have c := (topClass dim tri two).trans b
  have s := sumCritical M hM
  rw [three (critical M) (fun n hn => ?_) fun n hn => (large n hn).1] at s
  · refine ⟨a,c,by linarith,?_⟩
    have : (1 : ℤ) ≤ critical M 0 := by exact_mod_cast a
    have : (1 : ℤ) ≤ critical M 2 := by exact_mod_cast c
    linarith
  · unfold critical
    rw [Set.ncard_eq_zero (Set.toFinite _),Set.eq_empty_iff_forall_notMem]
    rintro s ⟨h,e⟩
    have := dim s h.1.1
    omega

end Arche.Lessons.Morse.SurfaceBounds
