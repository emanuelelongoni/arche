import Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Shared


namespace Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Marks

open Arche.Lessons.GeoCauchy.Shared
open Arche.Lessons.Polytopes.Shared
open Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Opening
open Arche.Lessons.GeoCauchy
open Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Shared
open Arche.Lessons.Polytopes.Faces Arche.Lessons.Polytopes.TwoDescriptions
open Equiv
noncomputable section

variable {P : Set E}
variable (D : ∀ x : Vert P, Fan x)

def face (a : Dart P) : Set E := (D a.fst).H (prv (D a.fst).n (ix D a))

theorem onto (h : IsPolytope P) (K : Set E) (hk : Facet P K) : ∃ a, face D a = K := by
  have ne : (K.extremePoints ℝ).Nonempty := by
    by_contra! h0
    have e := ((twoDescriptions K).2 (face_polytope h hk.1)).2
    rw [h0] at e
    simp at e
    exact hk.1.1.ne_empty e
  rw [face_vertices hk.1] at ne
  obtain ⟨v,hv,hk'⟩ := ne
  let x : Vert P := ⟨v,hv⟩
  obtain ⟨i,hi,eq⟩ := (D x).allFaces K hk hk'
  refine ⟨dart (D x) _ (nl hi),?_⟩
  change (D x).H (prv (D x).n (ix D (dart (D x) _ (nl hi)))) = K
  rw [ix_dart,show prv (D x).n (nxt (D x).n i) = i by
    unfold nxt; split <;> simp [prv]; omega,eq]

def localMark {x : Vert P} (A : Fan x) (f : Vert P → E) (i : ℕ) : SignType :=
  SignType.sign (dihedral A f i - dihedral A Subtype.val i)

def mark (f : Vert P → E) (a : Dart P) := localMark (D a.fst) f (ix D a)

theorem val (f : Vert P → E) (x : Vert P) (i : ℕ) (hi : i < (D x).n) :
    mark D f (dart (D x) i hi) = localMark (D x) f i :=
  congrArg (localMark (D x) f) (ix_dart D x i hi)

variable [Fintype (Vert P)] [DecidableEq (Vert P)] [DecidableRel (edgeGraph P).Adj]

theorem compare (f : Vert P → E) (x : Vert P) (r : ℕ) (hr : r < (D x).n) :
    FourChanges.changes (D x).n (localMark (D x) f) ≤
      Count.changesAt (rot D) (mark D f) (dart (D x) r hr) := by
  classical
  unfold FourChanges.changes Count.changesAt
  have lt (i) (hi : i ∈ (Finset.range (D x).n).filter (FourChanges.Change (D x).n
      (localMark (D x) f))) := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  apply Finset.card_le_card_of_injOn (fun i => (rot D ^ i) (dart (D x) 0 (by omega)))
  · intro i hi
    have h := lt i hi
    have a : ((rot D)^i) (dart (D x) 0 (by omega)) = dart (D x) i h := by
      rw [power]
      exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl (congrArg (D x).e (by rw [zero_add,Nat.mod_eq_of_lt h])))
    simp only [a,Finset.mem_coe,Finset.mem_filter]
    refine ⟨Finset.mem_univ _,(cycle D _ _).mpr rfl,?_⟩
    obtain ⟨ne,k,hk,e,z⟩ := (Finset.mem_filter.mp hi).2
    rw [Count.ChangeAt,val]
    refine ⟨ne,k,hk,?_,fun j hj jk => ?_⟩
    · rw [power,val]; exact e
    · rw [power,val]; exact z j hj jk
  · intro i hi j hj eq
    have h := lt i hi
    have k := lt j hj
    dsimp only at eq
    rw [power,power] at eq
    have q := congrArg (ix D) eq
    simpa only [ix_dart,zero_add,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt k] using q

theorem equal (ok : Count.Good (rot D) (rev P)) (gr : Count.IsGraph (rot D) (rev P))
    (f : Vert P → E) (inv : ∀ a, mark D f (rev P a) = mark D f a)
    (many : ∀ x, (∃ i < (D x).n, localMark (D x) f i ≠ 0) →
      4 ≤ FourChanges.changes (D x).n (localMark (D x) f)) :
    ∀ x, ∀ i < (D x).n, dihedral (D x) Subtype.val i = dihedral (D x) f i := by
  classical
  have sq : ∀ a, rev P (rev P a) = a := SimpleGraph.Dart.symm_symm
  have free : ∀ a, rev P a ≠ a := SimpleGraph.Dart.symm_ne
  intro x i hi
  by_contra ne
  have ex : ∃ a, mark D f a ≠ 0 := by
    refine ⟨dart (D x) i hi,?_⟩
    rw [val,localMark]
    simpa [sub_eq_zero] using Ne.symm ne
  obtain ⟨s,a,G,s1,s2,a1,a2⟩ := Count.removeAll sq free ok
    (Finset.univ.filter fun a => mark D f a = 0) (fun u hu => by simpa [inv] using hu)
  obtain ⟨u,hu,low⟩ := Count.countChanges gr sq free G _ inv ex s1 s2 a1 a2
  obtain ⟨y,j,hj,rfl⟩ := cases_dart D u
  rw [val] at hu
  have h := (many y ⟨j,hj,hu⟩).trans (compare D f y j hj)
  omega

end

end Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Marks
