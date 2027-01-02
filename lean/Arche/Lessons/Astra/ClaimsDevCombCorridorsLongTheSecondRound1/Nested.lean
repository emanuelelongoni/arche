import Arche.Lessons.Astra.CombCorridorsHardQuestions4.Walk

/-! The five nested graphs. Count a visit when a room first enters the seven innermost vertices. -/

namespace Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound1.Nested

open Arche.Lessons.Astra.CombCorridorsHardQuestions4.Census Arche.Lessons.Astra.CombCorridorsHardQuestions4.Walk

/-- Check one proposed word against the same available-vertex mask and adjacency
table as the exhaustive census. No search for the other words is needed here. -/
def testTail (t : Adjacency) : ℕ → ℕ → ℕ → Path → Bool
  | 0, v, _, [] => (atVertex t v).contains 0
  | 0, _, _, _ :: _ => false
  | _ + 1, _, _, [] => false
  | k + 1, v, mask, x :: xs =>
    (atVertex t v).contains x && mask.testBit x &&
      testTail t k x (mask ^^^ (2 ^ x)) xs

lemma testTail_sound (t : Adjacency) (k v mask : ℕ) (xs : Path)
    (h : testTail t k v mask xs = true) : xs ∈ suffixes t (some 0) k v mask := by
  induction k generalizing v mask xs with
  | zero =>
    cases xs with
    | nil => simpa [suffixes, testTail] using h
    | cons => contradiction
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [testTail, Bool.and_eq_true, List.contains_iff_mem] at h
      rw [suffixes]
      apply List.mem_flatMap.mpr
      refine ⟨x,h.1.1,?_⟩
      rw [ite_eq_left h.1.2]
      exact List.mem_map.mpr ⟨xs,ih _ _ _ h.2,rfl⟩

def test (n : ℕ) : Path → Bool
  | 0 :: xs => testTail (table n) (order n - 1) 0 ((2 ^ order n - 1) ^^^ 1) xs
  | _ => false

def key (n : ℕ) := edgeKey (roads n)

lemma mem_census {p : Path} {n : ℕ} (h : test n p = true) :
    key n p ∈ (cycleEdges n).toFinset := by
  have hw : p ∈ closedWords n := by
    match p with
    | [] => contradiction
    | (x+1) :: xs => contradiction
    | 0 :: xs =>
      exact List.mem_map.mpr ⟨xs,testTail_sound _ _ _ _ xs h,rfl⟩
  rw [List.mem_toFinset,cycleEdges,List.mem_eraseDups]
  exact List.mem_map.mpr ⟨p,hw,rfl⟩

/-- The third cycle uses the outer edges uw and uz. Its crossing is from b to c. -/
def third (n : ℕ) : Path := [0,1] ++ (crossings n 0).2.2 ++ [2]

def through (E : Roads) : Bool := E.contains (0,3) || E.contains (3,0)

lemma witnesses (i : Fin 5) :
    test i.val (start i.val) = true ∧ test i.val (finish i.val) = true ∧
    test i.val (third i.val) = true ∧
    through (key i.val (start i.val)) = true ∧
    through (key i.val (finish i.val)) = true ∧
    through (key i.val (third i.val)) = false := by
  set_option maxRecDepth 8192 in
  set_option maxHeartbeats 0 in
  fin_cases i <;> decide +kernel

/-- The two named words give all the undirected cycles containing ua, in the
census of every Hamilton cycle with start at 0. -/
lemma exactly (i : Fin 5) (hne : key i.val (start i.val) ≠ key i.val (finish i.val)) :
    (cycleEdges i.val).toFinset.filter (fun E => through E = true) =
      {key i.val (start i.val), key i.val (finish i.val)} := by
  obtain ⟨s,f,t,hs,hf,ht⟩ := witnesses i
  let A := key i.val (start i.val)
  let B := key i.val (finish i.val)
  let C := key i.val (third i.val)
  have ca : C ≠ A := fun eq => by
    have := (congrArg through eq).trans hs
    exact Bool.false_ne_true (ht.symm.trans this)
  have cb : C ≠ B := fun eq => by
    have := (congrArg through eq).trans hf
    exact Bool.false_ne_true (ht.symm.trans this)
  have sub : ({C,A,B} : Finset Roads) ⊆ (cycleEdges i.val).toFinset :=
    Finset.insert_subset_iff.mpr ⟨mem_census t, Finset.insert_subset_iff.mpr
      ⟨mem_census s, Finset.singleton_subset_iff.mpr (mem_census f)⟩⟩
  have full := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_insert_of_notMem (by simp [ca,cb]), Finset.card_pair hne]
    exact (List.toFinset_card_le _).trans_eq
      (Arche.Lessons.Astra.CombCorridorsHardQuestions4.Counts.counts i))
  rw [← full]
  change ({C,A,B} : Finset Roads).filter _ = {A,B}
  have a : through A = true := hs
  have b : through B = true := hf
  have c : through C = false := ht
  simp [Finset.filter_insert, Finset.filter_singleton, a, b, c]

/-- The state stores the path reversed, so the first entry is the end. Include
both terminal rooms. Every transition uses the same turn as the length check. -/
def ends (t : Adjacency) : ℕ → State → Option (List ℕ)
  | 0, _ => none
  | fuel + 1, s =>
    match turn t s with
    | .invalid => none
    | .stop => some [s.1.headD 0]
    | .next next => (ends t fuel next).map (s.1.headD 0 :: ·)

/-- Each layer contributes A,...,F in that order. The final vertex is k.
The innermost K₁ occupies the final seven labels when n is positive. -/
def inner (n x : ℕ) : Bool := decide (0 < n ∧ order n - 7 ≤ x ∧ x < order n)

/-- Count the starts of maximal nonempty runs. The flag says whether the
preceding end belonged to the inner piece, false before the initial room. -/
def blocks (n : ℕ) : Bool → List ℕ → ℕ
  | _, [] => 0
  | prev, x :: xs =>
    (if inner n x && !prev then 1 else 0) + blocks n (inner n x) xs

def visits : Fin 5 → ℕ := ![0, 1, 3, 9, 26]

def Trip (i : Fin 5) (p q : Path) : Prop :=
  follow (table i.val) (walkLength i + 1) (p.reverse, none) = some (walkLength i,q) ∧
  ∃ l, ends (table i.val) (walkLength i + 1) (p.reverse, none) = some l ∧
    l.length = walkLength i + 1 ∧ blocks i.val false l = visits i

def check (i : Fin 5) (p : Path) :=
  (ends (table i.val) (walkLength i + 1) (p.reverse, none)).any fun l =>
    l.length == walkLength i + 1 && blocks i.val false l == visits i

lemma to_trip {i : Fin 5} {p q : Path}
    (h : follow (table i.val) (walkLength i + 1) (p.reverse, none) = some (walkLength i,q))
    (ok : check i p = true) : Trip i p q := by
  refine ⟨h,?_⟩
  unfold check at ok
  cases e : ends (table i.val) (walkLength i + 1) (p.reverse, none) with
  | none => simp [e] at ok
  | some l =>
    refine ⟨l,rfl,?_⟩
    simpa [e] using ok

lemma count_ends (i : Fin 5) :
    check i (start i.val) = true ∧ check i (finish i.val) = true := by
  set_option maxRecDepth 8192 in
  set_option maxHeartbeats 0 in
  fin_cases i <;> decide +kernel

/-- m3. Graph Gₙ has u = 0 and a = 3 (k = 3 at depth zero). The two cycles
through this edge give opposite traversals. Both yield the listed lengths
1, 10, 34, 99, 275 and at positive depths the block counts 1, 3, 9, 26. -/
theorem certificate (i : Fin 5) :
    (cycleEdges i.val).toFinset.filter (fun E => through E = true) =
      {key i.val (start i.val), key i.val (finish i.val)} ∧
    key i.val (start i.val) ≠ key i.val (finish i.val) ∧
    closes i.val (start i.val) = true ∧ closes i.val (finish i.val) = true ∧
    Trip i (start i.val) (finish i.val) ∧ Trip i (finish i.val) (start i.val) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,all⟩ := Arche.Lessons.Astra.CombCorridorsHardQuestions4.Walk.certificate
  obtain ⟨_,_,a,b,ne,there,back⟩ := all i
  exact ⟨exactly i ne,ne,a,b,to_trip there (count_ends i).1,to_trip back (count_ends i).2⟩

end Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound1.Nested
