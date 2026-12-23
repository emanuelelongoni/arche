import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Set.Card
import Mathlib.Tactic
namespace Arche.Lessons.Equidistribution.ThreeGaps

/-- The length of the positive arc from `P_i` to `P_j` with `d = j - i`. -/
noncomputable def L (α : ℝ) (d : ℤ) : ℝ := Int.fract (d*α)

/-- `P_j` is the next one of the points `P_0, …, P_(N-1)` after `P_i` in the positive direction. -/
def Gap (α : ℝ) (N i j : ℕ) : Prop :=
  i < N ∧ j < N ∧ j ≠ i ∧ ∀ m < N, m ≠ i → L α (j-i) ≤ L α (m-i)

/-- The lengths of the gaps. -/
def lengths (α : ℝ) (N : ℕ) : Set ℝ := {l | ∃ i j, Gap α N i j ∧ l = L α (j-i)}

variable {α : ℝ} {N : ℕ}

lemma fractAdd (x y : ℝ) :
    (Int.fract (x+y) = Int.fract x + Int.fract y ∧ Int.fract x + Int.fract y < 1) ∨
    (Int.fract (x+y) = Int.fract x + Int.fract y - 1 ∧ 1 ≤ Int.fract x + Int.fract y) := by
  have e : x + y = (⌊x⌋+⌊y⌋ : ℤ) + (Int.fract x + Int.fract y) := by
    push_cast; linarith [Int.floor_add_fract x, Int.floor_add_fract y]
  have hx := Int.fract_nonneg x
  have hy := Int.fract_nonneg y
  have hx' := Int.fract_lt_one x
  have hy' := Int.fract_lt_one y
  rcases lt_or_ge (Int.fract x + Int.fract y) 1 with h | h
  · left
    refine ⟨?_,h⟩
    conv_lhs => rw [e, Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨by linarith, h⟩
  · right
    refine ⟨?_,h⟩
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, ⌊x⌋+⌊y⌋+1, by push_cast at e ⊢; linarith⟩

lemma add (a b : ℤ) : (L α (a+b) = L α a + L α b ∧ L α a + L α b < 1) ∨
    (L α (a+b) = L α a + L α b - 1 ∧ 1 ≤ L α a + L α b) := by
  unfold L
  push_cast
  rw [add_mul]
  exact fractAdd _ _

lemma pos (h : Irrational α) {d : ℤ} (hd : d ≠ 0) : 0 < L α d := by
  apply (Int.fract_nonneg _).lt_of_ne'
  intro e
  exact (h.intCast_mul hd).ne_int _ (by
    have := Int.floor_add_fract ((d:ℝ)*α)
    rw [show Int.fract ((d:ℝ)*α) = 0 from e, add_zero] at this
    exact this.symm)

lemma nn (d : ℤ) : 0 ≤ L α d := Int.fract_nonneg _
lemma lt1 (d : ℤ) : L α d < 1 := Int.fract_lt_one _
lemma zero : L α 0 = 0 := by simp [L]

/-- Each point has a next point. -/
lemma next (hN : 2 ≤ N) {i : ℕ} (hi : i < N) : ∃ j, Gap α N i j := by
  obtain ⟨j,hj,hm⟩ := ((Finset.range N).erase i).exists_min_image (fun m : ℕ => L α (m-i))
    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hi), Finset.card_range]; omega))
  rw [Finset.mem_erase, Finset.mem_range] at hj
  exact ⟨j,hi,hj.2,hj.1,fun m h1 h2 => hm m (by simp [h1,h2])⟩

/-- Each point is the next point of another one. -/
lemma prev (h : Irrational α) (hN : 2 ≤ N) {j : ℕ} (hj : j < N) : ∃ i, Gap α N i j := by
  obtain ⟨i,hi,hm⟩ := ((Finset.range N).erase j).exists_min_image (fun m : ℕ => L α (j-m))
    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hj), Finset.card_range]; omega))
  rw [Finset.mem_erase, Finset.mem_range] at hi
  refine ⟨i,hi.2,hj,hi.1.symm,fun m h1 h2 => ?_⟩
  by_cases hmj : m = j
  · rw [hmj]
  by_contra! hlt
  have a := hm m (by simp [h1,hmj])
  have p := pos h (d := (m:ℤ)-i) (by omega)
  have b := add (α := α) ((m:ℤ)-i) (j-m)
  rw [show (m:ℤ)-i+(j-m) = j-i by ring] at b
  rcases b with b | b <;> linarith [b.1, lt1 (α := α) ((j:ℤ)-m)]

/-- The interiors of different gaps are disjoint: a point `t` lies in at most one. -/
lemma disjoint {i j i' j' : ℕ} (g : Gap α N i j) (g' : Gap α N i' j') (t : ℝ)
    (h : Int.fract (t-i*α) < L α (j-i)) (h' : Int.fract (t-i'*α) < L α (j'-i')) : i = i' := by
  by_contra hne
  have a := g.2.2.2 i' g'.1 (Ne.symm hne)
  have b := g'.2.2.2 i g.1 hne
  have c := fractAdd (t-i'*α) (((i'-i:ℤ):ℝ)*α)
  have d := add (α := α) ((i':ℤ)-i) (i-i')
  rw [show (i':ℤ)-i+(i-i') = 0 by ring, zero] at d
  rw [show t-i'*α+((i'-i:ℤ):ℝ)*α = t-i*α by push_cast; ring] at c
  change (_ = _ + L α (i'-i) ∧ _ + L α (i'-i) < 1) ∨ (_ = _ + L α (i'-i) - 1 ∧ 1 ≤ _ + L α (i'-i)) at c
  have n1 := Int.fract_nonneg (t-i*α)
  have n2 := Int.fract_nonneg (t-i'*α)
  have n3 := nn (α := α) ((i':ℤ)-i)
  have n4 := nn (α := α) ((i:ℤ)-i')
  rcases c with c | c <;> rcases d with d | d <;> linarith [c.1,c.2,d.1,d.2]

/-- The points are different and the half-open gaps `[P_i, P_j)` cover each point of the circle
exactly once. So there are `N` arcs. -/
theorem partition (h : Irrational α) (hN : 2 ≤ N) :
    (∀ i j : ℕ, Int.fract (i*α) = Int.fract (j*α) → i = j) ∧
    ∀ t : ℝ, ∃! i, ∃ j, Gap α N i j ∧ Int.fract (t-i*α) < L α (j-i) := by
  constructor
  · intro i j e
    by_contra hne
    obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp e
    exact (h.intCast_mul (m := (i:ℤ)-j) (by omega)).ne_int z (by push_cast; linarith)
  · intro t
    obtain ⟨i,hi,hm⟩ := (Finset.range N).exists_min_image (fun m : ℕ => Int.fract (t-m*α))
      ⟨0,Finset.mem_range.mpr (by omega)⟩
    obtain ⟨j,g⟩ := next (α := α) hN (Finset.mem_range.mp hi)
    refine ⟨i,⟨j,g,?_⟩,fun i' ⟨j',g',h'⟩ => ?_⟩
    · by_contra! hle
      have a := hm j (Finset.mem_range.mpr g.2.1)
      have c := fractAdd (t-j*α) (((j-i:ℤ):ℝ)*α)
      rw [show t-j*α+((j-i:ℤ):ℝ)*α = t-i*α by push_cast; ring] at c
      have p := pos h (d := (j:ℤ)-i) (by have := g.2.2.1; omega)
      change (_ = _ + L α (j-i) ∧ _) ∨ (_ = _ + L α (j-i) - 1 ∧ _) at c
      rcases c with c | c <;> linarith [c.1, Int.fract_lt_one (t-j*α)]
    · obtain ⟨j,g⟩ := next (α := α) hN (Finset.mem_range.mp hi)
      refine disjoint g' g t h' ?_
      by_contra! hle
      have a := hm j (Finset.mem_range.mpr g.2.1)
      have c := fractAdd (t-j*α) (((j-i:ℤ):ℝ)*α)
      rw [show t-j*α+((j-i:ℤ):ℝ)*α = t-i*α by push_cast; ring] at c
      have p := pos h (d := (j:ℤ)-i) (by have := g.2.2.1; omega)
      change (_ = _ + L α (j-i) ∧ _) ∨ (_ = _ + L α (j-i) - 1 ∧ _) at c
      rcases c with c | c <;> linarith [c.1, Int.fract_lt_one (t-j*α)]

/-- The gap `c`: its image under the rotation contains `P_0` in its interior. -/
def Central (α : ℝ) (N i j : ℕ) : Prop :=
  Gap α N i j ∧ i+1 < N ∧ j+1 < N ∧ L α (0-(i+1)) < L α (j-i)

/-- The image of a gap is a gap, or it contains `P_0` in its interior. -/
lemma rotate {i j : ℕ} (g : Gap α N i j) (hi : i+1 < N) (hj : j+1 < N) :
    Gap α N (i+1) (j+1) ∨ Central α N i j := by
  by_cases h0 : L α (0-(i+1)) < L α (j-i)
  · exact .inr ⟨g,hi,hj,h0⟩
  refine .inl ⟨hi,hj,by have := g.2.2.1; omega,fun m h1 h2 => ?_⟩
  push_cast
  rw [show (j:ℤ)+1-(i+1) = j-i by ring]
  cases m with
  | zero => exact not_lt.mp h0
  | succ m =>
    push_cast
    rw [show (m:ℤ)+1-(i+1) = m-i by ring]
    exact g.2.2.2 m (by omega) (by omega)

/-- There is at most one gap `c`: before the rotation both contain the point `-α`. -/
lemma centralUnique {i j i' j' : ℕ} (g : Central α N i j) (g' : Central α N i' j') : i = i' := by
  apply disjoint g.1 g'.1 (-α)
  · rw [show -α-i*α = ((0-((i:ℤ)+1):ℤ):ℝ)*α by push_cast; ring]
    exact g.2.2.2
  · rw [show -α-i'*α = ((0-((i':ℤ)+1):ℤ):ℝ)*α by push_cast; ring]
    exact g'.2.2.2

/-- The two parts of the image of `c` are the gaps `b` and `a` that end and begin at `P_0`. -/
lemma centralSplit (h : Irrational α) {i j : ℕ} (g : Central α N i j) :
    Gap α N (i+1) 0 ∧ Gap α N 0 (j+1) ∧
    L α (j-i) = L α (((j+1:ℕ):ℤ)-((0:ℕ):ℤ)) + L α (((0:ℕ):ℤ)-((i+1:ℕ):ℤ)) := by
  obtain ⟨g,hi,hj,h0⟩ := g
  push_cast
  rw [sub_zero]
  have s := add (α := α) ((j:ℤ)+1) (0-(i+1))
  rw [show (j:ℤ)+1+(0-(i+1)) = j-i by ring] at s
  have e : L α (j-i) = L α (j+1) + L α (0-(i+1)) := by
    rcases s with s | s
    · exact s.1
    · linarith [s.1, lt1 (α := α) ((j:ℤ)+1)]
  refine ⟨⟨hi,by omega,by omega,fun m h1 h2 => ?_⟩,⟨by omega,hj,by omega,fun m h1 h2 => ?_⟩,e⟩
  · cases m with
    | zero => exact le_rfl
    | succ m =>
      push_cast
      rw [show (m:ℤ)+1-(i+1) = m-i by ring]
      exact h0.le.trans (g.2.2.2 m (by omega) (by omega))
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h2
    push_cast
    rw [sub_zero, sub_zero]
    by_contra! hlt
    have p := pos h (d := (m:ℤ)+1) (by omega)
    have r := add (α := α) ((m:ℤ)+1) (0-(i+1))
    rw [show (m:ℤ)+1+(0-(i+1)) = m-i by ring] at r
    have lt := lt1 (α := α) ((j:ℤ)-i)
    rcases r with r | r
    · by_cases hmi : m = i
      · subst hmi
        rw [sub_self, zero] at r
        linarith [r.1, nn (α := α) (0-((m:ℤ)+1))]
      · linarith [r.1, g.2.2.2 m (by omega) hmi]
    · linarith [r.2]

/-- nt.equidistribution.three-gaps.proof, step 1. Rotate until the process stops. The length of
`c`, if there is such a gap, is the sum of the lengths of `a` and `b`. -/
theorem forward (n : ℕ) : ∀ i j : ℕ, N = i+1+n → Gap α N i j →
    (∃ j', Gap α N (N-1) j' ∧ L α (j-i) = L α (j'-((N-1:ℕ):ℤ))) ∨
    (∃ i', Gap α N i' (N-1) ∧ L α (j-i) = L α (((N-1:ℕ):ℤ)-i')) ∨
    (∃ i' j', Central α N i' j' ∧ L α (j-i) = L α (j'-i')) := by
  induction n with
  | zero =>
    intro i j hn g
    obtain rfl : i = N-1 := by omega
    exact .inl ⟨j,g,rfl⟩
  | succ n ih =>
    intro i j hn g
    by_cases hj : j = N-1
    · subst hj
      exact .inr (.inl ⟨i,g,rfl⟩)
    rcases rotate g (by omega) (by have := g.2.1; omega) with g' | c
    · have := ih (i+1) (j+1) (by omega) g'
      push_cast at this
      rw [show (j:ℤ)+1-(i+1) = j-i by ring] at this
      exact this
    · exact .inr (.inr ⟨i,j,c,rfl⟩)

/-- The length of the gap that begins at a given point is determined. -/
lemma sameStart {i j j' : ℕ} (g : Gap α N i j) (g' : Gap α N i j') : L α (j-i) = L α (j'-i) :=
  le_antisymm (g.2.2.2 _ g'.2.1 g'.2.2.1) (g'.2.2.2 _ g.2.1 g.2.2.1)

/-- Only one gap ends at a given point. -/
lemma sameEnd (h : Irrational α) {i i' j : ℕ} (g : Gap α N i j) (g' : Gap α N i' j) : i = i' := by
  by_contra hne
  have a := g.2.2.2 i' g'.1 (Ne.symm hne)
  have b := g'.2.2.2 i g.1 hne
  have c := add (α := α) ((i':ℤ)-i) (j-i')
  have d := add (α := α) ((i':ℤ)-i) (i-i')
  rw [show (i':ℤ)-i+(i-i') = 0 by ring, zero] at d
  rw [show (i':ℤ)-i+(j-i') = j-i by ring] at c
  have p := pos h (d := (j:ℤ)-i) (by have := g.2.2.1; omega)
  have p' := pos h (d := (j:ℤ)-i') (by have := g'.2.2.1; omega)
  have q := pos h (d := (i':ℤ)-i) (by omega)
  have q' := nn (α := α) ((i:ℤ)-i')
  rcases c with c | c <;> rcases d with d | d <;> linarith [c.1,c.2,d.1,d.2]

/-- Step 1 for the set of lengths: `a, b` begin and end at `P_0`, `a', b'` at `P_(N-1)`. -/
lemma first (h : Irrational α) {ja ib ja' ib' : ℕ} (a : Gap α N 0 ja) (b : Gap α N ib 0)
    (a' : Gap α N (N-1) ja') (b' : Gap α N ib' (N-1)) :
    lengths α N ⊆ {L α (ja'-((N-1:ℕ):ℤ)), L α (((N-1:ℕ):ℤ)-ib'),
      L α (ja-((0:ℕ):ℤ)) + L α (((0:ℕ):ℤ)-ib)} := by
  rintro _ ⟨i,j,g,rfl⟩
  rcases forward (N-1-i) i j (by have := g.1; omega) g with ⟨j',g',e⟩ | ⟨i',g',e⟩ | ⟨i',j',c,e⟩
  · exact .inl (e.trans (sameStart g' a'))
  · obtain rfl := sameEnd h g' b'
    exact .inr (.inl e)
  · obtain ⟨g1,g2,e'⟩ := centralSplit h c
    refine .inr (.inr ?_)
    obtain rfl := sameEnd h g1 b
    rw [Set.mem_singleton_iff, e, e', sameStart g2 a]

/-- Rotation by `-α` exchanges the roles of `P_0` and `P_(N-1)`. -/
lemma mirror {i j : ℕ} (g : Gap α N i j) : Gap (-α) N (N-1-i) (N-1-j) := by
  obtain ⟨h1,h2,h3,h4⟩ := g
  have e (m : ℕ) (hm : m < N) : L (-α) (((N-1-m:ℕ):ℤ)-((N-1-i:ℕ):ℤ)) = L α (m-i) := by
    unfold L
    rw [show ((N-1-m:ℕ):ℤ)-((N-1-i:ℕ):ℤ) = -((m:ℤ)-i) by omega]
    push_cast
    congr 1
    ring
  refine ⟨by omega,by omega,by omega,fun m hm hne => ?_⟩
  rw [e j h2]
  have := e (N-1-m) (by omega)
  rw [show N-1-(N-1-m) = m by omega] at this
  rw [this]
  exact h4 _ (by omega) (by omega)

lemma mirrorLength {i j : ℕ} (hi : i < N) (hj : j < N) :
    L (-α) (((N-1-j:ℕ):ℤ)-((N-1-i:ℕ):ℤ)) = L α (j-i) := by
  unfold L
  rw [show ((N-1-j:ℕ):ℤ)-((N-1-i:ℕ):ℤ) = -((j:ℤ)-i) by omega]
  push_cast
  congr 1
  ring

/-- nt.equidistribution.three-gaps.proof, step 2. The first step for `-α`. -/
lemma second (h : Irrational α) {ja ib ja' ib' : ℕ} (a : Gap α N 0 ja) (b : Gap α N ib 0)
    (a' : Gap α N (N-1) ja') (b' : Gap α N ib' (N-1)) :
    lengths α N ⊆ {L α (ja-((0:ℕ):ℤ)), L α (((0:ℕ):ℤ)-ib),
      L α (ja'-((N-1:ℕ):ℤ)) + L α (((N-1:ℕ):ℤ)-ib')} := by
  rintro _ ⟨i,j,g,rfl⟩
  have hN : 0 < N := a.1
  have A := mirror a; have B := mirror b; have A' := mirror a'; have B' := mirror b'
  rw [show N-1-(N-1) = 0 by omega] at A' B'
  rw [show N-1-0 = N-1 by omega] at A B
  have t := first h.neg A' B' A B ⟨_,_,mirror g,rfl⟩
  have ea := mirrorLength (α := α) a.1 a.2.1
  have eb := mirrorLength (α := α) b.1 b.2.1
  have ea' := mirrorLength (α := α) a'.1 a'.2.1
  have eb' := mirrorLength (α := α) b'.1 b'.2.1
  rw [show N-1-(N-1) = 0 by omega] at ea' eb'
  rw [show N-1-0 = N-1 by omega] at ea eb
  rwa [mirrorLength g.1 g.2.1, ea, eb, ea', eb'] at t

lemma pairCard (x y : ℝ) : ({x,y} : Set ℝ).ncard ≤ 2 := by
  simpa using Set.ncard_insert_le x {y}

/-- nt.equidistribution.three-gaps.proof. For irrational `α` and `N ≥ 2` the points `iα`, `i < N`,
cut the circle into `N` arcs with at most three lengths, and with exactly three the largest is the
sum of the others. -/
theorem threeGaps (h : Irrational α) (hN : 2 ≤ N) :
    ((∀ i j : ℕ, Int.fract (i*α) = Int.fract (j*α) → i = j) ∧
      ∀ t : ℝ, ∃! i, ∃ j, Gap α N i j ∧ Int.fract (t-i*α) < L α (j-i)) ∧
    (lengths α N).Finite ∧ (lengths α N).ncard ≤ 3 ∧
    ((lengths α N).ncard = 3 → ∃ a b, 0 < a ∧ 0 < b ∧ a ≠ b ∧ lengths α N = {a, b, a+b}) := by
  obtain ⟨ja,a⟩ := next (α := α) hN (show 0 < N by omega)
  obtain ⟨ib,b⟩ := prev h hN (show 0 < N by omega)
  obtain ⟨ja',a'⟩ := next (α := α) hN (show N-1 < N by omega)
  obtain ⟨ib',b'⟩ := prev h hN (show N-1 < N by omega)
  have s1 := first h a b a' b'
  have s2 := second h a b a' b'
  have three (x y z : ℝ) : ({x,y,z} : Set ℝ).ncard ≤ 3 := by
    refine (Set.ncard_insert_le _ _).trans ?_
    exact Nat.succ_le_succ (pairCard _ _)
  have le := (Set.ncard_le_ncard s1 (by simp)).trans (three _ _ _)
  refine ⟨partition h hN,Set.Finite.subset (by simp) s1,le,fun e => ?_⟩
  have e1 := Set.eq_of_subset_of_ncard_le s1 (by rw [e]; exact three _ _ _) (by simp)
  have e2 := Set.eq_of_subset_of_ncard_le s2 (by rw [e]; exact three _ _ _) (by simp)
  have ma : L α (ja-((0:ℕ):ℤ)) ∈ lengths α N := ⟨_,_,a,rfl⟩
  have mb : L α (((0:ℕ):ℤ)-ib) ∈ lengths α N := ⟨_,_,b,rfl⟩
  have mc : L α (ja-((0:ℕ):ℤ)) + L α (((0:ℕ):ℤ)-ib) ∈ lengths α N := by rw [e1]; simp
  have pa := pos h (d := (ja:ℤ)-((0:ℕ):ℤ)) (by have := a.2.2.1; omega)
  have pb := pos h (d := ((0:ℕ):ℤ)-(ib:ℤ)) (by have := b.2.2.1; omega)
  have ne : L α (ja-((0:ℕ):ℤ)) ≠ L α (((0:ℕ):ℤ)-ib) := by
    intro he
    rw [e2, he, Set.insert_eq_of_mem (by simp)] at e
    have := pairCard (L α (((0:ℕ):ℤ)-ib)) (L α (ja'-((N-1:ℕ):ℤ)) + L α (((N-1:ℕ):ℤ)-ib'))
    omega
  refine ⟨_,_,pa,pb,ne,(Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.Finite.subset (by simp) s1)).symm⟩
  · rintro x (rfl|rfl|rfl) <;> assumption
  · rw [e, Set.ncard_eq_three.mpr ⟨_,_,_,ne,by linarith,by linarith,rfl⟩]

end Arche.Lessons.Equidistribution.ThreeGaps
