import Arche.Lessons.Morse.HeightsSurface
import Arche.Lessons.Morse.SurfaceMatching

/-! Critical simplices and passes on a triangulated torus (x.top.morse.torus). -/
noncomputable section
namespace Arche.Lessons.Morse.TorusHeights
open Matching Finset Paths Heights HeightsSurface
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Simplicial.Components (Vertex Parts edge)
open Arche.Lessons.Morse.SurfaceBounds (around bounds)
open Arche.Lessons.Morse.Inequalities (critical)

section general
variable {V : Type} [Finite V] [LinearOrder V] {K : Complex V}

omit [LinearOrder V] in
lemma pointOf {s : Finset V} (hs : s ∈ K.faces) {v : V} (h : v ∈ s) : {v} ∈ K.faces :=
  K.down hs (singleton_subset_iff.mpr h)

/-- A closed surface has no simplices of dimension 3. -/
lemma dim (hK : IsSurface K) (s : Finset V) (hs : s ∈ K.faces) : s.card ≤ 3 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
  · simp
  obtain ⟨m,c,hc⟩ := hK v (pointOf hs hv)
  have e := (hc.2.2 (s.erase v)).mp ⟨notMem_erase _ _,by rwa [insert_erase hv]⟩
  have a := card_erase_add_one hv
  rcases e with e | ⟨i,e⟩ | ⟨i,e⟩
  · rw [e] at a; simp at a; omega
  · rw [e,card_singleton] at a; omega
  · have := card_insert_le (c i) {c (i+1)}
    rw [← e,card_singleton] at this
    omega

/-- Each edge lies in exactly two triangles. -/
lemma two (hK : IsSurface K) (e : Finset V) (he : e ∈ K.faces) (h : e.card = 2) :
    (around K e).ncard = 2 := by
  obtain ⟨v,w,ne,rfl⟩ := card_eq_two.mp h
  obtain ⟨m,c,hc⟩ := hK v (pointOf he (by simp))
  obtain ⟨i,rfl⟩ := (adjIff hc w).mp ⟨ne,he⟩
  have out (j : ZMod m) : v ≠ c j := ((adjIff hc (c j)).mpr ⟨j,rfl⟩).1
  have pred : i - 1 + 1 = i := sub_add_cancel _ _
  have n1 : c i ≠ c (i+1) := hc.2.1.ne (neOne hc.1 i)
  have n2 : c i ≠ c (i-1) := hc.2.1.ne fun e => neOne hc.1 (i-1) (by rw [pred,← e])
  have n3 : c (i+1) ≠ c (i-1) := hc.2.1.ne fun e => neTwo hc.1 (i-1) (by rw [pred,e])
  rw [Set.ncard_eq_two]
  refine ⟨{v,c i,c (i+1)},{v,c i,c (i-1)},fun e => ?_,Set.ext fun t => ?_⟩
  · have : c (i+1) ∈ ({v,c i,c (i-1)} : Finset V) := e ▸ by simp
    simp only [mem_insert,mem_singleton] at this
    rcases this with a | a | a
    · exact out _ a.symm
    · exact n1 a.symm
    · exact n3 a
  · constructor
    · rintro ⟨ht,h3,sub⟩
      have hv : v ∈ t := sub (by simp)
      have hi : c i ∈ t.erase v := mem_erase.mpr ⟨(out i).symm,sub (by simp)⟩
      have a := card_erase_add_one hv
      rcases (hc.2.2 (t.erase v)).mp ⟨notMem_erase _ _,by rwa [insert_erase hv]⟩ with
        e | ⟨j,e⟩ | ⟨j,e⟩
      · rw [e] at a; simp at a; omega
      · rw [e,card_singleton] at a; omega
      · rw [e] at hi
        simp only [mem_insert,mem_singleton,hc.2.1.eq_iff] at hi
        rcases hi with rfl | rfl
        · left; rw [← e,insert_erase hv]
        · right
          rw [Set.mem_singleton_iff,add_sub_cancel_right,pair_comm,← e,insert_erase hv]
    · have key (x : V) (h1 : v ≠ x) (h2 : c i ≠ x) (h : insert v {c i,x} ∈ K.faces) :
          insert v {c i,x} ∈ around K {v,c i} :=
        ⟨h,card_eq_three.mpr ⟨_,_,_,out i,h1,h2,rfl⟩,by intro a; simp; tauto⟩
      rintro (rfl | rfl)
      · exact key _ (out _) n1 ((hc.2.2 _).mpr (.inr (.inr ⟨i,rfl⟩))).2
      · refine key _ (out _) n2 ((hc.2.2 _).mpr (.inr (.inr ⟨i-1,?_⟩))).2
        rw [pred,pair_comm]

omit [LinearOrder V] in
lemma sumLe (M : SimplexMatching K) :
    critical M 0 + critical M 1 + critical M 2 ≤ {s | M.Critical s}.ncard := by
  have dis (i j : ℕ) (h : i ≠ j) : Disjoint {s | M.Critical s ∧ s.card = i + 1}
      {s | M.Critical s ∧ s.card = j + 1} :=
    Set.disjoint_left.mpr fun s a b => h (by have := a.2; have := b.2; omega)
  unfold critical
  rw [← Set.ncard_union_eq (dis 0 1 (by norm_num)) (Set.toFinite _) (Set.toFinite _),
    ← Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨dis 0 2 (by norm_num),dis 1 2 (by norm_num)⟩)
      (Set.toFinite _) (Set.toFinite _)]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro s ((h | h) | h) <;> exact h.1

/-- Step 1. On a connected closed surface with `χ = 0` each acyclic matching has at least 4 critical
simplices. -/
theorem fourCritical (hK : IsSurface K) (conn : Connected K) (zero : chi K = 0)
    (M : SimplexMatching K) (hM : M.Acyclic) :
    1 ≤ critical M 0 ∧ 2 ≤ critical M 1 ∧ 1 ≤ critical M 2 ∧ 4 ≤ {s | M.Critical s}.ncard := by
  have tri : ∃ t ∈ K.faces, t.card = 3 := by
    obtain ⟨⟨v,hv⟩⟩ := conn.1
    obtain ⟨m,c,hc⟩ := hK v hv
    obtain ⟨a,b⟩ := (hc.2.2 _).mpr (.inr (.inr ⟨0,rfl⟩))
    refine ⟨_,b,?_⟩
    rw [card_insert_of_notMem a,card_pair (hc.2.1.ne (neOne hc.1 0))]
  obtain ⟨a,b,_,c⟩ := bounds (dim hK) tri conn (two hK) M hM
  have := sumLe M
  rw [zero] at c
  have c' : 2 ≤ critical M 1 := by omega
  exact ⟨a,c',b,by omega⟩

/-- Step 2. With one pit and one peak the formula gives exactly 2 passes. -/
theorem twoPasses (hK : IsSurface K) (zero : chi K = 0) (h : V → ℝ)
    (inj : ∀ v w, {v} ∈ K.faces → {w} ∈ K.faces → h v = h w → v = w)
    (pit : {v : Vertex K | Pit K h v.val}.ncard = 1)
    (peak : {v : Vertex K | Peak K h v.val}.ncard = 1) :
    ∑ᶠ v : Vertex K, (passes K h v.val : ℤ) = 2 := by
  have := ((heights K h inj).2 hK).2.2
  rw [pit,peak,zero] at this
  push_cast at this
  linarith
end general

/-- The torus with the vertices `ℤ/7` and the triangles `{i, i+1, i+3}` and `{i, i+2, i+3}`. -/
def seven : Complex (Fin 7) where
  faces := {s | ∃ i, s ⊆ {i,i+1,i+3} ∨ s ⊆ {i,i+2,i+3}}
  empty := ⟨0,.inl (empty_subset _)⟩
  down := fun ⟨i,h⟩ sub => ⟨i,h.imp sub.trans sub.trans⟩

instance : DecidablePred (· ∈ seven.faces) := fun s =>
  inferInstanceAs (Decidable (∃ i, s ⊆ {i,i+1,i+3} ∨ s ⊆ {i,i+2,i+3}))

/-- The neighbours of `0` in their order. -/
def ring7 : Fin 6 → Fin 7 := ![1,3,2,6,4,5]

/-- The neighbours of `0` form the cycle `1,3,2,6,4,5` in this order, and those of `v` its translate. -/
def around7 (v : Fin 7) (i : ZMod 6) : Fin 7 := v + ring7 i

lemma cycle7 (v : Fin 7) : IsCycle seven v 6 (around7 v) := by
  refine ⟨by norm_num,?_,?_⟩
  · have : ∀ v : Fin 7, ∀ i j : Fin 6, v + ring7 i = v + ring7 j → i = j := by decide +kernel
    exact fun i j => this v i j
  · have : ∀ v : Fin 7, ∀ s : Finset (Fin 7), (v ∉ s ∧ insert v s ∈ seven.faces) ↔
        s = ∅ ∨ (∃ i : Fin 6, s = {v + ring7 i}) ∨
          ∃ i : Fin 6, s = {v + ring7 i,v + ring7 (i+1)} := by decide +kernel
    exact this v

lemma surface7 : IsSurface seven := fun v _ => ⟨6,_,cycle7 v⟩

lemma point7 (v : Fin 7) : {v} ∈ seven.faces := ⟨v,.inl (by simp)⟩

/-- All vertices are neighbours of each other. -/
lemma adj7 (v w : Fin 7) (h : v ≠ w) : Adj seven v w :=
  ⟨h,by revert v w; decide +kernel⟩

lemma connected7 : Connected seven := by
  refine ⟨⟨⟨0,point7 0⟩⟩,fun a b => ?_⟩
  by_cases h : a = b
  · rw [h]; exact .refl _
  · exact .rel _ _ ((edgeIff a b).mpr ⟨h,(adj7 _ _ (Subtype.coe_injective.ne h)).2⟩)

/-- There are 7 vertices, 21 edges and 14 triangles, so `χ = 0`. -/
lemma chi7 : Nat.card (Face seven 1) = 7 ∧ Nat.card (Face seven 2) = 21 ∧
    Nat.card (Face seven 3) = 14 ∧ chi seven = 0 := by
  have card (n : ℕ) : Nat.card (Face seven n) =
      (univ.filter fun s : Finset (Fin 7) => s ∈ seven.faces ∧ s.card = n).card :=
    Nat.subtype_card _ (by simp)
  have a : Nat.card (Face seven 1) = 7 := by rw [card]; decide +kernel
  have b : Nat.card (Face seven 2) = 21 := by rw [card]; decide +kernel
  have c : Nat.card (Face seven 3) = 14 := by rw [card]; decide +kernel
  refine ⟨a,b,c,?_⟩
  rw [SurfaceMatching.chiThree (dim surface7),a,b,c]
  norm_num

variable {h : Fin 7 → ℝ} (inj : Function.Injective h) (low1 : ∀ v ∈ ({1,2,4} : Finset (Fin 7)), h v < h 0)
  (high : ∀ v ∈ ({3,5,6} : Finset (Fin 7)), h 0 < h v)
include inj

/-- The only pit is the lowest vertex, and the only peak is the highest one. -/
lemma extremes : {v : Vertex seven | Pit seven h v.val}.ncard = 1 ∧
    {v : Vertex seven | Peak seven h v.val}.ncard = 1 := by
  obtain ⟨a,-,ha⟩ := exists_min_image univ h univ_nonempty
  obtain ⟨b,-,hb⟩ := exists_max_image univ h univ_nonempty
  constructor <;> rw [Set.ncard_eq_one]
  · refine ⟨⟨a,point7 a⟩,Set.ext fun v => ⟨fun p => ?_,?_⟩⟩
    · by_contra ne
      have := p a (adj7 _ _ fun e => ne (Subtype.ext e))
      exact this.not_ge (ha _ (mem_univ _))
    · rintro rfl w hw
      exact (ha w (mem_univ _)).lt_of_ne (inj.ne hw.1)
  · refine ⟨⟨b,point7 b⟩,Set.ext fun v => ⟨fun p => ?_,?_⟩⟩
    · by_contra ne
      have := p b (adj7 _ _ fun e => ne (Subtype.ext e))
      exact this.not_ge (hb _ (mem_univ _))
    · rintro rfl w hw
      exact (hb w (mem_univ _)).lt_of_ne (inj.ne hw.1.symm)

omit inj in
include low1 high in
/-- In the cycle around `0` lower and higher neighbours alternate. -/
lemma alternate : low h 0 (around7 0) = {i : ZMod 6 | i ∈ ({0,2,4} : Finset (Fin 6))} := by
  have a1 := low1 1 (by decide)
  have a2 := low1 2 (by decide)
  have a4 := low1 4 (by decide)
  have a3 := high 3 (by decide)
  have a5 := high 5 (by decide)
  have a6 := high 6 (by decide)
  have key : ∀ i : Fin 6, h (around7 0 i) < h 0 ↔ i ∈ ({0,2,4} : Finset (Fin 6)) := by
    intro i
    fin_cases i
    · exact iff_of_true a1 (by decide)
    · exact iff_of_false a3.not_gt (by decide)
    · exact iff_of_true a2 (by decide)
    · exact iff_of_false a6.not_gt (by decide)
    · exact iff_of_true a4 (by decide)
    · exact iff_of_false a5.not_gt (by decide)
  exact Set.ext key

include low1 high in
/-- Step 2. In the example the vertex `0` carries both passes, and there are no others. -/
theorem example7 : parts seven h 0 = 3 ∧ passes seven h 0 = 2 ∧ ∀ v, v ≠ 0 → passes seven h v = 0 := by
  classical
  have r : parts seven h 0 = 3 := by
    rw [partsLast (cycle7 0),alternate low1 high]
    · have : {i : ZMod 6 | i ∈ {i : ZMod 6 | i ∈ ({0,2,4} : Finset (Fin 6))} ∧
          i + 1 ∉ {i : ZMod 6 | i ∈ ({0,2,4} : Finset (Fin 6))}} = (({0,2,4} : Finset (Fin 6)) :
            Set (Fin 6)) := by
        have : ∀ i : Fin 6, (i ∈ ({0,2,4} : Finset (Fin 6)) ∧ i + 1 ∉ ({0,2,4} : Finset (Fin 6))) ↔
          i ∈ ({0,2,4} : Finset (Fin 6)) := by decide
        exact Set.ext this
      rw [this]
      exact Set.ncard_coe_finset _
    · refine ⟨(1 : Fin 6),?_⟩
      rw [alternate low1 high]
      exact (by decide : (1 : Fin 6) ∉ ({0,2,4} : Finset (Fin 6)))
  have p : passes seven h 0 = 2 := by
    unfold passes
    rw [ite_eq_right,r]
    rintro (g | g)
    · exact (g 1 (adj7 _ _ (by decide))).not_gt (low1 1 (by decide))
    · exact (g 3 (adj7 _ _ (by decide))).not_gt (high 3 (by decide))
  refine ⟨r,p,fun v hv => ?_⟩
  obtain ⟨a,b⟩ := extremes inj
  have s := twoPasses surface7 chi7.2.2.2 h (fun _ _ _ _ e => inj e) a b
  let := Fintype.ofFinite (Vertex seven)
  rw [finsum_eq_sum_of_fintype,← add_sum_erase _ _ (mem_univ (⟨0,point7 0⟩ : Vertex seven)),p] at s
  have z : ∑ v ∈ univ.erase (⟨0,point7 0⟩ : Vertex seven), (passes seven h v.val : ℤ) = 0 := by
    push_cast at s
    linarith
  have := (sum_eq_zero_iff_of_nonneg fun _ _ => Int.natCast_nonneg _).mp z ⟨v,point7 v⟩
    (mem_erase.mpr ⟨fun e => hv (congrArg Subtype.val e),mem_univ _⟩)
  exact_mod_cast this

/-- Heights of the kind that the example needs. -/
def rank7 : Fin 7 → ℕ := ![3,0,1,4,2,5,6]

omit inj in
/-- x.top.morse.torus.solution. For connected closed surfaces with `χ = 0`, among them all triangulated
tori: each acyclic matching has at least 4 critical simplices, and a height function with one pit and
one peak has exactly 2 passes. The torus with 7 vertices is such a surface. If `0` has the middle
height, `1, 2, 4` are lower and `3, 5, 6` are higher, it has one pit and one peak, `r_0 = 3`, and both
passes lie at `0`; such heights exist. -/
theorem torus :
    (∀ (V : Type) [Finite V] [LinearOrder V] (K : Complex V), IsSurface K → Connected K → chi K = 0 →
      (∀ M : SimplexMatching K, M.Acyclic → 1 ≤ critical M 0 ∧ 2 ≤ critical M 1 ∧ 1 ≤ critical M 2 ∧
        4 ≤ {s | M.Critical s}.ncard) ∧
      ∀ h : V → ℝ, (∀ v w, {v} ∈ K.faces → {w} ∈ K.faces → h v = h w → v = w) →
        {v : Vertex K | Pit K h v.val}.ncard = 1 → {v : Vertex K | Peak K h v.val}.ncard = 1 →
        ∑ᶠ v : Vertex K, (passes K h v.val : ℤ) = 2) ∧
    (IsSurface seven ∧ Connected seven ∧ chi seven = 0) ∧
    (∀ h : Fin 7 → ℝ, Function.Injective h → (∀ v ∈ ({1,2,4} : Finset (Fin 7)), h v < h 0) →
      (∀ v ∈ ({3,5,6} : Finset (Fin 7)), h 0 < h v) →
      {v : Vertex seven | Pit seven h v.val}.ncard = 1 ∧
      {v : Vertex seven | Peak seven h v.val}.ncard = 1 ∧
      parts seven h 0 = 3 ∧ passes seven h 0 = 2 ∧ ∀ v, v ≠ 0 → passes seven h v = 0) ∧
    ∃ h : Fin 7 → ℝ, Function.Injective h ∧ (∀ v ∈ ({1,2,4} : Finset (Fin 7)), h v < h 0) ∧
      ∀ v ∈ ({3,5,6} : Finset (Fin 7)), h 0 < h v := by
  refine ⟨fun V _ _ K hK conn zero => ⟨fourCritical hK conn zero,twoPasses hK zero⟩,
    ⟨surface7,connected7,chi7.2.2.2⟩,fun h inj a b => ⟨(extremes inj).1,(extremes inj).2,
      example7 inj a b⟩,fun v => (rank7 v : ℝ),?_,?_,?_⟩
  · intro v w e
    have : ∀ v w : Fin 7, rank7 v = rank7 w →
      v = w := by decide
    exact this v w (Nat.cast_injective e)
  · intro v hv
    have : ∀ v ∈ ({1,2,4} : Finset (Fin 7)), rank7 v <
      rank7 0 := by decide
    exact Nat.cast_lt.mpr (this v hv)
  · intro v hv
    have : ∀ v ∈ ({3,5,6} : Finset (Fin 7)), rank7 0 <
      rank7 v := by decide
    exact Nat.cast_lt.mpr (this v hv)

end Arche.Lessons.Morse.TorusHeights
