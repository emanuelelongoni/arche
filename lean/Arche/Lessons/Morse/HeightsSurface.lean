import Arche.Lessons.Morse.Heights
import Mathlib.Data.ZMod.Basic

/-! Pits, passes and peaks on a closed surface (step 2 of top.morse.heights.proof). -/
noncomputable section
namespace Arche.Lessons.Morse.HeightsSurface
open Finset Paths Heights Relation
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Simplicial.Components (Vertex Parts edge)

section cycle
variable {m : ℕ} (A : Set (ZMod m)) (out : ∃ z, z ∉ A)

include out in
lemma leaves [NeZero m] (i : ZMod m) : ∃ n : ℕ, i + n + 1 ∉ A := by
  obtain ⟨z,hz⟩ := out
  exact ⟨(z - i - 1).val,by rwa [ZMod.natCast_zmod_val,show i + (z - i - 1) + 1 = z by ring]⟩

open Classical in
/-- The last point of the path in `A` on which `i` lies. -/
def last [NeZero m] (i : ZMod m) : ZMod m := i + (Nat.find (leaves A out i) : ℕ)

variable {A} [NeZero m] {i : ZMod m}

lemma lastOut : last A out i + 1 ∉ A := by
  classical
  exact Nat.find_spec (leaves A out i)

lemma lastIn (h : i ∈ A) : last A out i ∈ A := by
  classical
  unfold last
  rcases hn : Nat.find (leaves A out i) with _ | n
  · simpa using h
  · have := Nat.find_min (leaves A out i) (m := n) (by omega)
    rw [not_not] at this
    convert this using 1
    push_cast
    ring

lemma lastStep (h : i + 1 ∈ A) : last A out i = last A out (i+1) := by
  classical
  have e (n : ℕ) : i + ((n + 1 : ℕ) : ZMod m) + 1 = (i + 1) + n + 1 := by push_cast; ring
  have h2 : ∃ n : ℕ, i + ((n + 1 : ℕ) : ZMod m) + 1 ∉ A := by
    obtain ⟨n,hn⟩ := leaves A out (i+1)
    exact ⟨n,by rwa [e]⟩
  have a := Nat.find_comp_succ (leaves A out i) h2 (by simpa using h)
  have b : Nat.find h2 = Nat.find (leaves A out (i+1)) := by
    congr 1
    funext n
    rw [e]
  unfold last
  rw [a,b]
  push_cast
  ring

lemma lastSelf (h : i + 1 ∉ A) : last A out i = i := by
  classical
  have : Nat.find (leaves A out i) = 0 := (Nat.find_eq_zero _).mpr (by simpa using h)
  rw [last,this]
  simp
end cycle

variable {V : Type} [Finite V] [DecidableEq V]

/-- The neighbours of `v` form a cycle `c 0, …, c (m - 1)` with `m ≥ 3`: the simplices `σ` with `v ∉ σ`
and `σ ∪ {v} ∈ K` are the points and the edges of this cycle. -/
def IsCycle (K : Complex V) (v : V) (m : ℕ) (c : ZMod m → V) : Prop :=
  3 ≤ m ∧ Function.Injective c ∧ ∀ s, (v ∉ s ∧ insert v s ∈ K.faces) ↔
    s = ∅ ∨ (∃ i, s = {c i}) ∨ ∃ i, s = {c i,c (i+1)}

/-- A closed surface: the neighbours of each vertex form a cycle. -/
def IsSurface (K : Complex V) : Prop := ∀ v, {v} ∈ K.faces → ∃ m c, IsCycle K v m c

/-- `w` is a neighbour of `v`. -/
def Adj (K : Complex V) (v w : V) : Prop := v ≠ w ∧ {v,w} ∈ K.faces

/-- All neighbours are higher. -/
def Pit (K : Complex V) (h : V → ℝ) (v : V) : Prop := ∀ w, Adj K v w → h v < h w
/-- All neighbours are lower. -/
def Peak (K : Complex V) (h : V → ℝ) (v : V) : Prop := ∀ w, Adj K v w → h w < h v

/-- The number `r_v` of the separate parts of the lower neighbours of `v`: two lower neighbours are in
one part if one can go from one to the other along edges of `K_v`. -/
def parts (K : Complex V) (h : V → ℝ) (v : V) : ℕ := Nat.card (Parts (edge (lower K h v)))

open Classical in
/-- The number of passes at `v`. -/
def passes (K : Complex V) (h : V → ℝ) (v : V) : ℕ :=
  if Pit K h v ∨ Peak K h v then 0 else parts K h v - 1

variable {K : Complex V} {h : V → ℝ} {v : V} {m : ℕ} {c : ZMod m → V}

lemma adjIff (hc : IsCycle K v m c) (w : V) : Adj K v w ↔ ∃ i, w = c i := by
  have a : Adj K v w ↔ v ∉ ({w} : Finset V) ∧ insert v {w} ∈ K.faces := by
    rw [mem_singleton]; rfl
  rw [a,hc.2.2 {w}]
  constructor
  · rintro (e | ⟨i,e⟩ | ⟨i,e⟩)
    · simp at e
    · exact ⟨i,singleton_injective e⟩
    · have : c i ∈ ({w} : Finset V) := e ▸ mem_insert_self _ _
      exact ⟨i,(mem_singleton.mp this).symm⟩
  · rintro ⟨i,rfl⟩
    exact .inr (.inl ⟨i,rfl⟩)

lemma neOne (hm : 3 ≤ m) (i : ZMod m) : i ≠ i + 1 := by
  have := Fact.mk (show 1 < m by omega)
  simp

lemma neTwo (hm : 3 ≤ m) (i : ZMod m) : i ≠ i + 1 + 1 := by
  intro e
  have : ((2 : ℕ) : ZMod m) = 0 := by
    have : (i + 1 + 1) - i = 0 := by rw [← e,sub_self]
    push_cast
    rw [← this]
    ring
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

lemma pairInj (hc : IsCycle K v m c) {i j : ZMod m} (e : ({c i,c (i+1)} : Finset V) = {c j,c (j+1)}) :
    i = j := by
  have a : c i ∈ ({c j,c (j+1)} : Finset V) := e ▸ mem_insert_self _ _
  have b : c (i+1) ∈ ({c j,c (j+1)} : Finset V) := e ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton,hc.2.1.eq_iff] at a b
  rcases a with a | a
  · exact a
  · rcases b with b | b
    · exact (neTwo hc.1 j (by rw [← a,b])).elim
    · exact add_right_cancel b

/-- The lower neighbours. -/
def low (h : V → ℝ) (v : V) (c : ZMod m → V) : Set (ZMod m) := {i | h (c i) < h v}

/-- Step 2. The complex `K_v` consists of the lower neighbours and the edges between consecutive ones
in the cycle. -/
lemma lowerIff (hc : IsCycle K v m c) (s : Finset V) : s ∈ (lower K h v).faces ↔ s = ∅ ∨
    (∃ i ∈ low h v c, s = {c i}) ∨ ∃ i, i ∈ low h v c ∧ i + 1 ∈ low h v c ∧ s = {c i,c (i+1)} := by
  change s = ∅ ∨ (v ∉ s ∧ insert v s ∈ K.faces ∧ ∀ w ∈ s, h w < h v) ↔ _
  rw [← and_assoc,hc.2.2 s]
  constructor
  · rintro (e | ⟨e | ⟨i,rfl⟩ | ⟨i,rfl⟩,b⟩)
    · exact .inl e
    · exact .inl e
    · exact .inr (.inl ⟨i,b _ (mem_singleton_self _),rfl⟩)
    · exact .inr (.inr ⟨i,b _ (by simp),b _ (by simp),rfl⟩)
  · rintro (e | ⟨i,a,rfl⟩ | ⟨i,a,b,rfl⟩)
    · exact .inl e
    · exact .inr ⟨.inr (.inl ⟨i,rfl⟩),fun w hw => by rw [mem_singleton.mp hw]; exact a⟩
    · exact .inr ⟨.inr (.inr ⟨i,rfl⟩),by
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨a,b⟩⟩

open Classical in
/-- Step 2. So `χ(K_v)` is the number of lower neighbours minus the number of these edges. -/
lemma chiLower [NeZero m] (hc : IsCycle K v m c) : chi (lower K h v) =
    (univ.filter (· ∈ low h v c)).card - (univ.filter fun i => i ∈ low h v c ∧ i + 1 ∈ low h v c).card := by
  have ne (i : ZMod m) : c i ≠ c (i+1) := hc.2.1.ne (neOne hc.1 i)
  have e : simplices (lower K h v) = (univ.filter (· ∈ low h v c)).image (fun i => {c i}) ∪
      (univ.filter fun i => i ∈ low h v c ∧ i + 1 ∈ low h v c).image fun i => {c i,c (i+1)} := by
    ext s
    rw [memSimplices,lowerIff hc]
    simp only [mem_union,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨rfl | ⟨i,a,rfl⟩ | ⟨i,a,b,rfl⟩,g⟩
      · exact (not_nonempty_empty g).elim
      · exact .inl ⟨i,a,rfl⟩
      · exact .inr ⟨i,⟨a,b⟩,rfl⟩
    · rintro (⟨i,a,rfl⟩ | ⟨i,⟨a,b⟩,rfl⟩)
      · exact ⟨.inr (.inl ⟨i,a,rfl⟩),singleton_nonempty _⟩
      · exact ⟨.inr (.inr ⟨i,a,b,rfl⟩),insert_nonempty _ _⟩
  rw [chiSum,e,sum_union,sum_image fun i _ j _ e => hc.2.1 (singleton_injective e),
    sum_image fun i _ j _ e => pairInj hc e]
  · simp only [card_singleton,card_pair (ne _)]
    simp [sub_eq_add_neg]
  · rw [disjoint_left]
    rintro _ a b
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    obtain ⟨j,_,e⟩ := mem_image.mp b
    have := congrArg card e
    simp only [card_singleton,card_pair (ne _)] at this
    omega

/-- Step 2. If some neighbours are lower and some are higher, `K_v` consists of `r_v` separate paths.
Each has exactly one last point in the cycle, so `r_v` is the number of the last points. -/
lemma partsLast (hc : IsCycle K v m c) (out : ∃ z, z ∉ low h v c) :
    parts K h v = {i | i ∈ low h v c ∧ i + 1 ∉ low h v c}.ncard := by
  have := NeZero.mk (show m ≠ 0 by have := hc.1; omega)
  have vert {i} (hi : i ∈ low h v c) : {c i} ∈ (lower K h v).faces :=
    (lowerIff hc _).mpr (.inr (.inl ⟨i,hi,rfl⟩))
  have index (w : Vertex (lower K h v)) : ∃ i ∈ low h v c, w.val = c i := by
    rcases (lowerIff hc _).mp w.prop with e | ⟨i,a,e⟩ | ⟨i,a,b,e⟩
    · simp at e
    · exact ⟨i,a,singleton_injective e⟩
    · have := congrArg card e
      rw [card_singleton,card_pair (hc.2.1.ne (neOne hc.1 i))] at this
      omega
  choose x hx ex using index
  have same (w u : Vertex (lower K h v)) (a : edge (lower K h v) w u) :
      last (low h v c) out (x w) = last (low h v c) out (x u) := by
    obtain ⟨ne,f⟩ := a
    rw [ex w,ex u] at f
    have nx : c (x w) ≠ c (x u) := by rw [← ex,← ex]; exact Subtype.coe_injective.ne ne
    rcases (lowerIff hc _).mp f with e | ⟨i,_,e⟩ | ⟨i,a,b,e⟩
    · simp at e
    · have := congrArg card e
      rw [card_singleton,card_pair nx] at this
      omega
    · have p : c (x w) ∈ ({c i,c (i+1)} : Finset V) := e ▸ mem_insert_self _ _
      have q : c (x u) ∈ ({c i,c (i+1)} : Finset V) := e ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert,mem_singleton,hc.2.1.eq_iff] at p q
      rcases p with p | p <;> rcases q with q | q
      · exact (nx (by rw [p,q])).elim
      · rw [p,q]; exact lastStep out b
      · rw [p,q]; exact (lastStep out b).symm
      · exact (nx (by rw [p,q])).elim
  have all (w u : Vertex (lower K h v)) (a : EqvGen (edge (lower K h v)) w u) :
      last (low h v c) out (x w) = last (low h v c) out (x u) := by
    induction a with
    | rel _ _ a => exact same _ _ a
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ a b => exact a.trans b
  let f : Parts (edge (lower K h v)) → {i | i ∈ low h v c ∧ i + 1 ∉ low h v c} :=
    Quotient.lift (fun w => ⟨last (low h v c) out (x w),lastIn out (hx w),lastOut out⟩)
      fun w u a => Subtype.ext (all w u a)
  -- from each lower neighbour one can walk to the last point of its path
  have walk (n : ℕ) : ∀ i (hi : i ∈ low h v c) (hn : ∀ k ≤ n, i + (k : ℕ) ∈ low h v c),
      EqvGen (edge (lower K h v)) ⟨c i,vert hi⟩ ⟨c (i + (n : ℕ)),vert (hn n le_rfl)⟩ := by
    induction n with
    | zero =>
      intro i hi hn
      have e : (⟨c i,vert hi⟩ : Vertex (lower K h v)) = ⟨c (i + (0 : ℕ)),vert (hn 0 le_rfl)⟩ :=
        Subtype.ext (by simp)
      rw [← e]
      exact .refl _
    | succ n ih =>
      intro i hi hn
      refine .trans _ _ _ (ih i hi fun k hk => hn k (by omega)) (.rel _ _ ⟨fun e => ?_,?_⟩)
      · have := hc.2.1 (congrArg Subtype.val e)
        push_cast at this
        exact neOne hc.1 (i + (n : ZMod m)) (by rw [add_assoc]; exact this)
      · refine (lowerIff hc _).mpr (.inr (.inr ⟨i + (n : ℕ),hn n (by omega),?_,?_⟩))
        · have := hn (n+1) le_rfl
          push_cast at this
          rwa [← add_assoc] at this
        · push_cast
          rw [add_assoc]
  have key (w : Vertex (lower K h v)) : EqvGen (edge (lower K h v)) w
      ⟨c (last (low h v c) out (x w)),vert (lastIn out (hx w))⟩ := by
    classical
    have g := walk (Nat.find (leaves (low h v c) out (x w))) (x w) (hx w) (fun k hk => by
      rcases k with _ | k
      · simpa using hx w
      · have := Nat.find_min (leaves (low h v c) out (x w)) (m := k) (by omega)
        rw [not_not] at this
        push_cast
        rwa [← add_assoc])
    have e : (⟨c (x w),vert (hx w)⟩ : Vertex (lower K h v)) = w := Subtype.ext (ex w).symm
    rw [e] at g
    exact g
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun P Q e => ?_,fun ⟨i,a,b⟩ => ?_⟩)
  · induction P using Quotient.inductionOn with | _ w =>
    induction Q using Quotient.inductionOn with | _ u =>
    refine Quotient.sound ?_
    have e : last (low h v c) out (x w) = last (low h v c) out (x u) := congrArg Subtype.val e
    have a := key w
    have b := key u
    simp only [e] at a
    exact a.trans _ _ _ (b.symm _ _)
  · refine ⟨Quotient.mk _ ⟨c i,vert a⟩,Subtype.ext ?_⟩
    have : x ⟨c i,vert a⟩ = i := (hc.2.1 (ex ⟨c i,vert a⟩)).symm
    change last (low h v c) out (x ⟨c i,vert a⟩) = i
    rw [this]
    exact lastSelf out b

lemma pitIff (hc : IsCycle K v m c) (inj : ∀ v w, {v} ∈ K.faces → {w} ∈ K.faces → h v = h w → v = w) :
    Pit K h v ↔ ∀ i, i ∉ low h v c := by
  refine ⟨fun a i => (a _ ((adjIff hc _).mpr ⟨i,rfl⟩)).not_gt,fun a w hw => ?_⟩
  obtain ⟨i,rfl⟩ := (adjIff hc w).mp hw
  refine lt_of_le_of_ne (not_lt.mp (a i)) fun e => hw.1 (inj _ _ ?_ ?_ e)
  · exact K.down hw.2 (by simp)
  · exact K.down hw.2 (by simp)

lemma peakIff (hc : IsCycle K v m c) : Peak K h v ↔ ∀ i, i ∈ low h v c := by
  refine ⟨fun a i => a _ ((adjIff hc _).mpr ⟨i,rfl⟩),fun a w hw => ?_⟩
  obtain ⟨i,rfl⟩ := (adjIff hc w).mp hw
  exact a i

/-- Step 2. The contribution of a pit is `1`, the one of a peak is `1`, and otherwise it is `1 - r_v`
with `r_v ≥ 1`. -/
theorem local_contribution (hc : IsCycle K v m c)
    (inj : ∀ v w, {v} ∈ K.faces → {w} ∈ K.faces → h v = h w → v = w) :
    (Pit K h v → chi (lower K h v) = 0) ∧ (Peak K h v → chi (lower K h v) = 0) ∧
    ¬ (Pit K h v ∧ Peak K h v) ∧
    (¬ Pit K h v → ¬ Peak K h v → 1 ≤ parts K h v ∧ chi (lower K h v) = parts K h v) := by
  classical
  have := NeZero.mk (show m ≠ 0 by have := hc.1; omega)
  rw [chiLower hc,pitIff hc inj,peakIff hc]
  refine ⟨fun a => ?_,fun a => ?_,fun ⟨a,b⟩ => a 0 (b 0),fun a b => ?_⟩
  · simp [a]
  · simp [a]
  · push Not at a b
    have e := partsLast hc b
    have s : (univ.filter (· ∈ low h v c)).card =
        (univ.filter fun i => i ∈ low h v c ∧ i + 1 ∈ low h v c).card + parts K h v := by
      rw [e,← card_filter_add_card_filter_not (s := univ.filter (· ∈ low h v c))
        (fun i => i + 1 ∈ low h v c),filter_filter,filter_filter,← Set.ncard_coe_finset]
      congr 2
      rw [← Set.ncard_coe_finset]
      congr 1
      ext i
      simp
    refine ⟨?_,by rw [s]; push_cast; ring⟩
    obtain ⟨i,hi⟩ := a
    rw [e,Nat.succ_le_iff,Set.ncard_pos (Set.toFinite _)]
    exact ⟨last _ b i,lastIn b hi,lastOut b⟩

/-- top.morse.heights.proof. The first formula for every finite complex, and for a closed surface
`#pits - #passes + #peaks = χ(K)`. The number `r_v` of the separate paths of lower neighbours is at
least `1` if `v` is neither a pit nor a peak. -/
theorem heights (K : Complex V) (h : V → ℝ)
    (inj : ∀ v w, {v} ∈ K.faces → {w} ∈ K.faces → h v = h w → v = w) :
    chi K = ∑ᶠ v : Vertex K, (1 - chi (lower K h v.val)) ∧
    (IsSurface K →
      (∀ v, {v} ∈ K.faces → ¬ (Pit K h v ∧ Peak K h v)) ∧
      (∀ v, {v} ∈ K.faces → ¬ Pit K h v → ¬ Peak K h v →
        1 ≤ parts K h v ∧ passes K h v = parts K h v - 1) ∧
      (({v : Vertex K | Pit K h v.val}.ncard : ℤ) - ∑ᶠ v : Vertex K, (passes K h v.val : ℤ) +
        {v : Vertex K | Peak K h v.val}.ncard = chi K)) := by
  classical
  refine ⟨formula inj,fun hK => ⟨fun v hv => ?_,fun v hv a b => ?_,?_⟩⟩
  · obtain ⟨m,c,hc⟩ := hK v hv
    exact (local_contribution hc inj).2.2.1
  · obtain ⟨m,c,hc⟩ := hK v hv
    exact ⟨((local_contribution hc inj).2.2.2 a b).1,ite_eq_right (not_or.mpr ⟨a,b⟩)⟩
  · let := Fintype.ofFinite (Vertex K)
    rw [formula inj,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
    have count (P : Vertex K → Prop) : ({v | P v}.ncard : ℤ) = ∑ v, if P v then 1 else 0 := by
      rw [sum_boole,← Set.ncard_coe_finset]
      simp
    rw [count,count,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    obtain ⟨m,c,hc⟩ := hK v.val v.prop
    obtain ⟨a,b,no,d⟩ := local_contribution hc inj
    unfold passes
    by_cases p : Pit K h v.val
    · have q : ¬ Peak K h v.val := fun q => no ⟨p,q⟩
      simp [p,q,a p]
    · by_cases q : Peak K h v.val
      · simp [p,q,b q]
      · obtain ⟨one,e⟩ := d p q
        simp only [p,q,or_self,ite_false,e]
        push_cast [Nat.cast_sub one]
        ring

end Arche.Lessons.Morse.HeightsSurface
