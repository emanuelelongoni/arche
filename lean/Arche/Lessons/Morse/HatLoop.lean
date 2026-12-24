import Arche.Lessons.Morse.HatGluing

/-! The attaching map of the dunce hat runs as `c c c⁻¹` through the circle, and it is homotopic to a
homeomorphism, that is, to `c` (a step of top.morse.false-collapsible.witness). -/
noncomputable section
namespace Arche.Lessons.Morse.HatLoop
open Finset Space CutDisc HatGluing unitInterval
open Arche.Lessons.Simplicial.Chains (Complex IsMap)

section walks
variable {V : Type} [DecidableEq V]

/-- The point that divides the edge from `a` to `b` in the ratio `s : 1 - s`. -/
def seg (a b : V) (s : ℝ) (v : V) : ℝ := (if a = v then 1 - s else 0) + if b = v then s else 0

/-- The function with the value `1` at `0` that is linear on `[-1,0]` and `[0,1]` and `0` outside. -/
def tent (t : ℝ) : ℝ := max 0 (1 - |t|)

/-- The walk through the vertices `w 0, w 1, …, w N`: at the time `k` it is at `w k`, and between these
times it runs with constant speed along the edges. -/
def walk (w : ℕ → V) (N : ℕ) (t : ℝ) (v : V) : ℝ :=
  ∑ k ∈ range (N + 1), if w k = v then tent (t - k) else 0

lemma walkContinuous (w : ℕ → V) (N : ℕ) : Continuous (walk w N) := by
  refine continuous_pi fun v => continuous_finsetSum _ fun k _ => ?_
  split
  · unfold tent; fun_prop
  · exact continuous_const

lemma walkOn (w : ℕ → V) {N n : ℕ} (hn : n < N) {t : ℝ} (h : (n : ℝ) ≤ t) (h' : t ≤ n + 1) :
    walk w N t = seg (w n) (w (n + 1)) (t - n) := by
  have key (k : ℕ) : tent (t - k) =
      (if n = k then 1 - (t - n) else 0) + if n + 1 = k then t - n else 0 := by
    unfold tent
    rcases lt_trichotomy k n with g | rfl | g
    · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast g
      rw [ite_eq_right (by omega),ite_eq_right (by omega),abs_of_nonneg (by linarith),add_zero,
        max_eq_left (by linarith)]
    · rw [ite_eq_left rfl,ite_eq_right (by omega),abs_of_nonneg (by linarith),add_zero,
        max_eq_right (by linarith)]
    · rcases (Nat.succ_le_of_lt g).eq_or_lt with e | g
      · have e : n + 1 = k := e
        have : (n : ℝ) + 1 = k := by exact_mod_cast e
        rw [ite_eq_right (by omega),ite_eq_left e,abs_of_nonpos (by linarith),
          max_eq_right (by linarith)]
        linarith
      · have : (n : ℝ) + 1 + 1 ≤ k := by exact_mod_cast g
        rw [ite_eq_right (by omega),ite_eq_right (by omega),abs_of_nonpos (by linarith),add_zero,
          max_eq_left (by linarith)]
  funext v
  have split (k : ℕ) : (if w k = v then tent (t - k) else 0) =
      (if n = k then (if w n = v then 1 - (t - n) else 0) else 0) +
        if n + 1 = k then (if w (n + 1) = v then t - n else 0) else 0 := by
    rw [key]
    by_cases a : n = k
    · subst a; simp
    · by_cases b : n + 1 = k
      · subst b; simp
      · simp [a,b]
  unfold walk seg
  rw [sum_congr rfl fun k _ => split k,sum_add_distrib,sum_ite_eq,sum_ite_eq,
    ite_eq_left (mem_range.mpr (by omega)),ite_eq_left (mem_range.mpr (by omega))]

lemma step {N : ℕ} (hN : 0 < N) {t : ℝ} (h : 0 ≤ t) (h' : t ≤ N) :
    ∃ n < N, (n : ℝ) ≤ t ∧ t ≤ n + 1 := by
  rcases h'.eq_or_lt with rfl | g
  · refine ⟨N - 1,by omega,?_,?_⟩
    · exact_mod_cast Nat.sub_le N 1
    · exact_mod_cast (by omega : N ≤ N - 1 + 1)
  · exact ⟨⌊t⌋₊,(Nat.floor_lt h).mpr g,Nat.floor_le h,(Nat.lt_floor_add_one t).le⟩

variable [Fintype V] {K : Complex V}

lemma segMem {a b : V} (h : ({a,b} : Finset V) ∈ K.faces) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    seg a b s ∈ space K := by
  refine memSpace.mpr ⟨fun v => ?_,?_,_,h,fun v hv => ?_⟩
  · refine add_nonneg ?_ ?_ <;> split <;> linarith
  · simp only [seg,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
    ring
  · simp only [mem_insert,mem_singleton,not_or] at hv
    simp [seg,Ne.symm hv.1,Ne.symm hv.2]

lemma segOnly {a b : V} (ab : a ≠ b) {u : V → ℝ} (hu : u ∈ space K)
    (h : ∀ v, v ≠ a → v ≠ b → u v = 0) : u = seg a b (u b) ∧ 0 ≤ u b ∧ u b ≤ 1 := by
  have total : u a + u b = 1 := by
    rw [← hu.2.1,← sum_pair ab]
    refine sum_subset (subset_univ _) fun v _ g => ?_
    simp only [mem_insert,mem_singleton,not_or] at g
    exact h v g.1 g.2
  refine ⟨funext fun v => ?_,hu.1 b,by linarith [hu.1 a]⟩
  by_cases e : a = v
  · subst e
    simp only [seg,ite_true,ab.symm,ite_false]
    linarith
  · by_cases e' : b = v
    · subst e'
      simp [seg,ab]
    · simp [seg,e,e',h v (Ne.symm e) (Ne.symm e')]

lemma pushSeg {W : Type} [DecidableEq W] (g : V → W) (a b : V) (s : ℝ) :
    push g (seg a b s) = seg (g a) (g b) s := by
  funext w
  have (v : V) : (if g v = w then seg a b s v else 0) =
      (if a = v then (if g a = w then 1 - s else 0) else 0) +
        if b = v then (if g b = w then s else 0) else 0 := by
    unfold seg
    by_cases e : a = v <;> by_cases e' : b = v
    · subst e; subst e'; split <;> simp
    · subst e; simp [e']
    · subst e'; simp [e]
    · simp [e,e']
  unfold push
  rw [sum_congr rfl fun v _ => this v,sum_add_distrib,sum_ite_eq,sum_ite_eq]
  simp [seg]
end walks

/-- The vertices on the border of the disc, in their order. -/
def node (k : ℕ) : Fin 14 := Fin.ofNat 14 (k % 9)
/-- The vertices `1, 2, 3, 1, 2, 3, …` of the circle. -/
def third (k : ℕ) : Fin 8 := Fin.ofNat 8 (k % 3)

/-- The loop `c`, run through twice in the time from `0` to `6`. -/
def c (t : ℝ) : Fin 8 → ℝ := walk third 6 t

lemma cMem {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 6) : c t ∈ space circle := by
  obtain ⟨n,hn,a,b⟩ := step (N := 6) (by decide) h (by exact_mod_cast h')
  have : ∀ n < 6, ({third n,third (n + 1)} : Finset (Fin 8)) ∈ circle.faces := by decide +kernel
  rw [c,walkOn third hn a b]
  exact segMem (this n hn) (by linarith) (by linarith)

lemma thirds : third 0 = 0 ∧ third 1 = 1 ∧ third 2 = 2 ∧ third 3 = 0 := by decide

lemma cEnds : c 0 = c 3 := by
  have l := walkOn third (N := 6) (n := 0) (by decide) (t := 0) (by simp) (by simp)
  have r := walkOn third (N := 6) (n := 3) (by decide) (t := 3) (by norm_num) (by norm_num)
  rw [c,c,l,r,show third (0 + 1) = third (3 + 1) by decide,thirds.1,thirds.2.2.2]
  norm_num

/-- `c` passes each point of the circle once, except that it ends where it starts. -/
lemma cInjective {t t' : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 3) (h' : t' ∈ Set.Icc (0 : ℝ) 3)
    (e : c t = c t') : t = t' ∨ (t = 0 ∧ t' = 3) ∨ (t = 3 ∧ t' = 0) := by
  obtain ⟨n,hn,a,b⟩ := step (N := 3) (by decide) h.1 (by exact_mod_cast h.2)
  obtain ⟨m,hm,a',b'⟩ := step (N := 3) (by decide) h'.1 (by exact_mod_cast h'.2)
  rw [c,c,walkOn third (by omega) a b,walkOn third (by omega) a' b'] at e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  interval_cases n <;> interval_cases m <;>
    simp [seg,thirds] at e0 e1 e2 a b a' b' <;>
    first
    | exact .inl (by linarith)
    | exact .inr (.inl ⟨by linarith,by linarith⟩)
    | exact .inr (.inr ⟨by linarith,by linarith⟩)

lemma cOnto {y : Fin 8 → ℝ} (hy : y ∈ space circle) : ∃ t ∈ Set.Icc (0 : ℝ) 3, c t = y := by
  obtain ⟨_,_,s,hs,out⟩ := memSpace.mp hy
  have : ∀ s ∈ circle.faces, ∃ n < 3, s ⊆ {third n,third (n + 1)} := by decide +kernel
  obtain ⟨n,hn,sub⟩ := this s hs
  have ne : ∀ n < 3, third n ≠ third (n + 1) := by decide
  obtain ⟨e,p,q⟩ := segOnly (ne n hn) hy fun v a b => out v fun g => by
    have := sub g
    simp only [mem_insert,mem_singleton] at this
    exact this.elim a b
  have : (n : ℝ) + 1 ≤ 3 := by exact_mod_cast hn
  refine ⟨n + y (third (n + 1)),⟨by positivity,by linarith⟩,?_⟩
  rw [c,walkOn third (n := n) (by omega) (by linarith) (by linarith),add_sub_cancel_left]
  exact e.symm

/-! ### The border as a path -/

/-- The walk around the square. -/
def around (t : ℝ) : Fin 14 → ℝ := walk node 9 t

lemma aroundEnds : around 0 = around 9 := by
  rw [around,around,walkOn node (n := 0) (by decide) (by simp) (by simp),
    walkOn node (n := 8) (by decide) (by norm_num) (by norm_num),show node (8 + 1) = node 0 by decide]
  funext v
  norm_num [seg]

lemma aroundMem {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 9) : around t ∈ space disc ∧ Border (around t) := by
  obtain ⟨n,hn,a,b⟩ := step (N := 9) (by decide) h.1 (by exact_mod_cast h.2)
  have edge : ∀ n < 9, ∃ t ∈ tri, ({node n,node (n + 1)} : Finset (Fin 14)) ⊆ corners t := by
    decide +kernel
  have small : ∀ n < 9, ∀ v : Fin 14, 9 ≤ v → node n ≠ v ∧ node (n + 1) ≠ v := by decide +kernel
  rw [around,walkOn node hn a b]
  refine ⟨segMem (edge n hn) (by linarith) (by linarith),fun v hv => ?_⟩
  obtain ⟨p,q⟩ := small n hn v hv
  simp [seg,p,q]

/-- The walk as a map of `[0,9]` to the border of the square. -/
def e : C(Set.Icc (0 : ℝ) 9,Metric.sphere (0 : ℝ × ℝ) 2) where
  toFun t := ⟨draw (around t),mem_sphere_zero_iff_norm.mpr
    ((normBorder (aroundMem t.prop).1).mpr (aroundMem t.prop).2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (drawContinuous.comp ((walkContinuous node 9).comp ?_)) _
    exact continuous_subtypeVal

lemma eOnto : Function.Surjective e := by
  intro x
  set u := board.symm ⟨x.val,Metric.sphere_subset_closedBall x.prop⟩ with hu
  have ux : draw u.val = x.val := by rw [← boardVal,hu,board.apply_symm_apply]
  have border : Border u.val := (normBorder u.prop).mp (ux ▸ mem_sphere_zero_iff_norm.mp x.prop)
  obtain ⟨t,ht,out⟩ := support u.prop
  have edge : ∀ t ∈ tri, ∃ n < 9, ∀ v ∈ corners t, v < 9 → v = node n ∨ v = node (n + 1) :=
    allTri (by decide +kernel)
  obtain ⟨n,hn,only⟩ := edge t ht
  have ne : ∀ n < 9, node n ≠ node (n + 1) := by decide
  obtain ⟨eq,p,q⟩ := segOnly (ne n hn) u.prop fun v a b => by
    by_cases g : v ∈ corners t
    · exact border v (not_lt.mp fun l => (only v g l).elim a b)
    · exact out v g
  have : (n : ℝ) + 1 ≤ 9 := by exact_mod_cast hn
  refine ⟨⟨n + u.val (node (n + 1)),⟨by positivity,by linarith⟩⟩,Subtype.ext ?_⟩
  change draw (walk node 9 _) = x.val
  rw [walkOn node hn (by linarith) (by linarith),add_sub_cancel_left,← eq,ux]

/-- If the point runs around the square, `c (t/3)` is determined by the place `around t`. -/
lemma speed {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 9) (v : Fin 8) :
    c (t / 3) v = ∑ i : Fin 14, around t i * c ((i : ℕ) / 3) v := by
  obtain ⟨n,hn,a,b⟩ := step (N := 9) (by decide) h.1 (by exact_mod_cast h.2)
  have right : ∑ i : Fin 14, around t i * c ((i : ℕ) / 3) v =
      (1 - (t - n)) * c ((node n : ℕ) / 3) v + (t - n) * c ((node (n + 1) : ℕ) / 3) v := by
    rw [around,walkOn node hn a b]
    simp only [seg,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  have first : c ((node n : ℕ) / 3) = c (n / 3) := by
    have : ∀ n < 9, (node n : ℕ) = n := by decide
    rw [this n hn]
  have second : c ((node (n + 1) : ℕ) / 3) = c ((n + 1) / 3) := by
    have : ∀ n < 9, (node (n + 1) : ℕ) = n + 1 ∨ (n = 8 ∧ (node (n + 1) : ℕ) = 0) := by decide
    rcases this n hn with g | ⟨rfl,g⟩
    · rw [g]; push_cast; rfl
    · rw [g,Nat.cast_zero,zero_div,cEnds]; norm_num
  rw [right,first,second]
  -- the three times lie between two vertices of the circle
  set m := n / 3 with hm
  have lo : (3 * m : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 3
  have hi : (n + 1 : ℝ) ≤ 3 * m + 3 := by exact_mod_cast (by omega : n + 1 ≤ 3 * m + 3)
  have m6 : m < 6 := by omega
  rw [c,c,c,walkOn third m6 (t := t / 3) (by linarith) (by linarith),
    walkOn third m6 (t := n / 3) (by linarith) (by linarith),
    walkOn third m6 (t := (n + 1) / 3) (by linarith) (by linarith)]
  unfold seg
  split <;> split <;> ring

lemma eInjective {t t' : Set.Icc (0 : ℝ) 9} (h : e t = e t') :
    t = t' ∨ (t.val = 0 ∧ t'.val = 9) ∨ (t.val = 9 ∧ t'.val = 0) := by
  have a := drawInjective (aroundMem t.prop).1 (aroundMem t'.prop).1 (congrArg Subtype.val h)
  have b : c (t / 3) = c (t' / 3) := funext fun v => by rw [speed t.prop,speed t'.prop,a]
  have t0 := t.prop
  have t1 := t'.prop
  rcases cInjective ⟨by linarith [t0.1],by linarith [t0.2]⟩ ⟨by linarith [t1.1],by linarith [t1.2]⟩ b with
    g | ⟨g,g'⟩ | ⟨g,g'⟩
  · exact .inl (Subtype.ext (by linarith))
  · exact .inr (.inl ⟨by linarith,by linarith⟩)
  · exact .inr (.inr ⟨by linarith,by linarith⟩)

/-- The attaching map is `c · c · c⁻¹`: it runs as `c` twice up to the time 6, and then once back. -/
lemma fWalk (t : Set.Icc (0 : ℝ) 9) : (f (e t)).val = c (min t.val (12 - t.val)) := by
  have start : (f (e t)).val = push label (around t.val) := by
    change push label (board.symm (board ⟨around t.val,(aroundMem t.prop).1⟩)).val = _
    rw [board.symm_apply_apply]
  obtain ⟨n,hn,a,b⟩ := step (N := 9) (by decide) t.prop.1 (by exact_mod_cast t.prop.2)
  rw [start,around,walkOn node hn a b,pushSeg]
  by_cases g : n < 6
  · have : ∀ n < 6, label (node n) = third n ∧ label (node (n + 1)) = third (n + 1) := by decide
    have le : (n : ℝ) + 1 ≤ 6 := by exact_mod_cast g
    rw [min_eq_left (by linarith),c,walkOn third g a b,(this n g).1,(this n g).2]
  · have : ∀ n < 9, 6 ≤ n → label (node n) = third (11 - n + 1) ∧
        label (node (n + 1)) = third (11 - n) := by decide
    have ge : (6 : ℝ) ≤ n := by exact_mod_cast not_lt.mp g
    have m : ((11 - n : ℕ) : ℝ) = 11 - n := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [min_eq_right (by linarith),c,walkOn third (n := 11 - n) (by omega) (by rw [m]; linarith)
      (by rw [m]; linarith),(this n hn (not_lt.mp g)).1,(this n hn (not_lt.mp g)).2,m]
    funext v
    unfold seg
    rw [add_comm]
    congr 2 <;> ring

/-- The place at the time `t` in the stage `s` of the homotopy from `c (t/3)` to `c c c⁻¹`. -/
def time (s t : ℝ) : ℝ := (1 - s) * (t / 3) + s * min t (12 - t)

lemma timeMem (s : I) (t : Set.Icc (0 : ℝ) 9) : 0 ≤ time s t ∧ time s t ≤ 6 := by
  have s0 := s.prop.1
  have s1 := s.prop.2
  have t0 := t.prop.1
  have t1 := t.prop.2
  have m0 : 0 ≤ min t.val (12 - t.val) := le_min t0 (by linarith)
  have m1 : min t.val (12 - t.val) ≤ 6 := by
    rcases le_total t.val 6 with g | g
    · exact (min_le_left _ _).trans g
    · exact (min_le_right _ _).trans (by linarith)
  unfold time
  constructor
  · have := mul_nonneg (sub_nonneg.mpr s1) (div_nonneg t0 zero_le_three)
    have := mul_nonneg s0 m0
    linarith
  · nlinarith

/-- There is a homotopy `H` of maps from the border of the square to the circle that is `c (t/3)` in the
beginning and the attaching map in the end. -/
lemma homotopy : ∃ H : C(I × Metric.sphere (0 : ℝ × ℝ) 2,space circle),
    ∀ s t, (H (s,e t)).val = c (time s t) := by
  let h : C(I × Set.Icc (0 : ℝ) 9,space circle) :=
    ⟨fun q => ⟨c (time q.1 q.2),cMem (timeMem q.1 q.2).1 (timeMem q.1 q.2).2⟩,by
      refine Continuous.subtype_mk ((walkContinuous third 6).comp ?_) _
      unfold time
      fun_prop⟩
  let E : C(I × Set.Icc (0 : ℝ) 9,I × Metric.sphere (0 : ℝ × ℝ) 2) := ⟨fun q => (q.1,e q.2),by fun_prop⟩
  have onto : Function.Surjective E := by
    rintro ⟨s,x⟩
    obtain ⟨t,rfl⟩ := eOnto x
    exact ⟨(s,t),rfl⟩
  have quot : Topology.IsQuotientMap E := E.continuous.isClosedMap.isQuotientMap E.continuous onto
  have ends (s : I) : c (time s 0) = c (time s 9) := by
    have a : time s 0 = 0 := by unfold time; norm_num
    have b : time s 9 = 3 := by unfold time; norm_num; ring
    rw [a,b,cEnds]
  have fibre : ∀ q q', E q = E q' → h q = h q' := by
    rintro ⟨s,t⟩ ⟨s',t'⟩ g
    obtain rfl : s = s' := congrArg Prod.fst g
    have g : e t = e t' := congrArg Prod.snd g
    refine Subtype.ext ?_
    change c (time s t) = c (time s t')
    rcases eInjective g with rfl | ⟨a,b⟩ | ⟨a,b⟩
    · rfl
    · rw [a,b,ends]
    · rw [a,b,ends]
  exact ⟨quot.lift h fibre,fun s t =>
    congrArg Subtype.val (DFunLike.congr_fun (quot.lift_comp h fibre) (s,t))⟩

/-- The attaching map is homotopic to a homeomorphism of the border of the square with the circle. -/
theorem homotopic : ∃ g : Metric.sphere (0 : ℝ × ℝ) 2 ≃ₜ space circle,
    (∀ t : Set.Icc (0 : ℝ) 9, (g (e t)).val = c (t / 3)) ∧
      Nonempty ((⟨g,g.continuous⟩ : C(Metric.sphere (0 : ℝ × ℝ) 2,space circle)).Homotopy f) := by
  obtain ⟨H,hH⟩ := homotopy
  let g : C(Metric.sphere (0 : ℝ × ℝ) 2,space circle) := ⟨fun x => H (0,x),by fun_prop⟩
  have hg (t : Set.Icc (0 : ℝ) 9) : (g (e t)).val = c (t / 3) := by
    refine (hH 0 t).trans (congrArg c ?_)
    simp [time]
  have bij : Function.Bijective g := by
    constructor
    · intro x x' h
      obtain ⟨t,rfl⟩ := eOnto x
      obtain ⟨t',rfl⟩ := eOnto x'
      have h : c (t / 3) = c (t' / 3) := by rw [← hg,← hg,h]
      have t0 := t.prop
      have t1 := t'.prop
      have ends : ∀ a b : Set.Icc (0 : ℝ) 9, a.val = 0 → b.val = 9 → e a = e b := by
        intro a b ha hb
        refine Subtype.ext ?_
        change draw (around a) = draw (around b)
        rw [ha,hb,aroundEnds]
      rcases cInjective ⟨by linarith [t0.1],by linarith [t0.2]⟩ ⟨by linarith [t1.1],by linarith [t1.2]⟩ h
        with g | ⟨g,g'⟩ | ⟨g,g'⟩
      · exact congrArg e (Subtype.ext (by linarith))
      · exact ends _ _ (by linarith) (by linarith)
      · exact (ends _ _ (by linarith) (by linarith)).symm
    · intro y
      obtain ⟨t,ht,h⟩ := cOnto y.prop
      refine ⟨e ⟨3 * t,by linarith [ht.1],by linarith [ht.2]⟩,Subtype.ext ?_⟩
      rw [hg,← h]
      congr 1
      ring
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bij) g.continuous,hg,⟨?_⟩⟩
  exact {
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := fun x => rfl
    map_one_left := fun x => by
      obtain ⟨t,rfl⟩ := eOnto x
      refine Subtype.ext ((hH 1 t).trans ?_)
      rw [fWalk]
      simp [time] }

end Arche.Lessons.Morse.HatLoop
