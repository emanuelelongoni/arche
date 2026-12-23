import Mathlib
import Arche.Lessons.Coverings.Tree
import Arche.Lessons.Coverings.Classification

namespace Arche.Lessons.Coverings.FigureEightSpace
open Set Topology FundamentalGroup
open scoped unitInterval
noncomputable section
attribute [local instance] Classical.propDecidable

-- The free group on the two edges. The letter `false` is a and `true` is b.
abbrev F := FreeGroup Bool
abbrev e (i : Bool) : F := .of i

/-! The figure eight: two intervals, all four ends identified. -/

abbrev Arcs := Σ _ : Bool, I
def code (z : Arcs) : Option Arcs := if z.2 = 0 ∨ z.2 = 1 then none else some z
instance arcs : Setoid Arcs := Setoid.ker code
/-- The space with one vertex and the two edges a and b. -/
abbrev X := Quotient arcs
def edge (b : Bool) (t : I) : X := ⟦⟨b,t⟩⟧
def point : X := edge false 0

lemma edgeEq (b c : Bool) (s t : I) : edge b s = edge c t ↔ code ⟨b,s⟩ = code ⟨c,t⟩ :=
  Quotient.eq
lemma ends (b : Bool) : edge b 0 = point ∧ edge b 1 = point := by
  constructor <;> exact (edgeEq ..).mpr (by simp [code])
lemma edgeCont (b : Bool) : Continuous (edge b) := continuous_quot_mk.comp continuous_sigmaMk
lemma openX (s : Set X) : IsOpen s ↔ ∀ b, IsOpen (edge b ⁻¹' s) := isOpen_sigma_iff

/-- The edge as a loop at the vertex. -/
def loop (b : Bool) : Path point point :=
  ⟨⟨edge b,edgeCont b⟩,(ends b).1,(ends b).2⟩

/-! The unfolded graph: vertices g and edges from g to g·b, for g in the free group. -/

abbrev Bars := Σ _ : F × Bool, I
def name (z : Bars) : F ⊕ Bars :=
  if z.2 = 0 then .inl z.1.1 else if z.2 = 1 then .inl (z.1.1 * e z.1.2) else .inr z
instance bars : Setoid Bars := Setoid.ker name
abbrev Y := Quotient bars
def bar (g : F) (b : Bool) (t : I) : Y := ⟦⟨(g,b),t⟩⟧
def vtx (g : F) : Y := bar g false 0

lemma nameZero (g : F) (b : Bool) : name ⟨(g,b),0⟩ = .inl g := by simp [name]
lemma nameOne (g : F) (b : Bool) : name ⟨(g,b),1⟩ = .inl (g * e b) := by simp [name]
lemma nameMid (i : F × Bool) (t : I) (h : t ≠ 0) (k : t ≠ 1) : name ⟨i,t⟩ = .inr ⟨i,t⟩ := by
  simp [name,h,k]
lemma barEq (g h : F) (b c : Bool) (s t : I) :
    bar g b s = bar h c t ↔ name ⟨(g,b),s⟩ = name ⟨(h,c),t⟩ := Quotient.eq
lemma barZero (g : F) (b : Bool) : bar g b 0 = vtx g := (barEq ..).mpr (by simp only [nameZero])
lemma barOne (g : F) (b : Bool) : bar g b 1 = vtx (g * e b) :=
  (barEq ..).mpr (by rw [nameZero,nameOne])
lemma barCont (g : F) (b : Bool) : Continuous (bar g b) :=
  continuous_quot_mk.comp continuous_sigmaMk
lemma openY (s : Set Y) : IsOpen s ↔ ∀ g b, IsOpen (bar g b ⁻¹' s) :=
  isOpen_sigma_iff.trans ⟨fun h g b => h (g,b),fun h i => h i.1 i.2⟩

/-! The free group acts, and the quotient is the figure eight. -/

lemma nameEq {y z : Bars} (h : name y = name z) :
    y = z ∨ ((y.2 = 0 ∨ y.2 = 1) ∧ (z.2 = 0 ∨ z.2 = 1)) := by
  obtain ⟨i,s⟩ := y
  obtain ⟨j,t⟩ := z
  by_cases s0 : s = 0 <;> by_cases s1 : s = 1 <;> by_cases t0 : t = 0 <;>
    by_cases t1 : t = 1 <;> simp_all [name]

def push (h : F) (z : Bars) : Bars := ⟨(h * z.1.1,z.1.2),z.2⟩
lemma pushName (h : F) (z : Bars) :
    name (push h z) = Sum.map (h * ·) (push h) (name z) := by
  obtain ⟨⟨g,b⟩,t⟩ := z
  by_cases t0 : t = 0
  · subst t; simp [push,name]
  by_cases t1 : t = 1 <;> simp [push,name,t0,t1,mul_assoc]

instance : MulAction F Y where
  smul h := Quotient.map (push h) fun y z e => by
    change name _ = name _
    rw [pushName,pushName,show name y = name z from e]
  one_smul := by
    rintro ⟨⟨⟨g,b⟩,t⟩⟩
    exact congrArg (fun k => bar k b t) (one_mul g)
  mul_smul := by
    rintro h k ⟨⟨⟨g,b⟩,t⟩⟩
    exact congrArg (fun k => bar k b t) (mul_assoc h k g)

lemma smulBar (h g : F) (b : Bool) (t : I) : h • bar g b t = bar (h * g) b t := rfl
lemma smulVtx (h g : F) : h • vtx g = vtx (h * g) := rfl

def q : Y → X := Quotient.map (fun z : Bars => (⟨z.1.2,z.2⟩ : Arcs)) fun y z h => by
  change code _ = code _
  rcases nameEq h with rfl|⟨a,b⟩
  · rfl
  · simp [code,a,b]
lemma qBar (g : F) (b : Bool) (t : I) : q (bar g b t) = edge b t := rfl

-- Neighbourhoods: less than a third of each edge at a vertex, or one open edge.
def near (g : F) : Set Y := {y | ∃ k b t, y = bar k b t ∧
  ((k = g ∧ (t : ℝ) < 1/3) ∨ (k * e b = g ∧ (2/3 : ℝ) < t))}

lemma nearBar (g k : F) (b : Bool) (t : I) : bar k b t ∈ near g ↔
    (k = g ∧ (t : ℝ) < 1/3) ∨ (k * e b = g ∧ (2/3 : ℝ) < t) := by
  refine ⟨?_,fun h => ⟨k,b,t,rfl,h⟩⟩
  rintro ⟨l,c,s,h,m⟩
  have n := (barEq ..).mp h
  rcases nameEq n with h|⟨a,d⟩
  · cases h; exact m
  · change t = 0 ∨ t = 1 at a
    change s = 0 ∨ s = 1 at d
    rcases a with rfl|rfl <;> rcases d with rfl|rfl <;>
      simp only [nameZero,nameOne,Sum.inl.injEq] at n <;>
      norm_num at m ⊢ <;> exact n.trans m

lemma nearOpen (g : F) : IsOpen (near g) := by
  rw [openY]
  intro k b
  have eq : bar k b ⁻¹' near g =
      ({t | k = g} ∩ {t : I | (t : ℝ) < 1/3}) ∪ ({t | k * e b = g} ∩ {t : I | (2/3 : ℝ) < t}) := by
    ext t; exact nearBar ..
  rw [eq]
  exact (isOpen_const.inter (isOpen_lt (by fun_prop) (by fun_prop))).union
    (isOpen_const.inter (isOpen_lt (by fun_prop) (by fun_prop)))

def inside (g : F) (b : Bool) : Set Y := bar g b '' {t | t ≠ 0 ∧ t ≠ 1}
lemma insideBar (g k : F) (b c : Bool) (t : I) :
    bar k c t ∈ inside g b ↔ k = g ∧ c = b ∧ t ≠ 0 ∧ t ≠ 1 := by
  constructor
  · rintro ⟨s,⟨s0,s1⟩,h⟩
    rcases nameEq ((barEq ..).mp h) with h|⟨h,_⟩
    · cases h; exact ⟨rfl,rfl,s0,s1⟩
    · exact (h.elim s0 s1).elim
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨t,h,rfl⟩

lemma insideOpen (g : F) (b : Bool) : IsOpen (inside g b) := by
  rw [openY]
  intro k c
  have eq : bar k c ⁻¹' inside g b = {t | k = g} ∩ ({t | c = b} ∩ ({0}ᶜ ∩ {1}ᶜ)) := by
    ext t; exact insideBar ..
  rw [eq]
  exact isOpen_const.inter (isOpen_const.inter
    (isOpen_compl_singleton.inter isOpen_compl_singleton))

/-- top.coverings.graph-free.proof step 1 for this graph: the action is free with
disjoint translates and its quotient is the figure eight. -/
theorem quotient : IsQuotientCoveringMap q F where
  toIsQuotientMap := by
    refine ⟨.of_isOpen_preimage_iff_isOpen fun s => ?_,?_⟩
    · rw [openY,openX]
      exact ⟨fun h b => h 1 b,fun h _ b => h b⟩
    · rintro ⟨⟨b,t⟩⟩
      exact ⟨bar 1 b t,rfl⟩
  continuous_const_smul h := by
    rw [continuous_def]
    intro s o
    rw [openY] at o ⊢
    exact fun g b => o (h * g) b
  apply_eq_iff_mem_orbit := by
    rintro ⟨⟨⟨g,b⟩,s⟩⟩ ⟨⟨⟨k,c⟩,t⟩⟩
    change edge b s = edge c t ↔ ∃ h : F, h • bar k c t = bar g b s
    constructor
    · intro h
      have h := (edgeEq ..).mp h
      by_cases hs : s = 0 ∨ s = 1
      · have ht : t = 0 ∨ t = 1 := by
          by_contra ht
          simp [code,hs,ht] at h
        have a (g : F) (b : Bool) (s : I) (h : s = 0 ∨ s = 1) : ∃ k, bar g b s = vtx k := by
          rcases h with rfl|rfl
          exacts [⟨_,barZero ..⟩,⟨_,barOne ..⟩]
        obtain ⟨x,hx⟩ := a g b s hs
        obtain ⟨y,hy⟩ := a k c t ht
        exact ⟨x * y⁻¹,by rw [hx,hy,smulVtx,inv_mul_cancel_right]⟩
      · have ht : ¬ (t = 0 ∨ t = 1) := by
          intro ht
          simp [code,hs,ht] at h
        simp only [code,hs,ht,ite_false,Option.some.injEq] at h
        cases h
        exact ⟨g * k⁻¹,by rw [smulBar,inv_mul_cancel_right]⟩
    · rintro ⟨h,m⟩
      exact (congrArg q m).symm
  disjoint := by
    have atVertex (g : F) : ∃ U ∈ 𝓝 (vtx g), ∀ h : F, ((h • ·) '' U ∩ U).Nonempty → h = 1 := by
      refine ⟨near g,(nearOpen g).mem_nhds ((nearBar ..).mpr (.inl ⟨rfl,by norm_num⟩)),?_⟩
      rintro h ⟨_,⟨⟨⟨⟨k,b⟩,t⟩⟩,m,rfl⟩,n⟩
      have m := (nearBar g k b t).mp m
      have n := (nearBar g (h*k) b t).mp n
      rcases m with ⟨m,a⟩|⟨m,a⟩ <;> rcases n with ⟨n,c⟩|⟨n,c⟩
      · exact mul_eq_right.mp (n.trans m.symm)
      · linarith
      · linarith
      · rw [mul_assoc] at n
        exact mul_eq_right.mp (n.trans m.symm)
    rintro ⟨⟨⟨g,b⟩,t⟩⟩
    change ∃ U ∈ 𝓝 (bar g b t), _
    by_cases t0 : t = 0
    · subst t; rw [barZero]; exact atVertex _
    by_cases t1 : t = 1
    · subst t; rw [barOne]; exact atVertex _
    refine ⟨inside g b,(insideOpen g b).mem_nhds ((insideBar ..).mpr ⟨rfl,rfl,t0,t1⟩),?_⟩
    rintro h ⟨_,⟨⟨⟨⟨k,c⟩,s⟩⟩,m,rfl⟩,n⟩
    exact mul_eq_right.mp (((insideBar g (h*k) b c s).mp n).1.trans
      ((insideBar g k b c s).mp m).1.symm)

/-! The unfolded graph is a tree: each vertex g ≠ 1 has one edge towards 1,
the one that belongs to the last letter of the reduced word of g. -/

lemma wordMk {l : List (Bool × Bool)} (h : FreeGroup.IsReduced l) : (FreeGroup.mk l).toWord = l := by
  rw [FreeGroup.toWord_mk,h.reduce_eq]

lemma step (g : F) (b : Bool) : (g * e b).toWord = g.toWord ++ [(b,true)] ∨
    g.toWord = (g * e b).toWord ++ [(b,false)] := by
  have red : FreeGroup.IsReduced g.toWord := FreeGroup.isReduced_toWord
  by_cases h : ∃ l, g.toWord = l ++ [(b,false)]
  · right
    obtain ⟨l,hl⟩ := h
    have eq : g * e b = FreeGroup.mk l := by
      rw [← FreeGroup.mk_toWord (x := g),hl,← FreeGroup.mul_mk]
      change FreeGroup.mk l * (e b)⁻¹ * e b = _
      rw [inv_mul_cancel_right]
    rw [eq,wordMk (red.infix ⟨[],[(b,false)],by simp [hl]⟩),hl]
  · left
    have r : FreeGroup.IsReduced (g.toWord ++ [(b,true)]) := by
      apply List.IsChain.append red (List.isChain_singleton _)
      rintro ⟨c,ε⟩ hc _ hd
      simp only [List.head?_cons,Option.mem_some_iff] at hd
      subst hd
      rintro (rfl : c = b)
      cases ε
      · obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp hc
        exact (h ⟨l,hl⟩).elim
      · rfl
    rw [← wordMk r,← FreeGroup.mul_mk,FreeGroup.mk_toWord]
    rfl

abbrev Ed := F × Bool
def up (i : Ed) : Prop := (i.1 * e i.2).toWord = i.1.toWord ++ [(i.2,true)]
def far (i : Ed) : F := if up i then i.1 * e i.2 else i.1
def low (i : Ed) : F := if up i then i.1 else i.1 * e i.2

lemma farWord (i : Ed) : (far i).toWord = (low i).toWord ++ [(i.2,decide (up i))] := by
  by_cases h : up i
  · simp only [far,low,h,ite_true,decide_true]; exact h
  · simp only [far,low,h,ite_false,decide_false]
    exact (step i.1 i.2).resolve_left h

lemma farInj : Function.Injective far := by
  intro i j h
  have w := (farWord i).symm.trans ((congrArg _ h).trans (farWord j))
  obtain ⟨a,b⟩ := List.append_inj' w rfl
  have l := FreeGroup.toWord_injective a
  simp only [List.cons.injEq,Prod.mk.injEq,and_true,decide_eq_decide] at b
  refine Prod.ext ?_ b.1
  by_cases u : up i
  · simpa only [low,u,b.2.mp u,ite_true] using l
  · simpa only [far,u,mt b.2.mpr u,ite_false] using h

lemma farOnto (g : F) (hg : g ≠ 1) : ∃ i, far i = g := by
  have red : FreeGroup.IsReduced g.toWord := FreeGroup.isReduced_toWord
  rcases List.eq_nil_or_concat g.toWord with h|⟨l,⟨b,ε⟩,h⟩
  · exact (hg (FreeGroup.toWord_eq_nil_iff.mp h)).elim
  rw [List.concat_eq_append] at h
  have lr : (FreeGroup.mk l).toWord = l := wordMk (red.infix ⟨[],[(b,ε)],by simp [h]⟩)
  have eq : g = FreeGroup.mk l * FreeGroup.mk [(b,ε)] := by
    rw [FreeGroup.mul_mk,← h,FreeGroup.mk_toWord]
  cases ε
  · refine ⟨(g,b),?_⟩
    have m : g * e b = FreeGroup.mk l := by
      rw [eq]; change FreeGroup.mk l * (e b)⁻¹ * e b = _; rw [inv_mul_cancel_right]
    have u : ¬ up (g,b) := by
      intro u
      have := congrArg List.length (show (g * e b).toWord = _ from u)
      rw [m,lr,h] at this
      simp at this
    simp only [far,u,ite_false]
  · refine ⟨(FreeGroup.mk l,b),?_⟩
    have u : up (FreeGroup.mk l,b) := by
      change (FreeGroup.mk l * e b).toWord = (FreeGroup.mk l).toWord ++ _
      rw [lr,← h,eq]; rfl
    simp only [far,u,ite_true]
    exact eq.symm

def pick : Option Ed → F
  | none => 1
  | some i => far i

def names : Option Ed ≃ F := Equiv.ofBijective pick (by
  have ne (i : Ed) : far i ≠ 1 := by
    intro h
    have := farWord i
    rw [h,FreeGroup.toWord_one] at this
    simp at this
  constructor
  · rintro (_|i) (_|j) h
    · rfl
    · exact (ne j h.symm).elim
    · exact (ne i h).elim
    · exact congrArg some (farInj h)
  · intro g
    by_cases h : g = 1
    · exact ⟨none,h.symm⟩
    · obtain ⟨i,hi⟩ := farOnto g h
      exact ⟨some i,hi⟩)

def turn (i : Ed) (t : I) : I := if up i then t else unitInterval.symm t
lemma turnCont (i : Ed) : Continuous (turn i) := by
  by_cases h : up i
  · rw [show turn i = id by ext t; simp [turn,h]]; exact continuous_id
  · rw [show turn i = unitInterval.symm by ext t; simp [turn,h]]
    exact unitInterval.continuous_symm
lemma turnTwice (i : Ed) (t : I) : turn i (turn i t) = t := by
  by_cases h : up i <;> simp [turn,h]
lemma turnMid (i : Ed) (t : I) (a : t ≠ 0) (b : t ≠ 1) : turn i t ≠ 0 ∧ turn i t ≠ 1 := by
  by_cases h : up i
  · simp [turn,h,a,b]
  · simp only [turn,h,ite_false]
    exact ⟨fun h => b (by simpa using congrArg unitInterval.symm h),
      fun h => a (by simpa using congrArg unitInterval.symm h)⟩

/-- top.coverings.graph-free.proof step 2: the unfolded graph in rooted coordinates. -/
def rooted : Tree.Rooted Y Ed where
  cell := Quotient.lift (fun z => Sum.map names.symm Sigma.fst (name z))
    fun _ _ h => congrArg _ h
  edge i t := bar i.1 i.2 (turn i t)
  interior i t a b := by
    change Sum.map _ _ (name _) = _
    rw [nameMid _ _ (turnMid i t a b).1 (turnMid i t a b).2]
    rfl
  embedded i s hs t ht h := by
    simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] at hs
    rcases nameEq ((barEq ..).mp h) with h|⟨h,_⟩
    · have h := congrArg (turn i) (eq_of_heq (Sigma.mk.inj h).2)
      rwa [turnTwice,turnTwice] at h
    · exact (h.elim (turnMid i s hs.1 hs.2).1 (turnMid i s hs.1 hs.2).2).elim
  closed s h := by
    rw [← isOpen_compl_iff,openY]
    intro g b
    have o := ((h (g,b)).preimage (turnCont (g,b))).isOpen_compl
    convert o using 1
    ext t
    change _ ↔ ¬ bar g b (turn (g,b) (turn (g,b) t)) ∈ s
    rw [turnTwice]
    rfl
  vertex v := vtx (names v)
  label v := by
    change Sum.map _ _ (name _) = _
    rw [nameZero]
    exact congrArg Sum.inl (names.symm_apply_apply v)
  vertices := by
    rintro ⟨⟨⟨g,b⟩,t⟩⟩ v h
    change Sum.map _ _ (name _) = _ at h
    change bar g b t = _
    by_cases t0 : t = 0
    · subst t
      rw [nameZero] at h
      rw [barZero,← names.symm_apply_eq.mp (Sum.inl.inj h)]
    by_cases t1 : t = 1
    · subst t
      rw [nameOne] at h
      rw [barOne,← names.symm_apply_eq.mp (Sum.inl.inj h)]
    rw [nameMid _ _ t0 t1] at h
    contradiction
  edges := by
    rintro ⟨⟨⟨g,b⟩,t⟩⟩ i h
    change Sum.map _ _ (name _) = _ at h
    by_cases t0 : t = 0
    · subst t; rw [nameZero] at h; contradiction
    by_cases t1 : t = 1
    · subst t; rw [nameOne] at h; contradiction
    rw [nameMid _ _ t0 t1] at h
    obtain rfl := Sum.inr.inj h
    exact ⟨turn (g,b) t,by change bar g b (turn _ (turn _ t)) = bar g b t; rw [turnTwice]⟩
  parent i := names.symm (low i)
  start i := by
    rw [Equiv.apply_symm_apply]
    by_cases h : up i <;> simp [turn,low,h,barZero,barOne]
  finish i := by
    change _ = vtx (far i)
    by_cases h : up i <;> simp [turn,far,h,barZero,barOne]
  depth v := (names v).toWord.length
  closer i := by
    change _ < (far i).toWord.length
    rw [Equiv.apply_symm_apply,farWord]
    simp
  cont i := (barCont ..).comp (turnCont i)

instance : SimplyConnectedSpace Y := rooted.simplyConnected

/-! The fundamental group and the hypotheses of the classification. -/

instance : PathConnectedSpace X :=
  quotient.surjective.pathConnectedSpace quotient.continuous
instance : LocallyPathConnectedSpace X := by
  have : LocallyPathConnectedSpace I := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  infer_instance

/-- A small loop lifts to a loop in the simply connected space, so it contracts. -/
theorem semi : Classification.Semi X := by
  intro x
  have cov := quotient.isCoveringMap
  have contract : ∀ (y : X) (z : Y) (_ : q z = y) (γ : Path y y) (δ : Path z z),
      (∀ t, q (δ t) = γ t) → γ.Homotopic (.refl y) := by
    rintro _ z rfl γ δ h
    have H := (SimplyConnectedSpace.paths_homotopic δ (.refl z)).map ⟨q,cov.continuous⟩
    have eq : δ.map cov.continuous = γ := by ext1; exact funext h
    exact eq ▸ H
  obtain ⟨z,hz⟩ := quotient.surjective x
  have : Nonempty ↥(q ⁻¹' {x}) := ⟨⟨z,hz⟩⟩
  have := (cov x).discreteTopology_fiber
  let T := (cov x).toTrivialization
  refine ⟨T.baseSet,T.open_baseSet.mem_nhds (cov x).mem_toTrivialization_baseSet,?_⟩
  intro y γ sub
  let s (y : X) : Y := T.invFun (y,⟨z,hz⟩)
  have mem (t : I) : γ t ∈ T.baseSet := sub (mem_range_self t)
  have cont : Continuous fun t => s (γ t) := T.continuousOn_invFun.comp_continuous
    (by fun_prop) fun t => by rw [T.target_eq]; exact ⟨mem t,trivial⟩
  have down (t : I) : q (s (γ t)) = γ t := T.proj_symm_apply' (mem t)
  exact contract y (s y) (by simpa using down 0) γ
    ⟨⟨_,cont⟩,congrArg s γ.source,congrArg s γ.target⟩ down

/-- top.coverings.graph-free for the figure eight: the fundamental group is free, and the
two edges a and b, as loops, form a free basis. -/
theorem free : ∃ ψ : FundamentalGroup X point ≃* F,
    ∀ b, ψ (fromPath (.mk (loop b))) = e b := by
  let v : ↥(q ⁻¹' {point}) := ⟨vtx 1,rfl⟩
  let flip : F →* F := FreeGroup.lift fun b => (e b)⁻¹
  have two : flip.comp flip = MonoidHom.id F := by
    ext b; simp [flip]
  let ρ : F ≃* F := MonoidHom.toMulEquiv flip flip two two
  let ι := quotient.fundamentalGroupEquiv v
  refine ⟨(ι.trans (MulEquiv.inv' F).symm).trans ρ,fun b => ?_⟩
  let lift : C(I,Y) := ⟨bar 1 b,barCont 1 b⟩
  have h : ι (fromPath (.mk (loop b))) = MulOpposite.op (e b) :=
    quotient.fundamentalGroupToMulOpposite_apply_mk_eq (Γ := lift) rfl (barZero ..)
      ((barOne ..).trans (by rw [smulVtx,one_mul,mul_one]))
  change flip ((MulEquiv.inv' F).symm (ι _)) = _
  rw [h]
  change flip (e b)⁻¹ = _
  simp [flip]

end
end Arche.Lessons.Coverings.FigureEightSpace
