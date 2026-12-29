import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Uniform
import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Glue

namespace Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Longest
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open Arche.Lessons.Contractions.Gronwall
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a c s t : ℝ} {b ω : WithTop ℝ} {U K : Set E} {F : ℝ × E → E} {p : E}
  {x y : ℝ → E} {S : Set ℝ}

/-- Times reached by solutions on closed intervals. Restriction gives
every time in every admissible domain, including the initial point. -/
def reached (F : ℝ × E → E) (U : Set E) (a : ℝ) (b : WithTop ℝ) (p : E) : Set ℝ :=
  {t | t ∈ span a b ∧ ∃ x, Solves F U (Icc a t) x ∧ x a = p}

omit [FiniteDimensional ℝ E] in
lemma initialSegment (ex : c ∈ reached F U a b p) (ht : t ∈ Icc a c) :
    t ∈ reached F U a b p := by
  obtain ⟨hc,x,hx,e⟩ := ex
  exact ⟨toSpan hc.2 ht,x,hx.mono (Icc_subset_Icc_right ht.2),e⟩

lemma further (h : Law a b U F) (e : c ∈ reached F U a b p) :
    ∃ t ∈ reached F U a b p, c < t := by
  obtain ⟨hc,x,hx,eq⟩ := e
  obtain ⟨t,ct,tb,y,hy,ey⟩ := Uniform.localStart h hc (hx.maps (right_mem_Icc.mpr hc.1))
  obtain ⟨z,hz,zx,_⟩ := Glue.splice hc.1 ct.le hx hy ey
  exact ⟨t,⟨⟨hc.1.trans ct.le,tb⟩,z,hz,(zx (left_mem_Icc.mpr hc.1)).trans eq⟩,ct⟩

lemma interval (h : Law a b U F) (hp : p ∈ U) :
    ∃ ω : WithTop ℝ, (a : WithTop ℝ) < ω ∧ ω ≤ b ∧ reached F U a b p = span a ω := by
  let D := reached F U a b p
  let T : Set (WithTop ℝ) := (fun t : ℝ => (t : WithTop ℝ)) '' D
  obtain ⟨t,at',tb,x,hx,x0⟩ := Uniform.localStart h ⟨le_rfl,h.start⟩ hp
  have tD : t ∈ D := ⟨⟨at'.le,tb⟩,x,hx,x0⟩
  have tT : (t : WithTop ℝ) ∈ T := ⟨t,tD,rfl⟩
  have bd : b ∈ upperBounds T := by
    rintro _ ⟨s,hs,rfl⟩
    exact hs.1.2.le
  have ub : BddAbove T := ⟨b,bd⟩
  have ne : T.Nonempty := ⟨_,tT⟩
  refine ⟨sSup T,(WithTop.coe_lt_coe.mpr at').trans_le (le_csSup ub tT),csSup_le ne bd,?_⟩
  ext s
  constructor
  · intro hs
    obtain ⟨r,hr,sr⟩ := further h hs
    exact ⟨hs.1.1,(WithTop.coe_lt_coe.mpr sr).trans_le (le_csSup ub ⟨r,hr,rfl⟩)⟩
  · intro hs
    obtain ⟨_,⟨r,hr,rfl⟩,sr⟩ := exists_lt_of_lt_csSup ne hs.2
    exact initialSegment hr ⟨hs.1,(WithTop.coe_lt_coe.mp sr).le⟩

/-- Step 3. Choose the value at each reachable time from a solution up to
that time. Uniqueness makes these choices agree on every overlap. -/
theorem longest (h : Law a b U F) (hp : p ∈ U) : ∃ ω x, Maximal F U a b p ω x := by
  classical
  obtain ⟨ω,aw,wb,eq⟩ := interval h hp
  have witnesses (t : ℝ) (ht : t ∈ span a ω) : ∃ y, Solves F U (Icc a t) y ∧ y a = p :=
    (show t ∈ reached F U a b p from eq.symm ▸ ht).2
  choose! Y valid base using witnesses
  let x := fun t => Y t t
  have agree {t} (ht : t ∈ span a b) {y} (hy : Solves F U (Icc a t) y) (e : y a = p) :
      EqOn x y (Icc a t) := by
    intro s hs
    have ms : s ∈ span a b := toSpan ht.2 hs
    have sw : s ∈ span a ω := eq ▸ (show s ∈ reached F U a b p from
      ⟨ms,y,hy.mono (Icc_subset_Icc_right hs.2),e⟩)
    exact Uniform.unique h hs.1 ms.2 (valid s sw) (hy.mono (Icc_subset_Icc_right hs.2))
      ((base s sw).trans e.symm) (right_mem_Icc.mpr hs.1)
  have st := starts aw wb
  refine ⟨ω,x,aw,wb,⟨?_,?_⟩,base a st.left,?_⟩
  · exact fun t ht => (valid t ht).maps (right_mem_Icc.mpr ht.1)
  · intro t ht
    obtain ⟨u,tu,uw⟩ := later ht.2
    have hu : u ∈ span a ω := ⟨ht.1.trans tu.le,uw⟩
    have e := agree (st.sub hu) (valid u hu) (base u hu)
    have d := (Glue.congrSol (valid u hu) e).deriv t ⟨ht.1,tu.le⟩
    refine d.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds tu)]
      with s hs hs'
    exact ⟨hs.1, le_of_lt hs'⟩
  · intro S y domain hy e
    have sol (t) (ht : t ∈ S) := hy.mono (domain.interval.out domain.left ht)
    constructor
    · intro t ht
      rw [← eq]
      exact ⟨domain.sub ht,y,sol t ht,e⟩
    · intro t ht
      exact (agree (domain.sub ht) (sol t ht) e (right_mem_Icc.mpr (domain.sub ht).1)).symm

omit [FiniteDimensional ℝ E] in
lemma endpoint_le {v : WithTop ℝ} (aw : (a : WithTop ℝ) < ω)
    (sub : span a ω ⊆ span a v) : ω ≤ v := by
  by_contra! h
  obtain ⟨t,rfl,tw⟩ := WithTop.lt_iff_exists_coe.mp h
  have at' := (sub (show a ∈ span a ω from ⟨le_rfl,aw⟩)).2
  exact lt_irrefl _ (sub (show t ∈ span a ω from ⟨(WithTop.coe_lt_coe.mp at').le,tw⟩)).2

omit [FiniteDimensional ℝ E] in
theorem only {v : WithTop ℝ} (m : Maximal F U a b p ω x) (n : Maximal F U a b p v y) :
    ω = v ∧ EqOn y x (span a ω) := by
  have l := n.restrict _ _ (starts m.pos m.le) m.sol m.initial
  have r := m.restrict _ _ (starts n.pos n.le) n.sol n.initial
  exact ⟨le_antisymm (endpoint_le m.pos l.1) (endpoint_le n.pos r.1),l.2.symm⟩
end
end Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Longest

