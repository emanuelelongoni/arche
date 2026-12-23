import Arche.Lessons.SimplicialCohomology.CircleMaps

/-! A map `|K| → ℝ/ℤ` is homotopic to a constant if and only if its class is 0: the lifts on the
simplices fit together. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.CircleLifts
open Finset Arche.Lessons.Simplicial.Chains Shared CupFormula CircleMaps
open Arche.Lessons.Morse.Space (space memSpace)
open Arche.Lessons.Morse.TreeSpace (sameClass)
open Arche.Lessons.Simplicial.Components (Vertex edge)

local notation "I" => unitInterval

variable {V : Type} [Fintype V] [LinearOrder V] {K : Complex V}

section cls
/-- The class of `a`, for one choice of the numbers `g(v)`. -/
def cls (f : C(space K, S1)) : (chains ℤ K).HC 1 :=
  Cx.ccl ⟨(describes_exists (exists_chosen f).choose_spec).choose,
    describes_cocycle (exists_chosen f).choose_spec
      (describes_exists (exists_chosen f).choose_spec).choose_spec⟩

/-- Step 1. The class depends only on `f`. -/
lemma cls_eq {f : C(space K, S1)} {g : Vertex K → ℝ} {a : (chains ℤ K).Co 1} (hg : Chosen f g)
    (h : Describes f g a) : cls f = Cx.ccl ⟨a, describes_cocycle hg h⟩ :=
  (Cx.ccl_eq _ _).mpr (change_g (exists_chosen f).choose_spec hg
    (describes_exists (exists_chosen f).choose_spec).choose_spec h)

lemma cls_add (f f' : C(space K, S1)) : cls (f + f') = cls f + cls f' := by
  obtain ⟨g, hg⟩ := exists_chosen f
  obtain ⟨g', hg'⟩ := exists_chosen f'
  obtain ⟨a, h⟩ := describes_exists hg
  obtain ⟨a', h'⟩ := describes_exists hg'
  obtain ⟨p, q⟩ := describes_add hg hg' h h'
  rw [cls_eq hg h, cls_eq hg' h', cls_eq p q]; rfl

/-- Sums of maps go to sums of classes. -/
def clsHom : C(space K, S1) →+ (chains ℤ K).HC 1 := AddMonoidHom.mk' cls cls_add
end cls

section glue
variable (K) in
/-- The vertices of the smallest simplex that contains `x`. -/
def supp (x : space K) : Finset V := univ.filter fun v => x.val v ≠ 0

omit [LinearOrder V] in
lemma supp_sub {x : space K} {σ : Finset V} (h : x ∈ face K σ) : supp K x ⊆ σ := fun v hv => by
  by_contra n
  exact (mem_filter.mp hv).2 (h v n)
omit [LinearOrder V] in
lemma supp_face (x : space K) : x ∈ face K (supp K x) := fun v hv => by
  by_contra n
  exact hv (mem_filter.mpr ⟨mem_univ _, n⟩)
omit [LinearOrder V] in
lemma supp_mem (x : space K) : supp K x ∈ K.faces := by
  obtain ⟨_, _, s, hs, h⟩ := memSpace.mp x.property
  exact K.down hs (supp_sub h)
omit [LinearOrder V] in
lemma supp_ne (x : space K) : (supp K x).Nonempty := by
  by_contra n
  have e := (memSpace.mp x.property).2.1
  rw [sum_eq_zero fun v _ => supp_face x v (by rw [not_nonempty_iff_eq_empty.mp n]; simp)] at e
  exact zero_ne_one e

omit [LinearOrder V] in
lemma face_closed (σ : Finset V) : IsClosed (face K σ) := by
  have e : face K σ = ⋂ v, ⋂ (_ : v ∉ σ), {x : space K | x.val v = 0} := by ext x; simp [face]
  rw [e]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply v).comp continuous_subtypeVal) continuous_const

omit [LinearOrder V] in
/-- A function on `|K|` is continuous if it is continuous on each simplex. -/
lemma glue {Y : Type} [TopologicalSpace Y] {F : space K → Y}
    (h : ∀ σ ∈ K.faces, ContinuousOn F (face K σ)) : Continuous F := by
  refine LocallyFinite.continuous (f := fun σ : K.faces => face K σ.val)
    (locallyFinite_of_finite _) ?_ (fun σ => face_closed _) fun σ => h _ σ.property
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨⟨_, supp_mem x⟩, supp_face x⟩

/-- If `a = 0`, the lifts on the simplices with the values `g(w)` at the vertices agree on common
faces and form a continuous lift on `|K|`. -/
lemma global {f : C(space K, S1)} {g : Vertex K → ℝ} (hg : Chosen f g) (h : Describes f g 0) :
    ∃ F : C(space K, ℝ), ∀ x, (F x : S1) = f x := by
  have ex : ∀ σ : Finset V, ∃ L : space K → ℝ, σ ∈ K.faces → IsLift f σ L ∧
      ∀ w : Vertex K, w.val ∈ σ → L (corner w) = g w := by
    intro σ
    by_cases hσ : σ ∈ K.faces
    · rcases σ.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · have none : ∀ x : space K, x ∉ face K ∅ := fun x hx => by
          simpa using (supp_ne x).mono (supp_sub hx)
        exact ⟨0, fun _ => ⟨⟨continuousOn_const, fun x hx => (none x hx).elim⟩, by simp⟩⟩
      · let u : Vertex K := ⟨v, K.down hσ (singleton_subset_iff.mpr hv)⟩
        obtain ⟨L, hL, e⟩ := lift f hσ u hv (g u) (hg u)
        refine ⟨L, fun _ => ⟨hL, fun w hw => ?_⟩⟩
        have sub : [u.val, w.val].toFinset ⊆ σ := by
          intro t; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_insert,
            mem_singleton]
          rintro (rfl | rfl) <;> assumption
        have := h u w (K.down hσ sub) L (hL.mono sub)
        rw [LinearMap.zero_apply, Int.cast_zero, e] at this
        linarith
    · exact ⟨0, fun h => (hσ h).elim⟩
  choose L hL using ex
  -- the value at `x` can be computed with each simplex that contains `x`
  have agree : ∀ σ ∈ K.faces, ∀ x ∈ face K σ, L (supp K x) x = L σ x := by
    intro σ hσ x hx
    obtain ⟨w, hw⟩ := supp_ne x
    let u : Vertex K := ⟨w, K.down (supp_mem x) (singleton_subset_iff.mpr hw)⟩
    have := constant (supp_mem x) (hL _ (supp_mem x)).1 ((hL σ hσ).1.mono (supp_sub hx))
      (supp_face x) (corner_mem (v := u) hw)
    rw [(hL _ (supp_mem x)).2 u hw, (hL σ hσ).2 u (supp_sub hx hw), sub_self] at this
    exact sub_eq_zero.mp this
  refine ⟨⟨fun x => L (supp K x) x, glue fun σ hσ => ?_⟩, fun x => ?_⟩
  · exact (hL σ hσ).1.1.congr fun x hx => agree σ hσ x hx
  · exact (hL _ (supp_mem x)).1.2 x (supp_face x)

/-- Step 2. If the class is 0, `f` is homotopic to a constant: `s f̃ + ℤ` is a homotopy. -/
lemma contract {f : C(space K, S1)} (h : cls f = 0) : (0 : C(space K, S1)).Homotopic f := by
  obtain ⟨g, hg⟩ := exists_chosen f
  obtain ⟨a, ha⟩ := describes_exists hg
  rw [cls_eq hg ha] at h
  obtain ⟨u, hu⟩ := Cx.mem_BC.mp ((Cx.ccl_zero _).mp h)
  change (chains ℤ K).δ 0 u = a at hu
  -- replace `g` by `g + u`
  let n : Vertex K → ℤ := fun v => u (sx ℤ [v.val] rfl (by simpa using v.property))
  have hg' : Chosen f fun v => g v + n v := fun v => by
    rw [← hg v]
    exact sameClass.mpr ⟨n v, by ring⟩
  have h0 : Describes f (fun v => g v + n v) 0 := by
    intro p q hK L hL
    have e := ha p q hK L hL
    rw [← hu, δ_edge] at e
    push_cast at e
    change (u (sx ℤ [q.val] _ _) : ℝ) - (u (sx ℤ [p.val] _ _) : ℝ) = _ at e
    rw [LinearMap.zero_apply, Int.cast_zero]
    change 0 = L (corner q) - L (corner p) - ((g q + (u (sx ℤ [q.val] _ _) : ℝ)) -
      (g p + (u (sx ℤ [p.val] _ _) : ℝ)))
    linarith
  obtain ⟨F, hF⟩ := global hg' h0
  have cont : Continuous ((↑) : ℝ → S1) := AddCircle.continuous_mk' 1
  exact ⟨{ toFun := fun z => ((z.1.val * F z.2 : ℝ) : S1)
           continuous_toFun := cont.comp (by fun_prop)
           map_zero_left := fun x => by simp
           map_one_left := fun x => by simp [hF] }⟩

/-- Step 2. If `f` is homotopic to a constant, the homotopy lifts to `ℝ`, so `f` has a real lift on
`|K|`, and its class is 0. -/
lemma lifted {f : C(space K, S1)} {c : S1} (h : (ContinuousMap.const (space K) c).Homotopic f) :
    cls f = 0 := by
  obtain ⟨H⟩ := h
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨G, ⟨pG, _⟩, _⟩ := Arche.Lessons.Coverings.HomotopyLifting.lift
    (AddCircle.isCoveringMap_coe (1 : ℝ)) H.toContinuousMap (.const _ r) fun x =>
      (show (r : S1) = c from hr).trans (H.map_zero_left x).symm
  have hF : ∀ x, (G (1, x) : S1) = f x := fun x => (congrFun pG (1, x)).trans (H.map_one_left x)
  have hg : Chosen f fun v => G (1, corner v) := fun v => hF _
  have h0 : Describes f (fun v => G (1, corner v)) 0 := describes_of fun u v hK =>
    ⟨fun x => G (1, x), ⟨Continuous.continuousOn (by fun_prop), fun x _ => hF x⟩, by simp⟩
  rw [cls_eq hg h0]
  exact (Cx.ccl_zero _).mpr (Submodule.zero_mem _)

omit [LinearOrder V] in
/-- A homotopy of maps to the circle remains one after adding a map. -/
lemma shift {f f' : C(space K, S1)} (h : f.Homotopic f') (k : C(space K, S1)) :
    (f + k).Homotopic (f' + k) := by
  obtain ⟨H⟩ := h
  exact ⟨{ toFun := fun z => H z + k z.2
           continuous_toFun := by fun_prop
           map_zero_left := fun x => by simp
           map_one_left := fun x => by simp }⟩

/-- Step 2. Two maps are homotopic if and only if their classes agree. -/
theorem homotopic_iff (f f' : C(space K, S1)) : f.Homotopic f' ↔ cls f = cls f' := by
  have sub : cls (f' - f) = cls f' - cls f := map_sub (clsHom (K := K)) f' f
  constructor
  · intro h
    have := shift h (-f)
    rw [add_neg_cancel, ← sub_eq_add_neg] at this
    have := lifted (c := 0) this
    rw [sub, sub_eq_zero] at this
    exact this.symm
  · intro h
    have := shift (contract (f := f' - f) (by rw [sub, h, sub_self])) f
    rwa [zero_add, sub_add_cancel] at this
end glue
end Arche.Lessons.SimplicialCohomology.CircleLifts
