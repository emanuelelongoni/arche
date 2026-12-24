import Mathlib
open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u v w t
namespace Arche.Lessons.Adjunctions.Filtered
open IsFiltered
set_option backward.isDefEq.respectTransparency false
variable {I : Type u} [SmallCategory I] [IsFiltered I]

-- Step 1. Reduce the equivalence closure of the generating relations to spans.
def meet (Y : I ⥤ Type u) (x y : Σ i, Y.obj i) : Prop :=
  ∃ (k : I) (f : x.1 ⟶ k) (g : y.1 ⟶ k), Y.map f x.2 = Y.map g y.2

lemma joinSpans (Y : I ⥤ Type u) {x y z : Σ i, Y.obj i}
    (h : meet Y x y) (l : meet Y y z) : meet Y x z := by
  obtain ⟨k, a, b, e⟩ := h
  obtain ⟨m, c, d, q⟩ := l
  let p := leftToMax k m
  let r := rightToMax k m
  let w := coeqHom (b ≫ p) (c ≫ r)
  have he : b ≫ p ≫ w = c ≫ r ≫ w := by
    simpa only [Category.assoc] using coeq_condition (b ≫ p) (c ≫ r)
  refine ⟨_, a ≫ p ≫ w, d ≫ r ≫ w, ?_⟩
  calc
    _ = Y.map (b ≫ p ≫ w) y.2 := by simp only [Y.map_comp, types_comp_apply, e]
    _ = Y.map (c ≫ r ≫ w) y.2 := by rw [he]
    _ = _ := by simp only [Y.map_comp, types_comp_apply, q]

lemma reduceRel (Y : I ⥤ Type u) {x y : Σ i, Y.obj i}
    (h : Relation.EqvGen Y.ColimitTypeRel x y) : meet Y x y := by
  induction h with
  | rel x y h =>
    obtain ⟨f,h⟩ := h
    exact ⟨_, f, 𝟙 _, by simpa using h.symm⟩
  | refl x => exact ⟨_, 𝟙 _, 𝟙 _, rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨k,f,g,h⟩ := ih
    exact ⟨k,g,f,h.symm⟩
  | trans _ _ _ _ _ a b => exact joinSpans Y a b

lemma equality (Y : I ⥤ Type u) {i j : I} (x : Y.obj i) (y : Y.obj j) :
    colimit.ι Y i x = colimit.ι Y j y ↔
      ∃ (k : I) (f : i ⟶ k) (g : j ⟶ k), Y.map f x = Y.map g y := by
  constructor
  · exact fun h => reduceRel Y (Types.colimit_eq h)
  · rintro ⟨k,f,g,h⟩
    exact (Types.colimit_sound f h).trans (Types.colimit_sound g rfl).symm

-- Step 2. Add one equation at a time, keeping the previous equalities.
lemma together {R : Type*} [Finite R] (Y : R → I ⥤ Type u) (i : I)
    (x y : ∀ r, (Y r).obj i)
    (h : ∀ r, colimit.ι (Y r) i (x r) = colimit.ι (Y r) i (y r)) :
    ∃ (k : I) (w : i ⟶ k), ∀ r, (Y r).map w (x r) = (Y r).map w (y r) := by
  classical
  let _ := Fintype.ofFinite R
  suffices ∀ s : Finset R, ∃ (k : I) (w : i ⟶ k),
      ∀ r ∈ s, (Y r).map w (x r) = (Y r).map w (y r) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨i, 𝟙 _, by simp⟩
  | @insert r s _ ih =>
    obtain ⟨k,w,hw⟩ := ih
    obtain ⟨j,f,g,e⟩ := (equality _ _ _).mp (h r)
    let p := coeqHom f g
    have ep : (Y r).map (f ≫ p) (x r) = (Y r).map (f ≫ p) (y r) := by
      conv_rhs => rw [show f ≫ p = g ≫ p from coeq_condition f g]
      simp only [Functor.map_comp, types_comp_apply, e]
    obtain ⟨m,a,b,q⟩ := IsFiltered.span w (f ≫ p)
    refine ⟨m,w ≫ a, ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · rw [q, Functor.map_comp]
      exact congrArg (fun z => (Y t).map b z) ep
    · rw [Functor.map_comp]
      exact congrArg (fun z => (Y t).map a z) (hw t ht)

lemma common {R : Type*} [Finite R] (Y : R → I ⥤ Type u)
    (z : ∀ r, colimit (Y r)) :
    ∃ (i : I) (x : ∀ r, (Y r).obj i), ∀ r, colimit.ι (Y r) i (x r) = z r := by
  classical
  let _ := Fintype.ofFinite R
  choose j y hy using fun r => Types.jointly_surjective' (z r)
  let O := Finset.univ.image j
  let f (r : R) := toSup O ∅ (X := j r) (by simp [O])
  exact ⟨_, fun r => (Y r).map (f r) (y r),
    fun r => (Types.colimit_sound (f r) rfl).symm.trans (hy r)⟩

variable {J : Type u} [SmallCategory J] [FinCategory J]
  (X : I ⥤ J ⥤ Type u)
  (c : colimit (X ⋙ lim) ⟶ limit (X.flip ⋙ colim))
  (hc : ∀ i j (x : limit (X.obj i)),
    limit.π (X.flip ⋙ colim) j (c (colimit.ι (X ⋙ lim) i x)) =
    colimit.ι (X.flip.obj j) i (limit.π (X.obj i) j x))

include hc in
lemma injective : Function.Injective c := by
  intro a b h
  obtain ⟨i,x,hx⟩ := common (fun _ : Bool => X ⋙ lim) (fun t => if t then a else b)
  have ha := hx true
  have hb := hx false
  change colimit.ι (X ⋙ lim) i (x true) = a at ha
  change colimit.ι (X ⋙ lim) i (x false) = b at hb
  rw [← ha, ← hb] at h ⊢
  obtain ⟨k,w,hw⟩ := together X.flip.obj i
    (fun j => limit.π (X.obj i) j (x true)) (fun j => limit.π (X.obj i) j (x false))
    (fun j => by rw [← hc, ← hc, h])
  apply (equality _ _ _).mpr
  refine ⟨k,w,w, Types.limit_ext (X.obj k) _ _ ?_⟩
  intro j
  exact (ConcreteCategory.congr_hom (limMap_π (X.map w) j) (x true)).trans
    ((hw j).trans (ConcreteCategory.congr_hom (limMap_π (X.map w) j) (x false)).symm)

include hc in
lemma surjective : Function.Surjective c := by
  intro z
  obtain ⟨i,x,hx⟩ := common X.flip.obj (fun j => limit.π (X.flip ⋙ colim) j z)
  let R := Σ j l : J, j ⟶ l
  have eqs (r : R) :
      colimit.ι (X.flip.obj r.2.1) i ((X.obj i).map r.2.2 (x r.1)) =
      colimit.ι (X.flip.obj r.2.1) i (x r.2.1) := by
    obtain ⟨j,l,e⟩ := r
    change colimit.ι (X.flip.obj l) i ((X.obj i).map e (x j)) = colimit.ι (X.flip.obj l) i (x l)
    rw [hx]
    exact (ConcreteCategory.congr_hom (ι_colimMap (X.flip.map e) i) (x j)).symm.trans
      ((congrArg (fun y => colimMap (X.flip.map e) y) (hx j)).trans
        (ConcreteCategory.congr_hom (limit.w (X.flip ⋙ colim) e) z))
  obtain ⟨k,w,hw⟩ := together (fun r : R => X.flip.obj r.2.1) i
    (fun r => (X.obj i).map r.2.2 (x r.1)) (fun r => x r.2.1) eqs
  let y (j : J) := (X.map w).app j (x j)
  have hy (j l : J) (e : j ⟶ l) : (X.obj k).map e (y j) = y l :=
    ((X.map w).naturality_apply e (x j)).symm.trans (hw ⟨j,l,e⟩)
  refine ⟨colimit.ι (X ⋙ lim) k (Types.Limit.mk (X.obj k) y hy), Types.limit_ext _ _ _ ?_⟩
  intro j
  rw [hc, Types.Limit.π_mk]
  exact (Types.colimit_sound (F := X.flip.obj j) (x := x j) w rfl).symm.trans (hx j)

/-- cat.adjunction.filtered.proof. Mathlib places the limit index first. -/
theorem filtered (F : J × I ⥤ Type u) :
    Function.Bijective (colimitLimitToLimitColimit F) := by
  let G := Functor.curry.obj (CategoryTheory.Prod.swap I J ⋙ F)
  have h (i : I) (j : J) (x : limit (G.obj i)) :=
    ConcreteCategory.congr_hom (ι_colimitLimitToLimitColimit_π F j i) x
  exact ⟨injective G _ h, surjective G _ h⟩
