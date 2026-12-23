import Mathlib
open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u v w t
namespace Arche.Lessons.Adjunctions.FalseFiltered
set_option backward.isDefEq.respectTransparency false

abbrev segment (i : ℕ) := {n : ℕ // n ≤ i}

def X : ℕ ⥤ Type where
  obj := segment
  map f := ↾fun n => ⟨n.val, n.property.trans (leOfHom f)⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def unionCone : Cocone X where
  pt := ℕ
  ι := {
    app _ := ↾fun n => n.val
    naturality := by intros; rfl }

def unionColimit : IsColimit unionCone := by
  apply Types.FilteredColimit.isColimitOf
  · intro n
    exact ⟨n, ⟨n, le_rfl⟩, rfl⟩
  · intro i j x y h
    exact ⟨max i j, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _),
      Subtype.ext h⟩

def sequences : ℕ ⥤ Type where
  obj i := ℕ → X.obj i
  map f := ↾fun s j => X.map f (s j)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

abbrev bounded := {s : ℕ → ℕ // ∃ i, ∀ j, s j ≤ i}

def boundedCone : Cocone sequences where
  pt := bounded
  ι := {
    app i := ↾fun s => ⟨fun j => (s j).val, i, fun j => (s j).property⟩
    naturality := by intros; rfl }

def boundedColimit : IsColimit boundedCone := by
  apply Types.FilteredColimit.isColimitOf
  · rintro ⟨s, i, hi⟩
    exact ⟨i, fun j => ⟨s j, hi j⟩, rfl⟩
  · intro i j x y h
    refine ⟨max i j, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _), ?_⟩
    exact funext fun n => Subtype.ext (congrFun (congrArg Subtype.val h) n)

def projection (n : ℕ) : sequences ⟶ X where
  app _ := ↾fun s => s n
  naturality := by intros; rfl

def comparison (x : colimit sequences) (n : ℕ) : colimit X :=
  colimMap (projection n) x

def readNat : colimit X ≅ ℕ :=
  (colimit.isColimit X).coconePointUniqueUpToIso unionColimit

def readSeq : colimit sequences ≅ bounded :=
  (colimit.isColimit sequences).coconePointUniqueUpToIso boundedColimit

lemma identify (x : colimit sequences) (n : ℕ) :
    readNat.hom (comparison x n) = (readSeq.hom x).val n := by
  obtain ⟨i, s, rfl⟩ := Types.jointly_surjective' x
  change (colimit.ι sequences i ≫ colimMap (projection n) ≫ readNat.hom) s =
    ((colimit.ι sequences i ≫ readSeq.hom) s).val n
  simp [readNat, readSeq, IsColimit.coconePointUniqueUpToIso]
  rfl

/-- cat.adjunction.false-filtered.witness. The diagonal sequence has no
preimage because every representative has a single bound. -/
theorem witness : IsFiltered ℕ ∧ ¬ Function.Surjective comparison := by
  refine ⟨inferInstance, ?_⟩
  intro h
  obtain ⟨x, hx⟩ := h (fun n => readNat.inv n)
  obtain ⟨i, hi⟩ := (readSeq.hom x).property
  have e := hi (i+1)
  rw [← identify, hx] at e
  have he : readNat.hom (readNat.inv (i+1)) = i+1 := by simp
  exact Nat.not_succ_le_self i (he.ge.trans e)

-- The correction in the witness uses common upper bounds and simultaneous
-- equalization of families of parallel arrows.
section
variable {I J : Type u} [SmallCategory I] [IsFiltered I] (Y : J → I ⥤ Type u)

def products : I ⥤ Type u where
  obj i := ∀ j, (Y j).obj i
  map f := ↾fun x j => (Y j).map f (x j)
  map_id i := by ext x j; simp
  map_comp f g := by ext x j; simp

def proj (j : J) : products Y ⟶ Y j where
  app _ := ↾fun s => s j
  naturality := by intros; rfl

def compareProducts (x : colimit (products Y)) (j : J) := colimMap (proj Y j) x

omit [IsFiltered I] in
lemma coordinate (i : I) (x : (products Y).obj i) (j : J) :
    compareProducts Y (colimit.ι (products Y) i x) j = colimit.ι (Y j) i (x j) :=
  ConcreteCategory.congr_hom (ι_colimMap (proj Y j) i) x

/-- cat.adjunction.false-filtered.witness. The sufficient conditions in
the final remark, expressed for families indexed by J. -/
theorem correction
    (upper : ∀ a : J → I, ∃ k, Nonempty (∀ j, a j ⟶ k))
    (equalize : ∀ (i k : I) (f g : J → (i ⟶ k)),
      ∃ (l : I) (w : k ⟶ l), ∀ j, f j ≫ w = g j ≫ w) :
    Function.Bijective (compareProducts Y) := by
  constructor
  · intro a b h
    obtain ⟨i,x,rfl⟩ := Types.jointly_surjective' a
    obtain ⟨k,y,rfl⟩ := Types.jointly_surjective' b
    have e (j : J) := congrFun h j
    simp only [coordinate, Types.FilteredColimit.colimit_eq_iff] at e
    choose m f g he using e
    obtain ⟨l,⟨p⟩⟩ := upper m
    let r := IsFiltered.leftToMax i k
    let s := IsFiltered.rightToMax i k
    let t := IsFiltered.leftToMax l (IsFiltered.max i k)
    let v := IsFiltered.rightToMax l (IsFiltered.max i k)
    obtain ⟨n,w,hw⟩ := equalize i _ (fun j => f j ≫ p j ≫ t) (fun _ => r ≫ v)
    obtain ⟨o,u,hu⟩ := equalize k n (fun j => (g j ≫ p j ≫ t) ≫ w)
      (fun _ => (s ≫ v) ≫ w)
    apply (Types.FilteredColimit.colimit_eq_iff _).mpr
    refine ⟨o, ((r ≫ v) ≫ w) ≫ u, ((s ≫ v) ≫ w) ≫ u, ?_⟩
    funext j
    change (Y j).map (((r ≫ v) ≫ w) ≫ u) (x j) =
      (Y j).map (((s ≫ v) ≫ w) ≫ u) (y j)
    rw [← hw j, ← hu j]
    simp only [Functor.map_comp, types_comp_apply, he j]
  · intro z
    choose i x hx using fun j => Types.jointly_surjective' (z j)
    obtain ⟨k,⟨p⟩⟩ := upper i
    refine ⟨colimit.ι (products Y) k (fun j => (Y j).map (p j) (x j)), ?_⟩
    funext j
    rw [coordinate]
    exact (Types.colimit_sound (p j) rfl).symm.trans (hx j)

lemma finiteCorrection [Finite J] : Function.Bijective (compareProducts Y) := by
  classical
  let _ := Fintype.ofFinite J
  apply correction
  · intro a
    let O := Finset.univ.image a
    exact ⟨IsFiltered.sup O ∅, ⟨fun j => IsFiltered.toSup O ∅ (by simp [O])⟩⟩
  · intro i k f g
    suffices ∀ S : Finset J, ∃ (l : I) (w : k ⟶ l), ∀ j ∈ S, f j ≫ w = g j ≫ w by
      simpa using this Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨k, 𝟙 _, by simp⟩
    | @insert j S _ ih =>
      obtain ⟨l,w,hw⟩ := ih
      refine ⟨_, w ≫ IsFiltered.coeqHom (f j ≫ w) (g j ≫ w), ?_⟩
      intro r hr
      rw [← Category.assoc, ← Category.assoc]
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact IsFiltered.coeq_condition _ _
      · rw [hw r hr]
end
