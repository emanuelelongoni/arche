import Mathlib
set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsHelly1.Whole

open Set
open scoped Classical
noncomputable section

abbrev Grid := ℤ × ℤ
abbrev Plane := ℝ × ℝ
abbrev Colours := Fin 2 × Fin 2

def embed (z : Grid) : Plane := (z.1,z.2)

private def bit (n : ℤ) : Fin 2 := ⟨(n%2).toNat, by omega⟩
private def colour (z : Grid) : Colours := (bit z.1, bit z.2)

private lemma middleCoord {a b : ℤ} (h : bit a = bit b) :
    2 * ((a+b)/2) = a+b := by
  have eq := congrArg Fin.val h
  simp only [bit] at eq
  omega

/-- Only four parity classes. The integral midpoint stays inside the box. -/
private lemma middle {l r : Grid} (x y : Icc l r) (same : colour x.val = colour y.val) :
    ∃ z : Icc l r, embed z.val + embed z.val = embed x.val + embed y.val := by
  have hx := middleCoord (show bit x.val.1 = bit y.val.1 from congrArg Prod.fst same)
  have hy := middleCoord (show bit x.val.2 = bit y.val.2 from congrArg Prod.snd same)
  refine ⟨⟨((x.val.1+y.val.1)/2,(x.val.2+y.val.2)/2),?_⟩,?_⟩
  · have x₁ : l.1 ≤ x.val.1 := x.property.1.1
    have x₂ : l.2 ≤ x.val.2 := x.property.1.2
    have y₁ : l.1 ≤ y.val.1 := y.property.1.1
    have y₂ : l.2 ≤ y.val.2 := y.property.1.2
    have X₁ : x.val.1 ≤ r.1 := x.property.2.1
    have X₂ : x.val.2 ≤ r.2 := x.property.2.2
    have Y₁ : y.val.1 ≤ r.1 := y.property.2.1
    have Y₂ : y.val.2 ≤ r.2 := y.property.2.2
    exact ⟨⟨show l.1 ≤ (x.val.1+y.val.1)/2 by omega,show l.2 ≤ (x.val.2+y.val.2)/2 by omega⟩,
      ⟨show (x.val.1+y.val.1)/2 ≤ r.1 by omega,show (x.val.2+y.val.2)/2 ≤ r.2 by omega⟩⟩
  · apply Prod.ext
    · change (↑((x.val.1+y.val.1)/2 : ℤ) : ℝ) + ↑((x.val.1+y.val.1)/2 : ℤ) = ↑x.val.1 + ↑y.val.1
      rw [← two_mul]
      exact_mod_cast hx
    · change (↑((x.val.2+y.val.2)/2 : ℤ) : ℝ) + ↑((x.val.2+y.val.2)/2 : ℤ) = ↑x.val.2 + ↑y.val.2
      rw [← two_mul]
      exact_mod_cast hy

section Cover
variable {Z : Type} [Fintype Z] (f : Z → Z → ℝ)

/-- The forbidden sides of the half-planes, restricted to the finite grid.
Each can shrink, keeping all lower levels and never passing its initial bound. -/
private def Cover (B : Z → Set Z) : Prop :=
  (∀ z, ∃ i, z ∈ B i) ∧ (∀ i z, z ∈ B i → f i z ≤ f i i) ∧
  ∀ i x y, x ∈ B i → f i y ≤ f i x → y ∈ B i

private lemma minimal_cover : ∃ B, Minimal (Cover f) B := by
  apply exists_minimal_of_wellFoundedLT
  exact ⟨fun i => {z | f i z ≤ f i i},fun z => ⟨z,le_refl (f z z)⟩,fun _ _ h => h,
    fun _ _ _ h l => l.trans h⟩

/-- An indispensable forbidden side has a point on its last occupied
level which belongs to no other forbidden side. -/
private lemma witness {B : Z → Set Z} (h : Minimal (Cover f) B)
    (i : Z) (hi : (B i).Nonempty) :
    ∃ x ∈ B i, (∀ z ∈ B i, f i z ≤ f i x) ∧ ∀ j, j ≠ i → x ∉ B j := by
  obtain ⟨a,ha,ma⟩ := Finset.exists_max_image (B i).toFinset (f i)
    (by simpa using hi)
  simp only [Set.mem_toFinset] at ha ma
  let D : Z → Set Z := fun j => {z | z ∈ B j ∧ (j = i → f j z < f j a)}
  have sub : D ≤ B := fun _ _ hz => hz.1
  have missing : ¬ ∀ z, ∃ j, z ∈ D j := by
    intro hc
    have hd : Cover f D := by
      refine ⟨hc,fun j z hz => h.1.2.1 j z hz.1,?_⟩
      intro j x y hx le
      exact ⟨h.1.2.2 j x y hx.1 le,fun e => le.trans_lt (hx.2 e)⟩
    exact (lt_irrefl (f i a)) ((h.2 hd sub i ha).2 rfl)
  push Not at missing
  obtain ⟨x,hx⟩ := missing
  have only (j : Z) (ne : j ≠ i) : x ∉ B j := fun hj => hx j ⟨hj,fun e => (ne e).elim⟩
  obtain ⟨j,hj⟩ := h.1.1 x
  have ji : j = i := by_contra fun ne => only j ne hj
  subst j
  have le : f i a ≤ f i x := le_of_not_gt fun lt => hx i ⟨hj,fun _ => lt⟩
  exact ⟨x,hj,fun z hz => (ma z hz).trans le,only⟩

private lemma few {B : Z → Set Z} (h : Minimal (Cover f) B)
    (c : Z → Colours) (mid : ∀ x y, c x = c y →
      ∃ z, ∀ i, f i z + f i z = f i x + f i y) :
    Fintype.card {i // (B i).Nonempty} ≤ 4 := by
  let A := {i // (B i).Nonempty}
  choose x hx hm ho using (fun i : A => witness f h i.val i.property)
  have inj : Function.Injective (fun i : A => c (x i)) := by
    intro i j e
    obtain ⟨z,hz⟩ := mid _ _ e
    obtain ⟨k,hk⟩ := h.1.1 z
    have comp (l : A) (ne : k ≠ l.val) : f k z < f k (x l) :=
      lt_of_not_ge fun le => ho l k ne (h.1.2.2 k z _ hk le)
    by_contra ne
    have neq : i.val ≠ j.val := fun h => ne (Subtype.ext h)
    by_cases ki : k = i.val
    · subst k
      linarith [comp j neq, hm i z hk, hz i.val]
    by_cases kj : k = j.val
    · subst k
      linarith [comp i ki, hm j z hk, hz j.val]
    linarith [comp i ki,comp j kj,hz k]
  exact (Fintype.card_le_of_injective _ inj).trans (by decide)

end Cover

/-- Separate one excluded grid point from the grid points in a convex
set. We close only the convex hull of a finite set of points, so the
original set can be open, unbounded, or neither. -/
private lemma separate {l r : Grid} (C : Set Plane) (hc : Convex ℝ C)
    (x : Icc l r) (hx : embed x.val ∉ C) :
    ∃ f : Plane →L[ℝ] ℝ, ∀ z : Icc l r, embed z.val ∈ C → f (embed x.val) < f (embed z.val) := by
  let S := (embed '' Icc l r) ∩ C
  have fin : S.Finite := ((finite_Icc l r).image embed).inter_of_left _
  have sub : convexHull ℝ S ⊆ C := convexHull_min inter_subset_right hc
  obtain ⟨f,u,a,b⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ S)
    (fin.isCompact_convexHull ℝ).isClosed (fun h => hx (sub h))
  exact ⟨f,fun z hz => a.trans (b _ (subset_convexHull ℝ S ⟨⟨z.val,z.property,rfl⟩,hz⟩))⟩

theorem four {ι : Type*} [Fintype ι] (C : ι → Set Plane)
    (n : 4 ≤ Fintype.card ι) (hc : ∀ i, Convex ℝ (C i))
    (h : ∀ s : Finset ι, s.card = 4 → ∃ z : Grid, ∀ i ∈ s, embed z ∈ C i) :
    ∃ z : Grid, ∀ i, embed z ∈ C i := by
  choose p hp using (fun s : {s : Finset ι // s.card = 4} => h s.val s.property)
  obtain ⟨l,hl⟩ := (Set.finite_range p).exists_ge
  obtain ⟨r,hr⟩ := (Set.finite_range p).exists_le
  let Z := Icc l r
  by_contra! bad
  choose owner hout using (fun z : Z => bad z.val)
  choose g hg using (fun z : Z => separate (C (owner z)) (hc _) z (hout z))
  let f (i z : Z) := g i (embed z.val)
  obtain ⟨B,hB⟩ := minimal_cover f
  let A := {i : Z // (B i).Nonempty}
  have bound : Fintype.card A ≤ 4 := by
    refine few f hB (fun z => colour z.val) ?_
    intro x y he
    obtain ⟨z,hz⟩ := middle x y he
    refine ⟨z,fun i => ?_⟩
    unfold f
    rw [← map_add,hz,map_add]
  let a := Finset.univ.image (fun i : A => owner i.val)
  have size : a.card ≤ 4 := Finset.card_image_le.trans (by simpa using bound)
  obtain ⟨s,sub,hs⟩ := Finset.exists_superset_card_eq size n
  let q : {s : Finset ι // s.card = 4} := ⟨s,hs⟩
  let z : Z := ⟨p q,hl _ ⟨q,rfl⟩,hr _ ⟨q,rfl⟩⟩
  obtain ⟨i,hi⟩ := hB.1.1 z
  have mem : owner i ∈ s := sub (Finset.mem_image.mpr ⟨⟨i,z,hi⟩,Finset.mem_univ _,rfl⟩)
  exact (hg i z (hp q _ mem)).not_ge (hB.1.2.1 i z hi)


private def row (i : Colours) : Plane →ₗ[ℝ] ℝ :=
  (2*(i.1.val:ℝ)-1) • LinearMap.fst ℝ ℝ ℝ +
  (2*(i.2.val:ℝ)-1) • LinearMap.snd ℝ ℝ ℝ

/-- Cut off the i-th corner of the unit square along the opposite diagonal. -/
def triangle (i : Colours) : Set Plane :=
  Icc (0:Plane) (1,1) ∩ {z | row i z ≤ (i.1.val : ℝ) + i.2.val - 1}

private lemma convex_triangle (i : Colours) : Convex ℝ (triangle i) :=
  (convex_Icc _ _).inter (convex_halfSpace_le (row i).isLinear _)

def corner (i : Colours) : Grid := (i.1.val,i.2.val)

private lemma corner_mem (i j : Colours) :
    embed (corner j) ∈ triangle i ↔ i ≠ j := by
  obtain ⟨i,k⟩ := i
  obtain ⟨j,l⟩ := j
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    norm_num [embed, corner, triangle, row, Prod.le_def, Prod.ext_iff]

private lemma centre (i : Colours) : ((1/2,1/2) : Plane) ∈ triangle i := by
  obtain ⟨i,k⟩ := i
  fin_cases i <;> fin_cases k <;> norm_num [triangle, row, Prod.le_def]

private lemma whole_corner {z : Grid} {i : Colours} (h : embed z ∈ triangle i) :
    ∃ j, z = corner j := by
  have a : (0:ℝ) ≤ z.1 := h.1.1.1
  have b : (0:ℝ) ≤ z.2 := h.1.1.2
  have c : (z.1:ℝ) ≤ 1 := h.1.2.1
  have d : (z.2:ℝ) ≤ 1 := h.1.2.2
  norm_cast at a b c d
  exact ⟨(⟨z.1.toNat,by omega⟩,⟨z.2.toNat,by omega⟩),
    Prod.ext (Int.toNat_of_nonneg a).symm (Int.toNat_of_nonneg b).symm⟩

theorem sharp :
    Fintype.card Colours = 4 ∧
    (∀ i, Convex ℝ (triangle i)) ∧
    (∀ i, ((1/2,1/2) : Plane) ∈ triangle i) ∧
    (∀ i z, embed z ∈ triangle i ↔ ∃ j, i ≠ j ∧ z = corner j) ∧
    (∀ s : Finset Colours, s.card = 3 → ∃ z : Grid, ∀ i ∈ s, embed z ∈ triangle i) ∧
    ¬ ∃ z : Grid, ∀ i, embed z ∈ triangle i := by
  refine ⟨by decide,convex_triangle,centre,?_,?_,?_⟩
  · intro i z
    constructor
    · intro hz
      obtain ⟨j,rfl⟩ := whole_corner hz
      exact ⟨j,(corner_mem i j).mp hz,rfl⟩
    · rintro ⟨j,ne,rfl⟩
      exact (corner_mem i j).mpr ne
  · intro s hs
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show s.card < (Finset.univ : Finset Colours).card by rw [hs]; decide)
    exact ⟨corner j, fun i hi => (corner_mem i j).mpr (by rintro rfl; contradiction)⟩
  · rintro ⟨z,hz⟩
    obtain ⟨j,rfl⟩ := whole_corner (hz (0,0))
    exact (corner_mem j j).mp (hz j) rfl

theorem certificate {ι : Type*} [Fintype ι] (C : ι → Set Plane)
    (n : 4 ≤ Fintype.card ι) (hc : ∀ i, Convex ℝ (C i)) :
    ((∀ s : Finset ι, s.card = 4 → ∃ z : Grid, ∀ i ∈ s, embed z ∈ C i) →
      ∃ z : Grid, ∀ i, embed z ∈ C i) ∧ (type_of% sharp) :=
  ⟨four C n hc,sharp⟩

end
end Arche.Lessons.Astra.ClaimsHelly1.Whole
