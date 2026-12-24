import Mathlib
import Arche.Lessons.Symmetric.Submodule
import Arche.Lessons.TableauxAndPaths.SquareSumGrowth

/-!
# Specht modules indexed by diagrams

Common ground for the certificates of the cluster `grp-symmetric`. The model of the tabloid modules
is that of `Submodule.lean`: a tabloid is the function that sends each label to its row, `V K n` is
the free space on all such functions, and `alt K t t.row` is the polytabloid of a numbering `t`.
Here the Specht module is attached to a Young diagram with `n` boxes, and standard numberings are
matched with the chains of diagrams counted by `f`.
-/
namespace Arche.Lessons.Symmetric.Shared
open Arche.Lessons.Symmetric.Submodule Finset
open Arche.Lessons.TableauxAndPaths.Tableaux (Y Shape Tab Inc Chain AddRow sz f strictRow byRows
  addFacts tabExt)
noncomputable section
open Classical
variable {n : ℕ}

/-! ### Numberings of a diagram -/

def cell (t : Numbering n) (x : Fin n) : ℕ × ℕ := (t.row x, t.col x)

lemma cell_inj (t : Numbering n) : Function.Injective (cell t) := fun x y h =>
  t.unique x y (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The numbering `t` puts the labels into the boxes of the diagram `a`. -/
def Fills (t : Numbering n) (a : Shape n) : Prop := ∀ c, c ∈ a.val ↔ ∃ x, cell t x = c

lemma ext_num {t s : Numbering n} (h : cell t = cell s) : t = s := by
  have hr : t.row = s.row := funext fun x => congrArg Prod.fst (congrFun h x)
  have hc : t.col = s.col := funext fun x => congrArg Prod.snd (congrFun h x)
  cases t; cases s
  cases hr; cases hc
  rfl

lemma fills_ex (a : Shape n) : ∃ t : Numbering n, Fills t a := by
  let e : a.val.cells ≃ Fin n := a.val.cells.equivFinOfCardEq a.property
  refine ⟨⟨fun x => (e.symm x).val.1, fun x => (e.symm x).val.2, ?_, ?_⟩, ?_⟩
  · intro x y h g
    exact e.symm.injective (Subtype.ext (Prod.ext h g))
  · intro x i j hi hj
    have h : (i, j) ∈ a.val.cells :=
      a.val.up_left_mem hi hj ((YoungDiagram.mem_cells _).mp (e.symm x).property)
    exact ⟨e ⟨_, h⟩, by simp, by simp⟩
  · intro c
    constructor
    · intro h
      exact ⟨e ⟨c, (YoungDiagram.mem_cells _).mpr h⟩, by simp [cell]⟩
    · rintro ⟨x, rfl⟩
      exact (YoungDiagram.mem_cells _).mp (e.symm x).property

/-- Boxes in the first `i` rows. -/
def top (a : Shape n) (i : ℕ) : ℕ := #{c ∈ a.val.cells | c.1 < i}

lemma top_fills {t : Numbering n} {a : Shape n} (h : Fills t a) (i : ℕ) :
    #(topRows t.row i) = top a i := by
  unfold top topRows
  refine card_bij (fun x _ => cell t x) ?_ (fun x _ y _ e => cell_inj t e) ?_
  · intro x hx
    exact mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr ((h _).mpr ⟨x, rfl⟩), (mem_filter.mp hx).2⟩
  · intro c hc
    obtain ⟨hc, hi⟩ := mem_filter.mp hc
    obtain ⟨x, rfl⟩ := (h c).mp ((YoungDiagram.mem_cells _).mp hc)
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩

lemma top_succ (a : Shape n) (i : ℕ) : top a (i + 1) = top a i + a.val.rowLen i := by
  have e : a.val.cells.filter (fun c => c.1 < i + 1) =
      a.val.cells.filter (fun c => c.1 < i) ∪ a.val.row i := by
    ext c
    simp only [mem_filter, mem_union, YoungDiagram.mem_row_iff, YoungDiagram.mem_cells]
    constructor
    · rintro ⟨h, l⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp l with l | l
      · exact Or.inl ⟨h, l⟩
      · exact Or.inr ⟨h, l⟩
    · rintro (⟨h, l⟩ | ⟨h, l⟩)
      · exact ⟨h, by omega⟩
      · exact ⟨h, by omega⟩
  unfold top
  rw [e, card_union_of_disjoint, YoungDiagram.rowLen_eq_card]
  rw [disjoint_left]
  intro c h g
  have := (mem_filter.mp h).2
  have := (YoungDiagram.mem_row_iff.mp g).2
  omega

lemma shape_ext {a b : Shape n} (h : ∀ i, top a i = top b i) : a = b := by
  apply Subtype.ext
  apply byRows
  intro i
  have := top_succ a i
  have := top_succ b i
  have := h i
  have := h (i + 1)
  omega

/-- The row function `r` is a tabloid of the diagram `a`. -/
def Tabloid (a : Shape n) (r : Row n) : Prop := ∀ i, #(topRows r i) = top a i

lemma tabloid_iff {t : Numbering n} {a : Shape n} (h : Fills t a) (r : Row n) :
    Same t r ↔ Tabloid a r := by
  simp only [Same, Tabloid, top_fills h]

lemma tabloid_self {t : Numbering n} {a : Shape n} (h : Fills t a) : Tabloid a t.row :=
  top_fills h

lemma topRows_relabel (p : G n) (r : Row n) (i : ℕ) :
    #(topRows (relabel p r) i) = #(topRows r i) := by
  unfold topRows
  refine card_bij (fun x _ => p⁻¹ x) ?_ (fun x _ y _ e => p⁻¹.injective e) ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro x hx
    exact ⟨p x, mem_filter.mpr ⟨mem_univ _, by simpa [relabel] using (mem_filter.mp hx).2⟩, by simp⟩

lemma tabloid_relabel {a : Shape n} {r : Row n} (p : G n) (h : Tabloid a r) :
    Tabloid a (relabel p r) := fun i => (topRows_relabel p r i).trans (h i)

lemma relabel_one (r : Row n) : relabel 1 r = r := by
  funext x
  simp [relabel]

/-- Moving the labels of a numbering. -/
def move (p : G n) (t : Numbering n) : Numbering n where
  row := relabel p t.row
  col := relabel p t.col
  unique x y h g := p⁻¹.injective (t.unique _ _ h g)
  down x i j hi hj := by
    obtain ⟨y, h, g⟩ := t.down _ i j hi hj
    exact ⟨p y, by simpa [relabel] using h, by simpa [relabel] using g⟩

lemma fills_move {t : Numbering n} {a : Shape n} (p : G n) (h : Fills t a) : Fills (move p t) a := by
  intro c
  rw [h c]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨p x, by simp [cell, move, relabel]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨p⁻¹ x, rfl⟩

lemma move_ex {t s : Numbering n} {a : Shape n} (h : Fills t a) (g : Fills s a) :
    ∃ p, move p t = s := by
  have ex (x : Fin n) : ∃ y, cell t y = cell s x := (h _).mp ((g _).mpr ⟨x, rfl⟩)
  choose q hq using ex
  have inj : Function.Injective q := fun x y e => cell_inj s (by rw [← hq, ← hq, e])
  let p := Equiv.ofBijective q (Finite.injective_iff_bijective.mp inj)
  refine ⟨p⁻¹, ext_num (funext fun x => ?_)⟩
  change cell t (p⁻¹⁻¹ x) = _
  rw [inv_inv]
  exact hq x

/-! ### The representations -/
variable (K : Type) [Field K]

lemma act_mul (p q : G n) (x : V K n) : act K (p * q) x = act K p (act K q x) := by
  ext r
  simp only [atRow, mul_inv_rev, mulRow]

lemma act_one (x : V K n) : act K 1 x = x := by
  ext r
  rw [atRow, inv_one]
  rfl

lemma act_single (p : G n) (r : Row n) (c : K) :
    act K p (Finsupp.single r c) = Finsupp.single (relabel p r) c :=
  Finsupp.domLCongr_single (permute p) r c

/-- `S_n` permutes the labels of all row functions. -/
def rho (n : ℕ) : Representation K (G n) (V K n) where
  toFun p := (act K p).toLinearMap
  map_one' := LinearMap.ext fun x => act_one K x
  map_mul' p q := LinearMap.ext fun x => act_mul K p q x

lemma rho_apply (p : G n) (x : V K n) : rho K n p x = act K p x := rfl

/-- The polytabloid `e_t`. -/
def poly (t : Numbering n) : V K n := alt K t t.row

lemma mem_C_move (p : G n) (t : Numbering n) (q : G n) :
    q ∈ C (move p t) ↔ p⁻¹ * q * p ∈ C t := by
  rw [colMem, colMem]
  constructor
  · intro h x
    simpa [move, relabel] using h (p x)
  · intro h x
    simpa [move, relabel] using h (p⁻¹ x)

lemma act_poly (p : G n) (t : Numbering n) : act K p (poly K t) = poly K (move p t) := by
  unfold poly alt
  rw [map_sum]
  refine sum_bij' (fun q _ => p * q * p⁻¹) (fun q _ => p⁻¹ * q * p) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [mem_C_move]
    simpa [mul_assoc] using hq
  · intro q hq
    exact (mem_C_move p t q).mp hq
  · intro q _; group
  · intro q _; group
  · intro q _
    rw [act_single]
    congr 1
    · rw [show (move p t).row = relabel p t.row from rfl, ← mulRow, ← mulRow]
      congr 1
      group
    · rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e <;> simp [ε, e]

/-- The Specht module `S^a`, spanned by the polytabloids of all numberings of the diagram. -/
def S (a : Shape n) : Submodule K (V K n) := Submodule.span K {v | ∃ t, Fills t a ∧ poly K t = v}

lemma poly_mem {t : Numbering n} {a : Shape n} (h : Fills t a) : poly K t ∈ S K a :=
  Submodule.subset_span ⟨t, h, rfl⟩

lemma S_eq {t : Numbering n} {a : Shape n} (h : Fills t a) : S K a = specht K t := by
  unfold S specht
  congr 1
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨p, rfl⟩ := move_ex h hs
    exact ⟨p, act_poly K p t⟩
  · rintro ⟨p, rfl⟩
    exact ⟨move p t, fills_move p h, (act_poly K p t).symm⟩

lemma S_stable (a : Shape n) (p : G n) {x : V K n} (hx : x ∈ S K a) : act K p x ∈ S K a := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨t, ht, rfl⟩ := hv
    rw [act_poly]
    exact poly_mem K (fills_move p ht)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

lemma S_finite (a : Shape n) : FiniteDimensional K (S K a) := by
  obtain ⟨t, h⟩ := fills_ex a
  rw [S_eq K h]
  exact FiniteDimensional.span_of_finite K (Set.finite_range _)

/-- The Specht module as a space of its own. -/
def Sp (a : Shape n) : Type := S K a

instance (a : Shape n) : AddCommGroup (Sp K a) := inferInstanceAs (AddCommGroup (S K a))
instance (a : Shape n) : Module K (Sp K a) := inferInstanceAs (Module K (S K a))
instance (a : Shape n) : FiniteDimensional K (Sp K a) := S_finite K a

/-- The inclusion of the Specht module. -/
def inc (a : Shape n) : Sp K a →ₗ[K] V K n := (S K a).subtype

lemma inc_inj (a : Shape n) : Function.Injective (inc K a) := Subtype.val_injective
lemma inc_mem {a : Shape n} (x : Sp K a) : inc K a x ∈ S K a := x.property
def ofS {a : Shape n} (v : V K n) (h : v ∈ S K a) : Sp K a := ⟨v, h⟩
lemma inc_ofS {a : Shape n} (v : V K n) (h : v ∈ S K a) : inc K a (ofS K v h) = v := rfl
lemma inc_range (a : Shape n) : LinearMap.range (inc K a) = S K a := Submodule.range_subtype _

/-- The representation of `S_n` on the Specht module `S^a`. -/
def srep (a : Shape n) : Representation K (G n) (Sp K a) where
  toFun p := ((act K p).toLinearMap.comp (inc K a)).codRestrict (S K a)
    fun x => S_stable K a p (inc_mem K x)
  map_one' := LinearMap.ext fun _ => Subtype.ext (act_one K _)
  map_mul' p q := LinearMap.ext fun _ => Subtype.ext (act_mul K p q _)

lemma inc_srep (a : Shape n) (p : G n) (x : Sp K a) :
    inc K a (srep K a p x) = act K p (inc K a x) := rfl

/-- The polytabloid as a vector of the Specht module. -/
def pt {a : Shape n} {t : Numbering n} (h : Fills t a) : Sp K a := ofS K _ (poly_mem K h)
lemma inc_pt {a : Shape n} {t : Numbering n} (h : Fills t a) : inc K a (pt K h) = poly K t := rfl

/-- Each single polytabloid generates the Specht module. -/
lemma span_pt {a : Shape n} {t : Numbering n} (h : Fills t a) (x : Sp K a) :
    x ∈ Submodule.span K (Set.range fun p : G n => srep K a p (pt K h)) := by
  have hx := inc_mem K x
  rw [S_eq K h, specht] at hx
  have e : Set.range (fun p : G n => act K p (alt K t t.row)) =
      inc K a '' Set.range fun p : G n => srep K a p (pt K h) := by
    rw [← Set.range_comp]
    rfl
  rw [e, Submodule.span_image] at hx
  obtain ⟨y, hy, g⟩ := hx
  rwa [← inc_inj K a g]

/-- The tabloid module `M^a`. -/
def M (a : Shape n) : Submodule K (V K n) := Finsupp.supported K K {r | Tabloid a r}

lemma mem_M {a : Shape n} {x : V K n} : x ∈ M K a ↔ ∀ r ∈ x.support, Tabloid a r := by
  rw [M, Finsupp.mem_supported]
  rfl

lemma alt_mem_M {a : Shape n} (t : Numbering n) {r : Row n} (h : Tabloid a r) :
    alt K t r ∈ M K a :=
  Submodule.sum_mem _ fun p _ => Finsupp.single_mem_supported K _ (tabloid_relabel p h)

lemma S_le_M (a : Shape n) : S K a ≤ M K a := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t, h, rfl⟩
  exact alt_mem_M K t (tabloid_self h)

lemma uniqueTerm (t : Numbering n) {p q : G n} (hp : p ∈ C t) (hq : q ∈ C t)
    (e : relabel p t.row = relabel q t.row) : p = q := by
  apply inv_injective
  apply Equiv.ext
  intro x
  exact t.unique _ _ (congrFun e x)
    ((colMem.mp (invCol hp) x).trans (colMem.mp (invCol hq) x).symm)

lemma one_mem_C (t : Numbering n) : 1 ∈ C t := colMem.mpr fun _ => rfl

/-- Each column permutation gives a tabloid of its own in the polytabloid. -/
lemma poly_apply (t : Numbering n) {p : G n} (hp : p ∈ C t) :
    poly K t (relabel p t.row) = ε K p := by
  rw [poly, alt, sum_apply, sum_eq_single_of_mem p hp, Finsupp.single_eq_same]
  intro q hq ne
  exact Finsupp.single_eq_of_ne fun e => ne (uniqueTerm t hp hq e).symm

lemma poly_self (t : Numbering n) : poly K t t.row = 1 := by
  have := poly_apply K t (one_mem_C t)
  rwa [relabel_one, ε, Equiv.Perm.sign_one, Units.val_one, Int.cast_one] at this

lemma poly_ne (t : Numbering n) : poly K t ≠ 0 := fun h => by
  have := poly_self K t
  rw [h] at this
  exact zero_ne_one this

end
end Arche.Lessons.Symmetric.Shared
