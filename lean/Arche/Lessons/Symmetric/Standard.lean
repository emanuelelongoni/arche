import Arche.Lessons.Symmetric.Shared

/-!
# Standard numberings and chains of diagrams

A standard tableau is a numbering that increases along rows and down columns. The boxes with the
labels below `i` form a diagram, and this turns the standard tableaux of a diagram into the chains
counted by `f`.
-/
namespace Arche.Lessons.Symmetric.Standard
open Arche.Lessons.Symmetric.Shared
open Arche.Lessons.Symmetric.Submodule Finset
open Arche.Lessons.TableauxAndPaths.Tableaux (Y Shape Tab Inc Chain AddRow sz f strictRow byRows
  addFacts tabExt)
noncomputable section
open Classical
variable {n : ℕ}

/-- The numbers increase from left to right in each row and downwards in each column. -/
def Std (t : Numbering n) : Prop :=
  (∀ x y, t.row x = t.row y → t.col x < t.col y → x < y) ∧
  (∀ x y, t.col x = t.col y → t.row x < t.row y → x < y)

lemma std_mono {t : Numbering n} (h : Std t) {x y : Fin n} (hr : t.row x ≤ t.row y)
    (hc : t.col x ≤ t.col y) : x ≤ y := by
  obtain ⟨z, zr, zc⟩ := t.down y (t.row x) (t.col y) hr le_rfl
  have a : x ≤ z := by
    rcases (hc.trans zc.ge).eq_or_lt with e | l
    · exact (t.unique x z zr.symm e).le
    · exact (h.1 x z zr.symm l).le
  have b : z ≤ y := by
    rcases (zr.trans_le hr).eq_or_lt with e | l
    · exact (t.unique z y e zc).le
    · exact (h.2 z y zc l).le
  exact a.trans b

/-- The standard tableaux of the shape `a`. -/
abbrev StdTab (a : Shape n) := {t : Numbering n // Fills t a ∧ Std t}

/-- The chain `T` lists the boxes of the labels `1, …, i` of `t`. -/
def Follows (t : Numbering n) (T : ℕ → Y) : Prop :=
  ∀ i ≤ n, ∀ c, c ∈ T i ↔ ∃ x : Fin n, x.val < i ∧ cell t x = c

/-- The diagram of the first `i` labels. -/
def part (t : Numbering n) (h : Std t) (i : ℕ) : Y where
  cells := (univ.filter fun x : Fin n => x.val < i).image (cell t)
  isLowerSet := by
    rintro ⟨u, v⟩ ⟨k, l⟩ ⟨hk, hl⟩ hx
    obtain ⟨x, hx, e⟩ := mem_image.mp (Finset.mem_coe.mp hx)
    change k ≤ u at hk
    change l ≤ v at hl
    have e1 : t.row x = u := congrArg Prod.fst e
    have e2 : t.col x = v := congrArg Prod.snd e
    obtain ⟨y, hy, gy⟩ := t.down x k l (by omega) (by omega)
    have := std_mono h (x := y) (y := x) (by omega) (by omega)
    have lt := (mem_filter.mp hx).2
    exact Finset.mem_coe.mpr (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _,
      lt_of_le_of_lt this lt⟩, Prod.ext hy gy⟩)

lemma mem_part {t : Numbering n} (h : Std t) (i : ℕ) (c : ℕ × ℕ) :
    c ∈ part t h i ↔ ∃ x : Fin n, x.val < i ∧ cell t x = c := by
  rw [← YoungDiagram.mem_cells]
  simp [part]

lemma sz_part {t : Numbering n} (h : Std t) {i : ℕ} (hi : i ≤ n) : sz (part t h i) = i := by
  change #((univ.filter fun x : Fin n => x.val < i).image (cell t)) = i
  rw [card_image_of_injective _ (cell_inj t), Fin.card_filter_val_lt, min_eq_right hi]

/-- The chain of a standard tableau. -/
def chain {a : Shape n} (t : StdTab a) : Tab a := by
  refine ⟨part t.val t.property.2, ⟨?_, ?_⟩, ?_⟩
  · apply SetLike.ext
    intro c
    rw [mem_part]
    simp
  · intro i hi
    have h : sz (part t.val t.property.2 (i + 1)) = sz (part t.val t.property.2 i) + 1 := by
      rw [sz_part _ hi, sz_part _ hi.le]
    refine ⟨⟨?_, h.le⟩, h⟩
    intro c hc
    obtain ⟨x, hx, e⟩ := (mem_part _ _ _).mp hc
    exact (mem_part _ _ _).mpr ⟨x, by omega, e⟩
  · intro i hi
    apply SetLike.ext
    intro c
    rw [mem_part, t.property.1 c]
    exact ⟨fun ⟨x, _, e⟩ => ⟨x, e⟩, fun ⟨x, e⟩ => ⟨x, by omega, e⟩⟩

lemma follows_chain {a : Shape n} (t : StdTab a) : Follows t.val (chain t).val :=
  fun i _ c => mem_part t.property.2 i c

lemma follows_unique {t s : Numbering n} {T : ℕ → Y} (h : Follows t T) (g : Follows s T) :
    t = s := by
  apply ext_num
  funext x
  obtain ⟨y, hy, e⟩ := (g (x.val + 1) x.isLt _).mp ((h (x.val + 1) x.isLt _).mpr
    ⟨x, by omega, rfl⟩)
  rcases Nat.lt_succ_iff_lt_or_eq.mp hy with l | l
  · obtain ⟨z, hz, u⟩ := (h x.val x.isLt.le _).mp ((g x.val x.isLt.le _).mpr ⟨y, l, e⟩)
    have := cell_inj t u
    subst this
    omega
  · rw [← e, Fin.ext l]

/-- Every chain comes from a standard tableau. -/
lemma chain_ex {a : Shape n} (T : Tab a) : ∃ t : StdTab a, Follows t.val T.val := by
  have new (x : Fin n) : ∃ i, AddRow (T.val x.val) (T.val (x.val + 1)) i := by
    have h := T.property.1.2 x.val x.isLt
    refine strictRow h.1 fun e => ?_
    have := h.2
    rw [← e] at this
    omega
  choose r hr using new
  let c (x : Fin n) : ℕ × ℕ := (r x, (T.val x.val).rowLen (r x))
  have mem (x : Fin n) (p : ℕ × ℕ) : p ∈ T.val (x.val + 1) ↔ p = c x ∨ p ∈ T.val x.val := by
    rw [← YoungDiagram.mem_cells, show (T.val (x.val + 1)).cells = _ from hr x, mem_insert,
      YoungDiagram.mem_cells]
  have fresh (x : Fin n) : c x ∉ T.val x.val := by
    rw [YoungDiagram.mem_iff_lt_rowLen]
    exact lt_irrefl _
  have mono : ∀ i j, i ≤ j → j ≤ n → T.val i ≤ T.val j := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (T.property.1.2 j hj).1.1
  have inj : Function.Injective c := by
    have aux : ∀ x y : Fin n, x < y → c x ≠ c y := by
      intro x y l e
      apply fresh y
      rw [← e]
      exact mono (x.val + 1) y.val l y.isLt.le ((mem x _).mpr (Or.inl rfl))
    intro x y e
    rcases lt_trichotomy x y with l | l | l
    · exact absurd e (aux x y l)
    · exact l
    · exact absurd e.symm (aux y x l)
  have all : ∀ i ≤ n, ∀ p, p ∈ T.val i ↔ ∃ x : Fin n, x.val < i ∧ c x = p := by
    intro i
    induction i with
    | zero => intro _ p; rw [T.property.1.1]; simp
    | succ i ih =>
      intro hi p
      rw [mem ⟨i, hi⟩ p, ih (by omega)]
      constructor
      · rintro (e | ⟨x, hx, e⟩)
        · exact ⟨⟨i, hi⟩, by simp, e.symm⟩
        · exact ⟨x, by omega, e⟩
      · rintro ⟨x, hx, e⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with l | l
        · exact Or.inr ⟨x, l, e⟩
        · left
          rw [← e]
          congr 1
          exact Fin.ext l
  have low (x y : Fin n) (h1 : (c x).1 ≤ (c y).1) (h2 : (c x).2 ≤ (c y).2) : x ≤ y := by
    have : c x ∈ T.val (y.val + 1) :=
      (T.val (y.val + 1)).up_left_mem h1 h2 ((mem y _).mpr (Or.inl rfl))
    obtain ⟨z, hz, e⟩ := (all _ y.isLt _).mp this
    have := inj e
    subst this
    exact Fin.le_def.mpr (by omega)
  let t : Numbering n := ⟨fun x => (c x).1, fun x => (c x).2,
    fun x y h g => inj (Prod.ext h g), fun x i j hi hj => by
      have h : (i, j) ∈ T.val (x.val + 1) :=
        (T.val (x.val + 1)).up_left_mem hi hj ((mem x _).mpr (Or.inl rfl))
      obtain ⟨y, _, e⟩ := (all _ x.isLt _).mp h
      exact ⟨y, congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
  refine ⟨⟨t, ?_, ?_, ?_⟩, all⟩
  · intro p
    rw [← T.property.2 n le_rfl, all n le_rfl]
    exact ⟨fun ⟨x, _, e⟩ => ⟨x, e⟩, fun ⟨x, e⟩ => ⟨x, x.isLt, e⟩⟩
  · intro x y h l
    refine lt_of_le_of_ne (low x y h.le l.le) fun e => ?_
    subst e
    exact lt_irrefl _ l
  · intro x y h l
    refine lt_of_le_of_ne (low x y l.le h.le) fun e => ?_
    subst e
    exact lt_irrefl _ l

lemma follows_tab {t : Numbering n} {a : Shape n} {T U : Tab a} (h : Follows t T.val)
    (g : Follows t U.val) : T = U := by
  apply tabExt
  intro i hi
  apply SetLike.ext
  intro c
  rw [h i hi, g i hi]

lemma chain_bijective (a : Shape n) : Function.Bijective (chain (a := a)) := by
  constructor
  · intro t s e
    apply Subtype.ext
    refine follows_unique (follows_chain t) ?_
    rw [e]
    exact follows_chain s
  · intro T
    obtain ⟨t, h⟩ := chain_ex T
    exact ⟨t, follows_tab (follows_chain t) h⟩

/-- Standard tableaux correspond to chains of diagrams. -/
def stdEquiv (a : Shape n) : StdTab a ≃ Tab a := Equiv.ofBijective _ (chain_bijective a)

instance (a : Shape n) : Fintype (StdTab a) := Fintype.ofEquiv _ (stdEquiv a).symm

lemma card_std (a : Shape n) : Fintype.card (StdTab a) = f a := Fintype.card_congr (stdEquiv a)

end
end Arche.Lessons.Symmetric.Standard
