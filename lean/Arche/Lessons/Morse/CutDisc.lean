import Arche.Lessons.Morse.DunceHat
import Arche.Lessons.Morse.Space
import Mathlib.Analysis.Normed.Module.Basic

/-! The disc that arises when the dunce hat is cut along the edges `12`, `23`, `13`, drawn in the square
`|X| ≤ 2`, `|Y| ≤ 2` (a step of top.morse.false-collapsible.witness). -/
noncomputable section
namespace Arche.Lessons.Morse.CutDisc
open Finset Space
open Arche.Lessons.Simplicial.Chains (Complex IsMap)
open DunceHat (hat)

/-- The 17 triangles, now with 14 vertices. The vertices `0, …, 8` lie in this order on the border. -/
def tri : List (Fin 14 × Fin 14 × Fin 14) :=
  [(0,9,8),(0,1,10),(3,4,13),(6,7,11),(5,6,12),(2,3,13),(0,10,9),(6,11,12),(7,8,9),(1,2,10),(4,5,12),
    (4,12,11),(4,11,13),(7,9,11),(2,13,10),(9,10,13),(9,13,11)]

def corners (t : Fin 14 × Fin 14 × Fin 14) : Finset (Fin 14) := {t.1,t.2.1,t.2.2}

/-- The disc as a simplicial complex. -/
def disc : Complex (Fin 14) where
  faces := {s | ∃ t ∈ tri, s ⊆ corners t}
  empty := ⟨(0,9,8),by simp [tri],empty_subset _⟩
  down := fun ⟨t,h,a⟩ sub => ⟨t,h,sub.trans a⟩

/-- The vertex of `K` from which a vertex of the disc comes. Along the border one reads `1,2,3,1,2,3`
and then, backwards, `1,3,2`. -/
def label : Fin 14 → Fin 8 := ![0,1,2,0,1,2,0,2,1,3,4,5,6,7]

/-- The coordinates of the vertices in the drawing. -/
def px : Fin 14 → ℤ := ![-2,-2,-1,2,2,2,0,-2,-2,-1,-1,0,1,0]
def py : Fin 14 → ℤ := ![-1,-2,-2,-2,-1,2,2,2,1,0,-1,0,1,-1]

lemma allTri {P : Fin 14 × Fin 14 × Fin 14 → Prop} [DecidablePred P]
    (h : (tri.all fun t => decide (P t)) = true) : ∀ t ∈ tri, P t :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp h t ht)

lemma support {u : Fin 14 → ℝ} (hu : u ∈ space disc) : ∃ t ∈ tri, ∀ v, v ∉ corners t → u v = 0 := by
  obtain ⟨_,_,s,⟨t,ht,sub⟩,h⟩ := memSpace.mp hu
  exact ⟨t,ht,fun v hv => h v fun g => hv (sub g)⟩

lemma inCorner {u : Fin 14 → ℝ} {t} (h : ∀ v, v ∉ corners t → u v = 0) {v} (p : 0 < u v) :
    v ∈ corners t := by
  by_contra g
  exact p.ne' (h v g)

/-- The value of the affine function `A X + B Y + C` at a vertex. -/
def value (l : ℤ × ℤ × ℤ) (v : Fin 14) : ℤ := l.1 * px v + l.2.1 * py v + l.2.2

/-- The drawing `R` of the disc: affine on each triangle. -/
def draw (u : Fin 14 → ℝ) : ℝ × ℝ := (∑ v, u v * px v,∑ v, u v * py v)

lemma drawContinuous : Continuous draw := by unfold draw; fun_prop

lemma drawValue {u : Fin 14 → ℝ} (hu : u ∈ space disc) (l : ℤ × ℤ × ℤ) :
    ∑ v, u v * value l v = l.1 * (draw u).1 + l.2.1 * (draw u).2 + l.2.2 := by
  have : (l.2.2 : ℝ) = l.2.2 * ∑ v, u v := by rw [hu.2.1,mul_one]
  rw [this,draw,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [value,Int.cast_add,Int.cast_mul]
  ring

/-- The affine function that is `0` on the line through two vertices. -/
def through (a b : Fin 14) : ℤ × ℤ × ℤ :=
  (py a - py b,px b - px a,(px a) * (py b) - (px b) * (py a))

/-- Each triangle is nondegenerate, with the corners in the positive order. -/
lemma positive : ∀ t ∈ tri, 0 < value (through t.2.1 t.2.2) t.1 ∧ 0 < value (through t.2.2 t.1) t.2.1 ∧
    0 < value (through t.1 t.2.1) t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 :=
  allTri (by decide +kernel)

/-- Lines that separate the triangles from each other. -/
def lines : List (ℤ × ℤ × ℤ) :=
  [(-3,-3,-2),(2,0,1),(0,2,1),(0,-3,-2),(-3,-1,-2),(2,3,1),(-3,2,0),(1,-1,0),
    (-1,-3,-1),(1,3,1),(-3,-3,1),(-3,-2,-2),(1,0,0),(-3,0,-3),(-3,3,0),(0,-3,-3),
    (0,1,1),(1,0,1),(2,1,-1),(-3,-3,0),(-2,3,0),(1,1,0),(1,1,1),(2,-3,0),(3,-2,0),
    (-3,-3,-6),(-3,-3,-5),(-3,-3,-3),(-3,-2,-3),(-3,-2,4),(-3,0,0),(-3,1,1),(-3,2,1),
    (-2,3,-1),(-1,-3,-3),(-1,-2,0),(1,-3,-3),(1,1,2),(1,2,0),(1,2,2),(2,-3,1),(2,1,2),
    (2,2,3),(3,-2,-1),(3,2,-4),(3,2,2),(-3,-3,4),(-3,-3,6),(-3,-2,0),(-3,1,-3),
    (-3,1,-2),(-3,3,-3),(-3,3,3),(-2,-3,-1),(-2,-1,-2),(-2,-1,3),(-2,3,1),(-2,3,3),
    (-1,-2,-2),(-1,3,-1),(0,-3,0),(0,1,0),(1,-3,-2),(1,-1,-1),(1,-1,1),(1,1,-2),
    (1,3,3),(2,-1,1),(2,-1,2),(2,0,-1),(2,1,-3),(2,1,0),(2,2,1),(3,2,3)]

/-- For two different triangles there is a line that contains the common corners and has the other
corners of the triangles on different sides. -/
lemma separate : ∀ s ∈ tri, ∀ t ∈ tri, s = t ∨ ∃ l ∈ lines,
    (∀ v ∈ corners s, if v ∈ corners t then value l v = 0 else 0 < value l v) ∧
    (∀ v ∈ corners t, if v ∈ corners s then value l v = 0 else value l v < 0) := by
  have h : (tri.all fun s => tri.all fun t => decide (s = t) || lines.any fun l => decide (
    (∀ v ∈ corners s, if v ∈ corners t then value l v = 0 else 0 < value l v) ∧
    (∀ v ∈ corners t, if v ∈ corners s then value l v = 0 else value l v < 0))) = true := by
    decide +kernel
  intro s hs t ht
  rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp (List.all_eq_true.mp h s hs) t ht) with e | e
  · exact .inl (of_decide_eq_true e)
  · obtain ⟨l,hl,g⟩ := List.any_eq_true.mp e
    exact .inr ⟨l,hl,of_decide_eq_true g⟩

/-- A point is determined by its place in the drawing, if the triangle is given. -/
lemma sameTriangle {u u' : Fin 14 → ℝ} (hu : u ∈ space disc) (hu' : u' ∈ space disc) {t} (ht : t ∈ tri)
    (h : ∀ v, v ∉ corners t → u v = 0) (h' : ∀ v, v ∉ corners t → u' v = 0)
    (e : draw u = draw u') : u = u' := by
  obtain ⟨pa,pb,pc,ab,ac,bc⟩ := positive t ht
  obtain ⟨a,b,c⟩ := t
  dsimp only at pa pb pc ab ac bc
  have total (l) (w : Fin 14 → ℝ) (hw : ∀ v, v ∉ corners (a,b,c) → w v = 0) :
      ∑ v, w v * value l v = w a * value l a + w b * value l b + w c * value l c := by
    rw [← sum_subset (subset_univ (corners (a,b,c))) fun v _ g => by rw [hw v g,zero_mul]]
    unfold corners
    rw [sum_insert (by simp [ab,ac]),sum_insert (by simp [bc]),sum_singleton,add_assoc]
  have eq (l) : u a * value l a + u b * value l b + u c * value l c =
      u' a * value l a + u' b * value l b + u' c * value l c := by
    rw [← total l u h,← total l u' h',drawValue hu,drawValue hu',e]
  have z (a b : Fin 14) : value (through a b) a = 0 ∧ value (through a b) b = 0 := by
    constructor <;> simp only [value,through] <;> ring
  have ea := eq (through b c)
  have eb := eq (through c a)
  have ec := eq (through a b)
  simp only [z,Int.cast_zero,mul_zero,add_zero,zero_add] at ea eb ec
  funext v
  by_cases g : v ∈ corners (a,b,c)
  · simp only [corners,mem_insert,mem_singleton] at g
    rcases g with rfl | rfl | rfl
    · exact mul_right_cancel₀ (Int.cast_pos.mpr pa).ne' ea
    · exact mul_right_cancel₀ (Int.cast_pos.mpr pb).ne' eb
    · exact mul_right_cancel₀ (Int.cast_pos.mpr pc).ne' ec
  · rw [h v g,h' v g]

/-- The drawing is injective. -/
lemma drawInjective {u u' : Fin 14 → ℝ} (hu : u ∈ space disc) (hu' : u' ∈ space disc)
    (e : draw u = draw u') : u = u' := by
  obtain ⟨s,hs,h⟩ := support hu
  obtain ⟨t,ht,h'⟩ := support hu'
  rcases separate s hs t ht with rfl | ⟨l,_,a,b⟩
  · exact sameTriangle hu hu' hs h h' e
  · have p (v) : 0 ≤ u v * value l v := by
      by_cases g : v ∈ corners s
      · refine mul_nonneg (hu.1 v) (Int.cast_nonneg ?_)
        have := a v g
        split at this <;> omega
      · rw [h v g,zero_mul]
    have q (v) : u' v * value l v ≤ 0 := by
      by_cases g : v ∈ corners t
      · refine mul_nonpos_of_nonneg_of_nonpos (hu'.1 v) (Int.cast_nonpos.mpr ?_)
        have := b v g
        split at this <;> omega
      · rw [h' v g,zero_mul]
    have eq : ∑ v, u v * value l v = ∑ v, u' v * value l v := by rw [drawValue hu,drawValue hu',e]
    have zero : ∑ v, u v * value l v = 0 :=
      le_antisymm (eq.trans_le (sum_nonpos fun v _ => q v)) (sum_nonneg fun v _ => p v)
    have only (v) (g : v ∉ corners t) : u v = 0 := by
      by_cases g' : v ∈ corners s
      · have pos := a v g'
        rw [ite_eq_right g] at pos
        have := (sum_eq_zero_iff_of_nonneg fun v _ => p v).mp zero v (mem_univ v)
        exact (mul_eq_zero.mp this).resolve_right (Int.cast_pos.mpr pos).ne'
      · exact h v g'
    exact sameTriangle hu hu' ht only h' e

/-- A point of the plane that lies in one of the triangles is drawn. -/
lemma drawTriangle (X Y : ℝ) (t) (ht : t ∈ tri)
    (ha : 0 ≤ ((through t.2.1 t.2.2).1 * X + (through t.2.1 t.2.2).2.1 * Y + (through t.2.1 t.2.2).2.2 : ℝ))
    (hb : 0 ≤ ((through t.2.2 t.1).1 * X + (through t.2.2 t.1).2.1 * Y + (through t.2.2 t.1).2.2 : ℝ))
    (hc : 0 ≤ ((through t.1 t.2.1).1 * X + (through t.1 t.2.1).2.1 * Y + (through t.1 t.2.1).2.2 : ℝ)) :
    ∃ u ∈ space disc, draw u = (X,Y) := by
  obtain ⟨pos,_⟩ := positive t ht
  obtain ⟨a,b,c⟩ := t
  dsimp only at pos ha hb hc
  have posR : (0 : ℝ) < value (through b c) a := Int.cast_pos.mpr pos
  simp only [through,Int.cast_sub,Int.cast_mul] at ha hb hc
  set D : ℝ := ((value (through b c) a : ℤ) : ℝ) with hD
  have hD' : D = (py b - py c : ℝ) * px a + (px c - px b : ℝ) * py a + (px b * py c - px c * py b) := by
    rw [hD]; simp only [value,through]; push_cast; ring
  set α := ((py b - py c : ℝ) * X + (px c - px b : ℝ) * Y + (px b * py c - px c * py b)) / D with hα
  set β := ((py c - py a : ℝ) * X + (px a - px c : ℝ) * Y + (px c * py a - px a * py c)) / D with hβ
  set γ := ((py a - py b : ℝ) * X + (px b - px a : ℝ) * Y + (px a * py b - px b * py a)) / D with hγ
  have a0 : 0 ≤ α := div_nonneg ha posR.le
  have b0 : 0 ≤ β := div_nonneg hb posR.le
  have c0 : 0 ≤ γ := div_nonneg hc posR.le
  let u : Fin 14 → ℝ := fun v =>
    (if v = a then α else 0) + (if v = b then β else 0) + if v = c then γ else 0
  have total (F : Fin 14 → ℝ) : ∑ v, u v * F v = α * F a + β * F b + γ * F c := by
    simp only [u,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  refine ⟨u,memSpace.mpr ⟨fun v => ?_,?_,corners (a,b,c),⟨_,ht,Subset.refl _⟩,fun v hv => ?_⟩,?_⟩
  · simp only [u]
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split <;> first | assumption | rfl
  · have := total fun _ => 1
    simp only [mul_one] at this
    rw [this,hα,hβ,hγ,← add_div,← add_div,div_eq_one_iff_eq posR.ne',hD']
    ring
  · simp only [corners,mem_insert,mem_singleton,not_or] at hv
    simp [u,hv.1,hv.2.1,hv.2.2]
  · unfold draw
    rw [total,total]
    refine Prod.ext ?_ ?_
    · change _ = X
      rw [hα,hβ,hγ]
      field_simp
      rw [hD']
      ring
    · change _ = Y
      rw [hα,hβ,hγ]
      field_simp
      rw [hD']
      ring

/-- The triangles cover the square. -/
lemma cover {X Y : ℝ} (hX : |X| ≤ 2) (hY : |Y| ≤ 2) : ∃ u ∈ space disc, draw u = (X,Y) := by
  obtain ⟨x0,x1⟩ := abs_le.mp hX
  obtain ⟨y0,y1⟩ := abs_le.mp hY
  have go (t : Fin 14 × Fin 14 × Fin 14) (ht : t ∈ tri) (A B C A' B' C' A'' B'' C'' : ℤ)
      (e : through t.2.1 t.2.2 = (A,B,C)) (e' : through t.2.2 t.1 = (A',B',C'))
      (e'' : through t.1 t.2.1 = (A'',B'',C'')) (h : 0 ≤ (A * X + B * Y + C : ℝ))
      (h' : 0 ≤ (A' * X + B' * Y + C' : ℝ)) (h'' : 0 ≤ (A'' * X + B'' * Y + C'' : ℝ)) :
      ∃ u ∈ space disc, draw u = (X,Y) :=
    drawTriangle X Y t ht (by rw [e]; exact h) (by rw [e']; exact h') (by rw [e'']; exact h'')
  by_cases h1 : (0 ≤ 0 * X + 1 * Y + 1)
  · by_cases h2 : (0 ≤ 1 * X + 0 * Y + 0)
    · by_cases h3 : (0 ≤ 1 * X - 1 * Y + 0)
      · by_cases h4 : (0 ≤ 2 * X + 1 * Y - 3)
        · exact go (4,5,12) (by simp [tri]) 1 (-1) 0 2 1 (-3) (-3) 0 6
            (by decide) (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        · by_cases h5 : (0 ≤ 1 * X + 2 * Y + 0)
          · exact go (4,12,11) (by simp [tri]) 1 (-1) 0 1 2 0 (-2) (-1) 3
              (by decide) (by decide) (by decide)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          · exact go (4,11,13) (by simp [tri]) 1 0 0 0 2 2 (-1) (-2) 0
              (by decide) (by decide) (by decide)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      · by_cases h4 : (0 ≤ 1 * X + 1 * Y - 2)
        · exact go (5,6,12) (by simp [tri]) 1 1 (-2) (-1) 1 0 0 (-2) 4
            (by decide) (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        · exact go (6,11,12) (by simp [tri]) (-1) 1 0 (-1) (-1) 2 2 0 0
            (by decide) (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    · by_cases h3 : (0 ≤ 1 * X + 1 * Y + 1)
      · by_cases h4 : (0 ≤ 1 * X + 1 * Y + 0)
        · exact go (6,7,11) (by simp [tri]) 2 2 0 (-2) 0 0 0 (-2) 4
            (by decide) (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        · by_cases h5 : (0 ≤ 2 * X + 1 * Y + 2)
          · by_cases h6 : (0 ≤ 0 * X + 1 * Y + 0)
            · exact go (7,9,11) (by simp [tri]) 0 1 0 (-2) (-2) 0 2 1 2
                (by decide) (by decide) (by decide)
                (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            · exact go (9,13,11) (by simp [tri]) (-1) 0 0 0 (-1) 0 1 1 1
                (by decide) (by decide) (by decide)
                (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          · exact go (7,8,9) (by simp [tri]) 1 1 1 (-2) (-1) (-2) 1 0 2
              (by decide) (by decide) (by decide)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      · by_cases h4 : (0 ≤ 1 * X - 1 * Y + 1)
        · by_cases h5 : (0 ≤ 1 * X + 0 * Y + 1)
          · exact go (9,10,13) (by simp [tri]) 0 1 1 (-1) (-1) (-1) 1 0 1
              (by decide) (by decide) (by decide)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          · exact go (0,10,9) (by simp [tri]) (-1) 0 (-1) 1 (-1) 1 0 1 1
              (by decide) (by decide) (by decide)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        · exact go (0,9,8) (by simp [tri]) (-1) (-1) (-1) 2 0 4 (-1) 1 (-1)
            (by decide) (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  · by_cases h2 : (0 ≤ 1 * X - 1 * Y - 1)
    · by_cases h3 : (0 ≤ 1 * X + 2 * Y + 2)
      · exact go (3,4,13) (by simp [tri]) 0 (-2) (-2) 1 2 2 (-1) 0 2
          (by decide) (by decide) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      · exact go (2,3,13) (by simp [tri]) (-1) (-2) (-2) 1 (-1) (-1) 0 3 6
          (by decide) (by decide) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    · by_cases h3 : (0 ≤ 1 * X - 1 * Y + 0)
      · by_cases h4 : (0 ≤ 1 * X + 0 * Y + 1)
        · exact go (2,13,10) (by simp [tri]) 0 (-1) (-1) 1 0 1 (-1) 1 1
            (by decide) (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        · exact go (1,2,10) (by simp [tri]) (-1) 0 (-1) 1 (-1) 0 0 1 2
            (by decide) (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      · exact go (0,1,10) (by simp [tri]) (-1) 1 0 0 (-1) (-1) 1 0 2
          (by decide) (by decide) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)

end Arche.Lessons.Morse.CutDisc
