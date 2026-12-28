import Mathlib
import Arche.Lessons.Braids.Defs

namespace Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Cord

open Arche.Lessons.Braids

abbrev B := Braid 3
abbrev Index := Fin (3 - 1)
def a : B := σ 0
def b : B := σ 1

lemma artin3 : a * b * a = b * a * b := σ_near (n := 3) 0 1 rfl

lemma calc_comm {G : Type*} [Group G] (x y : G) (h : x*y*x = y*x*y) :
    x^2 * y^2 * (x^2)⁻¹ * (y^2)⁻¹ = (x*y⁻¹)^3 := by
  have f : x*y*x⁻¹ = y⁻¹*x*y := by
    calc
      _ = y⁻¹ * (y*x*y) * x⁻¹ := by group
      _ = _ := by rw [← h]; group
  calc
    _ = x * (x*y*x⁻¹)^2 * x⁻¹ * (y^2)⁻¹ := by simp only [pow_two]; group
    _ = x*y⁻¹*x*(x*y*x⁻¹)*(y^2)⁻¹ := by nth_rw 1 [f]; simp only [pow_succ, pow_zero]; group
    _ = _ := by rw [f]; simp only [pow_succ, pow_zero]; group

theorem partA : a^2 * b^2 * (a^2)⁻¹ * (b^2)⁻¹ = (a*b⁻¹)^3 :=
  calc_comm _ _ artin3

/-- An annular diagram is recorded by its successive crossings at a chosen cut,
numbered in order of increasing radius. A Boolean records which strand passes over. -/
abbrev Word := FreeMonoid (Index × Bool)
def letter (i : Index) (s : Bool) : Word := FreeMonoid.of (i,s)

inductive Disc : Word → Word → Prop
  | second (i : Index) (s : Bool) : Disc (letter i s * letter i (!s)) 1
  | third : Disc (letter 0 true * letter 1 true * letter 0 true)
      (letter 1 true * letter 0 true * letter 1 true)

/-- Local moves in arbitrary context, and changing the cut on the annulus. -/
inductive Annular : Word → Word → Prop
  | localMoves {u v} : conGen Disc u v → Annular u v
  | rotate (u v) : Annular (u*v) (v*u)

abbrev Closed := Relation.EqvGen Annular

def readWord : Word →* B := FreeMonoid.lift fun p =>
  if p.2 then σ p.1 else (σ p.1)⁻¹

@[simp] lemma read_letter (i s) :
    readWord (letter i s) = if s then σ i else (σ (n := 3) i)⁻¹ := by
  simp [letter, readWord]

abbrev Q := PresentedMonoid Disc
abbrev q := PresentedMonoid.mk Disc

def strand (i : Index) : Qˣ where
  val := q (letter i true)
  inv := q (letter i false)
  val_inv := by
    rw [← map_mul, ← map_one q]
    exact PresentedMonoid.mk_eq_mk_of_rel (Disc.second i true)
  inv_val := by
    rw [← map_mul, ← map_one q]
    exact PresentedMonoid.mk_eq_mk_of_rel (Disc.second i false)

def picture : B →* Qˣ := Braids.lift (n := 3) strand
  (by intro i j h; omega)
  (by
    intro i j h
    have hi : i = 0 := Fin.ext (by change i.val = 0; omega)
    have hj : j = 1 := Fin.ext (by change j.val = 1; omega)
    subst i j
    apply Units.ext
    simp only [Units.val_mul, strand, ← map_mul]
    exact PresentedMonoid.mk_eq_mk_of_rel Disc.third)

lemma recover (w : Word) : (picture (readWord w)).val = q w := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of p =>
    obtain ⟨i, s⟩ := p
    change (picture (readWord (letter i s))).val = _
    cases s <;> simp [picture, letter, readWord, Braids.lift_σ, strand, q]
  | mul _ _ hu hv => simp only [map_mul, Units.val_mul, hu, hv]

lemma same {u v : Word} (h : readWord u = readWord v) : Closed u v := by
  apply Relation.EqvGen.rel _ _ ∘ Annular.localMoves
  apply PresentedMonoid.mk_eq_mk_iff.mp
  rw [← recover, ← recover, h]

lemma represent (c : B) : ∃ u, readWord u = c := by
  induction c using braid_induction with
  | one => exact ⟨1, map_one _⟩
  | gen i => exact ⟨letter i true, by simp⟩
  | inv i => exact ⟨letter i false, by simp⟩
  | mul _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x*y, map_mul _ _ _⟩

theorem conjugate {u v : Word} (h : IsConj (readWord u) (readWord v)) : Closed u v := by
  obtain ⟨c,hc⟩ := isConj_iff.mp h
  obtain ⟨x,hx⟩ := represent c
  obtain ⟨y,hy⟩ := represent c⁻¹
  refine Relation.EqvGen.trans _ (u*y*x) _ (same (by simp [hx, hy, mul_assoc])) ?_
  refine Relation.EqvGen.trans _ (x*(u*y)) _ (.rel _ _ (.rotate _ _)) ?_
  apply same
  rw [map_mul, map_mul, hx, hy, ← mul_assoc, hc]

lemma mirror : IsConj ((a*b⁻¹)^3) ((a⁻¹*b)^3) := by
  let D := a*b*a
  have ha : D*a = b*D := by
    calc
      _ = b*a*b*a := by rw [show D = b*a*b from artin3]
      _ = _ := by unfold D; group
  have hb : D*b = a*D := by
    calc
      _ = a*(b*a*b) := by unfold D; group
      _ = _ := by rw [← artin3]
  have ca : MulAut.conj D a = b := by rw [MulAut.conj_apply, ha]; group
  have cb : MulAut.conj D b = a := by rw [MulAut.conj_apply, hb]; group
  apply IsConj.trans (b := (b*a⁻¹)^3)
  · apply isConj_iff.mpr
    exact ⟨D, show MulAut.conj D ((a*b⁻¹)^3) = (b*a⁻¹)^3 by rw [map_pow, map_mul, map_inv, ca, cb]⟩
  · exact isConj_iff.mpr ⟨b⁻¹, by simp only [pow_succ, pow_zero]; group⟩

/-! Radial geometry. Work in the Euclidean plane x+y+z=0 in three-space,
with squared length (d²/2)(x²+y²+z²). The centres are the three cyclic
orders of (2,-1,-1)/3. In each chart the first named circle is above
the second, the second above the third, the third above the first. -/

noncomputable section

def normSq (d x y z : ℝ) := d^2/2*(x^2+y^2+z^2)
def radius (A C x : ℝ) := (x + Real.sqrt (x^2 + A*C))/A

lemma centre (d : ℝ) :
    normSq d (2/3) (-1/3) (-1/3) = d^2/3 ∧
    normSq d (2/3 - -1/3) (-1/3 - 2/3) (-1/3 - -1/3) = d^2 := by
  constructor <;> unfold normSq <;> ring

lemma inside {R d : ℝ} (hd : 0 < d) (h : d < Real.sqrt 3 * R) :
    0 < 2*R^2/d^2 - 2/3 := by
  have hh := pow_lt_pow_left₀ h hd.le (show (2 : ℕ) ≠ 0 by decide)
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hh
  rw [sub_pos, lt_div_iff₀ (by positivity)]
  linarith

lemma root {A C : ℝ} (ha : 0 < A) (hc : 0 < C) (x : ℝ) :
    0 < radius A C x ∧ A * radius A C x ^ 2 - 2*x*radius A C x = C := by
  have hs := Real.sq_sqrt (show 0 ≤ x^2 + A*C by positivity)
  have ht := Real.sqrt_nonneg (x^2 + A*C)
  unfold radius
  constructor
  · apply div_pos _ ha
    nlinarith [mul_pos ha hc]
  · field_simp
    nlinarith

lemma root_order {A C x y u v : ℝ} (ha : 0 < A) (hc : 0 < C)
    (hu : 0 < u) (hv : 0 < v)
    (hx : A*u^2 - 2*x*u = C) (hy : A*v^2 - 2*y*v = C) :
    u < v ↔ x < y := by
  have h : (v-u)*(A*u*v+C) = (y-x)*(2*u*v) := by
    linear_combination u * hy - v * hx
  rw [← sub_pos, ← sub_pos (b := x), ← mul_pos_iff_of_pos_right
    (show 0 < A*u*v+C by positivity), h, mul_pos_iff_of_pos_right (by positivity)]

lemma radial_order {A C : ℝ} (ha : 0 < A) (hc : 0 < C) :
    StrictMono (radius A C) := by
  intro x y h
  exact (root_order ha hc (root ha hc x).1 (root ha hc y).1
    (root ha hc x).2 (root ha hc y).2).mpr h

/-- Every ray meets the circle exactly once. Cyclic permutation gives the
other circles, with exactly the same quadratic coefficient and constant. -/
lemma circle {d R : ℝ} (hd : 0 < d) (hr : d < Real.sqrt 3 * R)
    {x y z : ℝ} (h : x + y + z = 0) (ha : 0 < x^2+y^2+z^2) (u : ℝ) :
    (0 < u ∧ normSq d (u*x-2/3) (u*y+1/3) (u*z+1/3) = R^2) ↔
      u = radius (x^2+y^2+z^2) (2*R^2/d^2 - 2/3) x := by
  have e : normSq d (u*x-2/3) (u*y+1/3) (u*z+1/3) = R^2 ↔
      (x^2+y^2+z^2)*u^2 - 2*x*u = 2*R^2/d^2 - 2/3 := by
    unfold normSq
    rw [eq_sub_iff_add_eq, eq_div_iff (by positivity : d^2 ≠ 0)]
    constructor
    · intro he
      linear_combination 2*he - 2/3*d^2*u*h
    · intro he
      linear_combination he/2 + 1/3*d^2*u*h
  rw [e]
  have hc := inside hd hr
  have r := root ha hc x
  constructor
  · rintro ⟨hu,he⟩
    exact le_antisymm
      (le_of_not_gt fun l => (lt_irrefl x) ((root_order ha hc r.1 hu r.2 he).mp l))
      (le_of_not_gt fun l => (lt_irrefl x) ((root_order ha hc hu r.1 he r.2).mp l))
  · rintro rfl
    exact r

/-- The closed sector from (2,-1,-1) to (1,1,-2) is precisely x ≥ y ≥ z.
The six orders exhaust the plane. Its two walls give, respectively,
an inner and an outer crossing. -/
lemma sector {x y z : ℝ} (h : x+y+z = 0) :
    (x ≥ y ∧ y ≥ z) ↔ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
      x = 2*s+t ∧ y = -s+t ∧ z = -s-2*t := by
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨(x-y)/3, (y-z)/3, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
  · rintro ⟨s,t,hs,ht,rfl,rfl,rfl⟩
    constructor <;> linarith

lemma sectors (x y z : ℝ) :
    (x ≥ z ∧ z ≥ y) ∨ (x ≥ y ∧ y ≥ z) ∨ (y ≥ x ∧ x ≥ z) ∨
    (y ≥ z ∧ z ≥ x) ∨ (z ≥ y ∧ y ≥ x) ∨ (z ≥ x ∧ x ≥ y) := by
  grind

def onRay (C x y z : ℝ) := radius (x^2+y^2+z^2) C

lemma sweep {C : ℝ} (hc : 0 < C) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    let x := 2*s+t
    let y := -s+t
    let z := -s-2*t
    let r := onRay C x y z
    r z < r y ∧ r y < r x ∧
    let l := onRay C x z y
    l z < l y ∧ l y < l x ∧
    let m := onRay C y x z
    m z < m y ∧ m y < m x := by
  dsimp only [onRay]
  have h := sq_pos_of_pos (show 0 < 2*s+t by positivity)
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply radial_order (by positivity) hc <;> linarith

lemma walls {C : ℝ} (hc : 0 < C) {s : ℝ} (hs : 0 < s) :
    let r := onRay C (2*s) (-s) (-s)
    let l := onRay C s s (-2*s)
    r (-s) < r (2*s) ∧ l (-2*s) < l s := by
  dsimp only [onRay]
  constructor <;> apply radial_order (by positivity) hc <;> linarith


/-- For each crossing record the two incoming radii (upper, lower)
and the radius of the untouched circle. An absent reversal gives no letter. -/
def event (u v w u' v' : ℝ) : Word :=
  if (u < v ∧ v' < u') ∨ (v < u ∧ u' < v') then
    letter (if w > u then 0 else 1) (decide (u < v))
  else 1

/-- In each cyclic chart Y passes over Z, then X over Y. Samples
lie strictly in the consecutive sectors x>z>y, x>y>z, y>x>z. -/
def chart (C s t : ℝ) :=
  let x := 2*s+t
  let y := -s+t
  let z := -s-2*t
  let l := onRay C x z y
  let r := onRay C x y z
  let m := onRay C y x z
  event (l z) (l y) (l x) (r y) (r z) *
    event (r x) (r y) (r z) (m y) (m x)

def rings (d R s t : ℝ) := chart (2*R^2/d^2 - 2/3) s t ^ 3

theorem rings_word {d R s t : ℝ} (hd : 0 < d) (hr : d < Real.sqrt 3 * R)
    (hs : 0 < s) (ht : 0 < t) :
    rings d R s t = (letter 0 true * letter 1 false)^3 := by
  have H := sweep (inside hd hr) hs ht
  dsimp only at H
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := H
  unfold rings chart
  dsimp only
  simp [event, h₁, h₃, h₆, h₂, h₂.not_gt, (h₁.trans h₂).not_gt, h₃.trans h₄]

def swap : Word →* Word := FreeMonoid.lift fun p => letter p.1 (!p.2)
@[simp] lemma swap_letter (i s) : swap (letter i s) = letter i (!s) := by
  simp [swap, letter]

theorem partB {d R s t : ℝ} (hd : 0 < d) (hr : d < Real.sqrt 3 * R)
    (hs : 0 < s) (ht : 0 < t) :
    Closed ((letter 0 true * letter 1 false)^3) (rings d R s t) ∧
    Closed (rings d R s t) (swap (rings d R s t)) := by
  rw [rings_word hd hr hs ht]
  refine ⟨.refl _, conjugate ?_⟩
  simpa [a,b] using mirror

/-! Looking along the wall from below. Slots 0,1,2 are left, between
and right. A moving strand below a nail passes over it in this view. -/

open scoped Real

structure Wall where
  p : ℝ
  q : ℝ
  star : ℂ
  r : ℝ
  pos : 0 < r
  gap : 2*r < q-p
  left : p < star.re
  right : star.re < q
  below : star.im < 0

def chamber (W : Wall) (i : Fin 3) (z : ℂ) : Prop :=
  if i = 0 then z.re < W.p else if i = 1 then W.p < z.re ∧ z.re < W.q
  else W.q < z.re

def joint (i j : Fin 3) (z : ℂ) : Word :=
  if i = j then 1 else
  letter (if i = 0 ∨ j = 0 then 0 else 1)
    (if i < j then decide (z.im < 0) else decide (0 < z.im))

/-- Read a piecewise projection by its open chambers and the order
changes at their boundaries. A tangential contact leaves the chamber unchanged. -/
inductive Run (W : Wall) : {x y : ℂ} → Path x y → Fin 3 → Fin 3 → Word → Prop
  | piece {x y : ℂ} (g : Path x y) (i : Fin 3)
      (h : ∀ t : unitInterval, 0 < t.val → t.val < 1 → chamber W i (g t)) :
      Run W g i i 1
  | join {x y z : ℂ} {g : Path x y} {f : Path y z} {i j k l : Fin 3} {u v : Word}
      (hg : Run W g i j u) (hf : Run W f k l v) :
      Run W (g.trans f) i l (u * joint j k y * v)
  | back {x y : ℂ} {g : Path x y} {i j : Fin 3} {u : Word}
      (hg : Run W g i j u) : Run W g.symm j i (swap (star u))

def pole (p r : ℝ) : ℂ := ⟨p,-r⟩

/-- Clockwise from bottom to top, then (with -r) from top to bottom. -/
def half (p r : ℝ) : Path (pole p r) (pole p (-r)) where
  toFun t := ⟨p-r*Real.sin (π*t.val), -r*Real.cos (π*t.val)⟩
  continuous_toFun := by
    change Continuous (fun t : unitInterval => Complex.equivRealProdCLM.symm
      (p-r*Real.sin (π*t.val), -r*Real.cos (π*t.val)))
    fun_prop
  source' := by simp [pole]
  target' := by simp [pole]

def generator (W : Wall) (p : ℝ) : Path W.star W.star :=
  let l := Path.segment W.star (pole p W.r)
  let h := half p W.r
  let k := (half p (-W.r)).cast rfl (by simp)
  ((l.trans h).trans k).trans l.symm

lemma spoke (W : Wall) (p : ℝ) (hp : p = W.p ∨ p = W.q) :
    Run W (Path.segment W.star (pole p W.r)) 1 1 1 := by
  apply Run.piece
  intro t ht hu
  change chamber W 1 (AffineMap.lineMap W.star (pole p W.r) t.val)
  simp [chamber, AffineMap.lineMap_apply_module', pole]
  rcases hp with rfl|rfl <;> constructor <;> nlinarith [W.left,W.right]

lemma halfRun (W : Wall) (p r : ℝ) (i : Fin 3)
    (h : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ y : ℝ, chamber W i ⟨p-r*a,y⟩) :
    Run W (half p r) i i 1 := by
  apply Run.piece
  intro t ht hu
  exact h _ (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos])) (Real.sin_le_one _) _

lemma returnRun (W : Wall) (p : ℝ) (i : Fin 3)
    (h : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ y : ℝ, chamber W i ⟨p+W.r*a,y⟩) :
    Run W ((half p (-W.r)).cast rfl (show pole p W.r = pole p (- -W.r) by simp)) i i 1 := by
  apply Run.piece
  intro t ht hu
  change chamber W i ⟨p - -W.r * Real.sin (π*t.val), _⟩
  rw [neg_mul, sub_neg_eq_add]
  exact h _ (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos])) (Real.sin_le_one _) _

lemma first (W : Wall) :
    Run W (generator W W.p) 1 1 (letter 0 false * letter 0 false) := by
  have l := spoke W W.p (.inl rfl)
  have h : Run W (half W.p W.r) 0 0 1 := by
    apply halfRun
    intro a ha _ _
    simp [chamber, mul_pos W.pos ha]
  have k := returnRun W W.p 1 (by
    intro a ha h _
    simp [chamber]
    constructor <;> nlinarith [W.pos, W.gap])
  simpa [generator, joint, pole, W.pos, W.pos.not_gt] using
    (((l.join h).join k).join l.back)

lemma second (W : Wall) :
    Run W (generator W W.q) 1 1 (letter 1 false * letter 1 false) := by
  have l := spoke W W.q (.inr rfl)
  have h : Run W (half W.q W.r) 1 1 1 := by
    apply halfRun
    intro a ha hu _
    simp [chamber]
    constructor <;> nlinarith [W.pos,W.gap]
  have k := returnRun W W.q 2 (by
    intro a ha _ _
    simp [chamber, mul_pos W.pos ha])
  simpa [generator, joint, pole, W.pos, W.pos.not_gt] using
    (((l.join h).join k).join l.back)

def model (W : Wall) : Path W.star W.star :=
  let g := generator W W.p
  let h := generator W W.q
  ((g.trans h).trans g.symm).trans h.symm

def nailWord : Word :=
  let x := letter 0 false * letter 0 false
  let y := letter 1 false * letter 1 false
  x * y * swap (star x) * swap (star y)

theorem read_cord (W : Wall) : Run W (model W) 1 1 nailWord := by
  simpa [model, joint, nailWord] using
    ((((first W).join (second W)).join (first W).back).join (second W).back)

theorem negative :
    readWord nailWord = (a⁻¹*b)^3 := by
  have h : a⁻¹*b⁻¹*a⁻¹ = b⁻¹*a⁻¹*b⁻¹ := by
    simpa [mul_assoc] using congrArg Inv.inv artin3
  have e := calc_comm _ _ h
  simpa [nailWord, pow_two, a, b, letter, swap, readWord] using e

/-- Explicit form of equality of based loop classes in the twice punctured
plane. All slices of the homotopy avoid both punctures. -/
structure Deform (W : Wall) (γ : Path W.star W.star) where
  H : γ.Homotopy (model W)
  avoid : ∀ u, H u ≠ (W.p : ℂ) ∧ H u ≠ (W.q : ℂ)

def strands (W : Wall) (z : ℂ) (i : Fin 3) : ℂ :=
  if i = 0 then W.p else if i = 1 then z else W.q

theorem separate (W : Wall) {z : ℂ} (h : z ≠ W.p ∧ z ≠ W.q) :
    Function.Injective (strands W z) := by
  have pq : (W.p : ℂ) ≠ W.q := by exact_mod_cast (W.left.trans W.right).ne
  intro i j
  fin_cases i <;> fin_cases j <;> simp [strands, pq, pq.symm, h.1, h.2, h.1.symm, h.2.symm]

variable {W : Wall} {γ : Path W.star W.star}

def liftDepth (D : Deform W γ) (u : unitInterval) (s : Fin 3 × unitInterval) : ℂ × ℝ :=
  (strands W (D.H (u,s.2)) s.1,s.2.val)

theorem isotopy (D : Deform W γ) :
    (∀ i, Continuous (fun p : unitInterval × unitInterval => liftDepth D p.1 (i,p.2))) ∧
    (∀ u, Function.Injective (liftDepth D u)) ∧
    (∀ i s, liftDepth D 0 (i,s) = (strands W (γ s) i,s.val)) ∧
    (∀ i s, liftDepth D 1 (i,s) = (strands W (model W s) i,s.val)) ∧
    ∀ u i s, s = 0 ∨ s = 1 → liftDepth D u (i,s) = (strands W W.star i,s.val) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [liftDepth,strands] <;> constructor <;> fun_prop
  · rintro u ⟨i,s⟩ ⟨j,t⟩ h
    have e : s = t := Subtype.ext (congrArg Prod.snd h)
    subst t
    exact Prod.ext (separate W (D.avoid (u,s)) (congrArg Prod.fst h)) rfl
  · intro i s
    have e : D.H (0,s) = γ s := D.H.toHomotopy.apply_zero s
    rw [liftDepth, e]
  · intro i s
    have e : D.H (1,s) = model W s := D.H.toHomotopy.apply_one s
    rw [liftDepth, e]
  · rintro u i s (rfl|rfl)
    · have e : D.H (u,0) = W.star := (D.H.eval u).source
      rw [liftDepth, e]
    · have e : D.H (u,1) = W.star := (D.H.eval u).target
      rw [liftDepth, e]

/-! Closing arcs. Extend each end a little in the depth direction, then
travel out to distance parameter L in the corresponding exterior plane.
Connect the two far ends by a straight segment parallel to depth. -/

/-- u is the deformation parameter and v is distance in the taxicab metric. -/
def ray (W : Wall) (i : Fin 3) (u v : ℝ) : ℂ :=
  if i = 0 then ⟨W.p-(1-u)*v,-u*v⟩ else if i = 1 then
    ⟨W.star.re,W.star.im-v⟩ else ⟨W.q+(1-u)*v,-u*v⟩

lemma ray_order (W : Wall) {u v w : ℝ} (hu : u ≤ 1) (hv : 0 ≤ v) (hw : 0 ≤ w)
    {i j : Fin 3} (h : i < j) : (ray W i u v).re < (ray W j u w).re := by
  have lv := mul_nonneg (sub_nonneg.mpr hu) hv
  have lw := mul_nonneg (sub_nonneg.mpr hu) hw
  fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [ray] <;> linarith [W.left, W.right]

lemma ray_inj (W : Wall) {u v w : ℝ} (hu : u ≤ 1) (hv : 0 ≤ v) (hw : 0 ≤ w)
    {i j : Fin 3} (h : ray W i u v = ray W j u w) : i = j ∧ v = w := by
  rcases lt_trichotomy i j with hj|rfl|hj
  · exact absurd (congrArg Complex.re h) (ray_order W hu hv hw hj).ne
  · refine ⟨rfl,?_⟩
    have h₁ := congrArg Complex.re h
    have h₂ := congrArg Complex.im h
    fin_cases i <;> norm_num [ray] at h₁ h₂ <;> grind
  · exact absurd (congrArg Complex.re h.symm) (ray_order W hu hw hv hj).ne

lemma ray_shape (W : Wall) (i : Fin 3) :
    Continuous (fun p : ℝ × ℝ => ray W i p.1 p.2) ∧
    (∀ u, ray W i u 0 = strands W W.star i) ∧
    (∀ v, ray W i 1 v = strands W W.star i - v * Complex.I) := by
  refine ⟨?_,?_,?_⟩
  · rw [← (Complex.equivRealProdCLM.toHomeomorph.comp_continuous_iff)]
    change Continuous (fun p : ℝ × ℝ => ((ray W i p.1 p.2).re, (ray W i p.1 p.2).im))
    fin_cases i <;> simp [ray] <;> constructor <;> fun_prop
  · intro u
    fin_cases i <;> apply Complex.ext <;> simp [ray, strands]
  · intro v
    fin_cases i <;> apply Complex.ext <;> simp [ray, strands]

def size (W : Wall) (z : ℂ) :=
  |W.p-z.re| + |z.re-W.q| + |W.star.im-z.im| + |z.im|

lemma far (W : Wall) (L u : ℝ) (i : Fin 3) : L ≤ size W (ray W i u L) := by
  generalize hh : ray W i u L = z
  have h₁ := congrArg Complex.re hh
  have h₂ := congrArg Complex.im hh
  unfold size
  have e₁ := le_abs_self (W.p-z.re)
  have e₂ := le_abs_self (z.re-W.q)
  have e₃ := le_abs_self (W.star.im-z.im)
  have e₄ := neg_le_abs z.im
  have a₁ := abs_nonneg (W.p-z.re)
  have a₂ := abs_nonneg (z.re-W.q)
  have a₃ := abs_nonneg (W.star.im-z.im)
  have a₄ := abs_nonneg z.im
  fin_cases i <;> norm_num [ray] at h₁ h₂ <;> linarith

def Outside (D : Deform W γ) (L : ℝ) : Prop :=
  ∀ i u s, size W (liftDepth D u (i,s)).1 < L

theorem enough_space (D : Deform W γ) : ∃ L : ℝ, 0 < L ∧ Outside D L := by
  let f (p : Fin 3 × unitInterval × unitInterval) :=
    size W (liftDepth D p.2.1 (p.1,p.2.2)).1
  have hf : Continuous f := by
    have hc : Continuous (fun p : Fin 3 × unitInterval × unitInterval =>
        liftDepth D p.2.1 (p.1,p.2.2)) := by
      apply continuous_prod_of_discrete_left.mpr
      exact (isotopy D).1
    unfold f size
    fun_prop
  obtain ⟨b,hb⟩ := (isCompact_range hf).bddAbove
  refine ⟨max b 0 + 1,by positivity, ?_⟩
  intro i u s
  have h : f (i,u,s) ≤ b := hb (Set.mem_range_self _)
  exact lt_of_le_of_lt h (by linarith [le_max_left b 0])

/-- The returning depth segments miss the entire deformation, even after
forgetting depth. The outward pieces in the two external planes are
disjoint by ray_inj. At the end every outward piece is vertical. -/
theorem closing (D : Deform W γ) {L : ℝ} (h : Outside D L) :
    (∀ i j u t s, ray W j t L ≠ (liftDepth D u (i,s)).1) ∧
    (∀ u ≤ 1, ∀ i j v w, 0 ≤ v → 0 ≤ w →
      ray W i u v = ray W j u w → i = j ∧ v = w) ∧
    (∀ i v, ray W i 1 v = strands W W.star i - v * Complex.I) := by
  refine ⟨?_, fun _ hu _ _ _ _ hv hw => ray_inj W hu hv hw,
    fun i => (ray_shape W i).2.2⟩
  intro i j u t s he
  have e := far W L t j
  rw [he] at e
  exact (h i u s).not_ge e

lemma after_extension {d R s t : ℝ} (hd : 0 < d) (hr : d < Real.sqrt 3 * R)
    (hs : 0 < s) (ht : 0 < t) (D : Deform W γ) {L : ℝ} (h : Outside D L) :
    (∀ u, Function.Injective (liftDepth D u)) ∧
    (∀ i j u a b, ray W j a L ≠ (liftDepth D u (i,b)).1) ∧
    (∀ u ≤ 1, ∀ i j v w, 0 ≤ v → 0 ≤ w →
      ray W i u v = ray W j u w → i = j ∧ v = w) ∧
    (∀ i v, ray W i 1 v = strands W W.star i - v * Complex.I) ∧
    ∃ w, Run W (model W) 1 1 w ∧ Closed w (rings d R s t) := by
  obtain ⟨out,inj,down⟩ := closing D h
  refine ⟨(isotopy D).2.1,out,inj,down,nailWord,read_cord W,conjugate ?_⟩
  rw [negative, rings_word hd hr hs ht]
  simpa [a,b] using mirror.symm


lemma ray_start (W : Wall) (v : ℝ) :
    ray W 0 0 v = (W.p : ℂ) - v ∧ ray W 1 0 v = W.star - v * Complex.I ∧
    ray W 2 0 v = (W.q : ℂ) + v := by
  refine ⟨?_,?_,?_⟩ <;> apply Complex.ext <;> simp [ray]

/-- Initially even moving a return farther out on its original ray misses
the three strands. This only concerns the given loop, not its homotopy. -/
def Remote (W : Wall) (γ : Path W.star W.star) (L : ℝ) : Prop :=
  ∀ v ≥ L, ∀ i j s, ray W j 0 v ≠ strands W (γ s) i

theorem remote_exists (D : Deform W γ) : ∃ L : ℝ, 0 < L ∧ Remote W γ L := by
  obtain ⟨L,hL,h⟩ := enough_space D
  refine ⟨L,hL,?_⟩
  intro v hv i j s
  have e := (closing D (L := v) fun i u s => (h i u s).trans_le hv).1 i j 0 0 s
  rwa [(isotopy D).2.2.1] at e

/-- A certificate for the diagram read after closing. The three successive
motions are extension along the original rays, deformation at fixed depths
and rotation of the two outer rays. The two external planes are disjoint
from the open strands by depth. On the final vertical returns the order
is fixed from left to right, giving the identity part of the annular word. -/
def Draws (W : Wall) (γ : Path W.star W.star) (L : ℝ) (w : Word) : Prop :=
  ∃ (D : Deform W γ) (M : ℝ), L ≤ M ∧
    (∀ v ∈ Set.Icc L M, ∀ i j s, ray W j 0 v ≠ strands W (γ s) i) ∧
    (∀ u, Function.Injective (liftDepth D u)) ∧
    (∀ i j u t s, ray W j t M ≠ (liftDepth D u (i,s)).1) ∧
    (∀ u ≤ 1, ∀ i j v z, 0 ≤ v → 0 ≤ z →
      ray W i u v = ray W j u z → i = j ∧ v = z) ∧
    (∀ i v, ray W i 1 v = strands W W.star i - v * Complex.I) ∧
    (∀ i j : Fin 3, i < j → ∀ v z : ℝ, 0 ≤ v → 0 ≤ z →
      (ray W i 1 v).re < (ray W j 1 z).re) ∧
    Run W (D.H.eval 1) 1 1 w

theorem partC {d R : ℝ} (hd : 0 < d) (hr : d < Real.sqrt 3 * R)
    (D : Deform W γ) {L : ℝ} (h : Remote W γ L) :
    ∃ w, Draws W γ L w ∧ Closed w (rings d R 1 1) := by
  obtain ⟨M,_,hm⟩ := enough_space D
  have out : Outside D (max L M) := fun i u s => (hm i u s).trans_le (le_max_right _ _)
  obtain ⟨iso,avoid,inj,down,w,run,closed⟩ := after_extension hd hr
    (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 1 by norm_num) D out
  refine ⟨w,⟨D,max L M,le_max_left _ _,fun v hv => h v hv.1,iso,avoid,inj,down,
    fun _ _ hij _ _ hv hz => ray_order W le_rfl hv hz hij,?_⟩,closed⟩
  have he : D.H.eval 1 = model W := by
    apply Path.ext
    funext s
    exact D.H.toHomotopy.apply_one s
  rwa [he]

end


theorem certificate :
    a^2 * b^2 * (a^2)⁻¹ * (b^2)⁻¹ = (a*b⁻¹)^3 ∧
    ∀ d R : ℝ, 0 < d → d < Real.sqrt 3 * R →
      (∀ s t : ℝ, 0 < s → 0 < t →
        Closed ((letter 0 true * letter 1 false)^3) (rings d R s t) ∧
        Closed (rings d R s t) (swap (rings d R s t))) ∧
      ∀ (W : Wall) (γ : Path W.star W.star), Deform W γ →
        (∃ L : ℝ, 0 < L ∧ Remote W γ L) ∧
        ∀ L, Remote W γ L → ∃ w, Draws W γ L w ∧ Closed w (rings d R 1 1) :=
  ⟨partA,fun _ _ hd hr => ⟨fun _ _ hs ht => partB hd hr hs ht,
    fun _ _ D => ⟨remote_exists D, fun _ h => partC hd hr D h⟩⟩⟩

end Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Cord

