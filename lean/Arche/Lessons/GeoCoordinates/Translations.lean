import Arche.Lessons.GeoCoordinates.Plane

/-! Desargues's theorem as a property of an affine plane, and the translations it provides. -/

namespace Arche.Lessons.GeoCoordinates.Plane.AffinePlane
variable {P : Type*}

/-- The condition (D1) of geo.coordinates.desargues, for three different parallel lines. -/
class D1 (A : AffinePlane P) : Prop where
  out : ∀ a ∈ A.lines, ∀ b ∈ A.lines, ∀ c ∈ A.lines, a ≠ b → a ≠ c → b ≠ c →
    Par a b → Par a c → Par b c →
    ∀ X ∈ a, ∀ X' ∈ a, ∀ Y ∈ b, ∀ Y' ∈ b, ∀ Z ∈ c, ∀ Z' ∈ c,
    Par (A.ln X Y) (A.ln X' Y') → Par (A.ln X Z) (A.ln X' Z') → Par (A.ln Y Z) (A.ln Y' Z')

/-- The condition (D2) of geo.coordinates.desargues, for three different lines through `O`. -/
class D2 (A : AffinePlane P) : Prop where
  out : ∀ O, ∀ a ∈ A.lines, ∀ b ∈ A.lines, ∀ c ∈ A.lines, a ≠ b → a ≠ c → b ≠ c →
    O ∈ a → O ∈ b → O ∈ c →
    ∀ X ∈ a, ∀ X' ∈ a, ∀ Y ∈ b, ∀ Y' ∈ b, ∀ Z ∈ c, ∀ Z' ∈ c,
    X ≠ O → X' ≠ O → Y ≠ O → Y' ≠ O → Z ≠ O → Z' ≠ O →
    Par (A.ln X Y) (A.ln X' Y') → Par (A.ln X Z) (A.ln X' Z') → Par (A.ln Y Z) (A.ln Y' Z')

variable (A : AffinePlane P)

open Classical in
/-- The parallel to `l` through `p`. -/
noncomputable def pl (l : Set P) (p : P) : Set P :=
  if h : l ∈ A.lines then (through h p).choose else ∅

variable {A} {l m n : Set P} {p q r r' s u v x y : P}

lemma pl_spec (hl : l ∈ A.lines) (p : P) :
    A.pl l p ∈ A.lines ∧ p ∈ A.pl l p ∧ Par (A.pl l p) l := by
  unfold pl; rw [dite_eq_left hl]; exact (through hl p).choose_spec
lemma pl_line (hl : l ∈ A.lines) (p : P) : A.pl l p ∈ A.lines := (pl_spec hl p).1
lemma pl_mem (hl : l ∈ A.lines) (p : P) : p ∈ A.pl l p := (pl_spec hl p).2.1
lemma pl_par (hl : l ∈ A.lines) (p : P) : Par (A.pl l p) l := (pl_spec hl p).2.2
lemma pl_eq (hl : l ∈ A.lines) (hm : m ∈ A.lines) (a : p ∈ m) (h : Par m l) : A.pl l p = m :=
  (par_trans (pl_line hl p) hl hm (pl_par hl p) h.symm).eq (pl_mem hl p) a
lemma pl_class (hl : l ∈ A.lines) (hm : m ∈ A.lines) (h : Par m l) (p : P) :
    A.pl m p = A.pl l p :=
  (pl_eq hl (pl_line hm p) (pl_mem hm p) (par_trans (pl_line hm p) hm hl (pl_par hm p) h)).symm
lemma pl_same (hl : l ∈ A.lines) (h : q ∈ A.pl l p) : A.pl l q = A.pl l p :=
  pl_eq hl (pl_line hl p) h (pl_par hl p)
lemma pl_off (hl : l ∈ A.lines) (h : p ∉ l) (a : x ∈ A.pl l p) : x ∉ l := fun b =>
  h ((pl_par hl p).eq a b ▸ pl_mem hl p)

variable (A) in
open Classical in
/-- The fourth corner `f(S)`: the common point of the parallel to `l` through `s` and the
parallel to `ps` through `q`. -/
noncomputable def F (l : Set P) (p q s : P) : P :=
  if h : ∃ x, x ∈ A.pl l s ∧ x ∈ A.pl (A.ln p s) q then h.choose else s

lemma ne_of (a : p ∈ l) (b : s ∉ l) : p ≠ s := by rintro rfl; exact b a

lemma cross (_ : l ∈ A.lines) (pl' : p ∈ l) (hs : s ∉ l) : ¬ Par (A.ln p s) l := fun h =>
  hs (h.eq (ln_left (ne_of pl' hs)) pl' ▸ ln_right (ne_of pl' hs))

lemma F_spec (hl : l ∈ A.lines) (hp : p ∈ l) (hs : s ∉ l) (q : P) :
    A.F l p q s ∈ A.pl l s ∧ A.F l p q s ∈ A.pl (A.ln p s) q := by
  have hk := ln_line (A := A) (ne_of hp hs)
  have ex : ∃ x, x ∈ A.pl l s ∧ x ∈ A.pl (A.ln p s) q := meet fun h =>
    cross hl hp hs (par_trans hk (pl_line hk q) hl (pl_par hk q).symm
      (par_trans (pl_line hk q) (pl_line hl s) hl h.symm (pl_par hl s)))
  unfold F; rw [dite_eq_left ex]; exact ex.choose_spec

lemma F_off (hl : l ∈ A.lines) (hp : p ∈ l) (hs : s ∉ l) (q : P) : A.F l p q s ∉ l :=
  pl_off hl hs (F_spec hl hp hs q).1

lemma F_par (hl : l ∈ A.lines) (hp : p ∈ l) (hq : q ∈ l) (hs : s ∉ l) :
    Par (A.ln q (A.F l p q s)) (A.ln p s) := by
  have hk := ln_line (A := A) (ne_of hp hs)
  rw [ln_eq (pl_line hk q) (ne_of hq (F_off hl hp hs q)) (pl_mem hk q) (F_spec hl hp hs q).2]
  exact pl_par hk q

/-- The two properties that define `f(s)`. -/
lemma F_eq (hl : l ∈ A.lines) (hp : p ∈ l) (hq : q ∈ l) (hs : s ∉ l) (a : x ∈ A.pl l s)
    (b : Par (A.ln q x) (A.ln p s)) : A.F l p q s = x := by
  have hk := ln_line (A := A) (ne_of hp hs)
  have qx := ne_of hq (pl_off hl hs a)
  have c := F_spec hl hp hs q
  rw [pl_eq hk (ln_line qx) (ln_left qx) b] at c
  refine one (pl_line hl s) (ln_line qx) (fun e => cross hl hp hs ?_) c.1 c.2 a (ln_right qx)
  exact par_trans hk (ln_line qx) hl b.symm (e ▸ pl_par hl s)

/-- Step 1: the shift outside one line. -/
lemma shift [D1 A] (hl : l ∈ A.lines) (hp : p ∈ l) (hq : q ∈ l) (hs : s ∉ l) (hu : u ∉ l)
    (su : s ≠ u) : A.F l p q s ≠ A.F l p q u ∧
      Par (A.ln (A.F l p q s) (A.F l p q u)) (A.ln s u) := by
  have fs := F_spec hl hp hs q
  have fu := F_spec hl hp hu q
  by_cases e : A.pl l s = A.pl l u
  · have eq : A.pl l s = A.ln s u :=
      (ln_eq (pl_line hl s) su (pl_mem hl s) (e ▸ pl_mem hl u)).symm
    have ps := ne_of hp hs
    have pu := ne_of hp hu
    have ne : A.F l p q s ≠ A.F l p q u := fun k => by
      have a := F_par hl hp hq hs
      have b := F_par hl hp hq hu
      rw [← k] at b
      have c := (par_trans (ln_line ps) (ln_line (ne_of hq (F_off hl hp hs q))) (ln_line pu)
        a.symm b).eq (ln_left ps) (ln_left pu)
      have d := ln_eq (ln_line ps) su (ln_right ps) (c ▸ ln_right pu)
      exact pl_off hl hs (by rw [eq, d]; exact ln_left ps) hp
    refine ⟨ne, ?_⟩
    rw [ln_eq (pl_line hl s) ne fs.1 (e ▸ fu.1), eq]
    exact Par.refl _
  · have ls : l ≠ A.pl l s := fun k => hs (k ▸ pl_mem hl s)
    have lu : l ≠ A.pl l u := fun k => hu (k ▸ pl_mem hl u)
    have par := par_trans (pl_line hl s) hl (pl_line hl u) (pl_par hl s) (pl_par hl u).symm
    refine ⟨fun k => e (par.eq fs.1 (k ▸ fu.1)), ?_⟩
    exact (D1.out l hl _ (pl_line hl s) _ (pl_line hl u) ls lu e (pl_par hl s).symm
      (pl_par hl u).symm par p hp q hq s (pl_mem hl s) _ fs.1 u (pl_mem hl u) _ fu.1
      (F_par hl hp hq hs).symm (F_par hl hp hq hu).symm).symm

lemma F_ne (hl : l ∈ A.lines) (hp : p ∈ l) (hq : q ∈ l) (pq : p ≠ q) (hs : s ∉ l) :
    A.F l p q s ≠ s := fun e => by
  have a := F_par hl hp hq hs
  rw [e] at a
  have ps := ne_of hp hs
  have qs := ne_of hq hs
  have b := a.eq (ln_right qs) (ln_right ps)
  exact hs (ln_eq hl pq hp hq ▸ ln_eq (ln_line ps) pq (ln_left ps) (b ▸ ln_left qs) ▸ ln_right ps)

/-- Step 2: two shifts agree. Here `r' = f(r)` and the line `m` is `rr'`. -/
lemma agree [D1 A] (hl : l ∈ A.lines) (hp : p ∈ l) (hq : q ∈ l) (hr : r ∉ l) :
    A.F (A.pl l r) r (A.F l p q r) p = q ∧ ∀ s, s ∉ l → s ∉ A.pl l r →
      A.F l p q s = A.F (A.pl l r) r (A.F l p q r) s := by
  have hm := pl_line hl r
  have par := pl_par hl r
  have rr := (F_spec hl hp hr q).1
  have pm : p ∉ A.pl l r := fun h => pl_off hl hr h hp
  constructor
  · refine F_eq hm (pl_mem hl r) rr pm ?_ ?_
    · rw [pl_class hl hm par, pl_eq hl hl hp (Par.refl l)]; exact hq
    · rw [ln_comm, ln_comm r]; exact F_par hl hp hq hr
  · intro s sl sm
    refine (F_eq hm (pl_mem hl r) rr sm ?_ ?_).symm
    · rw [pl_class hl hm par]; exact (F_spec hl hp sl q).1
    · exact (shift hl hp hq hr sl (ne_of (pl_mem hl r) sm)).2

lemma back (hl : l ∈ A.lines) (hp : p ∈ l) (hq : q ∈ l) (hs : s ∉ l) :
    A.F l q p (A.F l p q s) = s := by
  refine F_eq hl hq hp (F_off hl hp hs q) ?_ (F_par hl hp hq hs).symm
  rw [pl_same hl (F_spec hl hp hs q).1]; exact pl_mem hl s

lemma F_keep (hl : l ∈ A.lines) (hm : m ∈ A.lines) (h : Par m l) (ml : m ≠ l) (hr : r ∈ m)
    (hs : s ∈ l) (r' : P) : A.F m r r' s ∈ l := by
  have := (F_spec hm hr (fun k => ml (h.eq k hs)) r').1
  rwa [pl_eq hm hl hs h.symm] at this

open Classical in
/-- Step 3: the one map, with the inverse that is built from `q, p` and `r', r`. -/
noncomputable def tau (hl : l ∈ A.lines) (hm : m ∈ A.lines) (h : Par m l) (ml : m ≠ l)
    (hp : p ∈ l) (hq : q ∈ l) (hr : r ∈ m) (hr' : r' ∈ m) : Equiv.Perm P where
  toFun s := if s ∈ l then A.F m r r' s else A.F l p q s
  invFun s := if s ∈ l then A.F m r' r s else A.F l q p s
  left_inv s := by
    by_cases a : s ∈ l
    · simp only [a, ite_true, F_keep hl hm h ml hr a]
      exact back hm hr hr' fun k => ml (h.eq k a)
    · simp only [a, ite_false, F_off hl hp a]; exact back hl hp hq a
  right_inv s := by
    by_cases a : s ∈ l
    · simp only [a, ite_true, F_keep hl hm h ml hr' a]
      exact back hm hr' hr fun k => ml (h.eq k a)
    · simp only [a, ite_false, F_off hl hq a]; exact back hl hq hp a

/-- Step 4, the small case: if `l` and `m` are the only lines of their class, `l` has no
three points. -/
lemma small (hl : l ∈ A.lines) (hm : m ∈ A.lines) (h : Par m l) (ml : m ≠ l)
    (only : ∀ z, z ∈ l ∨ z ∈ m) (hx : x ∈ l) (hy : y ∈ l) (hv : v ∈ l) (hr : r ∈ m)
    (hr' : r' ∈ m) (rr : r ≠ r') : x = y ∨ x = v ∨ y = v := by
  by_contra k; push Not at k
  obtain ⟨xy, xv, yv⟩ := k
  have dis : ∀ z ∈ l, z ∉ m := fun z a b => ml (h.eq b a)
  have ne : ∀ {a b}, a ∈ l → b ∈ m → a ≠ b := fun {a b} c d => by rintro rfl; exact dis a c d
  -- a line `zw` meets `l` in `z` only and `m` in `w` only
  have cl : ∀ {z w t}, z ∈ l → w ∈ m → t ∈ A.ln z w → t ∈ l → t = z := fun {z w t} a b c d =>
    one (ln_line (ne a b)) hl (fun e => dis w (e ▸ ln_right (ne a b)) b) c d (ln_left (ne a b)) a
  have cm : ∀ {z w t}, z ∈ l → w ∈ m → t ∈ A.ln z w → t ∈ m → t = w := fun {z w t} a b c d =>
    one (ln_line (ne a b)) hm (fun e => dis z a (e ▸ ln_left (ne a b))) c d (ln_right (ne a b)) b
  have no : ∀ z ∈ l, x ≠ z → ∀ t ∈ A.ln z r', t ∉ A.ln x r := fun z hz xz t a b => by
    rcases only t with c | c
    · exact xz ((cl hx hr b c).symm.trans (cl hz hr' a c))
    · exact rr ((cm hx hr b c).symm.trans (cm hz hr' a c))
  have e := (A.playfair _ (ln_line (ne hx hr)) r' (no y hy xy r' (ln_right (ne hy hr')))).unique
    ⟨ln_line (ne hy hr'), ln_right (ne hy hr'), no y hy xy⟩
    ⟨ln_line (ne hv hr'), ln_right (ne hv hr'), no v hv xv⟩
  exact yv (cl hv hr' (e ▸ ln_left (ne hy hr')) hy)

lemma exists_shift [D1 A] (pq : p ≠ q) : ∃ τ, A.IsTrans τ ∧ τ p = q := by
  classical
  have hl := ln_line (A := A) pq
  obtain ⟨r, hr⟩ := off hl
  have hp := ln_left (A := A) pq
  have hq := ln_right (A := A) pq
  generalize A.ln p q = l at *
  have hm := pl_line hl r
  have par := pl_par hl r
  have rm := pl_mem hl r
  have rm' := (F_spec hl hp hr q).1
  have rr := (F_ne hl hp hq pq hr).symm
  have ml : A.pl l r ≠ l := fun e => hr (e ▸ rm)
  obtain ⟨gp, fg⟩ := agree hl hp hq hr
  have fr : ∀ s, s ∉ l → tau hl hm par ml hp hq rm rm' s = A.F l p q s := fun s h => by
    simp [tau, h]
  have gr : ∀ s, s ∈ l → tau hl hm par ml hp hq rm rm' s =
      A.F (A.pl l r) r (A.F l p q r) s := fun s h => by simp [tau, h]
  have r1 : tau hl hm par ml hp hq rm rm' r = A.F l p q r := fr r hr
  have p1 : tau hl hm par ml hp hq rm rm' p = q := (gr p hp).trans gp
  generalize tau hl hm par ml hp hq rm rm' = τ at *
  generalize A.F l p q r = r' at *
  generalize A.pl l r = m at *
  have dis : ∀ z ∈ l, z ∉ m := fun z a b => ml (par.eq b a)
  have gm : ∀ s, s ∉ m → τ s = A.F m r r' s := fun s h => by
    by_cases k : s ∈ l
    · exact gr s k
    · rw [fr s k, fg s k h]
  have free : ∀ s, τ s ≠ s := fun s => by
    by_cases k : s ∈ l
    · rw [gr s k]; exact F_ne hm rm rm' rr (dis s k)
    · rw [fr s k]; exact F_ne hl hp hq pq k
  have tl : ∀ s ∈ l, τ s ∈ l := fun s h => gr s h ▸ F_keep hl hm par ml rm h r'
  have tm : ∀ s ∈ m, τ s ∈ m := fun s h =>
    fr s (fun k => dis s k h) ▸ F_keep hm hl par.symm (Ne.symm ml) hp h q
  -- Step 4: the cases in which one shift moves both points
  have c1 : ∀ s u, s ≠ u → s ∉ l → u ∉ l → Par (A.ln (τ s) (τ u)) (A.ln s u) :=
    fun s u su a b => by rw [fr s a, fr u b]; exact (shift hl hp hq a b su).2
  have c2 : ∀ s u, s ≠ u → s ∉ m → u ∉ m → Par (A.ln (τ s) (τ u)) (A.ln s u) :=
    fun s u su a b => by rw [gm s a, gm u b]; exact (shift hm rm rm' a b su).2
  have ne : ∀ {a b}, a ∈ l → b ∈ m → a ≠ b := fun {a b} c d => by rintro rfl; exact dis a c d
  have mixed : ∀ s ∈ l, ∀ u ∈ m, Par (A.ln (τ s) (τ u)) (A.ln s u) := by
    intro s sl u um
    by_cases ex : ∃ n ∈ A.lines, Par n l ∧ n ≠ l ∧ n ≠ m
    · obtain ⟨n, hn, nl, nl', nm'⟩ := ex
      obtain ⟨v, vn, -⟩ := two_points hn
      have nm := par_trans hn hl hm nl par.symm
      have vl : v ∉ l := fun k => nl' (nl.eq vn k)
      have vm : v ∉ m := fun k => nm' (nm.eq vn k)
      have tv : τ v ∈ n := by
        have := (F_spec hl hp vl q).1
        rwa [← fr v vl, pl_eq hl hn vn nl] at this
      exact (D1.out n hn l hl m hm nl' nm' (Ne.symm ml) nl nm par.symm v vn _ tv
        s sl _ (tl s sl) u um _ (tm u um) (c2 v s (ne_of sl vl).symm vm (dis s sl)).symm
        (c1 v u (ne_of um vm).symm vl fun k => dis u k um).symm).symm
    · push Not at ex
      have only : ∀ z, z ∈ l ∨ z ∈ m := fun z => by
        by_cases k : A.pl l z = l
        · exact Or.inl (k ▸ pl_mem hl z)
        · exact Or.inr (ex _ (pl_line hl z) (pl_par hl z) k ▸ pl_mem hl z)
      -- both lines have only two points, and `τ` exchanges them
      have two : ∀ z ∈ l, z = p ∨ z = q := fun z hz => by
        rcases small hl hm par ml only hz hp hq rm rm' rr with e | e | e
        exacts [Or.inl e, Or.inr e, (pq e).elim]
      have two' : ∀ z ∈ m, z = r ∨ z = r' := fun z hz => by
        rcases small hm hl par.symm (Ne.symm ml) (fun z => (only z).symm) hz rm rm' hp hq pq
          with e | e | e
        exacts [Or.inl e, Or.inr e, (rr e).elim]
      have q1 : τ q = p := (two _ (tl q hq)).resolve_right (free q)
      have r2 : τ r' = r := (two' _ (tm r' rm')).resolve_right (free r')
      -- the lines `ab` and `cd` have no common point if `a ≠ c` on `l` and `b ≠ d` on `m`
      have apart : ∀ a ∈ l, ∀ b ∈ m, ∀ c ∈ l, ∀ d ∈ m, a ≠ c → b ≠ d →
          Par (A.ln a b) (A.ln c d) := by
        intro a ha b hb c hc d hd ac bd
        refine Or.inr fun t h k => ?_
        have L : ∀ {z w}, z ∈ l → w ∈ m → t ∈ A.ln z w → t ∈ l → t = z := fun {z w} a b c d =>
          one (ln_line (ne a b)) hl (fun e => dis w (e ▸ ln_right (ne a b)) b) c d
            (ln_left (ne a b)) a
        have M : ∀ {z w}, z ∈ l → w ∈ m → t ∈ A.ln z w → t ∈ m → t = w := fun {z w} a b c d =>
          one (ln_line (ne a b)) hm (fun e => dis z a (e ▸ ln_left (ne a b))) c d
            (ln_right (ne a b)) b
        rcases only t with e | e
        · exact ac ((L ha hb h e).symm.trans (L hc hd k e))
        · exact bd ((M ha hb h e).symm.trans (M hc hd k e))
      rcases two s sl with rfl | rfl <;> rcases two' u um with rfl | rfl <;>
        simp only [p1, q1, r1, r2]
      · exact apart _ hq _ rm' _ hp _ rm pq.symm rr.symm
      · exact apart _ hq _ rm _ hp _ rm' pq.symm rr
      · exact apart _ hp _ rm' _ hq _ rm pq rr.symm
      · exact apart _ hp _ rm _ hq _ rm' pq rr
  refine ⟨τ, ⟨fun s u su => ?_, Or.inr free⟩, p1⟩
  by_cases a : s ∈ l <;> by_cases b : u ∈ l
  · exact c2 s u su (dis s a) (dis u b)
  · by_cases c : u ∈ m
    · exact mixed s a u c
    · exact c2 s u su (dis s a) c
  · by_cases c : s ∈ m
    · rw [ln_comm, ln_comm s]; exact mixed u b s c
    · exact c2 s u su c (dis u b)
  · exact c1 s u su a b

end Arche.Lessons.GeoCoordinates.Plane.AffinePlane

namespace Arche.Lessons.GeoCoordinates.Translations
open Plane Plane.AffinePlane
variable {P : Type*}

/-- geo.coordinates.translations.proof. Two parallelogram shifts are glued to a translation;
two directions make the group commutative. -/
theorem translations (A : AffinePlane P) [D1 A] :
    (∀ p q, ∃! τ, τ ∈ A.T ∧ τ p = q) ∧ ∀ τ ∈ A.T, ∀ ρ ∈ A.T, τ * ρ = ρ * τ := by
  have ex : ∀ p q, ∃ τ, A.IsTrans τ ∧ τ p = q := fun p q => by
    by_cases h : p = q
    · exact ⟨1, A.T.one_mem, h⟩
    · exact exists_shift h
  refine ⟨fun p q => ?_, ?_⟩
  · obtain ⟨τ, h, e⟩ := ex p q
    exact ⟨τ, ⟨h, e⟩, fun ρ k => trans_ext k.1 h (k.2.trans e.symm)⟩
  · obtain ⟨p, q, r, pq, pr, -, h⟩ := A.triangle
    obtain ⟨τ, a, rfl⟩ := ex p q
    obtain ⟨ρ, b, rfl⟩ := ex p r
    refine (rigid A).2.2.2.2.2 ⟨⟨_, ln_line pq⟩, ⟨_, ln_line pr⟩, fun k => ?_,
      ⟨τ, dir_self a pq.symm, ?_⟩, ρ, dir_self b pr.symm, ?_⟩
    · have := k.eq (ln_left pq) (ln_left pr)
      exact h _ (ln_line pq) ⟨ln_left pq, ln_right pq, (show A.ln p (τ p) = A.ln p (ρ p) from this) ▸ ln_right pr⟩
    · rintro rfl; exact pq rfl
    · rintro rfl; exact pr rfl

end Arche.Lessons.GeoCoordinates.Translations
