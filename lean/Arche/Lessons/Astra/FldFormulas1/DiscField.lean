import Arche.Lessons.Astra.FldFormulas1.Expressions

/-! A field of meromorphic functions on a disc with formula numerators and denominators. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.DiscField
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas1.Shared

open Expressions Polynomial
open Arche.Lessons.EntirePaths.Monodromy (germ)

variable {D B : Disc} {f g : Fn} {a : ℂ}

abbrev Basic (D : Disc) (f : Fn) := Build True D.set f

def value (df : Basic D f) (h : a ∈ D.set) := localHol (df.hol.analyticOnNhd isOpen_ball _ h)

lemma value_eq (df : Basic D f) (dg : Basic D g) (h : a ∈ D.set) :
    value df h = value dg h ↔ EqOn f g D.set :=
  localHol_eq.trans (germ isOpen_ball (convex_ball _ _) df.hol dg.hol h)

lemma value_nz (df : Basic D f) (h : a ∈ D.set) :
    value df h ≠ 0 ↔ ¬ EqOn f 0 D.set :=
  (value_eq df (const True D.set 0) h).not

structure Frac (D : Disc) where
  num : Fn
  den : Fn
  n : Basic D num
  d : Basic D den
  nz : ¬ EqOn den 0 D.set

namespace Frac
variable (p q : Frac D) (h : a ∈ D.set)

def atPt : Mer a := value p.n h / value p.d h

lemma nonzero : value p.d h ≠ 0 := (value_nz p.d h).mpr p.nz

/-- Cross multiplication gives the same test for equality at every centre. -/
lemma eq : p.atPt h = q.atPt h ↔ EqOn (p.num * q.den) (q.num * p.den) D.set :=
  (div_eq_div_iff (p.nonzero h) (q.nonzero h)).trans
    (value_eq (p.n.mul q.d) (q.n.mul p.d) h)

lemma move {b : ℂ} (k : b ∈ D.set) (e : p.atPt h = q.atPt h) :
    p.atPt k = q.atPt k := (p.eq q k).mpr ((p.eq q h).mp e)

def ofHol (df : Basic D f) : Frac D :=
  ⟨f, 1, df, const True D.set 1, fun e => one_ne_zero (α := ℂ) (e D.mem)⟩

lemma ofHol_val (df : Basic D f) : (ofHol df).atPt h = value df h := div_one _

lemma nz_prod : ¬ EqOn (p.den * q.den) 0 D.set :=
  (value_nz (p.d.mul q.d) D.mem).mp (mul_ne_zero (p.nonzero D.mem) (q.nonzero D.mem))

def plus : Frac D :=
  ⟨_, _, (p.n.mul q.d).add (q.n.mul p.d), p.d.mul q.d, p.nz_prod q⟩

def times : Frac D := ⟨_, _, p.n.mul q.n, p.d.mul q.d, p.nz_prod q⟩

lemma plus_val : (p.plus q).atPt h = p.atPt h + q.atPt h := by
  change (value p.n h * value q.d h + value q.n h * value p.d h) /
    (value p.d h * value q.d h) = _ / _ + _ / _
  rw [div_add_div _ _ (p.nonzero h) (q.nonzero h)]
  ring

lemma times_val : (p.times q).atPt h = p.atPt h * q.atPt h :=
  (div_mul_div_comm (value p.n h) (value p.d h) (value q.n h) (value q.d h)).symm

lemma num_nz (nz : p.atPt h ≠ 0) : ¬ EqOn p.num 0 D.set :=
  (value_nz p.n h).mp (fun e => nz (by rw [atPt, e, zero_div]))

def fromK (D : Disc) (r : K) : Frac D :=
  ⟨_, _, poly True D.set r.num, poly True D.set r.denom,
    (value_nz (poly True D.set r.denom) D.mem).mp (by
      change localHol (r.denom.differentiable.analyticAt D.center) ≠ 0
      rw [← base_poly]
      exact poly_ne (RatFunc.denom_ne_zero r))⟩

lemma fromK_val (r : K) : (fromK D r).atPt h = algebraMap K (Mer a) r := by
  change localHol (r.num.differentiable.analyticAt a) /
    localHol (r.denom.differentiable.analyticAt a) = _
  rw [← base_poly, ← base_poly, ← map_div₀, RatFunc.num_div_denom]

def shrink (sub : B.set ⊆ D.set) : Frac B :=
  ⟨_, _, p.n.mono sub, p.d.mono sub, (value_nz (p.d.mono sub) B.mem).mp (p.nonzero (sub B.mem))⟩

end Frac

open Frac

/-- A meromorphic function on D is recorded by its germ at the centre.
The denominator may vanish there, but cannot vanish identically. -/
def E (D : Disc) : IntermediateField K (Mer D.center) where
  carrier := {x | ∃ p : Frac D, p.atPt D.mem = x}
  algebraMap_mem' r := ⟨fromK D r, fromK_val D.mem r⟩
  zero_mem' := ⟨ofHol (const True D.set 0), ofHol_val D.mem _⟩
  one_mem' := ⟨ofHol (const True D.set 1), ofHol_val D.mem _⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p.plus q, p.plus_val q D.mem⟩
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p.times q, p.times_val q D.mem⟩
  inv_mem' := by
    rintro _ ⟨p, rfl⟩
    by_cases h : p.atPt D.mem = 0
    · rw [h, inv_zero]
      exact ⟨ofHol (const True D.set 0), ofHol_val D.mem _⟩
    exact ⟨⟨_, _, p.d, p.n, p.num_nz D.mem h⟩, (inv_div _ _).symm⟩

def rep (x : E D) : Frac D := Classical.choose (show ∃ p : Frac D, p.atPt D.mem = x.val from x.property)

lemma rep_val (x : E D) : (rep x).atPt D.mem = x.val :=
  Classical.choose_spec (show ∃ p : Frac D, p.atPt D.mem = x.val from x.property)

def centerAt (h : a ∈ D.set) : E D →ₐ[K] Mer a where
  toFun x := (rep x).atPt h
  map_zero' := by
    refine ((rep (D := D) 0).move (ofHol (const True D.set 0)) D.mem h ?_).trans
      (ofHol_val h _)
    rw [rep_val, ofHol_val]; rfl
  map_one' := by
    refine ((rep (D := D) 1).move (ofHol (const True D.set 1)) D.mem h ?_).trans
      (ofHol_val h _)
    rw [rep_val, ofHol_val]; rfl
  map_add' x y := by
    refine ((rep (x+y)).move ((rep x).plus (rep y)) D.mem h ?_).trans (plus_val _ _ h)
    rw [rep_val, plus_val, rep_val, rep_val]; rfl
  map_mul' x y := by
    refine ((rep (x*y)).move ((rep x).times (rep y)) D.mem h ?_).trans (times_val _ _ h)
    rw [rep_val, times_val, rep_val, rep_val]; rfl
  commutes' r := by
    refine ((rep (algebraMap K (E D) r)).move (fromK D r) D.mem h ?_).trans (fromK_val h r)
    rw [rep_val, fromK_val]; rfl

lemma centerAt_of (h : a ∈ D.set) (p : Frac D) {x : E D} (e : p.atPt D.mem = x.val) :
    centerAt h x = p.atPt h :=
  (rep x).move p D.mem h ((rep_val x).trans e.symm)

def restrict (sub : B.set ⊆ D.set) : E D →ₐ[K] E B :=
  (centerAt (sub B.mem)).codRestrict (E B).toSubalgebra (fun x => ⟨(rep x).shrink sub, rfl⟩)

def ofBasic (df : Basic D f) : E D :=
  ⟨value df D.mem, ofHol df, ofHol_val D.mem _⟩

lemma centerAt_basic (df : Basic D f) (h : a ∈ D.set) :
    centerAt h (ofBasic df) = value df h :=
  (centerAt_of h (ofHol df) (ofHol_val D.mem df)).trans (ofHol_val h df)

lemma div_value (df : Basic D f) (dg : Basic D g) (nz : ∀ t ∈ D.set, g t ≠ 0)
    (h : a ∈ D.set) :
    value (df.div dg nz) h = value df h / value dg h := by
  apply (eq_div_iff ((value_nz dg h).mpr (fun e => nz a h (e h)))).mpr
  exact (value_eq ((df.div dg nz).mul dg) df h).mpr (fun t ht => div_mul_cancel₀ _ (nz t ht))

lemma restrict_eq (x : E D) (sub : B.set ⊆ D.set)
    (nz : ∀ t ∈ B.set, (rep x).den t ≠ 0) :
    restrict sub x = ofBasic (((rep x).n.mono sub).div ((rep x).d.mono sub) nz) :=
  Subtype.ext (div_value ((rep x).n.mono sub) ((rep x).d.mono sub) nz B.mem).symm

/-- Simultaneous restriction for a finite collection of nonzero holomorphic functions. -/
lemma avoid {ι : Type} [Finite ι] {u : ι → Fn} (du : ∀ i, Basic D (u i))
    (nz : ∀ i, ¬ EqOn (u i) 0 D.set) {bad : Set ℂ} (fin : bad.Finite) :
    ∃ B : Disc, B.set ⊆ D.set ∧ ∀ t ∈ B.set, t ∉ bad ∧ ∀ i, u i t ≠ 0 := by
  let Z (i : ι) := {t ∈ D.set | u i t = 0}
  have ct (i) : (Z i).Countable :=
    countableZeros ((du i).hol.analyticOnNhd isOpen_ball) (nz i)
  obtain ⟨a, ha, e⟩ := mem_closure_iff_nhds.mp
    ((fin.countable.union (countable_iUnion ct)).dense_compl ℝ D.center)
      D.set (ball_mem_nhds D.center D.pos)
  have he : a ∉ bad := fun h => e (.inl h)
  have ha' (i : ι) : u i a ≠ 0 := fun h => e (.inr (mem_iUnion.mpr ⟨i, ha, h⟩))
  have sol : ∀ᶠ t in 𝓝 a, ∀ i, u i t ≠ 0 := eventually_all.mpr fun i =>
    ((du i).hol.continuousOn.continuousAt (isOpen_ball.mem_nhds ha)).eventually_ne (ha' i)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_mem_set.mpr (isOpen_ball.mem_nhds ha)).and
      ((fin.isClosed.isOpen_compl.eventually_mem he).and sol))
  exact ⟨⟨a, r, hr⟩, fun t ht => (h t ht).1, fun t ht => (h t ht).2⟩

lemma common {ι : Type} [Finite ι] (x : ι → E D) {bad : Set ℂ} (fin : bad.Finite) :
    ∃ (B : Disc) (sub : B.set ⊆ D.set), (∀ t ∈ B.set, t ∉ bad) ∧
      ∀ i, ∃ (f : Fn) (df : Basic B f), restrict sub (x i) = ofBasic df := by
  obtain ⟨B, sub, h⟩ := avoid (fun i => (rep (x i)).d) (fun i => (rep (x i)).nz) fin
  exact ⟨B, sub, fun t ht => (h t ht).1, fun i => ⟨_, _,
    restrict_eq (x i) sub (fun t ht => (h t ht).2 i)⟩⟩

/-- Shrink away from zeros and poles before taking the next radical. -/
lemma extract (x : E D) (nx : x ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    ∃ (B : Disc) (sub : B.set ⊆ D.set) (y : E B), y^m = restrict sub x := by
  have nn := (rep x).num_nz D.mem (by
    rw [rep_val]
    exact fun e => nx (Subtype.ext e))
  let p := rep x
  have dp := p.n.mul p.d
  have np : ¬ EqOn (p.num * p.den) 0 D.set :=
    (value_nz dp D.mem).mp (mul_ne_zero ((value_nz p.n D.mem).mpr nn) (p.nonzero D.mem))
  obtain ⟨B, s, h⟩ := avoid (fun _ : Unit => dp) (fun _ => np) finite_empty
  have good (t : ℂ) (ht : t ∈ B.set) : p.num t ≠ 0 ∧ p.den t ≠ 0 :=
    mul_ne_zero_iff.mp ((h t ht).2 ())
  have nz (t : ℂ) (ht : t ∈ B.set) := (good t ht).2
  have df : Basic B (p.num / p.den) := (p.n.mono s).div (p.d.mono s) nz
  obtain ⟨g, dg, eq⟩ := Arche.Lessons.Conformal.Star.logarithm isOpen_ball B.mem
    ((convex_ball _ _).starConvex B.mem) df.hol
      (fun z hz => div_ne_zero (good z hz).1 (nz z hz))
  let ρ (z : ℂ) := Complex.exp (g z / m)
  have pow (z) (hz : z ∈ B.set) : ρ z ^ m = (p.num / p.den) z := by
    have ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    dsimp only [ρ]
    rw [eq z hz, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ ne]
  have dr : Basic B ρ := df.root (dg.div_const _).cexp m (Nat.pos_of_ne_zero hm) pow
  refine ⟨B, s, ofBasic dr, ?_⟩
  rw [restrict_eq x s nz]
  apply Subtype.ext
  exact (value_eq (dr.pow m) df B.mem).mpr fun t ht => pow t ht

end Arche.Lessons.Astra.FldFormulas1.DiscField
