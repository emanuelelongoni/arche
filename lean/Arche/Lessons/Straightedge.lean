import Arche.Lessons.RootChoices
import Arche.Lessons.TowerBasis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! Real straightedge and compass, Aluffi VII §3. Every point in a derivation
comes from O and P by intersection of previously drawn figures. -/

noncomputable section
namespace Arche.Straightedge
open IntermediateField Module Polynomial Arche.RootChoices

abbrev FieldR := IntermediateField ℚ ℝ

inductive Tower : FieldR → Prop
  | start : Tower ⊥
  | step {F : FieldR} (E : IntermediateField F ℝ) :
      Tower F → finrank F E = 2 → Tower (E.restrictScalars ℚ)

theorem towerSize {F : FieldR} (h : Tower F) : ∃ n : ℕ, finrank ℚ F = 2 ^ n := by
  induction h with
  | start => exact ⟨0, IntermediateField.finrank_bot⟩
  | @step F E _ he ih =>
    obtain ⟨n, hn⟩ := ih
    have := Module.finite_of_finrank_pos (show 0 < finrank ℚ F by rw [hn]; positivity)
    have := Module.finite_of_finrank_pos (show 0 < finrank F E by rw [he]; decide)
    refine ⟨n + 1, ?_⟩
    change finrank ℚ E = _
    rw [TowerBasis.degrees (finBasis F E) (finBasis ℚ F), he, hn, pow_succ']

theorem quadratic {F : FieldR} {x : ℝ} (sq : x ^ 2 ∈ F) (fresh : x ∉ F) :
    finrank F F⟮x⟯ = 2 := by
  let r : F := ⟨x ^ 2, sq⟩
  let p : F[X] := X ^ 2 - C r
  have mon : p.Monic := monic_X_pow_sub_C r (by decide)
  have root : aeval x p = 0 := by
    simp only [p, map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have hi : IsIntegral F x := ⟨p, mon, root⟩
  have upper := natDegree_le_of_dvd (minpoly.dvd F x root) mon.ne_zero
  rw [show p.natDegree = 2 from natDegree_X_pow_sub_C r] at upper
  rw [adjoin.finrank hi]
  apply upper.antisymm
  apply (minpoly.two_le_natDegree_iff hi).mpr
  rintro ⟨z, rfl⟩
  exact fresh z.property

/-- For every tower endpoint F, some tower endpoint E contains F and x.
Only the inclusion of the endpoint fields is required. -/
def Ready (x : ℝ) := ∀ F : FieldR, Tower F → ∃ E : FieldR, Tower E ∧ F ≤ E ∧ x ∈ E

theorem pair {x y : ℝ} (hx : Ready x) (hy : Ready y) (f : ℝ → ℝ → ℝ)
    (closed : ∀ F : FieldR, x ∈ F → y ∈ F → f x y ∈ F) : Ready (f x y) := by
  intro F hF
  obtain ⟨K, hK, fk, xk⟩ := hx F hF
  obtain ⟨E, hE, ke, ye⟩ := hy K hK
  exact ⟨E, hE, fk.trans ke, closed E (ke xk) ye⟩

def ready : FieldR where
  carrier := {x | Ready x}
  zero_mem' := fun F h => ⟨F, h, le_rfl, F.zero_mem⟩
  one_mem' := fun F h => ⟨F, h, le_rfl, F.one_mem⟩
  add_mem' := fun x y => pair x y (· + ·) (fun F => F.add_mem)
  mul_mem' := fun x y => pair x y (· * ·) (fun F => F.mul_mem)
  inv_mem' := by
    intro x h F t
    obtain ⟨E, e, le, a⟩ := h F t
    exact ⟨E, e, le, E.inv_mem a⟩
  algebraMap_mem' := fun x F h => ⟨F, h, le_rfl, F.algebraMap_mem x⟩

theorem readySquare (x : ℝ) (h : x ^ 2 ∈ ready) : x ∈ ready := by
  intro F t
  obtain ⟨K, k, le, s⟩ := (show Ready (x ^ 2) from h) F t
  by_cases hx : x ∈ K
  · exact ⟨K, k, le, hx⟩
  exact ⟨_, .step K⟮x⟯ k (quadratic s hx),
    fun y hy => K⟮x⟯.algebraMap_mem ⟨y, le hy⟩, mem_adjoin_simple_self K x⟩

def Closed (K : FieldR) := ∀ x : ℝ, x ^ 2 ∈ K → x ∈ K

theorem squareTrick {K : FieldR} (h : Closed K) {a b c x : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (ne : a ≠ 0)
    (eq : a * x ^ 2 + b * x + c = 0) : x ∈ K := by
  have hs : (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by linear_combination 4 * a * eq
  have ht := h (2 * a * x + b) (by
    rw [hs]
    exact K.sub_mem (K.pow_mem hb 2) (K.mul_mem (K.mul_mem (by norm_num) ha) hc))
  have mem := K.div_mem (K.sub_mem ht hb) (K.mul_mem (by norm_num : (2 : ℝ) ∈ K) ha)
  rwa [show (2 * a * x + b - b) / (2 * a) = x by field_simp; ring] at mem

/-! VII.3.5. Use coefficients for ax + by + c = 0 and
x² + y² + ax + by + c = 0. -/

variable {a b c e f g u v s t x y : ℝ} {K : FieldR}

def L (a b c x y : ℝ) := a*x + b*y + c = 0
def Cc (a b c x y : ℝ) := x^2 + y^2 + a*x + b*y + c = 0
def Coeff (K : FieldR) (a b c : ℝ) := a ∈ K ∧ b ∈ K ∧ c ∈ K

theorem join (hu : u ∈ K) (hv : v ∈ K) (hs : s ∈ K) (ht : t ∈ K)
    (diff : u ≠ s ∨ v ≠ t) :
    let a := v - t; let b := s - u; let c := -a*u - b*v
    Coeff K a b c ∧ (a ≠ 0 ∨ b ≠ 0) ∧ L a b c u v ∧ L a b c s t := by
  have ha := K.sub_mem hv ht
  have hb := K.sub_mem hs hu
  refine ⟨⟨ha, hb, K.sub_mem (K.mul_mem (K.neg_mem ha) hu) (K.mul_mem hb hv)⟩,
    diff.elim (fun h => .inr (sub_ne_zero.mpr h.symm)) (fun h => .inl (sub_ne_zero.mpr h)),
    ?_, ?_⟩ <;> unfold L <;> ring

theorem swing (hu : u ∈ K) (hv : v ∈ K) (hs : s ∈ K) (ht : t ∈ K) :
    let c := u^2 + v^2 - (s-u)^2 - (t-v)^2
    Coeff K (-2*u) (-2*v) c ∧
    ∀ x y, Cc (-2*u) (-2*v) c x y ↔ (x-u)^2 + (y-v)^2 = (s-u)^2 + (t-v)^2 := by
  have h : (-2 : ℝ) ∈ K := by norm_num
  refine ⟨⟨K.mul_mem h hu, K.mul_mem h hv, K.sub_mem
    (K.sub_mem (K.add_mem (K.pow_mem hu 2) (K.pow_mem hv 2)) (K.pow_mem (K.sub_mem hs hu) 2))
    (K.pow_mem (K.sub_mem ht hv) 2)⟩, ?_⟩
  intro x y
  unfold Cc
  constructor <;> intro hx <;> linear_combination hx

theorem cross (h : Coeff K a b c) (k : Coeff K e f g)
    (ne : a*f - b*e ≠ 0) (p : L a b c x y) (q : L e f g x y) :
    x = (b*g-c*f)/(a*f-b*e) ∧ y = (c*e-a*g)/(a*f-b*e) ∧ x ∈ K ∧ y ∈ K := by
  unfold L at p q
  have hx : x = (b*g-c*f)/(a*f-b*e) := (eq_div_iff ne).mpr (by linear_combination f*p - b*q)
  have hy : y = (c*e-a*g)/(a*f-b*e) := (eq_div_iff ne).mpr (by linear_combination a*q - e*p)
  obtain ⟨ha,hb,hc⟩ := h
  obtain ⟨he,hf,hg⟩ := k
  have d := K.sub_mem (K.mul_mem ha hf) (K.mul_mem hb he)
  refine ⟨hx,hy,?_,?_⟩
  · rw [hx]; exact K.div_mem (K.sub_mem (K.mul_mem hb hg) (K.mul_mem hc hf)) d
  · rw [hy]; exact K.div_mem (K.sub_mem (K.mul_mem hc he) (K.mul_mem ha hg)) d

/-- A slope and an intercept enter one square completion. -/
theorem slope {m r : ℝ} (closed : Closed K) (hm : m ∈ K) (hr : r ∈ K)
    (k : Coeff K e f g) (p : y = m*x + r) (q : Cc e f g x y) :
    x ∈ K ∧ y ∈ K := by
  obtain ⟨he,hf,hg⟩ := k
  subst y
  unfold Cc at q
  have root : (m^2+1)*x^2 + (2*m*r+f*m+e)*x + (r^2+f*r+g) = 0 := by
    linear_combination q
  have hx := squareTrick closed (K.add_mem (K.pow_mem hm 2) K.one_mem)
    (K.add_mem (K.add_mem (K.mul_mem (K.mul_mem (by norm_num : (2 : ℝ) ∈ K) hm) hr)
      (K.mul_mem hf hm)) he) (K.add_mem (K.add_mem (K.pow_mem hr 2) (K.mul_mem hf hr)) hg)
    (by positivity) root
  exact ⟨hx,K.add_mem (K.mul_mem hm hx) hr⟩

theorem cut (closed : Closed K) (h : Coeff K a b c) (k : Coeff K e f g)
    (ne : a ≠ 0 ∨ b ≠ 0) (p : L a b c x y) (q : Cc e f g x y) :
    x ∈ K ∧ y ∈ K := by
  obtain ⟨ha,hb,hc⟩ := h
  unfold L at p
  by_cases nb : b = 0
  · have na := ne.resolve_right (not_not.mpr nb)
    apply And.symm
    apply slope closed (K.div_mem (K.neg_mem hb) ha) (K.div_mem (K.neg_mem hc) ha)
      ⟨k.2.1,k.1,k.2.2⟩
    · field_simp; linear_combination p
    · unfold Cc at *; linear_combination q
  apply slope closed (K.div_mem (K.neg_mem ha) hb) (K.div_mem (K.neg_mem hc) hb) k _ q
  field_simp
  linear_combination p

theorem cancelCircles (closed : Closed K) (h : Coeff K a b c) (k : Coeff K e f g)
    (ne : a ≠ e ∨ b ≠ f ∨ c ≠ g) (p : Cc a b c x y) (q : Cc e f g x y) :
    x ∈ K ∧ y ∈ K := by
  apply cut closed
    ⟨K.sub_mem h.1 k.1, K.sub_mem h.2.1 k.2.1, K.sub_mem h.2.2 k.2.2⟩ h _ _ p
  · by_contra! hn
    obtain ⟨rfl,rfl⟩ := And.intro (sub_eq_zero.mp hn.1) (sub_eq_zero.mp hn.2)
    unfold Cc at p q
    exact (ne.resolve_left (by simp) |>.resolve_left (by simp)) (by linarith)
  · unfold Cc at p q; unfold L; linear_combination p - q

inductive Figure
  | point (x y : ℝ)
  | line (a b c : ℝ)
  | circle (a b c : ℝ)

open Figure

inductive Marked : Figure → Prop
  | origin : Marked (point 0 0)
  | unit : Marked (point 1 0)
  | line {a b c u v s t : ℝ} : Marked (point u v) → Marked (point s t) →
      (u ≠ s ∨ v ≠ t) → (a ≠ 0 ∨ b ≠ 0) → L a b c u v → L a b c s t →
      Marked (.line a b c)
  | circle {a b c s t : ℝ} : Marked (point (-a/2) (-b/2)) → Marked (point s t) →
      Cc a b c s t → Marked (.circle a b c)
  | ll {a b c e f g x y : ℝ} : Marked (.line a b c) → Marked (.line e f g) →
      a*f - b*e ≠ 0 → L a b c x y → L e f g x y → Marked (point x y)
  | lc {a b c e f g x y : ℝ} : Marked (.line a b c) → Marked (.circle e f g) →
      L a b c x y → Cc e f g x y → Marked (point x y)
  | cc {a b c e f g x y : ℝ} : Marked (.circle a b c) → Marked (.circle e f g) →
      (a ≠ e ∨ b ≠ f ∨ c ≠ g) → Cc a b c x y → Cc e f g x y → Marked (point x y)

/-- Equations for a line are unique only up to nonzero scale. -/
def Defined (K : FieldR) : Figure → Prop
  | .point x y => x ∈ K ∧ y ∈ K
  | .line a b c => ∃ d : ℝ, d ≠ 0 ∧ Coeff K (d*a) (d*b) (d*c) ∧ (d*a ≠ 0 ∨ d*b ≠ 0)
  | .circle a b c => Coeff K a b c

theorem normalise (hu : u ∈ K) (hv : v ∈ K) (hs : s ∈ K) (ht : t ∈ K)
    (diff : u ≠ s ∨ v ≠ t) (ne : a ≠ 0 ∨ b ≠ 0)
    (p : L a b c u v) (q : L a b c s t) : Defined K (line a b c) := by
  obtain ⟨coeff,nd,_⟩ := join hu hv hs ht diff
  unfold L at p q
  by_cases ha : a = 0
  · have hb := ne.resolve_left (by simp [ha])
    have ns : s - u ≠ 0 := by
      intro h
      have vt : v = t := by apply mul_left_cancel₀ hb; rw [ha] at p q; linarith
      exact diff.elim (fun k => k (sub_eq_zero.mp h).symm) (fun k => k vt)
    refine ⟨(s-u)/b, div_ne_zero ns hb, ?_⟩
    rw [div_mul_cancel₀ _ hb, show (s-u)/b*a = v-t by field_simp; linear_combination q - p,
      show (s-u)/b*c = -(v-t)*u - (s-u)*v by field_simp; linear_combination s*p - u*q]
    exact ⟨coeff,nd⟩
  have nv : v - t ≠ 0 := by
    intro h
    have us : u = s := by apply mul_left_cancel₀ ha; rw [sub_eq_zero.mp h] at p; linarith
    exact diff.elim (fun k => k us) (fun k => k (sub_eq_zero.mp h))
  refine ⟨(v-t)/a, div_ne_zero nv ha, ?_⟩
  rw [div_mul_cancel₀ _ ha, show (v-t)/a*b = s-u by field_simp; linear_combination p - q,
    show (v-t)/a*c = -(v-t)*u - (s-u)*v by field_simp; linear_combination v*q - t*p]
  exact ⟨coeff,nd⟩

theorem scale (d : ℝ) (p : L a b c x y) : L (d*a) (d*b) (d*c) x y := by
  unfold L at *
  linear_combination d*p

theorem geometry {fig : Figure} (h : Marked fig) : Defined ready fig := by
  induction h with
  | origin => exact ⟨ready.zero_mem,ready.zero_mem⟩
  | unit => exact ⟨ready.one_mem,ready.zero_mem⟩
  | line _ _ diff ne p q m n => exact normalise m.1 m.2 n.1 n.2 diff ne p q
  | @circle a b c s t _ _ p m n =>
    obtain ⟨⟨ha,hb,hc⟩,_⟩ := swing m.1 m.2 n.1 n.2
    rw [show -2 * (-a/2) = a by ring] at ha
    rw [show -2 * (-b/2) = b by ring] at hb
    unfold Cc at p
    rw [show (-a/2)^2 + (-b/2)^2 - (s- -a/2)^2 - (t- -b/2)^2 = c by
      linear_combination -p] at hc
    exact ⟨ha,hb,hc⟩
  | ll _ _ ne p q m n =>
    obtain ⟨d,hd,i,_⟩ := m
    obtain ⟨r,hr,j,_⟩ := n
    exact (cross i j (by
      convert mul_ne_zero (mul_ne_zero hd hr) ne using 1
      ring) (scale d p) (scale r q)).2.2
  | lc _ _ p q m n =>
    obtain ⟨d,_,i,nd⟩ := m
    exact cut readySquare i n nd (scale d p) q
  | cc _ _ ne p q m n => exact cancelCircles readySquare m n ne p q

theorem forward (h : Marked (point x y)) :
    ∃ E : FieldR, Tower E ∧ x ∈ E ∧ y ∈ E := by
  obtain ⟨hx,hy⟩ : Ready x ∧ Ready y := geometry h
  obtain ⟨K,k,_,xk⟩ := hx ⊥ .start
  obtain ⟨E,e,le,ye⟩ := hy K k
  exact ⟨E,e,le xk,ye⟩

theorem required (z : ℝ) (hz : Marked (point z 0)) : ∃ n : ℕ, finrank ℚ ℚ⟮z⟯ = 2 ^ n := by
  obtain ⟨K,k,h,_⟩ := forward hz
  obtain ⟨n,d⟩ := towerSize k
  have := Module.finite_of_finrank_pos (show 0 < finrank ℚ K by rw [d]; positivity)
  have divides := TowerBasis.obstruction (adjoin_simple_le_iff.mpr h : ℚ⟮z⟯ ≤ K)
  rw [d] at divides
  obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp divides
  exact ⟨m,hm⟩

theorem impossible : ∀ z : ℝ, z ^ 3 = 2 → ¬ Marked (point z 0) := by
  intro z hz h
  obtain ⟨n,d⟩ := required _ h
  rw [oneReal hz, threeTargets.2.2.1] at d
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (dvd_of_eq d))

/-! Implement arithmetic without assuming a marked ruler, parallels or
freely transportable compass openings. -/

abbrev Xmark (x : ℝ) := Marked (point x 0)
abbrev Ymark (y : ℝ) := Marked (point 0 y)

theorem baseline : Marked (line 0 1 0) :=
  .line .origin .unit (by simp) (by simp) (by norm_num [L]) (by norm_num [L])

theorem roundPoint (m : Marked (point u v)) (n : Marked (point s t)) (p : Cc a b c s t)
    (ha : a = -2*u) (hb : b = -2*v) : Marked (circle a b c) := by
  apply Marked.circle _ n p
  rwa [ha,hb,show -(-2*u)/2 = u by ring, show -(-2*v)/2 = v by ring]

theorem reflect (m : Xmark u) (n : Xmark s) : Xmark (2*u-s) := by
  have swing := roundPoint (c := 2*u*s - s^2) m n (by unfold Cc; ring) rfl rfl
  exact .lc baseline swing (by unfold L; ring) (by unfold Cc; ring)

theorem bisect (m : Xmark u) (n : Xmark s) (ne : u ≠ s) :
    Marked (line 1 0 (-((u+s)/2))) := by
  have left := roundPoint (c := 2*u*s - s^2) m n (by unfold Cc; ring) rfl rfl
  have right := roundPoint (c := 2*s*u - u^2) n m (by unfold Cc; ring) rfl rfl
  let d := Real.sqrt (3*(s-u)^2/4)
  have hd : d^2 = 3*(s-u)^2/4 := Real.sq_sqrt (by positivity)
  have pos : 0 < d := Real.sqrt_pos.mpr (by have := sub_ne_zero.mpr ne.symm; positivity)
  have marks (y : ℝ) (hy : y^2 = 3*(s-u)^2/4) : Marked (point ((u+s)/2) y) := by
    apply Marked.cc left right (.inl (by intro h; apply ne; linarith)) <;>
      unfold Cc <;> linear_combination hy
  exact .line (marks d hd) (marks (-d) (by rwa [neg_sq])) (.inr (by linarith))
    (by simp) (by unfold L; ring) (by unfold L; ring)

theorem half (m : Xmark u) : Xmark (u/2) := by
  by_cases h : u = 0
  · rw [h,zero_div]; exact .origin
  exact .ll (bisect m .origin h) baseline (by norm_num) (by unfold L; ring)
    (by unfold L; ring)

theorem subtract (m : Xmark u) (n : Xmark s) : Xmark (u-s) := by
  simpa only [show 2*(u/2) = u by ring] using reflect (half m) n

theorem upright : Marked (line 1 0 0) := by
  convert bisect (reflect .origin .unit) .unit (by norm_num) using 2
  norm_num

theorem post : Marked (line 1 0 (-1)) := by
  convert bisect .origin (reflect .unit .origin) (by norm_num) using 2
  norm_num

theorem transfer (x : ℝ) : Xmark x ↔ Ymark x := by
  constructor
  · intro m
    exact .lc upright (roundPoint (c := -(x^2)) .origin m (by unfold Cc; ring) rfl rfl)
      (by unfold L; ring) (by unfold Cc; ring)
  · intro m
    exact .lc baseline (roundPoint (c := -(x^2)) .origin m (by unfold Cc; ring) rfl rfl)
      (by unfold L; ring) (by unfold Cc; ring)

theorem project (m : Marked (point 1 y)) : Ymark y := by
  have a := roundPoint (c := -1-y^2) .origin m (by unfold Cc; ring) rfl rfl
  have b := roundPoint (c := -1-y^2+2*y) ((transfer 1).mp .unit) m (by unfold Cc; ring) rfl rfl
  have t : Marked (point (-1) y) :=
    .cc a b (by norm_num) (by unfold Cc; ring) (by unfold Cc; ring)
  have row : Marked (line 0 1 (-y)) :=
    .line t m (by norm_num) (by norm_num) (by unfold L; ring) (by unfold L; ring)
  exact .ll upright row (by norm_num) (by unfold L; ring) (by unfold L; ring)

theorem divide (m : Xmark u) (n : Xmark s) : Xmark (u/s) := by
  by_cases h : s = 0
  · rw [h,div_zero]; exact .origin
  have slant : Marked (line u s (-u*s)) :=
    .line n ((transfer _).mp m) (.inl h) (.inr h) (by unfold L; ring) (by unfold L; ring)
  have atOne : Marked (point 1 (u-u/s)) :=
    .ll post slant (by simpa) (by unfold L; ring) (by unfold L; field_simp; ring)
  have hx := subtract m ((transfer _).mpr (project atOne))
  rwa [sub_sub_cancel] at hx

theorem times (m : Xmark u) (n : Xmark s) : Xmark (u*s) := by
  simpa using divide m (divide .unit n)

def axis : Subfield ℝ where
  carrier := {x | Xmark x}
  zero_mem' := Marked.origin
  one_mem' := Marked.unit
  add_mem' := fun m n => by simpa using subtract m (subtract .origin n)
  mul_mem' := times
  neg_mem' := fun m => by simpa using subtract .origin m
  inv_mem' := fun _ m => by simpa using divide .unit m

def drawn : FieldR := axis.toIntermediateField (fun q => by simp)

theorem squareMark : Closed drawn := by
  intro x h
  let u := (1-x^2)/2
  have m : Xmark u := half (subtract .unit h)
  have a := roundPoint (c := -(x^2)) m .unit (by unfold Cc u; ring) rfl rfl
  exact (transfer _).mpr (.lc upright a (by unfold L; ring) (by unfold Cc; ring))

theorem quadraticTerms (F : FieldR) (E : IntermediateField F ℝ) (degree : finrank F E = 2)
    (z : E) (fresh : (z : ℝ) ∉ F) : ∃ b c : F, (z : ℝ)^2 + b.val*z + c.val = 0 := by
  have := Module.finite_of_finrank_pos (show 0 < finrank F E by rw [degree]; decide)
  have int : IsIntegral F z := IsIntegral.of_finite F z
  have deg : (minpoly F z).natDegree = 2 := by
    apply ((minpoly.natDegree_le z).trans degree.le).antisymm
    apply (minpoly.two_le_natDegree_iff int).mpr
    rintro ⟨w,rfl⟩
    exact fresh w.property
  have lead := (minpoly.monic int).coeff_natDegree
  rw [deg] at lead
  have root : aeval (z : ℝ) (minpoly F z) = 0 := by
    change aeval (E.val z) _ = _
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  rw [aeval_eq_sum_range, deg] at root
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, lead, map_one, one_mul,
    Algebra.smul_def, pow_zero, pow_one, mul_one] at root
  refine ⟨(minpoly F z).coeff 1, (minpoly F z).coeff 0, ?_⟩
  rw [add_comm, add_comm (_ ^ 2), ← add_assoc]
  exact root

theorem reverse {F : FieldR} (t : Tower F) : F ≤ drawn := by
  induction t with
  | start => exact bot_le
  | @step F E _ degree ih =>
    intro x hx
    by_cases h : x ∈ F
    · exact ih h
    obtain ⟨b,c,eq⟩ := quadraticTerms F E degree ⟨x,hx⟩ h
    exact squareTrick squareMark drawn.one_mem (ih b.property) (ih c.property)
      one_ne_zero (by rw [one_mul]; exact eq)

theorem criterion (z : ℝ) : Marked (point z 0) ↔ ∃ K : FieldR, Tower K ∧ z ∈ K := by
  constructor
  · intro h
    obtain ⟨K,t,m,_⟩ := forward h
    exact ⟨K,t,m⟩
  · rintro ⟨K,t,m⟩
    exact reverse t m

theorem ink (K : FieldR) (hu : u ∈ K) (hv : v ∈ K) (hs : s ∈ K) (ht : t ∈ K) :
    ((u ≠ s ∨ v ≠ t) → ∃ a b c, Coeff K a b c ∧ (a ≠ 0 ∨ b ≠ 0) ∧
      L a b c u v ∧ L a b c s t) ∧
    (∃ c, Coeff K (-2*u) (-2*v) c ∧
      ∀ x y, Cc (-2*u) (-2*v) c x y ↔ (x-u)^2+(y-v)^2 = (s-u)^2+(t-v)^2) ∧
    ∀ a b c e f g x y, Coeff K a b c → Coeff K e f g → a*f-b*e ≠ 0 →
      L a b c x y → L e f g x y → x ∈ K ∧ y ∈ K :=
  ⟨fun ne => ⟨_,_,_,join hu hv hs ht ne⟩, ⟨_,swing hu hv hs ht⟩,
   fun _ _ _ _ _ _ _ _ m n h p q => (cross m n h p q).2.2⟩

theorem tile : Xmark (-2) ∧ Xmark (-1/2) ∧
    Marked (circle 1 0 (-2)) ∧ Ymark (Real.sqrt 2) ∧
    (1/2 : ℝ)^2 + (Real.sqrt 2)^2 = (3/2)^2 ∧ Xmark (Real.sqrt 2) := by
  have two : Xmark (-2) := by
    change (-2 : ℝ) ∈ drawn
    norm_num
  have middle : Xmark (-1/2) := by
    convert half (subtract .unit (show Xmark 2 by change (2 : ℝ) ∈ drawn; norm_num)) using 1
    norm_num
  have swing : Marked (circle 1 0 (-2)) :=
    roundPoint middle .unit (by norm_num [Cc]) (by norm_num) (by norm_num)
  have sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have mark : Ymark (Real.sqrt 2) :=
    .lc upright swing (by simp [L]) (by norm_num [Cc,sq])
  exact ⟨two,middle,swing,mark,by rw [sq]; norm_num,(transfer _).mpr mark⟩

theorem squareOrder : (Real.sqrt 2)^2 = 2 ∧ Xmark (Real.sqrt 2) ∧
    finrank ℚ ℚ⟮Real.sqrt 2⟯ = 2 := by
  have sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨sq, tile.2.2.2.2.2, ?_⟩
  let p : ℚ[X] := X ^ 2 - C 2
  have mon : p.Monic := monic_X_pow_sub_C 2 (by decide)
  have root : aeval (Real.sqrt 2) p = 0 := by simp [p,sq]
  have hi : IsIntegral ℚ (Real.sqrt 2) := ⟨p,mon,root⟩
  have upper := natDegree_le_of_dvd (minpoly.dvd ℚ _ root) mon.ne_zero
  rw [show p.natDegree = 2 from natDegree_X_pow_sub_C 2] at upper
  rw [adjoin.finrank hi]
  apply upper.antisymm
  apply (minpoly.two_le_natDegree_iff hi).mpr
  rintro ⟨z,hz⟩
  exact irrational_sqrt_two.ne_rat z (by simpa using hz.symm)

theorem twoOrders : ((Real.sqrt 2)^2 = 2 ∧ Xmark (Real.sqrt 2) ∧
    finrank ℚ ℚ⟮Real.sqrt 2⟯ = 2) ∧ realCube^3 = 2 ∧
    Irreducible cubic ∧ minpoly ℚ realCube = cubic ∧ finrank ℚ ℚ⟮realCube⟯ = 3 ∧
    ∀ z : ℝ, z^3 = 2 → ¬ Xmark z :=
  ⟨squareOrder, cubeValue, cubeMinimum.2.1 ▸ minpoly.irreducible cubeMinimum.1,
    cubeMinimum.2.1, threeTargets.2.2.1, impossible⟩

def quartic : ℚ[X] := X^4 - C 2 * X - C 2
def resolvent : ℚ[X] := X^3 + C 8 * X - C 4

theorem quarticDegree (h : x^4 - 2*x - 2 = 0) : finrank ℚ ℚ⟮x⟯ = 4 := by
  let p : ℤ[X] := X^4 - C 2 * X - C 2
  have m : p.Monic := by unfold p; monicity!
  have d : p.degree = 4 := by unfold p; compute_degree!
  have iz : Irreducible p := by
    refine irreducible_of_eisenstein_criterion
      (Ideal.isPrime_span_singleton_of_prime (show Prime (2:ℤ) by norm_num; decide))
      ?_ ?_ (by rw [d]; norm_num) ?_ m.isPrimitive
    · rw [m.leadingCoeff,Ideal.mem_span_singleton]; norm_num
    · intro n hn
      rw [d] at hn
      have hn' : n < 4 := by exact_mod_cast hn
      interval_cases n <;> norm_num [Ideal.mem_span_singleton,p,coeff_X_pow,coeff_X]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [p,coeff_X_pow]
  have irr : Irreducible quartic := by
    simpa only [p, quartic, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_C,
      map_X, Int.coe_castRingHom, Int.cast_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast m.isPrimitive).mp iz
  have mon : quartic.Monic := by unfold quartic; monicity!
  have root : aeval x quartic = 0 := by simpa [quartic] using h
  have hi : IsIntegral ℚ x := ⟨quartic,mon,root⟩
  rw [adjoin.finrank hi, ← minpoly.eq_of_irreducible_of_monic irr root mon]
  unfold quartic
  compute_degree!

theorem noSmallRoot (q : ℚ) : q^3 + 8*q - 4 ≠ 0 := by
  intro h
  let p : ℤ[X] := X^3 + C 8 * X - C 4
  have m : p.Monic := by unfold p; monicity!
  have root : aeval q p = 0 := by
    simp only [p, map_sub, map_add, map_pow, map_mul, aeval_X, aeval_C]
    norm_num
    exact h
  obtain ⟨n,rfl,_⟩ := exists_integer_of_is_root_of_monic m root
  norm_num at h
  have hn : n^3 + 8*n - 4 = 0 := by exact_mod_cast h
  by_cases le : 0 ≤ n
  · have := pow_nonneg le 3
    have ne : n ≠ 0 := by intro e; rw [e] at hn; norm_num at hn
    linarith [show n ≥ 1 by omega]
  · have := pow_nonneg (show 0 ≤ -n by omega) 3
    linarith

theorem forbidCubic (h : x^3 + 8*x - 4 = 0) : ¬ Xmark x := by
  have deg : resolvent.natDegree = 3 := by unfold resolvent; compute_degree!
  have irr : Irreducible resolvent := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide) ?_
    intro z
    simpa [IsRoot,resolvent] using noSmallRoot z
  have mon : resolvent.Monic := by unfold resolvent; monicity!
  have root : aeval x resolvent = 0 := by simpa [resolvent] using h
  have hi : IsIntegral ℚ x := ⟨resolvent,mon,root⟩
  intro m
  obtain ⟨n,d⟩ := required _ m
  rw [adjoin.finrank hi, ← minpoly.eq_of_irreducible_of_monic irr root mon, deg] at d
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (dvd_of_eq d))

theorem extractCubic (h : x^4 - 2*x - 2 = 0) (fresh : x ∉ K)
    (hb : b ∈ K) (hc : c ∈ K) (q : x^2 + b*x + c = 0) :
    (b^2)^3 + 8*b^2 - 4 = 0 := by
  let A := -b^3 + 2*b*c - 2
  let B := c^2 - b^2*c - 2
  have r : A*x + B = 0 := by
    unfold A B
    linear_combination h - (x^2 - b*x + b^2 - c)*q
  have two : (2 : ℝ) ∈ K := by norm_num
  have az : A = 0 := by
    by_contra ne
    have ha : A ∈ K := K.sub_mem (K.add_mem (K.neg_mem (K.pow_mem hb 3))
      (K.mul_mem (K.mul_mem two hb) hc)) two
    have hk : B ∈ K := K.sub_mem
      (K.sub_mem (K.pow_mem hc 2) (K.mul_mem (K.pow_mem hb 2) hc)) two
    have eq : x = -B/A := (eq_div_iff ne).mpr (by linarith)
    exact fresh (eq.symm ▸ K.div_mem (K.neg_mem hk) ha)
  have bz : B = 0 := by simpa [az] using r
  unfold A at az
  unfold B at bz
  linear_combination (-b^3 + 2*b*c + 2)*az - 4*b^2*bz

theorem noQuartic {F : FieldR} (t : Tower F) (z : ℝ) (hz : z^4 - 2*z - 2 = 0) :
    z ∉ F := by
  induction t with
  | start =>
    intro h
    have le : ℚ⟮z⟯ ≤ (⊥ : FieldR) := adjoin_simple_le_iff.mpr h
    have d := TowerBasis.obstruction le
    rw [quarticDegree hz, IntermediateField.finrank_bot] at d
    exact (by decide : ¬ 4 ∣ 1) d
  | @step F E t degree ih =>
    intro h
    obtain ⟨b,c,q⟩ := quadraticTerms F E degree ⟨z,h⟩ ih
    exact forbidCubic (extractCubic hz ih b.property c.property q)
      (reverse t (F.pow_mem b.property 2))

theorem counterexample : ∃ z : ℝ, 1 < z ∧ z < 2 ∧ z^4 - 2*z - 2 = 0 ∧
    finrank ℚ ℚ⟮z⟯ = 4 ∧ ¬ Xmark z := by
  let f := fun z : ℝ => z^4 - 2*z - 2
  have cont : Continuous f := by unfold f; fun_prop
  obtain ⟨z,⟨a,b⟩,h⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2) cont.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (f 1) (f 2) by norm_num [f])
  refine ⟨z,a,b,h,quarticDegree h,?_⟩
  intro m
  obtain ⟨F,t,hz⟩ := (criterion z).mp m
  exact noQuartic t z h hz

theorem arithmetic : (∀ q : ℚ, Xmark (q:ℝ)) ∧
    (∀ u s : ℝ, Xmark u → Xmark s → Xmark (u-s) ∧ Xmark (u*s) ∧ (s ≠ 0 → Xmark (u/s))) ∧
    (∀ x : ℝ, Xmark (x^2) → Xmark x) :=
  ⟨fun q => drawn.algebraMap_mem q,
   fun _ _ m n => ⟨subtract m n,times m n,fun _ => divide m n⟩, squareMark⟩

theorem workshop : (∀ q : ℚ, Xmark (q:ℝ)) ∧
    (∀ u s : ℝ, Xmark u → Xmark s → Xmark (u-s) ∧ Xmark (u*s) ∧ (s ≠ 0 → Xmark (u/s))) ∧
    (∀ x : ℝ, Xmark (x^2) → Xmark x) ∧
    ∀ F : FieldR, Tower F → ∀ x ∈ F, Xmark x :=
  ⟨arithmetic.1, arithmetic.2.1, arithmetic.2.2,fun _ h _ hx => reverse h hx⟩

end Arche.Straightedge
