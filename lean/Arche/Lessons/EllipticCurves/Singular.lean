import Arche.Lessons.EllipticCurves.SingularLines
/-!
`nt.elliptic.singular.proof`. The set `C` is defined by hand: the points of `y² = x²(x+c)`
without `(0,0)`, and `O`. For `c = 0` this is `y² = x³`. `Line P Q R` says that `P,Q,R` are three
points of `C` on a line, counted with multiplicity. A group law on `C` is a commutative group
structure with the neutral element `O` in which three points on a line have the sum `O`.
-/
namespace Arche.Lessons.EllipticCurves.Singular
open Polynomial SingularLines
variable {K : Type*} [Field K]

/-- The set `C`. -/
inductive Pt (c : K)
  | O
  | pt (x y : K) (eq : y^2 = x^2*(x+c)) (ne : (x,y) ≠ (0,0))

variable {c : K}

/-- The point `(x,-y)`, and `O` for `O`. -/
def opp : Pt c → Pt c
  | .O => .O
  | .pt x y e n => .pt x (-y) (by rw [neg_sq, e])
      (fun h => n (Prod.ext (show x = 0 from congrArg Prod.fst h)
        (neg_eq_zero.mp (congrArg Prod.snd h))))

/-- Three points on a line, counted with multiplicity. A line `y = lx+m` meets the curve in three
finite points, a vertical line in `P`, its opposite and `O`, and the line at infinity in `O,O,O`. -/
def Line : Pt c → Pt c → Pt c → Prop
  | .O, Q, R => R = opp Q
  | P, .O, R => R = opp P
  | P, Q, .O => Q = opp P
  | .pt x₁ y₁ _ _, .pt x₂ y₂ _ _, .pt x₃ y₃ _ _ => OnLine c x₁ y₁ x₂ y₂ x₃ y₃

/-- A commutative group structure with the neutral element `O` in which three points on a line
have the sum `O`. -/
def Law (G : AddCommGroup (Pt c)) : Prop :=
  G.zero = Pt.O ∧ ∀ P Q R : Pt c, Line P Q R → G.add (G.add P Q) R = Pt.O

section general
variable {H : Type*} [CommGroup H] (e : Pt c ≃ H) (h0 : e .O = 1)
  (hn : ∀ P, e (opp P) = (e P)⁻¹)
include h0 hn

/-- If parameters with the product `1` belong to points of a line, the converse holds, since two
points determine the third point of their line. -/
lemma line_iff (two : (2:K) ≠ 0)
    (aff : ∀ x₁ y₁ h₁ n₁ x₂ y₂ h₂ n₂ x₃ y₃ h₃ n₃,
      e (.pt x₁ y₁ h₁ n₁)*e (.pt x₂ y₂ h₂ n₂)*e (.pt x₃ y₃ h₃ n₃) = 1 →
        OnLine c x₁ y₁ x₂ y₂ x₃ y₃) (P Q R : Pt c) :
    Line P Q R ↔ e P*e Q*e R = 1 := by
  have key (P Q : Pt c) : Q = opp P ↔ e P*e Q = 1 := by
    rw [← e.injective.eq_iff, hn, eq_comm, inv_eq_iff_mul_eq_one]
  rcases P with _ | ⟨x₁, y₁, h₁, n₁⟩
  · rw [h0, one_mul]; exact key Q R
  rcases Q with _ | ⟨x₂, y₂, h₂, n₂⟩
  · rw [h0, mul_one]; exact key _ R
  rcases R with _ | ⟨x₃, y₃, h₃, n₃⟩
  · rw [h0, mul_one]; exact key _ _
  refine ⟨fun l => ?_, aff _ _ _ _ _ _ _ _ _ _ _ _⟩
  change OnLine c x₁ y₁ x₂ y₂ x₃ y₃ at l
  obtain ⟨S, hS⟩ := e.surjective (e (.pt x₁ y₁ h₁ n₁)*e (.pt x₂ y₂ h₂ n₂))⁻¹
  rcases S with _ | ⟨x, y, h, n⟩
  · -- opposite points are not on a line `y = lx+m` together with a third point
    exfalso
    have q := (key (.pt x₁ y₁ h₁ n₁) (.pt x₂ y₂ h₂ n₂)).mpr
      (inv_eq_one.mp (hS.symm.trans h0))
    obtain ⟨rfl, rfl⟩ := Pt.pt.inj q
    obtain ⟨a, m, e₁, e₂, -, p⟩ := l
    rcases slope h₁ n₁ e₁ e₂ p with ⟨z, -⟩ | ⟨-, z, ny, -⟩
    · exact z rfl
    · exact mul_ne_zero two ny (by linear_combination z)
  · have l' := aff _ _ h₁ n₁ _ _ h₂ n₂ _ _ h n (by rw [hS, mul_inv_cancel])
    obtain ⟨rfl, rfl⟩ := third_unique two h₁ n₁ l l'
    rw [hS, mul_inv_cancel]

/-- In every group law the parametrisation is multiplicative. -/
lemma law_mul (line : ∀ P Q R, Line P Q R ↔ e P*e Q*e R = 1) {G : AddCommGroup (Pt c)}
    (hG : Law G) (P Q : Pt c) : e (G.add P Q) = e P*e Q := by
  let := G
  have z : (0 : Pt c) = .O := hG.1
  have s (P Q R : Pt c) (l : Line P Q R) : P+Q+R = 0 := (hG.2 P Q R l).trans z.symm
  obtain ⟨S, hS⟩ := e.surjective (e P*e Q)
  have h1 := s P Q (opp S) ((line _ _ _).mpr (by rw [hn, hS, mul_inv_cancel]))
  have h2 := s S (opp S) .O ((line _ _ _).mpr (by rw [hn, h0, mul_one, mul_inv_cancel]))
  rw [← z, add_zero] at h2
  have : P+Q = S := add_right_cancel (h1.trans h2.symm)
  exact (congrArg e this).trans hS

/-- There is exactly one group law, and in it three points have the sum `O` only if they are on
a line. -/
lemma law_unique (line : ∀ P Q R, Line P Q R ↔ e P*e Q*e R = 1) :
    (∃! G : AddCommGroup (Pt c), Law G) ∧ ∀ G : AddCommGroup (Pt c), Law G →
      ∀ P Q R, Line P Q R ↔ G.add (G.add P Q) R = Pt.O := by
  constructor
  · let G : AddCommGroup (Pt c) := (e.trans Additive.ofMul).addCommGroup
    have add (P Q : Pt c) : e (G.add P Q) = e P*e Q := e.apply_symm_apply _
    have zero : G.zero = Pt.O := e.injective ((e.apply_symm_apply _).trans h0.symm)
    refine ⟨G, ⟨zero, fun P Q R l => e.injective ?_⟩, fun G' h' => ?_⟩
    · rw [add, add, h0]; exact (line P Q R).mp l
    · apply AddCommGroup.ext
      funext P Q
      exact e.injective ((law_mul e h0 hn line h' P Q).trans (add P Q).symm)
  · intro G hG P Q R
    rw [line, ← e.injective.eq_iff, law_mul e h0 hn line hG, law_mul e h0 hn line hG, h0]
end general

/-! ### Part (a) -/

/-- Step 1: the points different from `O` are the `(t⁻²,t⁻³)` with `t ≠ 0`. -/
noncomputable def cuspMap : Pt (0:K) ≃ Multiplicative K where
  toFun
    | .O => 1
    | .pt x y _ _ => .ofAdd (x/y)
  invFun t := open Classical in if h : t.toAdd = 0 then .O else
    have p := cusp.mpr ⟨h, rfl, rfl⟩
    .pt (1/t.toAdd^2) (1/t.toAdd^3) (by rw [p.1]; ring) p.2.1
  left_inv := by
    rintro (_ | ⟨x, y, h, n⟩)
    · simp
    · obtain ⟨a, b, d⟩ := cusp.mp ⟨by rw [h]; ring, n, rfl⟩
      simp only [toAdd_ofAdd, dite_eq_right a, Pt.pt.injEq]
      exact ⟨b.symm, d.symm⟩
  right_inv t := by
    by_cases h : t.toAdd = 0
    · simp only [dite_eq_left h]; exact (toAdd_eq_zero.mp h).symm
    · simp only [dite_eq_right h]
      exact congrArg Multiplicative.ofAdd (cusp.mpr ⟨h, rfl, rfl⟩).2.2.symm

lemma cuspLine_iff (two : (2:K) ≠ 0) (P Q R : Pt (0:K)) :
    Line P Q R ↔ cuspMap P*cuspMap Q*cuspMap R = 1 := by
  refine line_iff cuspMap rfl ?_ two ?_ P Q R
  · rintro (_ | ⟨x, y, h, n⟩)
    · exact inv_one.symm
    · exact congrArg Multiplicative.ofAdd (div_neg x)
  · intro x₁ y₁ h₁ n₁ x₂ y₂ h₂ n₂ x₃ y₃ h₃ n₃ p
    obtain ⟨a₁, b₁, d₁⟩ := cusp.mp ⟨by rw [h₁]; ring, n₁, rfl⟩
    obtain ⟨a₂, b₂, d₂⟩ := cusp.mp ⟨by rw [h₂]; ring, n₂, rfl⟩
    obtain ⟨a₃, b₃, d₃⟩ := cusp.mp ⟨by rw [h₃]; ring, n₃, rfl⟩
    have := cuspOnLine a₁ a₂ a₃ (congrArg Multiplicative.toAdd p)
    rwa [← b₁, ← d₁, ← b₂, ← d₂, ← b₃, ← d₃] at this

/-! ### Part (b) -/

section node
variable {s : K} (two : (2:K) ≠ 0) (ns : s ≠ 0)

/-- Step 2: the points different from `O` correspond to the `u ≠ 0,1`. -/
noncomputable def nodeMap : Pt (s^2) ≃ Kˣ where
  toFun
    | .O => 1
    | .pt x y h n => Units.mk0 ((y-s*x)/(y+s*x)) ((node two ns).mp ⟨h, n, rfl⟩).1
  invFun u := open Classical in if h : u = 1 then .O else
    have p := (node two ns).mpr ⟨u.ne_zero, fun t => h (Units.ext t), rfl, rfl⟩
    .pt _ _ p.1 p.2.1
  left_inv := by
    rintro (_ | ⟨x, y, h, n⟩)
    · simp
    · obtain ⟨-, a, b, d⟩ := (node two ns).mp ⟨h, n, rfl⟩
      have a' : ¬ Units.mk0 ((y-s*x)/(y+s*x)) ((node two ns).mp ⟨h, n, rfl⟩).1 = 1 :=
        fun t => a (congrArg Units.val t)
      simp only [dite_eq_right a', Pt.pt.injEq]
      exact ⟨b.symm, d.symm⟩
  right_inv u := by
    by_cases h : u = 1
    · simp only [dite_eq_left h]; exact h.symm
    · simp only [dite_eq_right h]
      exact Units.ext ((node two ns).mpr
        ⟨u.ne_zero, fun t => h (Units.ext t), rfl, rfl⟩).2.2.symm

/-- The parameter of `(x,-y)` is the inverse. -/
lemma param_opp {F : Type*} [Field F] (s x y : F) :
    (-y-s*x)/(-y+s*x) = ((y-s*x)/(y+s*x))⁻¹ := by
  rw [inv_div, ← neg_div_neg_eq]; congr 1 <;> ring

/-- Points whose parameters have the product `1` are on a line. -/
lemma nodeAffine {F : Type*} [Field F] {s : F} (two : (2:F) ≠ 0) (ns : s ≠ 0)
    {x₁ y₁ x₂ y₂ x₃ y₃ : F}
    (h₁ : y₁^2 = x₁^2*(x₁+s^2)) (n₁ : (x₁,y₁) ≠ (0,0))
    (h₂ : y₂^2 = x₂^2*(x₂+s^2)) (n₂ : (x₂,y₂) ≠ (0,0))
    (h₃ : y₃^2 = x₃^2*(x₃+s^2)) (n₃ : (x₃,y₃) ≠ (0,0))
    (p : (y₁-s*x₁)/(y₁+s*x₁)*((y₂-s*x₂)/(y₂+s*x₂))*((y₃-s*x₃)/(y₃+s*x₃)) = 1) :
    OnLine (s^2) x₁ y₁ x₂ y₂ x₃ y₃ := by
  obtain ⟨z₁, o₁, b₁, d₁⟩ := (node two ns).mp ⟨h₁, n₁, rfl⟩
  obtain ⟨z₂, o₂, b₂, d₂⟩ := (node two ns).mp ⟨h₂, n₂, rfl⟩
  obtain ⟨-, o₃, b₃, d₃⟩ := (node two ns).mp ⟨h₃, n₃, rfl⟩
  have := nodeOnLine two ns z₁ z₂ o₁ o₂ o₃ p
  rwa [← b₁, ← d₁, ← b₂, ← d₂, ← b₃, ← d₃] at this

lemma nodeMap_opp (P : Pt (s^2)) : nodeMap two ns (opp P) = (nodeMap two ns P)⁻¹ := by
  rcases P with _ | ⟨x, y, h, n⟩
  · exact inv_one.symm
  · refine Units.ext (Eq.trans ?_ (Units.val_inv_eq_inv_val _).symm)
    exact param_opp s x y

lemma nodeLine_iff (P Q R : Pt (s^2)) :
    Line P Q R ↔ nodeMap two ns P*nodeMap two ns Q*nodeMap two ns R = 1 :=
  line_iff _ rfl (nodeMap_opp two ns) two (fun _ _ h₁ n₁ _ _ h₂ n₂ _ _ h₃ n₃ p =>
    nodeAffine two ns h₁ n₁ h₂ n₂ h₃ n₃ (congrArg Units.val p)) P Q R
end node

/-! ### Part (c) -/

section nonsplit
variable {L : Type*} [Field L] [Algebra K L] {s : L}
local notation "ι" => algebraMap K L

/-- The conjugation `p+q√c ↦ p-q√c` of `K(√c)`, and its fixed field `K`. -/
lemma conjugation (two : (2:K) ≠ 0) (hc : ¬ IsSquare c) (hs : s^2 = ι c)
    (gen : IntermediateField.adjoin K {s} = ⊤) :
    ∃ σ : L ≃ₐ[K] L, σ s = -s ∧ (∀ u, σ (σ u) = u) ∧ ∀ u, σ u = u → ∃ p, u = ι p := by
  have rel : s*s = c•1+(0:K)•s := by
    rw [zero_smul, add_zero, Algebra.smul_def, mul_one, ← hs, pow_two]
  let f := QuadraticAlgebra.lift (R := K) ⟨s, rel⟩
  have fv (z) : f z = ι z.re+ι z.im*s := by
    simp [f, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def]
  have int : IsIntegral K s := ⟨X^2-C c, monic_X_pow_sub_C c two_ne_zero, by simp [hs]⟩
  have sur : Function.Surjective f := (QuadraticAlgebra.lift_surjective_iff rel).mpr
    ((IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic int.isAlgebraic).mp gen)
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [fv] at hz
    have q : z.im = 0 := by
      by_contra q
      have q' : ι z.im ≠ 0 := (map_ne_zero ι).mpr q
      apply hc
      refine ⟨-z.re/z.im, (algebraMap K L).injective ?_⟩
      have : s = -ι z.re/ι z.im := by
        rw [eq_div_iff q']; linear_combination hz
      rw [← hs, this]; simp only [map_mul, map_div₀, map_neg]; ring
    rw [q, map_zero, zero_mul, add_zero] at hz
    exact QuadraticAlgebra.ext ((map_eq_zero ι).mp hz) q
  let e := AlgEquiv.ofBijective f ⟨inj, sur⟩
  let σ : L ≃ₐ[K] L := e.symm.trans (QuadraticAlgebra.starAlgEquiv.trans e)
  have hσ (z) : σ (f z) = f (star z) := by
    change e (star (e.symm (e z))) = _
    rw [e.symm_apply_apply]; rfl
  refine ⟨σ, ?_, fun u => ?_, fun u hu => ?_⟩
  · have : s = f QuadraticAlgebra.omega := by rw [fv]; simp
    rw [this, hσ, fv, fv]; simp
  · obtain ⟨z, rfl⟩ := sur u
    rw [hσ, hσ, star_star]
  · obtain ⟨z, rfl⟩ := sur u
    rw [hσ] at hu
    have i := congrArg QuadraticAlgebra.im (inj hu)
    rw [QuadraticAlgebra.im_star] at i
    have q : z.im = 0 :=
      (mul_eq_zero.mp (show 2*z.im = 0 by linear_combination -i)).resolve_left two
    exact ⟨z.re, by rw [fv, q]; simp⟩

/-- The group of all `u` with `u·σ(u) = 1`. -/
def normOneGroup (σ : L ≃ₐ[K] L) : Subgroup Lˣ where
  carrier := {u | (u:L)*σ u = 1}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    change ((u*v : Lˣ) : L)*σ ((u*v : Lˣ) : L) = 1
    rw [Units.val_mul, map_mul]
    have hu' : (u:L)*σ u = 1 := hu
    have hv' : (v:L)*σ v = 1 := hv
    linear_combination (v:L)*σ v*hu'+hv'
  inv_mem' {u} hu := by
    change ((u⁻¹ : Lˣ) : L)*σ ((u⁻¹ : Lˣ) : L) = 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, ← mul_inv, show (u:L)*σ u = 1 from hu, inv_one]

lemma lift_eq (hs : s^2 = ι c) {x y : K} (h : y^2 = x^2*(x+c)) : (ι y)^2 = (ι x)^2*(ι x+s^2) := by
  rw [hs, ← map_pow, h]; simp

lemma lift_ne {x y : K} (n : (x,y) ≠ (0,0)) : (ι x, ι y) ≠ (0,0) := fun t =>
  n (Prod.ext ((map_eq_zero ι).mp (congrArg Prod.fst t)) ((map_eq_zero ι).mp (congrArg Prod.snd t)))

/-- A line over `L` through three points with coordinates in `K` is a line over `K`. -/
lemma line_descends (hs : s^2 = ι c) (two : (2:K) ≠ 0) {x₁ y₁ x₂ y₂ x₃ y₃ : K} (h : y₁^2 = x₁^2*(x₁+c))
    (n : (x₁,y₁) ≠ (0,0))
    (l : OnLine (s^2) (ι x₁) (ι y₁) (ι x₂) (ι y₂) (ι x₃) (ι y₃)) :
    OnLine c x₁ y₁ x₂ y₂ x₃ y₃ := by
  have inj := (algebraMap K L).injective
  obtain ⟨l, m, e₁, e₂, e₃, p⟩ := l
  have hl : ∃ k, l = ι k := by
    rcases slope (lift_eq hs h) (lift_ne n) e₁ e₂ p with ⟨-, e⟩ | ⟨-, -, ny, e⟩
    · exact ⟨(y₁-y₂)/(x₁-x₂), by rw [e]; simp⟩
    · refine ⟨(3*x₁^2+2*c*x₁)/(2*y₁), ?_⟩
      have two' : (2:L) ≠ 0 := fun t => two (inj (by rw [map_ofNat, t, map_zero]))
      rw [hs] at e
      simp only [map_div₀, map_add, map_mul, map_pow, map_ofNat]
      rw [eq_div_iff (mul_ne_zero two' ny), ← e]; ring
  obtain ⟨k, rfl⟩ := hl
  obtain rfl : m = ι (y₁-k*x₁) := by rw [map_sub, map_mul]; linear_combination -e₁
  obtain ⟨a, b, d⟩ := coefficients.mp p
  rw [hs] at a
  exact ⟨k, y₁-k*x₁, by ring, inj (by simpa using e₂), inj (by simpa using e₃),
    coefficients.mpr ⟨inj (by simpa using a), inj (by simpa only [map_add, map_sub, map_mul, map_neg, map_ofNat] using b), inj (by simpa using d)⟩⟩

/-- Step 3: the points correspond to the `u` with `u·σ(u) = 1`. -/
lemma nonsplitMap (hs : s^2 = ι c) (two : (2:K) ≠ 0) (ns : s ≠ 0) (σ : L ≃ₐ[K] L) (hσ : σ s = -s)
    (fixed : ∀ u, σ u = u → ∃ p, u = ι p) :
    ∃ e : Pt c ≃ normOneGroup σ, e .O = 1 ∧
      (∀ x y h n, ((e (.pt x y h n) : Lˣ) : L) = (ι y-s*ι x)/(ι y+s*ι x)) ∧
      ∀ P Q R, Line P Q R ↔ e P*e Q*e R = 1 := by
  have two' : (2:L) ≠ 0 := fun t => two ((algebraMap K L).injective (by
    rw [map_ofNat, t, map_zero]))
  have P (x y : K) (h : y^2 = x^2*(x+c)) (n : (x,y) ≠ (0,0)) :=
    (node two' ns).mp ⟨lift_eq hs h, lift_ne (L := L) n, rfl⟩
  let g : Pt c → normOneGroup σ
    | .O => 1
    | .pt x y h n => ⟨Units.mk0 _ (P x y h n).1, (normOne two' ns σ.toRingEquiv hσ
        (P x y h n).2.1).mpr ⟨ι x, ι y, σ.commutes x, σ.commutes y, lift_eq hs h, lift_ne n, rfl⟩⟩
  have gv (x y h n) : ((g (.pt x y h n) : Lˣ) : L) = (ι y-s*ι x)/(ι y+s*ι x) := rfl
  have bij : Function.Bijective g := by
    constructor
    · rintro (_ | ⟨x, y, h, n⟩) (_ | ⟨z, w, k, m⟩) t
      · rfl
      · exact ((P z w k m).2.1 (congrArg (fun u : normOneGroup σ => ((u:Lˣ):L)) t).symm).elim
      · exact ((P x y h n).2.1 (congrArg (fun u : normOneGroup σ => ((u:Lˣ):L)) t)).elim
      · have t' := congrArg (fun u : normOneGroup σ => ((u:Lˣ):L)) t
        simp only [gv] at t'
        obtain ⟨-, -, a, b⟩ := P x y h n
        obtain ⟨-, -, a', b'⟩ := P z w k m
        rw [← t'] at a' b'
        obtain rfl := (algebraMap K L).injective (a.trans a'.symm)
        obtain rfl := (algebraMap K L).injective (b.trans b'.symm)
        rfl
    · rintro ⟨u, hu⟩
      by_cases o : u = 1
      · exact ⟨.O, Subtype.ext o.symm⟩
      · obtain ⟨x, y, hx, hy, h, n, k⟩ := (normOne two' ns σ.toRingEquiv hσ
          (fun t => o (Units.ext t))).mp hu
        obtain ⟨x, rfl⟩ := fixed x hx
        obtain ⟨y, rfl⟩ := fixed y hy
        refine ⟨.pt x y ((algebraMap K L).injective ?_) (fun t => n ?_), ?_⟩
        · rw [hs] at h; simpa using h
        · rw [show x = 0 from congrArg Prod.fst t, show y = 0 from congrArg Prod.snd t, map_zero]
        · exact Subtype.ext (Units.ext k.symm)
  let e := Equiv.ofBijective g bij
  refine ⟨e, rfl, gv, line_iff e rfl ?_ two ?_⟩
  · rintro (_ | ⟨x, y, h, n⟩)
    · exact inv_one.symm
    · refine Subtype.ext (Units.ext ?_)
      rw [InvMemClass.coe_inv, Units.val_inv_eq_inv_val]
      refine Eq.trans ?_ (param_opp s (ι x) (ι y))
      change (ι (-y)-s*ι x)/(ι (-y)+s*ι x) = _
      rw [map_neg]
  · intro x₁ y₁ h₁ n₁ x₂ y₂ h₂ n₂ x₃ y₃ h₃ n₃ p
    exact line_descends hs two h₁ n₁ (nodeAffine two' ns (lift_eq hs h₁) (lift_ne n₁)
      (lift_eq hs h₂) (lift_ne n₂) (lift_eq hs h₃) (lift_ne n₃)
      (congrArg (fun u : normOneGroup σ => ((u:Lˣ):L)) p))
end nonsplit

/-! ### The theorem -/

/-- The rule "three points on a line have the sum `O`" is one group law on `C`: there is exactly
one, and three points have the sum `O` only if they are on a line. -/
def RuleIsGroup (c : K) : Prop :=
  (∃! G : AddCommGroup (Pt c), Law G) ∧ ∀ G : AddCommGroup (Pt c), Law G →
    ∀ P Q R, Line P Q R ↔ G.add (G.add P Q) R = Pt.O

/-- nt.elliptic.singular.proof (a). For `y² = x³` the map `(x,y) ↦ x/y`, `O ↦ 0`, is an
isomorphism from `C` to `(K,+)`. -/
theorem partA (two : (2:K) ≠ 0) :
    (∀ x y : K, y^2 = x^2*(x+0) ↔ y^2 = x^3) ∧ RuleIsGroup (0:K) ∧
    ∃ φ : Pt (0:K) → K, Function.Bijective φ ∧ φ .O = 0 ∧ (∀ x y h n, φ (.pt x y h n) = x/y) ∧
      ∀ G : AddCommGroup (Pt (0:K)), Law G → ∀ P Q, φ (G.add P Q) = φ P+φ Q := by
  have hn (P : Pt (0:K)) : cuspMap (opp P) = (cuspMap P)⁻¹ := by
    rcases P with _ | ⟨x, y, h, n⟩
    · exact inv_one.symm
    · exact congrArg Multiplicative.ofAdd (div_neg x)
  refine ⟨fun x y => by rw [add_zero, ← pow_succ], law_unique cuspMap rfl hn (cuspLine_iff two),
    fun P => (cuspMap P).toAdd, Multiplicative.toAdd.bijective.comp cuspMap.bijective, rfl,
    fun _ _ _ _ => rfl, fun G hG P Q => ?_⟩
  exact congrArg Multiplicative.toAdd (law_mul cuspMap rfl hn (cuspLine_iff two) hG P Q)

/-- nt.elliptic.singular.proof (b). For `c = s²`, `s ≠ 0`, the map `(x,y) ↦ (y-sx)/(y+sx)`,
`O ↦ 1`, is an isomorphism from `C` to `Kˣ`. -/
theorem partB (two : (2:K) ≠ 0) {s : K} (ns : s ≠ 0) (hs : c = s^2) :
    RuleIsGroup c ∧
    ∃ φ : Pt c → Kˣ, Function.Bijective φ ∧ φ .O = 1 ∧
      (∀ x y h n, (φ (.pt x y h n) : K) = (y-s*x)/(y+s*x)) ∧
      ∀ G : AddCommGroup (Pt c), Law G → ∀ P Q, φ (G.add P Q) = φ P*φ Q := by
  subst hs
  have line := nodeLine_iff two ns
  exact ⟨law_unique _ rfl (nodeMap_opp two ns) line, nodeMap two ns, (nodeMap two ns).bijective,
    rfl, fun _ _ _ _ => rfl, fun G hG => law_mul _ rfl (nodeMap_opp two ns) line hG⟩

/-- nt.elliptic.singular.proof (c). If `c` is not a square in `K` and `L = K(s)` with `s² = c`,
then `L` has the conjugation `s ↦ -s` over `K`, and the same map is an isomorphism from `C` to the
group of all `u ∈ L` with `u·ū = 1`. -/
theorem partC (two : (2:K) ≠ 0) (hc : ¬ IsSquare c) {L : Type*} [Field L] [Algebra K L] {s : L}
    (hs : s^2 = algebraMap K L c) (gen : IntermediateField.adjoin K {s} = ⊤) :
    RuleIsGroup c ∧
    ∃ σ : L ≃ₐ[K] L, σ s = -s ∧ (∀ u, σ (σ u) = u) ∧
    ∃ φ : Pt c → normOneGroup σ, Function.Bijective φ ∧ φ .O = 1 ∧
      (∀ x y h n, ((φ (.pt x y h n) : Lˣ) : L) =
        (algebraMap K L y-s*algebraMap K L x)/(algebraMap K L y+s*algebraMap K L x)) ∧
      ∀ G : AddCommGroup (Pt c), Law G → ∀ P Q, φ (G.add P Q) = φ P*φ Q := by
  have ns : s ≠ 0 := by
    rintro rfl
    apply hc
    rw [zero_pow two_ne_zero] at hs
    exact ⟨0, by rw [mul_zero]; exact (map_eq_zero _).mp hs.symm⟩
  obtain ⟨σ, hσ, inv, fixed⟩ := conjugation two hc hs gen
  obtain ⟨e, h0, hv, line⟩ := nonsplitMap hs two ns σ hσ fixed
  have hn (P : Pt c) : e (opp P) = (e P)⁻¹ := by
    have := (line P (opp P) .O).mp (by cases P <;> rfl)
    rw [h0, mul_one] at this
    exact (inv_eq_of_mul_eq_one_right this).symm
  exact ⟨law_unique e h0 hn line, σ, hσ, inv, e, e.bijective, h0, hv,
    fun G hG => law_mul e h0 hn line hG⟩

/-- nt.elliptic.singular.proof, all three parts. In each the rule "three points on a line have the
sum `O`" is exactly one group law on `C`, and the map of the atom is an isomorphism for it:
(a) `y² = x³` and `(K,+)`; (b) `c = s²` and `Kˣ`; (c) `c` not a square, `L = K(s)` with `s² = c`,
and the group of all `u ∈ L` with `u·ū = 1`. -/
theorem singular (two : (2:K) ≠ 0) :
    ((∀ x y : K, y^2 = x^2*(x+0) ↔ y^2 = x^3) ∧ RuleIsGroup (0:K) ∧
      ∃ φ : Pt (0:K) → K, Function.Bijective φ ∧ φ .O = 0 ∧
        (∀ x y h n, φ (.pt x y h n) = x/y) ∧
        ∀ G : AddCommGroup (Pt (0:K)), Law G → ∀ P Q, φ (G.add P Q) = φ P+φ Q) ∧
    (∀ c s : K, s ≠ 0 → c = s^2 → RuleIsGroup c ∧
      ∃ φ : Pt c → Kˣ, Function.Bijective φ ∧ φ .O = 1 ∧
        (∀ x y h n, (φ (.pt x y h n) : K) = (y-s*x)/(y+s*x)) ∧
        ∀ G : AddCommGroup (Pt c), Law G → ∀ P Q, φ (G.add P Q) = φ P*φ Q) ∧
    ∀ c : K, ¬ IsSquare c → ∀ (L : Type*) [Field L] [Algebra K L] (s : L),
      s^2 = algebraMap K L c → IntermediateField.adjoin K {s} = ⊤ → RuleIsGroup c ∧
      ∃ σ : L ≃ₐ[K] L, σ s = -s ∧ (∀ u, σ (σ u) = u) ∧
      ∃ φ : Pt c → normOneGroup σ, Function.Bijective φ ∧ φ .O = 1 ∧
        (∀ x y h n, ((φ (.pt x y h n) : Lˣ) : L) =
          (algebraMap K L y-s*algebraMap K L x)/(algebraMap K L y+s*algebraMap K L x)) ∧
        ∀ G : AddCommGroup (Pt c), Law G → ∀ P Q, φ (G.add P Q) = φ P*φ Q :=
  ⟨partA two, fun _ _ ns hs => partB two ns hs, fun _ hc _ _ _ _ hs gen => partC two hc hs gen⟩

end Arche.Lessons.EllipticCurves.Singular
