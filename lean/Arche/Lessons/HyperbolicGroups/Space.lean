import Mathlib.Data.Set.Finite.List
import Mathlib.Geometry.Group.WordMetric
import Mathlib.Tactic

/-!
Definitions of `grp.hyperbolic.space`: Gromov products, hyperbolic spaces, geodesics with a
coarse set of parameters, word metrics and hyperbolic groups.
-/

namespace Arche.Lessons.HyperbolicGroups

section Spaces

variable {X : Type*} [MetricSpace X]

/-- The Gromov product `(x|y)_w`. -/
noncomputable def gp (x y w : X) : ℝ := (dist x w + dist y w - dist x y) / 2

lemma gp_nonneg (x y w : X) : 0 ≤ gp x y w := by
  unfold gp; linarith [dist_triangle_right x y w]

lemma gp_le_left (x y w : X) : gp x y w ≤ dist x w := by
  unfold gp; linarith [dist_triangle_left y w x]

lemma gp_comm (x y w : X) : gp x y w = gp y x w := by
  unfold gp; rw [dist_comm x y]; ring

lemma gp_le_right (x y w : X) : gp x y w ≤ dist y w := by
  rw [gp_comm]; exact gp_le_left _ _ _

variable (X) in
/-- `X` is `δ`-hyperbolic. -/
def Hyp (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x y z w : X, min (gp x z w) (gp z y w) - δ ≤ gp x y w

/-- The inequality for four points in the form with sums of distances. -/
lemma hyp_iff {δ : ℝ} : Hyp X δ ↔ 0 ≤ δ ∧ ∀ x y z w : X,
    dist x y + dist z w ≤ max (dist x z + dist y w) (dist y z + dist x w) + 2 * δ := by
  unfold Hyp gp
  refine and_congr_right fun _ => forall_congr' fun x => forall_congr' fun y =>
    forall_congr' fun z => forall_congr' fun w => ?_
  rw [dist_comm z y]
  constructor
  · intro h
    rcases min_cases ((dist x w + dist z w - dist x z) / 2)
      ((dist z w + dist y w - dist y z) / 2) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h
    · linarith [le_max_left (dist x z + dist y w) (dist y z + dist x w)]
    · linarith [le_max_right (dist x z + dist y w) (dist y z + dist x w)]
  · intro h
    rcases max_cases (dist x z + dist y w) (dist y z + dist x w) with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rw [e] at h
    · linarith [min_le_left ((dist x w + dist z w - dist x z) / 2)
        ((dist z w + dist y w - dist y z) / 2)]
    · linarith [min_le_right ((dist x w + dist z w - dist x z) / 2)
        ((dist z w + dist y w - dist y z) / 2)]

lemma Hyp.four {δ : ℝ} (h : Hyp X δ) (x y z w : X) :
    dist x y + dist z w ≤ max (dist x z + dist y w) (dist y z + dist x w) + 2 * δ :=
  (hyp_iff.mp h).2 x y z w

lemma Hyp.mono {δ ε : ℝ} (h : Hyp X δ) (le : δ ≤ ε) : Hyp X ε :=
  ⟨h.1.trans le, fun x y z w => by linarith [h.2 x y z w]⟩

lemma Hyp.of_dist {Y : Type*} [MetricSpace Y] {δ : ℝ} (h : Hyp X δ) (f : Y → X)
    (iso : ∀ x y, dist (f x) (f y) = dist x y) : Hyp Y δ :=
  ⟨h.1, fun x y z w => by simpa only [gp, iso] using h.2 (f x) (f y) (f z) (f w)⟩

/-- The admissible sets of parameters of a geodesic of length `L`. -/
structure Parameters (T : Set ℝ) (L : ℝ) : Prop where
  sub : T ⊆ Set.Icc 0 L
  zero : 0 ∈ T
  last : L ∈ T
  meets : ∀ u, 0 ≤ u → u + 1 ≤ L → ∃ t ∈ T, t ∈ Set.Icc u (u + 1)

/-- `γ` restricted to `T` is a geodesic from `x` to `y`. Its values outside `T` do not matter. -/
structure Geodesic (T : Set ℝ) (γ : ℝ → X) (x y : X) : Prop where
  par : Parameters T (dist x y)
  start : γ 0 = x
  finish : γ (dist x y) = y
  iso : ∀ s ∈ T, ∀ t ∈ T, dist (γ s) (γ t) = |s - t|

variable (X) in
/-- There is a geodesic from each point to each other point. -/
def HasGeodesics : Prop := ∀ x y : X, ∃ T γ, Geodesic T γ x y

/-- The whole interval is an admissible set of parameters. -/
lemma parameters_Icc {L : ℝ} (h : 0 ≤ L) : Parameters (Set.Icc 0 L) L :=
  ⟨subset_rfl, ⟨le_rfl, h⟩, ⟨h, le_rfl⟩, fun u hu hL =>
    ⟨u, ⟨hu, by linarith⟩, le_rfl, by linarith⟩⟩

/-- The integers `0, 1, …, L`. -/
def steps (L : ℕ) : Set ℝ := {t | ∃ i : ℕ, i ≤ L ∧ (i : ℝ) = t}

lemma parameters_steps (L : ℕ) : Parameters (steps L) L := by
  refine ⟨?_, ⟨0, Nat.zero_le _, by simp⟩, ⟨L, le_rfl, rfl⟩, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hi⟩
  · intro u hu hL
    have h := Nat.ceil_lt_add_one hu
    exact ⟨⌈u⌉₊, ⟨_, by exact_mod_cast h.le.trans hL, rfl⟩, Nat.le_ceil u, h.le⟩

/-- A sequence of points with integral parameters gives a geodesic. -/
lemma geodesic_of_nat {x y : X} {L : ℕ} (hL : dist x y = L) {p : ℕ → X} (h0 : p 0 = x)
    (h1 : p L = y) (iso : ∀ i ≤ L, ∀ j ≤ L, dist (p i) (p j) = |(i : ℝ) - j|) :
    Geodesic (steps L) (fun t => p ⌊t⌋₊) x y := by
  refine ⟨hL ▸ parameters_steps L, by simpa using h0, by simpa [hL] using h1, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  simpa using iso i hi j hj

end Spaces

section Groups

variable {G I : Type*} [Group G]

/-- The group `G` with the word metric of the generating family `S`. -/
def WordSpace (_ : Group.Generators G I) : Type _ := G

/-- The word metric `d(g,h) = |g⁻¹h|` on `G`. -/
@[reducible] noncomputable def wordMetric (S : Group.Generators G I) : MetricSpace G where
  dist g h := S.wordLength (g⁻¹ * h)
  dist_self g := by simp [S.wordLength_one]
  dist_comm g h := by
    rw [← S.wordLength_inv (g⁻¹ * h)]; simp
  dist_triangle g h k := by
    have := S.wordLength_mul_le (g⁻¹ * h) (h⁻¹ * k)
    rw [show g⁻¹ * h * (h⁻¹ * k) = g⁻¹ * k by group] at this
    exact_mod_cast this
  eq_of_dist_eq_zero {g h} e := by
    have : S.wordLength (g⁻¹ * h) = 0 := by exact_mod_cast e
    exact inv_mul_eq_one.mp ((S.wordLength_eq_zero_iff).mp this)

variable (S : Group.Generators G I)

noncomputable instance : MetricSpace (WordSpace S) :=
  wordMetric (G := G) S

instance : Group (WordSpace S) := inferInstanceAs (Group G)

lemma dist_word (g h : WordSpace S) :
    dist g h = (S.wordLength ((g : G)⁻¹ * (h : G)) : ℝ) := rfl

/-- Left multiplication does not change distances. -/
lemma dist_mul (a g h : WordSpace S) : dist (a * g) (a * h) = dist g h := by
  have e : ∀ a g h : G, (a * g)⁻¹ * (a * h) = g⁻¹ * h := by intros; group
  exact congrArg (fun k : G => (S.wordLength k : ℝ)) (e a g h)

lemma nat_word (g h : G) : ∃ p : ℕ → G, p 0 = g ∧ p (S.wordLength (g⁻¹ * h)) = h ∧
    ∀ i k, i + k ≤ S.wordLength (g⁻¹ * h) → S.wordLength ((p i)⁻¹ * p (i + k)) = k := by
  obtain ⟨w, hw, e⟩ := S.exists_isGeodesic (g⁻¹ * h)
  let p (i : ℕ) : G := g * S.wordProd (w.take i)
  have up (i k : ℕ) : S.wordLength ((p i)⁻¹ * p (i + k)) ≤ k := by
    have cut : w.take (i + k) = w.take i ++ (w.drop i).take k := List.take_add
    simp only [p]
    rw [cut, S.wordProd_append, show ∀ a b c : G, (a * b)⁻¹ * (a * (b * c)) = c by
      intros; group]
    exact (S.wordLength_wordProd_le _).trans (List.length_take_le _ _)
  have p0 : p 0 = g := by simp [p]
  have pL : p w.length = h := by simp only [p]; rw [List.take_length, e, mul_inv_cancel_left]
  rw [← e, hw.eq]
  refine ⟨p, p0, pL, fun i k hk => le_antisymm (up i k) ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  have a := up 0 i
  have b := up (i + k) m
  rw [Nat.zero_add, p0] at a
  rw [← hm, pL] at b
  have t1 := S.wordLength_mul_le (g⁻¹ * p i) ((p i)⁻¹ * p (i + k))
  have t2 := S.wordLength_mul_le (g⁻¹ * p (i + k)) ((p (i + k))⁻¹ * h)
  rw [show ∀ a b c : G, a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c by intros; group] at t1 t2
  rw [← e, hw.eq] at t2
  omega

/-- From `g` to `h` there is a sequence `p 0, …, p L` with `d(p i, p j) = |i - j|`. -/
theorem nat_geodesic (g h : WordSpace S) : ∃ (L : ℕ) (p : ℕ → WordSpace S),
    dist g h = L ∧ p 0 = g ∧ p L = h ∧
    ∀ i ≤ L, ∀ j ≤ L, dist (p i) (p j) = |(i : ℝ) - j| := by
  obtain ⟨p, p0, pL, d⟩ := nat_word S g h
  have eq (i k : ℕ) (hk : i + k ≤ _) : dist (α := WordSpace S) (p i) (p (i + k)) = k :=
    congrArg (Nat.cast (R := ℝ)) (d i k hk)
  refine ⟨_, p, rfl, p0, pL, fun i hi j hj => ?_⟩
  rcases le_total i j with le | le <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  · rw [eq i k hj]; simp
  · refine (dist_comm (α := WordSpace S) _ _).trans ((eq j k hi).trans ?_)
    simp

/-- A group with a word metric has geodesics. -/
theorem hasGeodesics : HasGeodesics (WordSpace S) := by
  intro g h
  obtain ⟨L, p, hL, h0, h1, iso⟩ := nat_geodesic S g h
  exact ⟨_, _, geodesic_of_nat hL h0 h1 iso⟩

/-- The balls of a word metric are finite. -/
theorem finite_ball [Finite I] (g : WordSpace S) (r : ℝ) :
    {h : WordSpace S | dist g h ≤ r}.Finite := by
  have base : {k : G | (S.wordLength k : ℝ) ≤ r}.Finite := by
    apply ((List.finite_length_le (I × Bool) ⌊r⌋₊).image S.wordProd).subset
    intro k hk
    exact (S.wordLength_le_iff k).mp (Nat.le_floor hk)
  exact base.preimage (f := fun h : G => Inv.inv (α := G) g * h)
    (mul_right_injective _).injOn

/-- What the proofs use of a word metric: it is left invariant, has geodesics with integral
parameters, and its balls are finite. -/
structure WordLike (G : Type*) [Group G] [MetricSpace G] : Prop where
  inv : ∀ a g h : G, dist (a * g) (a * h) = dist g h
  geo : ∀ g h : G, ∃ (L : ℕ) (p : ℕ → G), dist g h = L ∧ p 0 = g ∧ p L = h ∧
    ∀ i ≤ L, ∀ j ≤ L, dist (p i) (p j) = |(i : ℝ) - j|
  ball : ∀ (g : G) (r : ℝ), {h : G | dist g h ≤ r}.Finite

lemma wordLike [Finite I] : WordLike (WordSpace S) :=
  ⟨dist_mul S, nat_geodesic S, finite_ball S⟩

end Groups

/-- `G` is hyperbolic: it has a finite generating family whose word metric is hyperbolic. -/
def HypGroup (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (S : Group.Generators G (Fin n)) (δ : ℝ), Hyp (WordSpace S) δ

lemma length_le_of_map {G J K : Type*} [Group G] (A : Group.Generators G J)
    (B : Group.Generators G K) (f : J → K) (hf : ∀ j, B.val (f j) = A.val j) (g : G) :
    B.wordLength g ≤ A.wordLength g := by
  obtain ⟨w, hw, rfl⟩ := A.exists_isGeodesic g
  have e : B.wordProd (w.map fun a => (f a.1, a.2)) = A.wordProd w := by
    clear hw
    induction w with
    | nil => simp
    | cons a w ih => rw [List.map_cons, B.wordProd_cons, A.wordProd_cons, ih, hf]
  rw [hw.eq, ← e]
  simpa using B.wordLength_wordProd_le (w.map fun a => (f a.1, a.2))

/-- Any finite index type may be used for the generating family. -/
lemma HypGroup.of {G I : Type*} [Group G] [Finite I] (S : Group.Generators G I) {δ : ℝ}
    (h : Hyp (WordSpace S) δ) : HypGroup G := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let S' : Group.Generators G (Fin n) := ⟨S.val ∘ e.symm, by
    rw [e.symm.surjective.range_comp]; exact S.closure_eq_top⟩
  have len (g : G) : S'.wordLength g = S.wordLength g :=
    le_antisymm (length_le_of_map S S' e (by simp [S']) g) (length_le_of_map S' S e.symm (fun _ => rfl) g)
  exact ⟨n, S', δ, h.of_dist (Y := WordSpace S') (fun x => x) fun x y =>
    congrArg (Nat.cast (R := ℝ)) (len _).symm⟩

end Arche.Lessons.HyperbolicGroups
