import Arche.Lessons.Fibrations.Normalise
import Arche.Lessons.Fibrations.Sequence
import Arche.Lessons.Degree.Degree

/-! A homomorphism `π_n(S^n) → ℤ`, for Step 3 of top.fibrations.pi-n.proof. The prose integrates a
differential form. Here the homomorphism is made with the degree of maps between domains of
`ℝ^(n+1)`, from top.degree.degree: the degree of `(t, x) ↦ (1 - t) f(x) + t e` at `0`. -/

namespace Arche.Lessons.Fibrations.DegreeMap
open Set Topology Metric Shared Boundary Normalise Sequence
open Degree.Degree (deg Good homotopy excision attained)
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {n : ℕ} {e : Std n}

/-- The space of the pairs `(t, x)`: the coordinate with the number `0` is the time `t`. -/
abbrev T (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The nearest point in `[0, 1]`. -/
def near (t : ℝ) : I := projIcc 0 1 zero_le_one t

lemma near_continuous : Continuous near := continuous_projIcc (h := zero_le_one)

lemma near_low {t : ℝ} (h : t ≤ 0) : near t = 0 := projIcc_of_le_left _ h
lemma near_high {t : ℝ} (h : 1 ≤ t) : near t = 1 := projIcc_of_right_le _ h
lemma near_in {t : ℝ} (h : t ∈ I) : (near t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem _ h)

/-- The cone of a map of the cube: `(1 - t) f(x) + t e` for `0 ≤ t ≤ 1`. -/
def cone (f : (Fin n → I) → Std n) (e : Std n) (y : T n) : T n :=
  (1 - (near (y 0) : ℝ)) • (f fun i => near (y i.succ) : T n) + (near (y 0) : ℝ) • (e : T n)

lemma coords_continuous : Continuous fun y : T n => (fun i => near (y i.succ) : Fin n → I) :=
  continuous_pi fun i => near_continuous.comp (PiLp.continuous_apply 2 _ i.succ)

/-- The cone depends continuously on a parameter. -/
lemma cone_family {Y : Type*} [TopologicalSpace Y] {F : Y × (Fin n → I) → Std n}
    (hF : Continuous F) : Continuous fun z : Y × T n => cone (fun x => F (z.1, x)) e z.2 := by
  have c0 : Continuous fun z : Y × T n => (near (z.2 0) : ℝ) :=
    continuous_subtypeVal.comp (near_continuous.comp ((PiLp.continuous_apply 2 _ 0).comp
      continuous_snd))
  exact ((continuous_const.sub c0).smul (continuous_subtypeVal.comp (hF.comp
    (continuous_fst.prodMk (coords_continuous.comp continuous_snd))))).add
      (c0.smul continuous_const)

lemma cone_continuous (f : Ω^ (Fin n) (Std n) e) : Continuous (cone f e) := by
  have c0 : Continuous fun y : T n => (near (y 0) : ℝ) :=
    continuous_subtypeVal.comp (near_continuous.comp (PiLp.continuous_apply 2 _ 0))
  exact ((continuous_const.sub c0).smul (continuous_subtypeVal.comp
    (f.1.continuous.comp coords_continuous))).add (c0.smul continuous_const)

/-- The zeros of a cone are inside of the cube. -/
lemma cone_zero {f : (Fin n → I) → Std n} (hf : ∀ x ∈ Cube.boundary (Fin n), f x = e) {y : T n}
    (h : cone f e y = 0) (i) : y i ∈ Ioo (0 : ℝ) 1 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · constructor <;> by_contra! h1
    · rw [cone, near_low h1] at h
      exact std_ne _ (by simpa using h)
    · rw [cone, near_high h1] at h
      exact std_ne e (by simpa using h)
  · by_contra h1
    have hb : (fun i => near (y i.succ) : Fin n → I) ∈ Cube.boundary (Fin n) := by
      refine ⟨i, ?_⟩
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at h1
      exact h1.imp near_low near_high
    rw [cone, hf _ hb, ← add_smul, sub_add_cancel, one_smul] at h
    exact std_ne e h

/-- A ball that contains the cube. -/
def Big (n : ℕ) : Set (T n) := ball 0 (n + 2)

lemma mem_big {y : T n} (h : ∀ i, y i ∈ Ioo (0 : ℝ) 1) : y ∈ Big n := by
  rw [Big, mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' (by positivity)]
  have : ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
    rw [Real.norm_eq_abs, sq_abs]
    have := h i
    nlinarith [this.1, this.2]
  refine this.trans_lt ?_
  simp
  nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

lemma good {g : T n → T n} (cg : Continuous g) (h : ∀ y, g y = 0 → ∀ i, y i ∈ Ioo (0 : ℝ) 1) :
    Good g (Big n) 0 :=
  ⟨isOpen_ball, isBounded_ball, cg.continuousOn, fun y hy h0 => by
    have o : IsOpen (Big n) := isOpen_ball
    rw [o.frontier_eq] at hy
    exact hy.2 (mem_big (h y h0))⟩

/-- The degree of maps with zeros only in the cube does not change in a homotopy. -/
lemma constant {G : I × T n → T n} (cG : Continuous G)
    (h : ∀ s y, G (s, y) = 0 → ∀ i, y i ∈ Ioo (0 : ℝ) 1) :
    deg (fun y => G (0, y)) (Big n) 0 = deg (fun y => G (1, y)) (Big n) 0 := by
  have := homotopy (H := fun z => G (near z.1, z.2)) (p := fun _ => 0)
    (isOpen_ball : IsOpen (Big n)) isBounded_ball (cG.comp ((near_continuous.comp continuous_fst).prodMk
      continuous_snd)).continuousOn continuousOn_const (fun t _ y hy =>
        (good (cG.comp (Continuous.prodMk_right (near t))) (h _)).av y hy)
    0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
  simp only [near_low le_rfl, near_high le_rfl] at this
  exact this

/-- The number of a map of the cube. -/
def num (f : Ω^ (Fin n) (Std n) e) : ℤ := deg (cone f e) (Big n) 0

lemma num_homotopic {f g : Ω^ (Fin n) (Std n) e} (h : cl f = cl g) : num f = num g := by
  obtain ⟨H⟩ := cl_eq.1 h
  have b (s : I) (x) (hx : x ∈ Cube.boundary (Fin n)) : H (s, x) = e :=
    (H.eq_fst s hx).trans (GenLoop.boundary f x hx)
  have := constant (cone_family (e := e) (F := fun z => H z) H.continuous)
    fun s y h i => cone_zero (b s) h i
  have e0 : (fun x => H (0, x)) = f := funext H.apply_zero
  have e1 : (fun x => H (1, x)) = g := funext H.apply_one
  simp only [e0, e1] at this
  exact this

lemma deg_empty {g : T n → T n} : deg g ∅ 0 = 0 := by
  by_contra h
  obtain ⟨x, hx, -⟩ := attained ⟨isOpen_empty, Bornology.isBounded_empty, by simp, by simp⟩ h
  exact hx

/-- Change the first coordinate of `x`. -/
def shift (α β : ℝ) (y : T (n + 1)) : T (n + 1) :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp y) 1 (α + β * y 1))

lemma shift_one (α β : ℝ) (y : T (n + 1)) : shift α β y 1 = α + β * y 1 := by
  simp [shift]

lemma shift_ne (α β : ℝ) (y : T (n + 1)) {i} (h : i ≠ 1) : shift α β y i = y i :=
  Function.update_of_ne h ..

/-- One half of a product has the same degree as the factor. -/
lemma half {e : Std (n + 1)} (f : Ω^ (Fin (n + 1)) (Std (n + 1)) e) {g : T (n + 1) → T (n + 1)}
    (cg : Continuous g) {α : ℝ} (hα : α ∈ Icc (-1 : ℝ) 0) {A : Set (T (n + 1))} (oA : IsOpen A)
    (sA : A ⊆ Big (n + 1)) (av : ∀ y, cone f e (shift α 2 y) = 0 → y ∈ A)
    (eq : ∀ y ∈ closure A, g y = cone f e (shift α 2 y)) : deg g A 0 = num f := by
  have bA : Bornology.IsBounded A := isBounded_ball.subset sA
  have cs : Continuous (shift (n := n) α 2) := by unfold shift; fun_prop
  have cc := (cone_continuous f).comp cs
  -- the zeros during the change of the coordinate
  have z (s : I) (y) (h : cone f e (shift (s * α) (1 + s) y) = 0) (i) : y i ∈ Ioo (0 : ℝ) 1 := by
    have h1 := cone_zero (fun x hx => GenLoop.boundary f x hx) h i
    by_cases hi : i = 1
    · subst hi
      rw [shift_one] at h1
      have a := s.2.1
      have b := mul_nonneg a (by linarith [hα.2] : 0 ≤ -α)
      have c := mul_nonneg a (by linarith [hα.1] : 0 ≤ 1 + α)
      constructor <;> by_contra! h2 <;> nlinarith [h1.1, h1.2]
    · rwa [shift_ne _ _ _ hi] at h1
  have h1 : num f = deg (fun y => cone f e (shift α 2 y)) (Big (n + 1)) 0 := by
    have := constant (G := fun z => cone f e (shift (z.1 * α) (1 + z.1) z.2))
      ((cone_continuous f).comp (by unfold shift; fun_prop)) z
    have e0 (y : T (n + 1)) : shift (((0 : I) : ℝ) * α) (1 + ((0 : I) : ℝ)) y = y := by
      refine PiLp.ext fun i => ?_
      by_cases hi : i = 1
      · subst hi
        rw [shift_one]
        simp
      · exact shift_ne _ _ _ hi
    have e1 : ((1 : I) : ℝ) * α = α := one_mul α
    have e2 : 1 + ((1 : I) : ℝ) = 2 := by norm_num
    simp only [e0, e1, e2] at this
    exact this
  have h2 := excision (f := fun y => cone f e (shift α 2 y)) (p := 0) (A := A) (B := ∅)
    isOpen_ball isBounded_ball cc.continuousOn oA isOpen_empty sA (empty_subset _)
    (disjoint_empty A) fun y hy h => hy.2 (.inl (av y h))
  rw [deg_empty, add_zero] at h2
  rw [h1]
  refine Eq.trans (Degree.Degree.boundary ⟨oA, bA, cg.continuousOn, fun y hy h => ?_⟩
    cc.continuousOn fun y hy => eq y (frontier_subset_closure hy)) h2.symm
  rw [oA.frontier_eq] at hy
  rw [eq y hy.1] at h
  exact hy.2 (av y h)

/-- The number of a product is the sum. -/
theorem num_mul {e : Std (n + 1)} (f g : Ω^ (Fin (n + 1)) (Std (n + 1)) e) :
    num (GenLoop.transAt 0 f g) = num f + num g := by
  let h := GenLoop.transAt 0 f g
  have c1 : Continuous fun y : T (n + 1) => y 1 := PiLp.continuous_apply 2 _ 1
  let A : Set (T (n + 1)) := Big (n + 1) ∩ {y | y 1 < 1 / 2}
  let B : Set (T (n + 1)) := Big (n + 1) ∩ {y | 1 / 2 < y 1}
  have oA : IsOpen A := isOpen_ball.inter (isOpen_lt c1 continuous_const)
  have oB : IsOpen B := isOpen_ball.inter (isOpen_lt continuous_const c1)
  -- the two halves
  have upd (y : T (n + 1)) (α : ℝ) (u : I) (hu : u = near (α + 2 * y 1)) :
      Function.update (fun i : Fin (n + 1) => near (y i.succ)) 0 u =
        fun i => near (shift α 2 y i.succ) := by
    funext i
    by_cases hi : i = 0
    · subst hi
      rw [Function.update_self, hu]
      exact congrArg near (shift_one α 2 y).symm
    · rw [Function.update_of_ne hi, shift_ne]
      exact fun h => hi (Fin.succ_injective _ h)
  have t0 (y : T (n + 1)) (α : ℝ) : shift α 2 y 0 = y 0 := shift_ne _ _ _ (by simp)
  have low (y : T (n + 1)) (hy : y 1 ≤ 1 / 2) : cone h e y = cone f e (shift 0 2 y) := by
    have h1 : (near (y 1) : ℝ) ≤ 1 / 2 := by
      rcases le_total (y 1) 0 with h0 | h0
      · rw [near_low h0]
        norm_num
      · rwa [near_in ⟨h0, by linarith⟩]
    have h2 : h (fun i => near (y i.succ)) = f fun i => near (shift 0 2 y i.succ) := by
      rw [show h = _ from rfl, trans_apply]
      refine (ite_eq_left h1).trans (congrArg f (upd y 0 _ ?_))
      change near (2 * near (y 1)) = _
      rcases le_total (y 1) 0 with h0 | h0
      · rw [near_low h0, near_low (by simp), near_low (by linarith)]
      · rw [near_in ⟨h0, by linarith⟩, zero_add]
    rw [cone, cone, h2, t0]
  have high (y : T (n + 1)) (hy : 1 / 2 ≤ y 1) : cone h e y = cone g e (shift (-1) 2 y) := by
    have h1 : near (2 * near (y 1) - 1) = near (-1 + 2 * y 1) := by
      rcases le_total 1 (y 1) with h0 | h0
      · rw [near_high h0, near_high (by norm_num), near_high (by linarith)]
      · rw [near_in ⟨by linarith, h0⟩]
        ring_nf
    have h2 : h (fun i => near (y i.succ)) = g fun i => near (shift (-1) 2 y i.succ) := by
      rw [show h = _ from rfl, trans_apply]
      split_ifs with h3
      on_goal 1 => replace h3 : (near (y 1) : ℝ) ≤ 1 / 2 := h3
      · have h4 : y 1 = 1 / 2 := by
          refine le_antisymm ?_ hy
          by_contra! h5
          rcases le_total 1 (y 1) with h0 | h0
          · rw [near_high h0] at h3
            norm_num at h3
          · rw [near_in ⟨by linarith, h0⟩] at h3
            linarith
        have h5 : near (y 1) = ⟨1 / 2, by norm_num⟩ := Subtype.ext (by
          rw [near_in ⟨by linarith, by linarith⟩, h4])
        rw [GenLoop.boundary f _ ⟨0, .inr ?_⟩, GenLoop.boundary g _ ⟨0, .inl ?_⟩]
        · change near (shift (-1) 2 y 1) = 0
          rw [shift_one, h4]
          exact near_low (by norm_num)
        · rw [Function.update_self]
          change near (2 * near (y 1)) = 1
          rw [h5]
          exact near_high (by norm_num)
      · exact congrArg g (upd y (-1) _ h1)
    rw [cone, cone, h2, t0]
  have zf (y : T (n + 1)) (α : ℝ) (k : Ω^ (Fin (n + 1)) (Std (n + 1)) e)
      (h : cone k e (shift α 2 y) = 0) (hα : α ∈ Icc (-1 : ℝ) 0) :
      y ∈ Big (n + 1) ∧ α + 2 * y 1 ∈ Ioo (0 : ℝ) 1 := by
    have h1 := cone_zero (fun x hx => GenLoop.boundary k x hx) h
    have h2 := h1 1
    rw [shift_one] at h2
    refine ⟨mem_big fun i => ?_, h2⟩
    by_cases hi : i = 1
    · subst hi
      constructor <;> linarith [h2.1, h2.2, hα.1, hα.2]
    · have := h1 i
      rwa [shift_ne _ _ _ hi] at this
  have cl1 : closure A ⊆ {y | y 1 ≤ 1 / 2} :=
    closure_minimal (fun y hy => (show y 1 < 1 / 2 from hy.2).le) (isClosed_le c1 continuous_const)
  have cl2 : closure B ⊆ {y | 1 / 2 ≤ y 1} :=
    closure_minimal (fun y hy => (show 1 / 2 < y 1 from hy.2).le) (isClosed_le continuous_const c1)
  have ch := cone_continuous h
  have ex := excision (f := cone h e) (p := 0) (A := A) (B := B) isOpen_ball isBounded_ball
    ch.continuousOn oA oB inter_subset_left inter_subset_left
    (disjoint_left.2 fun y h1 h2 => lt_asymm (show y 1 < 1 / 2 from h1.2) h2.2) fun y hy h0 => by
      rcases le_total (y 1) (1 / 2) with h1 | h1
      · rw [low y h1] at h0
        obtain ⟨h2, h3⟩ := zf y 0 f h0 (by norm_num)
        exact hy.2 (.inl ⟨h2, show y 1 < 1 / 2 by linarith [h3.2]⟩)
      · rw [high y h1] at h0
        obtain ⟨h2, h3⟩ := zf y (-1) g h0 (by norm_num)
        exact hy.2 (.inr ⟨h2, show 1 / 2 < y 1 by linarith [h3.1]⟩)
  refine ex.trans (congrArg₂ (· + ·) ?_ ?_)
  · refine half f ch (by norm_num) oA inter_subset_left (fun y h0 => ?_) fun y hy => low y (cl1 hy)
    obtain ⟨h2, h3⟩ := zf y 0 f h0 (by norm_num)
    exact ⟨h2, show y 1 < 1 / 2 by linarith [h3.2]⟩
  · refine half g ch (by norm_num) oB inter_subset_left (fun y h0 => ?_) fun y hy => high y (cl2 hy)
    obtain ⟨h2, h3⟩ := zf y (-1) g h0 (by norm_num)
    exact ⟨h2, show 1 / 2 < y 1 by linarith [h3.1]⟩

/-- The homomorphism of `π_n(S^n)` to the integers. -/
def hom (e : Std (n + 1)) : π_ (n + 1) (Std (n + 1)) e →* Multiplicative ℤ :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (Quotient.lift num (fun _ _ h =>
    num_homotopic (Quotient.sound h)) x)) fun x y => by
      induction x, y using Quotient.inductionOn₂ with
      | h f g =>
        refine congrArg Multiplicative.ofAdd (a₂ := num f + num g) ?_
        exact ((congrArg (Quotient.lift num _) (cl_mul 0 f g)).trans (num_mul g f)).trans
          (add_comm _ _)

lemma hom_cl {e : Std (n + 1)} (f : Ω^ (Fin (n + 1)) (Std (n + 1)) e) :
    hom e (cl f) = Multiplicative.ofAdd (num f) := rfl

end
end Arche.Lessons.Fibrations.DegreeMap
