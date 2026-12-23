import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.PNat.Basic
import Arche.Lessons.Duality.KreinMilman
import Arche.Lessons.Duality.MarkovKakutani

noncomputable section
open Set Filter Topology
open scoped BoundedContinuousFunction
namespace Arche.Lessons.Duality.BanachLimit

/-- The space `B(G)` of the bounded real functions on a set `G`. -/
def B (G : Type*) : Submodule ℝ (G → ℝ) where
  carrier := {f | ∃ C, ∀ x, |f x| ≤ C}
  add_mem' := fun ⟨C,hC⟩ ⟨D,hD⟩ => ⟨C+D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := fun c f ⟨C,hC⟩ => ⟨|c| * C, fun x => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩

/-- The constant function. -/
def const (G : Type*) (c : ℝ) : B G := ⟨fun _ => c, |c|, fun _ => le_rfl⟩

/-- Composition with a map of `G`; for `x ↦ g x` this is `f_g`. -/
def move {G : Type*} (m : G → G) (f : B G) : B G := ⟨fun x => f.1 (m x), by
  obtain ⟨C,hC⟩ := f.2
  exact ⟨C, fun x => hC _⟩⟩

/-- `L` is linear, positive and has the value `1` at the constant `1`. -/
def Mean {G : Type*} (L : B G →ₗ[ℝ] ℝ) : Prop :=
  L (const G 1) = 1 ∧ ∀ f : B G, (∀ x, 0 ≤ f.1 x) → 0 ≤ L f

section Semigroup
variable {G : Type*} [TopologicalSpace G]

/-- The set `K` of the means, as linear functions on `B(G)` with the norm `sup |f|`. -/
def K (G : Type*) [TopologicalSpace G] : Set (WeakDual ℝ (G →ᵇ ℝ)) :=
  {φ | φ 1 = 1 ∧ ∀ f : G →ᵇ ℝ, 0 ≤ f → 0 ≤ φ f}

lemma bound (φ : (G →ᵇ ℝ) →ₗ[ℝ] ℝ) (one : φ 1 = 1) (pos : ∀ f, 0 ≤ f → 0 ≤ φ f)
    (f : G →ᵇ ℝ) : |φ f| ≤ ‖f‖ := by
  have le (t : G) := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm t))
  have a := pos (‖f‖ • 1 + f) (fun t => by
    have := le t
    change 0 ≤ ‖f‖ * 1 + f t
    linarith)
  have b := pos (‖f‖ • 1 - f) (fun t => by
    have := le t
    change 0 ≤ ‖f‖ * 1 - f t
    linarith)
  rw [map_add, map_smul, one, smul_eq_mul] at a
  rw [map_sub, map_smul, one, smul_eq_mul] at b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A linear function with the two properties is an element of `K`. -/
lemma exists_mem (φ : (G →ᵇ ℝ) →ₗ[ℝ] ℝ) (one : φ 1 = 1) (pos : ∀ f, 0 ≤ f → 0 ≤ φ f) :
    ∃ ψ : K G, ∀ f, ψ.1 f = φ f :=
  ⟨⟨StrongDual.toWeakDual (φ.mkContinuous 1 fun f => by simpa using bound φ one pos f),
    one, pos⟩, fun _ => rfl⟩

/-- `K` is a closed subset of the dual unit ball, so it is compact. -/
lemma K_compact : IsCompact (K G) := by
  apply Alaoglu.compact.of_isClosed_subset
  · simp only [K, ofPred_and, ofPred_forall]
    exact (isClosed_eq (WeakDual.continuous_eval continuous_id _) continuous_const).inter
      (isClosed_iInter fun f => isClosed_iInter fun _ =>
        isClosed_le continuous_const (WeakDual.continuous_eval continuous_id _))
  · intro φ hφ
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact bound (WeakDual.toStrongDual φ).toLinearMap hφ.1 hφ.2 f

lemma K_convex : Convex ℝ (K G) := by
  intro φ hφ ψ hψ a b ha hb s
  constructor
  · change a * φ 1 + b * ψ 1 = 1
    rw [hφ.1, hψ.1, mul_one, mul_one, s]
  · intro f hf
    exact add_nonneg (mul_nonneg ha (hφ.2 f hf)) (mul_nonneg hb (hψ.2 f hf))

/-- `K` contains the evaluations. -/
lemma K_nonempty [Nonempty G] : (K G).Nonempty := by
  let x := Classical.arbitrary G
  obtain ⟨ψ,_⟩ := exists_mem (G := G)
    { toFun := fun f => f x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    rfl (fun f hf => hf x)
  exact ⟨ψ, ψ.2⟩

variable [DiscreteTopology G] [CommSemigroup G]

/-- The function `f_g(x) = f(gx)`. -/
def trans (g : G) (f : G →ᵇ ℝ) : G →ᵇ ℝ :=
  f.compContinuous ⟨fun x => g*x, continuous_of_discreteTopology⟩

lemma trans_apply (g : G) (f : G →ᵇ ℝ) (x : G) : trans g f x = f (g*x) := rfl

/-- `(f_g)_h = f_{gh}`. -/
lemma trans_trans (g h : G) (f : G →ᵇ ℝ) : trans h (trans g f) = trans (g*h) f := by
  ext x
  simp only [trans_apply, mul_assoc]

/-- The map `T_g` of `K`. -/
lemma exists_T (g : G) (L : K G) : ∃ M : K G, ∀ f, M.1 f = L.1 (trans g f) :=
  exists_mem { toFun := fun f => L.1 (trans g f)
               map_add' := fun a b => map_add L.1 (trans g a) (trans g b)
               map_smul' := fun c a => map_smul L.1 c (trans g a) }
    L.2.1 (fun _ hf => L.2.2 _ fun x => hf (g*x))

/-- Step 1. An invariant mean, by the common fixed point of the maps `T_g`. -/
lemma invariant [Nonempty G] : ∃ L : K G, ∀ g f, L.1 (trans g f) = L.1 f := by
  choose T hT using exists_T (G := G)
  have ext' {L M : K G} (h : ∀ f, L.1 f = M.1 f) : L = M := Subtype.ext (DFunLike.ext _ _ h)
  obtain ⟨L,hL⟩ := MarkovKakutani.markov_kakutani KreinMilman.weakStar_seminorms
    KreinMilman.weakStar_separating K_nonempty K_compact K_convex (range T) (by
      rintro _ ⟨g,rfl⟩
      apply Continuous.subtype_mk (f := fun L => (T g L).1)
      apply WeakDual.continuous_of_continuous_eval
      intro f
      simp only [hT]
      exact WeakDual.continuous_eval continuous_subtypeVal _) (by
      rintro _ ⟨g,rfl⟩ x y z t _ _ h
      apply DFunLike.ext
      intro f
      change (T g z).1 f = t * (T g x).1 f + (1-t) * (T g y).1 f
      rw [hT, hT, hT, h]
      rfl) (by
      rintro _ ⟨g,rfl⟩ _ ⟨h,rfl⟩ x
      apply ext'
      intro f
      rw [hT, hT, hT, hT, trans_trans, trans_trans, mul_comm])
  exact ⟨L, fun g f => by rw [← hT, hL _ ⟨g,rfl⟩]⟩

end Semigroup

/-- Step 1 on the space `B(G)`. -/
lemma exists_mean (G : Type*) [CommSemigroup G] [Nonempty G] :
    ∃ L : B G →ₗ[ℝ] ℝ, Mean L ∧ ∀ g f, L (move (g * ·) f) = L f := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨L,hL⟩ := invariant (G := G)
  let i (f : B G) : G →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f.1
    (Classical.choose f.2) (Classical.choose_spec f.2)
  refine ⟨{ toFun := fun f => L.1 (i f)
            map_add' := fun a b => map_add L.1 (i a) (i b)
            map_smul' := fun c a => map_smul L.1 c (i a) }, ⟨L.2.1, fun f hf => L.2.2 _ hf⟩,
    fun g f => hL g (i f)⟩

/-- Step 2. If `x_n ≤ c` for `n > N`, then `L(x) ≤ c`: shift `N` times. -/
lemma le_of_tail {L : B ℕ+ →ₗ[ℝ] ℝ} (hL : Mean L) (inv : ∀ x, L (move (1 + ·) x) = L x)
    {c : ℝ} (N : ℕ) : ∀ x : B ℕ+, (∀ n : ℕ+, N < n → x.1 n ≤ c) → L x ≤ c := by
  induction N with
  | zero =>
    intro x h
    have := hL.2 (c • const ℕ+ 1 - x) (fun n => by
      have := h n n.pos
      change 0 ≤ c * 1 - x.1 n
      linarith)
    rw [map_sub, map_smul, hL.1, smul_eq_mul] at this
    linarith
  | succ N ih =>
    intro x h
    rw [← inv x]
    exact ih _ fun n hn => h (1+n) (by rw [PNat.add_coe, PNat.one_coe]; omega)

lemma le_limsup {L : B ℕ+ →ₗ[ℝ] ℝ} (hL : Mean L) (inv : ∀ x, L (move (1 + ·) x) = L x)
    (x : B ℕ+) : L x ≤ limsup x.1 atTop := by
  obtain ⟨C,hC⟩ := x.2
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  have ev := eventually_lt_of_limsup_lt hc
    (isBoundedUnder_of ⟨C, fun n => (abs_le.mp (hC n)).2⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  exact le_of_tail hL inv N x fun n hn => (hN n (by exact_mod_cast hn.le)).le

lemma liminf_le {L : B ℕ+ →ₗ[ℝ] ℝ} (hL : Mean L) (inv : ∀ x, L (move (1 + ·) x) = L x)
    (x : B ℕ+) : liminf x.1 atTop ≤ L x := by
  obtain ⟨C,hC⟩ := x.2
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  have ev := eventually_lt_of_lt_liminf hc
    (isBoundedUnder_of ⟨-C, fun n => (abs_le.mp (hC n)).1⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  -- the same for `-x`
  have := le_of_tail hL inv (c := -c) N (-x) fun n hn =>
    neg_le_neg (hN n (by exact_mod_cast hn.le)).le
  rw [map_neg] at this
  linarith

/-- ana.duality.banach-limit.proof. A nonempty commutative semigroup has an invariant mean on its
bounded functions. For the positive integers with addition such means exist, and each of them lies
between the lower and the upper limit and is not changed by a shift. -/
theorem banach_limit :
    (∀ (G : Type*) [CommSemigroup G] [Nonempty G],
      ∃ L : B G →ₗ[ℝ] ℝ, Mean L ∧ ∀ g f, L (move (g * ·) f) = L f) ∧
    (∃ L : B ℕ+ →ₗ[ℝ] ℝ, Mean L ∧ ∀ g x, L (move (g + ·) x) = L x) ∧
    ∀ L : B ℕ+ →ₗ[ℝ] ℝ, Mean L → (∀ g x, L (move (g + ·) x) = L x) → ∀ x : B ℕ+,
      liminf x.1 atTop ≤ L x ∧ L x ≤ limsup x.1 atTop ∧ L (move (· + 1) x) = L x := by
  refine ⟨fun G => exists_mean G, exists_mean (Multiplicative ℕ+), fun L hL inv x =>
    ⟨liminf_le hL (inv 1) x, le_limsup hL (inv 1) x, ?_⟩⟩
  rw [show ((· + 1) : ℕ+ → ℕ+) = (1 + ·) from funext fun n => add_comm n 1]
  exact inv 1 x

end Arche.Lessons.Duality.BanachLimit
