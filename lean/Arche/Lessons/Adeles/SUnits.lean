import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Arche.Lessons.Adeles.ClassNumber
import Arche.Lessons.Adeles.Adeles
import Arche.Lessons.LatticePoints.Discrete

/-! Steps 2 to 5 of `nt.adeles.finiteness.proof`. A finite set `S` of places that contains all
infinite ones is given by the finite set `T` of its finite places. -/

open Set Filter Topology IsDedekindDomain NumberField
open scoped NumberField.AdeleRing
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.ClassNumber
noncomputable section
namespace Arche.Lessons.Adeles.SUnits

variable {K : Type*} [Field K] [NumberField K] (T : Finset (FinPlace K))

/-- The places in `S`: all infinite places and the finite places in `T`. -/
abbrev Pl := InfinitePlace K ⊕ T

/-- The `S`-units: the numbers with `|x|_v = 1` for all `v ∉ S`. -/
def sunits : Subgroup Kˣ where
  carrier := {x | ∀ v ∉ T, ‖((x : K) : v.adicCompletion K)‖ = 1}
  one_mem' := ((off T).comap principal).one_mem
  mul_mem' := ((off T).comap principal).mul_mem
  inv_mem' := ((off T).comap principal).inv_mem

variable {T}
lemma mem_sunits {x : Kˣ} : x ∈ sunits T ↔ principal x ∈ off T := Iff.rfl

/-- The normalised absolute value of a component at a place in `S`. -/
def comp (a : 𝔸[K]ˣ) : Pl T → ℝ := Sum.elim (fun v => absInf v (a.1.1 v)) fun v => ‖a.1.2 v.1‖

lemma comp_pos (a : 𝔸[K]ˣ) (v : Pl T) : 0 < comp a v := by
  rcases v with v | v
  · exact pow_pos (norm_pos_iff.2 (idele_ne_inf a v)) _
  · exact norm_pos_iff.2 (idele_ne_fin a v)

lemma comp_mul (a b : 𝔸[K]ˣ) (v : Pl T) : comp (a * b) v = comp a v * comp b v := by
  rcases v with v | v
  · change ‖a.1.1 v * b.1.1 v‖ ^ _ = ‖a.1.1 v‖ ^ _ * ‖b.1.1 v‖ ^ _
    rw [norm_mul, mul_pow]
  · exact norm_mul _ _

lemma comp_cont (v : Pl T) : Continuous fun a : 𝔸[K]ˣ => comp a v := by
  rcases v with v | v
  · exact ((continuous_inf v).comp Units.continuous_val).norm.pow _
  · exact ((continuous_fin v.1).comp Units.continuous_val).norm

/-- The logarithms `L(a) = (ln |a_v|_v)`. -/
def L (a : 𝔸[K]ˣ) : Pl T → ℝ := fun v => Real.log (comp a v)

lemma L_mul (a b : 𝔸[K]ˣ) : (L (a * b) : Pl T → ℝ) = L a + L b := funext fun v => by
  change Real.log _ = Real.log _ + Real.log _
  rw [comp_mul, Real.log_mul (comp_pos a v).ne' (comp_pos b v).ne']

lemma L_one : (L (1 : 𝔸[K]ˣ) : Pl T → ℝ) = 0 := by
  have := L_mul (T := T) (1 : 𝔸[K]ˣ) 1
  rw [mul_one] at this
  exact left_eq_add.1 this

variable (T) in
/-- `L` as a homomorphism on `Kˣ`. -/
def LK : Kˣ →* Multiplicative (Pl T → ℝ) where
  toFun x := Multiplicative.ofAdd (L (principal x))
  map_one' := by rw [map_one, L_one]; rfl
  map_mul' x y := by rw [map_mul, L_mul]; rfl

lemma LK_apply (x : Kˣ) : (LK T x).toAdd = L (principal x) := rfl

/-- `|a|` is the product over `S`, when the other components have the absolute value `1`. -/
lemma abs_comp {a : 𝔸[K]ˣ} (h : a ∈ off T) : ideleAbs a = ∏ v : Pl T, comp a v := by
  rw [ideleAbs_apply, Fintype.prod_sum_type,
    finprod_eq_prod_of_mulSupport_subset _ (s := T) fun v hv => by
      by_contra hT; exact hv (h v hT), ← Finset.prod_coe_sort T]
  rfl

lemma sum_L {a : 𝔸[K]ˣ} (h1 : a ∈ J1 K) (h2 : a ∈ off T) : ∑ v : Pl T, L a v = 0 := by
  change ∑ v : Pl T, Real.log (comp a v) = 0
  rw [← Real.log_prod fun v _ => (comp_pos a v).ne', ← abs_comp h2, mem_J1.1 h1, Real.log_one]

/-! ### Step 2: representatives for the `S`-units -/

lemma representatives {E : Set 𝔸[K]ˣ} (hE : IsCompact E) (E1 : E ⊆ J1 K)
    (hJ : ∀ a ∈ J1 K, ∃ x : Kˣ, ∃ e ∈ E, a = principal x * e) :
    ∃ R : ℝ, ∀ a ∈ J1 K ⊓ off T, ∃ u ∈ sunits T, ∃ e ∈ J1 K ⊓ off T, a = principal u * e ∧
      ∀ v : Pl T, |L e v| ≤ R := by
  classical
  obtain ⟨t, ht⟩ := finite_cosets T hE
  -- For each coset that contains an element `xa`, choose such an `x`.
  let P (g : 𝔸[K]ˣ) : Prop := ∃ x : Kˣ, g⁻¹ * principal x ∈ off T
  let X (g : 𝔸[K]ˣ) : Kˣ := if h : P g then h.choose else 1
  have hX (g) (h : P g) : g⁻¹ * principal (X g) ∈ off T := by
    simp only [X, h, dite_true]; exact h.choose_spec
  let F : Set 𝔸[K]ˣ := ⋃ g ∈ t, (fun e => (principal (X g))⁻¹ * e) '' E
  have hF : IsCompact F := t.isCompact_biUnion fun g _ => hE.image (continuous_const.mul continuous_id)
  have bd (v : Pl T) : ∃ R : ℝ, ∀ e ∈ F, |L e v| ≤ R := by
    have c : Continuous fun a : 𝔸[K]ˣ => L a v :=
      (comp_cont v).log fun a => (comp_pos a v).ne'
    obtain ⟨R, hR⟩ := (hF.image c).isBounded.exists_norm_le
    exact ⟨R, fun e he => hR _ ⟨e, he, rfl⟩⟩
  choose R hR using bd
  refine ⟨∑ v, |R v|, fun a ha => ?_⟩
  obtain ⟨x, e', he', rfl⟩ := hJ a ha.1
  obtain ⟨g, hg, hge⟩ := ht e' he'
  have hP : P g := ⟨x⁻¹, by
    have := (off T).mul_mem hge ((off T).inv_mem ha.2)
    rwa [show g⁻¹ * e' * (principal x * e')⁻¹ = g⁻¹ * principal x⁻¹ by
      rw [map_inv, mul_inv_rev]; group] at this⟩
  have he : (principal (X g))⁻¹ * e' ∈ off T := by
    have := (off T).mul_mem ((off T).inv_mem (hX g hP)) hge
    rwa [show (g⁻¹ * principal (X g))⁻¹ * (g⁻¹ * e') = (principal (X g))⁻¹ * e' by group] at this
  have eq : principal x * e' = principal (x * X g) * ((principal (X g))⁻¹ * e') := by
    rw [map_mul]; group
  refine ⟨x * X g, ?_, _, ⟨?_, he⟩, eq, fun v => ?_⟩
  · rw [mem_sunits]
    have := (off T).mul_mem ha.2 ((off T).inv_mem he)
    rwa [eq, mul_inv_cancel_right] at this
  · exact (J1 K).mul_mem ((J1 K).inv_mem (ProductFormula.principal_mem_J1 _)) (E1 he')
  · refine (hR v _ (mem_biUnion hg ⟨e', he', rfl⟩)).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun v => |R v|) (fun v _ => abs_nonneg _) (Finset.mem_univ v)

/-! ### Step 3: discrete logarithms -/

lemma isCompact_fin_ball (v : FinPlace K) (M : ℝ) : IsCompact {x : v.adicCompletion K | ‖x‖ ≤ M} := by
  obtain ⟨z, hz0, hz⟩ : ∃ z : v.adicCompletion K, z ≠ 0 ∧ M ≤ ‖z‖ := by
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
    have q1 := Completions.one_lt_q v
    have n : ‖((π : K) : v.adicCompletion K)⁻¹‖ = Completions.q v := by
      rw [norm_inv, Completions.norm_coe_eq, hπ, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
      simp [Completions.q]
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M q1
    have e : ‖(((π : K) : v.adicCompletion K)⁻¹) ^ k‖ = Completions.q v ^ k := by rw [norm_pow, n]
    exact ⟨_, norm_pos_iff.1 (by rw [e]; positivity), by rw [e]; exact hk.le⟩
  have c := (Completions.isCompact_integers v).image (continuous_const_mul z)
  refine c.of_isClosed_subset (isClosed_le continuous_norm continuous_const) fun x hx => ?_
  refine ⟨z⁻¹ * x, ?_, mul_inv_cancel_left₀ hz0 x⟩
  change ‖z⁻¹ * x‖ ≤ 1
  rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hz0), mul_one]
  exact le_trans hx hz

/-- Every bounded set contains `L(u)` for only finitely many `S`-units `u`. -/
lemma finite_bounded (r : ℝ) : {u : Kˣ | u ∈ sunits T ∧ ∀ v : Pl T, |L (principal u) v| ≤ r}.Finite := by
  classical
  let M := Real.exp |r|
  have M1 : 1 ≤ M := Real.one_le_exp (abs_nonneg r)
  let D : Set K∞ := univ.pi fun v => {x : v.Completion | ‖x‖ ≤ M}
  have hD : IsCompact D := isCompact_univ_pi fun v => Adeles.isCompact_inf_ball v M
  have c := Adeles.compact_adele_box D hD
    (fun v => {x : v.adicCompletion K | ‖x‖ ≤ if v ∈ T then M else 1}) (fun v => isCompact_fin_ball v _)
    (T.finite_toSet.subset fun v hv => by
      by_contra h
      have h : v ∉ T := h
      refine hv fun x hx => (mem_integers_iff v x).2 ?_
      have hx : ‖x‖ ≤ if v ∈ T then M else 1 := hx
      rwa [ite_eq_right h] at hx)
  refine Set.Finite.of_finite_image ((Adeles.finite_of_compact c).subset ?_) Units.val_injective.injOn
  rintro _ ⟨u, ⟨hu, hb⟩, rfl⟩
  have le (v : Pl T) : comp (principal u) v ≤ M := by
    rw [← Real.exp_log (comp_pos (principal u) v)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans ((hb v).trans (le_abs_self r)))
  refine ⟨fun v _ => ?_, fun v => ?_⟩
  · have h : ‖(principal u).1.1 v‖ ^ v.mult ≤ M := le (Sum.inl v)
    change ‖(principal u).1.1 v‖ ≤ M
    by_contra big
    have big := not_le.1 big
    have := le_self_pow₀ (M1.trans big.le) (InfinitePlace.mult_ne_zero (w := v))
    linarith
  · change ‖(principal u).1.2 v‖ ≤ if v ∈ T then M else 1
    split_ifs with h
    · exact le (Sum.inr ⟨v, h⟩)
    · exact (hu v h).le

/-- A root of unity has the absolute value one at all places. -/
lemma root_of_unity {z : Kˣ} (h : IsOfFinOrder z) :
    z ∈ sunits T ∧ (L (principal z) : Pl T → ℝ) = 0 := by
  obtain ⟨n, hn, hz⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have pw : principal z ^ n = 1 := by rw [← map_pow, hz, map_one]
  constructor
  · intro v _
    have : ((principal z).1.2 v) ^ n = 1 := congrArg (fun a : 𝔸[K]ˣ => a.1.2 v) pw
    have := congrArg norm this
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this
  · have := congrArg (fun m => m.toAdd) (map_pow (LK T) z n)
    rw [hz, map_one] at this
    have : (0 : Pl T → ℝ) = n • L (principal z) := this
    exact (smul_eq_zero.1 this.symm).resolve_left hn.ne'

/-- The `S`-units with `L(u) = 0`. -/
def kernel (T : Finset (FinPlace K)) : Subgroup Kˣ := sunits T ⊓ (LK T).ker

lemma mem_kernel {u : Kˣ} : u ∈ kernel T ↔ u ∈ sunits T ∧ (L (principal u) : Pl T → ℝ) = 0 := Iff.rfl

lemma kernel_finite : Finite (kernel T) := by
  refine Set.Finite.to_subtype (s := (kernel T : Set Kˣ))
    ((finite_bounded (T := T) 0).subset fun u hu => ?_)
  have h := mem_kernel.1 (SetLike.mem_coe.1 hu)
  exact ⟨h.1, fun v => by rw [h.2]; simp⟩

/-- They form the group of the roots of unity. -/
lemma kernel_eq (u : Kˣ) : u ∈ kernel T ↔ IsOfFinOrder u := by
  refine ⟨fun h => ?_, root_of_unity⟩
  have := kernel_finite (T := T)
  exact (Submonoid.isOfFinOrder_coe (H := (kernel T).toSubmonoid)).2 (isOfFinOrder_of_finite (⟨u, h⟩ : kernel T))

lemma roots_finite_cyclic : Finite (CommGroup.torsion Kˣ) ∧ IsCyclic (CommGroup.torsion Kˣ) := by
  have e : CommGroup.torsion Kˣ = kernel (∅ : Finset (FinPlace K)) :=
    Subgroup.ext fun u => (kernel_eq u).symm
  have : Finite (CommGroup.torsion Kˣ) := by rw [e]; exact kernel_finite
  exact ⟨this, inferInstance⟩

/-! ### Step 4: the logarithms span -/

/-- The space `H` of the vectors with sum `0`. -/
def H (T : Finset (FinPlace K)) : Submodule ℝ (Pl T → ℝ) :=
  LinearMap.ker (∑ v : Pl T, LinearMap.proj v : (Pl T → ℝ) →ₗ[ℝ] ℝ)

lemma mem_H {t : Pl T → ℝ} : t ∈ H T ↔ ∑ v, t v = 0 := by simp [H]

/-- The set `L(𝒪_Sˣ)`. -/
def logs (T : Finset (FinPlace K)) : Set (Pl T → ℝ) := (fun u => L (principal u)) '' (sunits T : Set Kˣ)

lemma logs_sub : logs T ⊆ H T := by
  rintro _ ⟨u, hu, rfl⟩
  exact mem_H.2 (sum_L (ProductFormula.principal_mem_J1 u) hu)

/-- At a place `v ∈ S` other than the infinite place `w` there is an idele in `J_S` whose
logarithms are different from `0` exactly at `v` and `w`. -/
lemma two_components (w : InfinitePlace K) (v : Pl T) (hv : v ≠ Sum.inl w) :
    ∃ a ∈ J1 K ⊓ off T, L a v ≠ 0 ∧ ∀ z : Pl T, z ≠ v → z ≠ Sum.inl w → L a z = 0 := by
  classical
  suffices ∃ a ∈ off T, ∃ s : ℝ, 0 < s ∧ s ≠ 1 ∧ comp a v = s ∧ comp a (Sum.inl w : Pl T) = s⁻¹ ∧
      ∀ z : Pl T, z ≠ v → z ≠ Sum.inl w → comp a z = 1 by
    obtain ⟨a, ha, s, s0, s1, av, aw, az⟩ := this
    refine ⟨a, ⟨?_, ha⟩, ?_, fun z h1 h2 => ?_⟩
    · refine mem_J1.2 ?_
      rw [abs_comp ha, Finset.prod_eq_mul v (Sum.inl w) hv (fun z _ h => az z h.1 h.2)
        (by simp) (by simp), av, aw, mul_inv_cancel₀ s0.ne']
    · change Real.log (comp a v) ≠ 0
      rw [av]
      exact Real.log_ne_zero_of_pos_of_ne_one s0 s1
    · change Real.log (comp a z) = 0
      rw [az z h1 h2, Real.log_one]
  have one (z : InfinitePlace K) : absInf z 1 = 1 := by rw [absInf, norm_one, one_pow]
  have nzi (z : InfinitePlace K) : (1 : z.Completion) ≠ 0 := one_ne_zero
  have nzf (z : FinPlace K) : (1 : z.adicCompletion K) ≠ 0 := one_ne_zero
  rcases v with v | v
  · have vw : v ≠ w := fun h => hv (h ▸ rfl)
    obtain ⟨x, x0, hx⟩ := exists_absInf v two_pos
    obtain ⟨y, y0, hy⟩ := exists_absInf w (inv_pos.2 (two_pos (α := ℝ)))
    obtain ⟨a, a1, a2⟩ := exists_idele (Function.update (Function.update (fun _ => 1) w y) v x)
      (fun _ => 1) (fun z => by
        by_cases h : z = v
        · subst h; rwa [Function.update_self]
        · rw [Function.update_of_ne h]
          by_cases h' : z = w
          · subst h'; rwa [Function.update_self]
          · rw [Function.update_of_ne h']; exact nzi z)
      nzf (Eventually.of_forall fun _ => norm_one)
    refine ⟨a, fun z _ => by rw [a2]; exact norm_one, 2, two_pos, by norm_num, ?_, ?_, ?_⟩
    · change absInf v _ = _
      rw [a1, Function.update_self, hx]
    · change absInf w _ = _
      rw [a1, Function.update_of_ne vw.symm, Function.update_self, hy]
    · rintro (z | z) h1 h2
      · change absInf z _ = _
        rw [a1, Function.update_of_ne fun h => h1 (congrArg Sum.inl h),
          Function.update_of_ne fun h => h2 (congrArg Sum.inl h), one]
      · change ‖a.1.2 z.1‖ = 1
        rw [a2]; exact norm_one
  · obtain ⟨π, hπ⟩ := v.1.valuation_exists_uniformizer K
    have q1 := Completions.one_lt_q v.1
    have n : ‖((π : K) : v.1.adicCompletion K)‖ = (Completions.q v.1)⁻¹ := by
      rw [Completions.norm_coe_eq, hπ, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
      simp [Completions.q]
    have q0 : 0 < (Completions.q v.1)⁻¹ := inv_pos.2 (by linarith)
    obtain ⟨y, y0, hy⟩ := exists_absInf w (inv_pos.2 q0)
    obtain ⟨a, a1, a2⟩ := exists_idele (Function.update (fun _ => 1) w y)
      (Function.update (fun _ => 1) v.1 ((π : K) : v.1.adicCompletion K)) (fun z => by
        by_cases h : z = w
        · subst h; rwa [Function.update_self]
        · rw [Function.update_of_ne h]; exact nzi z) (fun z => by
        by_cases h : z = v.1
        · subst h; rw [Function.update_self]; exact norm_pos_iff.1 (n ▸ q0)
        · rw [Function.update_of_ne h]; exact nzf z)
      ((Set.finite_singleton v.1).subset fun z hz => by
        by_contra h
        exact hz (by change ‖_‖ = 1; rw [Function.update_of_ne h]; exact norm_one))
    have off1 (z : FinPlace K) (h : z ≠ v.1) : ‖a.1.2 z‖ = 1 := by
      rw [a2, Function.update_of_ne h]; exact norm_one
    refine ⟨a, fun z hz => off1 z fun h => hz (h ▸ v.2), _, q0, (inv_lt_one_of_one_lt₀ q1).ne,
      ?_, ?_, ?_⟩
    · change ‖a.1.2 v.1‖ = _
      rw [a2, Function.update_self, n]
    · change absInf w _ = _
      rw [a1, Function.update_self, hy]
    · rintro (z | z) h1 h2
      · change absInf z _ = _
        rw [a1, Function.update_of_ne fun h => h2 (congrArg Sum.inl h), one]
      · exact off1 z.1 fun h => h1 (congrArg Sum.inr (Subtype.ext h))

/-- Step 4. A linear map that is zero on the logarithms of the `S`-units is bounded on `L(J_S)`,
so it is zero there and on `H`. -/
lemma span_logs {R : ℝ} (hR : ∀ a ∈ J1 K ⊓ off T, ∃ u ∈ sunits T, ∃ e ∈ J1 K ⊓ off T,
    a = principal u * e ∧ ∀ v : Pl T, |L e v| ≤ R) : Submodule.span ℝ (logs T) = H T := by
  classical
  apply le_antisymm (Submodule.span_le.2 logs_sub)
  intro h hh
  by_contra no
  obtain ⟨l, lh, lW⟩ := Submodule.exists_le_ker_of_notMem no
  have l0 (u : Kˣ) (hu : u ∈ sunits T) : l (L (principal u)) = 0 :=
    lW (Submodule.subset_span ⟨u, hu, rfl⟩)
  let e (v : Pl T) : Pl T → ℝ := fun j => if v = j then 1 else 0
  have expand (t : Pl T → ℝ) : l t = ∑ v, t v * l (e v) := l.pi_apply_eq_sum_univ t
  let B : ℝ := ∑ v, R * |l (e v)|
  have bounded (a : 𝔸[K]ˣ) (ha : a ∈ J1 K ⊓ off T) : |l (L a)| ≤ B := by
    obtain ⟨u, hu, c, _, rfl, hc⟩ := hR a ha
    rw [L_mul, map_add, l0 u hu, zero_add, expand]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hc v) (abs_nonneg _)
  have power (a : 𝔸[K]ˣ) (n : ℕ) : l (L (a ^ n)) = n * l (L a) := by
    induction n with
    | zero => rw [pow_zero, L_one, map_zero]; simp
    | succ n ih => rw [pow_succ, L_mul, map_add, ih]; push_cast; ring
  have zero (a : 𝔸[K]ˣ) (ha : a ∈ J1 K ⊓ off T) : l (L a) = 0 := by
    by_contra ne
    obtain ⟨n, hn⟩ := exists_nat_gt (B / |l (L a)|)
    have := bounded (a ^ n) (Subgroup.pow_mem _ ha n)
    rw [power, abs_mul, Nat.abs_cast] at this
    rw [div_lt_iff₀ (abs_pos.2 ne)] at hn
    linarith
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  have same (v : Pl T) : l (e v) = l (e (Sum.inl w)) := by
    by_cases hv : v = Sum.inl w
    · rw [hv]
    obtain ⟨a, ha, ne, az⟩ := two_components w v hv
    have s : L a v + L a (Sum.inl w : Pl T) = 0 := by
      rw [← sum_L ha.1 ha.2, Finset.sum_eq_add v (Sum.inl w) hv (fun z _ h => az z h.1 h.2)
        (by simp) (by simp)]
    have := zero a ha
    rw [expand, Finset.sum_eq_add v (Sum.inl w) hv (fun z _ h => by rw [az z h.1 h.2, zero_mul])
      (by simp) (by simp)] at this
    have : L a v * (l (e v) - l (e (Sum.inl w))) = 0 := by
      linear_combination this - l (e (Sum.inl w)) * s
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ne)
  apply lh
  rw [expand]
  simp_rw [same]
  rw [← Finset.sum_mul, mem_H.1 hh, zero_mul]

/-! ### Step 5: the units -/

/-- A discrete group of vectors consists of the integral combinations of linearly independent
vectors, from the certificate of `geo.lattice.discrete.proof`. -/
lemma lattice {ι : Type*} [Fintype ι] (M : Submodule ℤ (ι → ℝ))
    (h : ∀ r : ℝ, {t | t ∈ M ∧ ∀ v, |t v| ≤ r}.Finite) :
    ∃ r : ℕ, ∃ v : Fin r → ι → ℝ, LinearIndependent ℝ v ∧ Submodule.span ℤ (range v) = M := by
  let e : (ι → ℝ) ≃ₗ[ℝ] (Fin (Fintype.card ι) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin ι).symm
  let e' : (ι → ℝ) ≃ₗ[ℤ] (Fin (Fintype.card ι) → ℝ) := e.restrictScalars ℤ
  have he (t : ι → ℝ) (v : ι) : t v = e t (Fintype.equivFin ι v) := by
    simp [e, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  obtain ⟨r, v, li, sp⟩ := (LatticePoints.Discrete.cert (M.map (e' : (ι → ℝ) →ₗ[ℤ] (Fin (Fintype.card ι) → ℝ)))).1 (by
    intro S hS
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin (Fintype.card ι) → ℝ)).1 hS
    refine ((h r).image e).subset ?_
    rintro _ ⟨hS, t, ht, rfl⟩
    change e t ∈ S at hS
    change e t ∈ e '' _
    refine mem_image_of_mem e ⟨ht, fun v => ?_⟩
    rw [he t v]
    exact (norm_le_pi_norm (e t) _).trans (mem_closedBall_zero_iff.1 (hr hS)))
  refine ⟨r, fun i => e.symm (v i), li.map' e.symm.toLinearMap (LinearEquiv.ker _), ?_⟩
  have : range (fun i => e.symm (v i)) = (e'.symm : _ →ₗ[ℤ] (ι → ℝ)) '' range v := by
    rw [← range_comp]; rfl
  rw [this, ← Submodule.map_span, sp, ← Submodule.map_comp]
  convert Submodule.map_id M
  ext1 t
  exact e.symm_apply_apply t

/-- The logarithms of the `S`-units as a group of vectors. -/
def logGroup (T : Finset (FinPlace K)) : Submodule ℤ (Pl T → ℝ) :=
  AddSubgroup.toIntSubmodule
    { carrier := logs T
      zero_mem' := ⟨1, one_mem _, by dsimp only; rw [map_one, L_one]⟩
      add_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        exact ⟨u * v, mul_mem hu hv, by dsimp only; rw [map_mul, L_mul]⟩
      neg_mem' := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u⁻¹, inv_mem hu, congrArg (fun m => m.toAdd) (map_inv (LK T) u)⟩ }

lemma mem_logGroup {t : Pl T → ℝ} : t ∈ logGroup T ↔ ∃ u ∈ sunits T, L (principal u) = t := Iff.rfl

lemma finrank_H : Module.finrank ℝ (H T) = Fintype.card (Pl T) - 1 := by
  classical
  let f : (Pl T → ℝ) →ₗ[ℝ] ℝ := ∑ v : Pl T, LinearMap.proj v
  have := f.finrank_range_add_finrank_ker
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  have onto : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun c =>
    ⟨Pi.single (Sum.inl w) c, by
      simp only [f, LinearMap.sum_apply, LinearMap.proj_apply]
      rw [Finset.sum_eq_single (Sum.inl w) (fun z _ h => by simp [h]) (by simp),
        Pi.single_eq_same]⟩
  rw [onto, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at this
  change Module.finrank ℝ (LinearMap.ker f) = _
  omega

lemma L_product {r : ℕ} (z : Kˣ) (b : Fin r → Kˣ) (k : Fin r → ℤ) :
    (L (principal (z * ∏ i, b i ^ k i)) : Pl T → ℝ) =
      L (principal z) + ∑ i, k i • L (principal (b i)) := by
  have := congrArg (fun m => m.toAdd) (map_mul (LK T) z (∏ i, b i ^ k i))
  refine this.trans ?_
  rw [map_prod]
  simp only [map_zpow, toAdd_mul, toAdd_prod, toAdd_zpow, LK_apply]

/-- Steps 2 to 5: the `S`-units, from the compact set `E`. -/
theorem sunit_theorem {E : Set 𝔸[K]ˣ} (hE : IsCompact E) (E1 : E ⊆ J1 K)
    (hJ : ∀ a ∈ J1 K, ∃ x : Kˣ, ∃ e ∈ E, a = principal x * e) (T : Finset (FinPlace K)) :
    ∃ b : Fin (Fintype.card (InfinitePlace K) + T.card - 1) → Kˣ, (∀ i, b i ∈ sunits T) ∧
      ∀ u ∈ sunits T, ∃! zk : Kˣ × (Fin (Fintype.card (InfinitePlace K) + T.card - 1) → ℤ),
        IsOfFinOrder zk.1 ∧ u = zk.1 * ∏ i, b i ^ zk.2 i := by
  obtain ⟨R, hR⟩ := representatives (T := T) hE E1 hJ
  have full := span_logs hR
  obtain ⟨r, v, li, sp⟩ := lattice (logGroup T) fun r => by
    refine ((finite_bounded (T := T) r).image fun u => L (principal u)).subset ?_
    rintro _ ⟨⟨u, hu, rfl⟩, h⟩
    exact ⟨u, ⟨hu, h⟩, rfl⟩
  have spanR : Submodule.span ℝ (range v) = H T := by
    rw [← full]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have : v i ∈ logGroup T := by rw [← sp]; exact Submodule.subset_span ⟨i, rfl⟩
      exact Submodule.subset_span this
    · rw [Submodule.span_le]
      intro t ht
      have : t ∈ Submodule.span ℤ (range v) := by rw [sp]; exact ht
      exact Submodule.span_le_restrictScalars ℤ ℝ _ this
  have rank : r = Fintype.card (InfinitePlace K) + T.card - 1 := by
    have := finrank_span_eq_card li
    rw [spanR, finrank_H, Fintype.card_fin, Fintype.card_sum, Fintype.card_coe] at this
    exact this.symm
  subst rank
  have pick (i) : ∃ b ∈ sunits T, L (principal b) = v i := by
    apply mem_logGroup.1
    rw [← sp]; exact Submodule.subset_span ⟨i, rfl⟩
  choose b hb hv using pick
  refine ⟨b, hb, fun u hu => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : _ → ℤ, ∑ i, k i • v i = L (principal u) := by
    apply (Submodule.mem_span_range_iff_exists_fun ℤ).1
    rw [sp]; exact ⟨u, hu, rfl⟩
  have prodmem (k : _ → ℤ) : ∏ i, b i ^ k i ∈ sunits T :=
    Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (hb i) _
  refine ⟨(u * (∏ i, b i ^ k i)⁻¹, k), ⟨?_, (inv_mul_cancel_right _ _).symm⟩, ?_⟩
  · refine (kernel_eq (T := T) _).1 (mem_kernel.2 ⟨mul_mem hu (inv_mem (prodmem k)), ?_⟩)
    have := L_product (T := T) (u * (∏ i, b i ^ k i)⁻¹) b k
    rw [inv_mul_cancel_right] at this
    simp_rw [hv] at this
    rw [hk] at this
    exact right_eq_add.1 this
  · rintro ⟨z, k'⟩ ⟨hz, e⟩
    dsimp only at hz e
    have h := L_product (T := T) z b k'
    rw [← e, (root_of_unity (T := T) hz).2, zero_add] at h
    simp_rw [hv] at h
    have kk : k' = k := by
      funext i
      have z0 : ∑ i, ((k' i - k i : ℤ) : ℝ) • v i = 0 := by
        have := h.symm.trans hk.symm
        simp only [Int.cast_sub, sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul]
        exact sub_eq_zero.2 this
      have := Fintype.linearIndependent_iff.1 li _ z0 i
      exact sub_eq_zero.1 (by exact_mod_cast this)
    subst kk
    exact Prod.ext (eq_mul_inv_of_mul_eq e.symm) rfl

end Arche.Lessons.Adeles.SUnits
