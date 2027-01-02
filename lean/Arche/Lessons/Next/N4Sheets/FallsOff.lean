import Arche.Lessons.Next.N4Sheets.Polynomials
import Arche.Lessons.Coverings.HomotopyLifting
import Arche.Lessons.Coverings.UniqueLift

set_option autoImplicit false

/-! `x.top.sheets.falls-off`: a local homeomorphism that is not a covering, and a path whose lifts
fall off. -/

noncomputable section
namespace Arche.Lessons.Next.N4Sheets.FallsOff
open Set Topology SharedA
open scoped unitInterval

/-- The plane without `1` and `-1`. -/
abbrev E : Set ℂ := {1, -1}ᶜ
/-- The map `z ↦ z³ - 3z` on `E`. -/
def f (z : E) : ℂ := z.1 ^ 3 - 3 * z.1

lemma mem_E {z : ℂ} : z ∈ E ↔ z ≠ 1 ∧ z ≠ -1 := by simp

/-! ### The facts named in the exercise -/

lemma f_local : IsLocalHomeomorph f := by
  have h : IsLocalHomeomorphOn (fun z => Polynomials.cubic.eval z) E :=
    (Polynomials.local_homeo Polynomials.cubic).mono fun z hz => by
      rw [mem_E] at hz
      change Polynomials.cubic.derivative.eval z ≠ 0
      rw [Polynomials.cubic_derivative]
      have h1 : z - 1 ≠ 0 := sub_ne_zero.2 hz.1
      have h2 : z + 1 ≠ 0 := fun h => hz.2 (eq_neg_of_add_eq_zero_left h)
      exact mul_ne_zero (mul_ne_zero three_ne_zero h1) h2
  have oE : IsOpen E := (toFinite ({1, -1} : Set ℂ)).isClosed.isOpen_compl
  have := restrict_local oE isOpen_univ h (fun z => ⟨f z, trivial⟩)
    fun z => (Polynomials.cubic_eval z.1).symm
  exact isOpen_univ.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp this

lemma over_two {z : ℂ} : z ^ 3 - 3 * z = 2 ↔ z = -1 ∨ z = 2 := by
  rw [← sub_eq_zero, show z ^ 3 - 3 * z - 2 = (z + 1) ^ 2 * (z - 2) by ring, mul_eq_zero,
    pow_eq_zero_iff two_ne_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

lemma over_zero {z : ℂ} : z ^ 3 - 3 * z = 0 ↔ z = 0 ∨ z = (√3 : ℝ) ∨ z = -(√3 : ℝ) := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [show z ^ 3 - 3 * z = z * ((z - (√3 : ℝ)) * (z + (√3 : ℝ))) by
      linear_combination z * h3, mul_eq_zero, mul_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg]

lemma s3 : 1 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)

lemma real_E {x : ℝ} (h1 : x ≠ 1) (h2 : x ≠ -1) : (x : ℂ) ∈ E :=
  mem_E.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- The three points over `0`. -/
def e₀ : E := ⟨0, mem_E.2 (by norm_num)⟩
def e₁ : E := ⟨(√3 : ℝ), real_E s3.ne' (by linarith [s3])⟩
def e₂ : E := ⟨-(√3 : ℝ), by
  have := real_E (x := -√3) (by linarith [s3]) (by linarith [s3]); push_cast at this; exact this⟩

lemma fibre_zero (z : E) : f z = 0 ↔ z = e₀ ∨ z = e₁ ∨ z = e₂ := by
  simp only [Subtype.ext_iff]
  exact over_zero

/-! ### Step 1 -/

theorem partA : ¬ IsCoveringMap f := by
  intro cov
  obtain ⟨φ⟩ := Arche.Lessons.Coverings.Sheets.sheets cov 0 2
  have one (z : f ⁻¹' {2}) : z.1.1 = 2 :=
    (over_two.1 z.2).resolve_left (mem_E.1 z.1.2).2
  let a : f ⁻¹' {0} := ⟨e₀, (fibre_zero _).2 (.inl rfl)⟩
  let b : f ⁻¹' {0} := ⟨e₁, (fibre_zero _).2 (.inr (.inl rfl))⟩
  have h : a = b := φ.injective (Subtype.ext (Subtype.ext ((one _).trans (one _).symm)))
  have h : (0 : ℂ) = (√3 : ℝ) := congrArg (fun z => z.1.1) h
  have h : (0 : ℝ) = √3 := by exact_mod_cast h
  linarith [s3]

/-! ### Step 2 -/

/-- The map on the real line. -/
def r (x : ℝ) : ℝ := x ^ 3 - 3 * x

lemma r_cont : Continuous r := by unfold r; fun_prop
lemma r_deriv (x : ℝ) : deriv r x = 3 * (x ^ 2 - 1) := by
  have : HasDerivAt r (3 * x ^ 2 - 3 * 1) x :=
    ((hasDerivAt_pow 3 x).sub ((hasDerivAt_id x).const_mul 3)).congr_deriv (by norm_num)
  rw [this.deriv]; ring

lemma r_mono : StrictMonoOn r (Ici 1) :=
  strictMonoOn_of_deriv_pos (convex_Ici 1) r_cont.continuousOn fun x hx => by
    rw [interior_Ici, mem_Ioi] at hx
    rw [r_deriv]; nlinarith

lemma r_anti : StrictAntiOn r (Icc (-1) 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) r_cont.continuousOn fun x hx => by
    rw [interior_Icc, mem_Ioo] at hx
    rw [r_deriv]; nlinarith

/-- The inverse of a continuous increasing function is continuous. -/
lemma inverse {g : ℝ → ℝ} {S T : Set ℝ} (h : StrictMonoOn g S) (hS : S.OrdConnected)
    (hT : g '' S = T) (oT : T.OrdConnected) :
    ∃ k : T → ℝ, Continuous k ∧ ∀ t, k t ∈ S ∧ g (k t) = t := by
  subst hT
  let o := h.orderIso g S
  exact ⟨fun t => (o.symm t).1, continuous_subtypeVal.comp o.symm.continuous,
    fun t => ⟨(o.symm t).2, congrArg Subtype.val (o.apply_symm_apply t)⟩⟩

/-- The real root that is at least `1`. -/
lemma right_root : ∃ k : ℝ → ℝ, Continuous k ∧ ∀ v, -2 ≤ v → 1 ≤ k v ∧ r (k v) = v := by
  have img : r '' Ici 1 = Ici (-2) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := r_mono.monotoneOn (mem_Ici.2 le_rfl) hx hx
      rwa [show r 1 = -2 by norm_num [r]] at this
    · intro hy
      rw [mem_Ici] at hy
      obtain ⟨x, hx, h⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ y + 4 by linarith)
        r_cont.continuousOn (show y ∈ Icc (r 1) (r (y + 4)) from
          ⟨by norm_num [r]; linarith, by unfold r; nlinarith [sq_nonneg (y + 2), sq_nonneg (y+4)]⟩)
      exact ⟨x, hx.1, h⟩
  obtain ⟨k, ck, hk⟩ := inverse r_mono ordConnected_Ici img ordConnected_Ici
  have cl (v : ℝ) : max (-2) v ∈ Ici (-2 : ℝ) := mem_Ici.2 (le_max_left _ _)
  refine ⟨fun v => k ⟨_, cl v⟩, ck.comp (Continuous.subtype_mk (by fun_prop) _), fun v hv => ?_⟩
  have := hk ⟨_, cl v⟩
  exact ⟨this.1, this.2.trans (max_eq_right hv)⟩

/-- The real root between `-1` and `1`. -/
lemma middle_root : ∃ k : ℝ → ℝ, Continuous k ∧
    ∀ v, -2 ≤ v → v ≤ 2 → k v ∈ Icc (-1) 1 ∧ r (k v) = v := by
  have m : StrictMonoOn (fun x => -r x) (Icc (-1) 1) := fun a ha b hb h => neg_lt_neg (r_anti ha hb h)
  have img : (fun x => -r x) '' Icc (-1) 1 = Icc (-2) 2 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := m.monotoneOn (left_mem_Icc.2 (by norm_num)) hx hx.1
      have h2 := m.monotoneOn hx (right_mem_Icc.2 (by norm_num)) hx.2
      norm_num [r] at h1 h2 ⊢
      constructor <;> linarith
    · intro hy
      exact intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) r_cont.neg.continuousOn
        (show y ∈ Icc (-r (-1)) (-r 1) by norm_num [r]; exact hy)
  obtain ⟨k, ck, hk⟩ := inverse m ordConnected_Icc img ordConnected_Icc
  have cl (v : ℝ) : max (-2) (min 2 (-v)) ∈ Icc (-2 : ℝ) 2 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨fun v => k ⟨_, cl v⟩, ck.comp (Continuous.subtype_mk (by fun_prop) _), fun v h1 h2 => ?_⟩
  have := hk ⟨_, cl v⟩
  refine ⟨this.1, neg_injective (this.2.trans ?_)⟩
  change max (-2) (min 2 (-v)) = -v
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- A lift of the path `s ↦ 4s` that begins at `e`. -/
def Begins (e : E) := ∃ g : C(I, E), g 0 = e ∧ ∀ s : I, f (g s) = 4 * (s : ℝ)

lemma begins_right : Begins e₁ := by
  obtain ⟨k, ck, hk⟩ := right_root
  have big (s : I) : k (4 * s) ∈ Ioi 1 := by
    obtain ⟨h1, h2⟩ := hk (4 * s) (by linarith [s.2.1])
    refine lt_of_le_of_ne h1 fun h => ?_
    rw [← h] at h2
    norm_num [r] at h2
    linarith [s.2.1]
  have eq (s : I) : r (k (4 * s)) = 4 * s := (hk _ (by linarith [s.2.1])).2
  refine ⟨⟨fun s => ⟨(k (4 * s) : ℝ), real_E (big s).ne' (by linarith [mem_Ioi.1 (big s)])⟩,
    by fun_prop⟩, ?_, fun s => ?_⟩
  · have h0 : f ⟨(k (4 * (0 : I)) : ℝ), real_E (big 0).ne' (by linarith [mem_Ioi.1 (big 0)])⟩ = 0 := by
      have := eq 0
      change ((k (4 * (0 : I)) : ℝ) : ℂ) ^ 3 - 3 * (k (4 * (0 : I)) : ℝ) = 0
      have h : r (k (4 * (0 : I))) = 0 := by rw [this]; simp
      unfold r at h
      exact_mod_cast h
    have pos := mem_Ioi.1 (big 0)
    refine Subtype.ext ?_
    rcases (fibre_zero _).1 h0 with h | h | h
    · have h : ((k (4 * (0 : I)) : ℝ) : ℂ) = 0 := congrArg Subtype.val h
      have : k (4 * (0 : I)) = 0 := by exact_mod_cast h
      linarith
    · exact congrArg Subtype.val h
    · have h : ((k (4 * (0 : I)) : ℝ) : ℂ) = -(√3 : ℝ) := congrArg Subtype.val h
      have : k (4 * (0 : I)) = -√3 := by exact_mod_cast h
      linarith [s3]
  · have := eq s
    unfold r at this
    change ((k (4 * s) : ℝ) : ℂ) ^ 3 - 3 * (k (4 * s) : ℝ) = _
    exact_mod_cast this

/-- If a real root begins at `e` and reaches `-1` at the time `1/2`, there is no lift from `e`: the
two agree for `s < 1/2`, because there the map is a covering, and so also for `s = 1/2`. -/
lemma stuck {e : E} {k : ℝ → ℝ} (ck : Continuous k)
    (hk : ∀ s, 0 ≤ s → s ≤ 1 / 2 → r (k s) = 4 * s) (k0 : (k 0 : ℂ) = e) (k1 : k (1 / 2) = -1) :
    ¬ Begins e := by
  rintro ⟨g, g0, hg⟩
  obtain ⟨-, -, -, q, hq, cov, -⟩ := Polynomials.polynomials
  have inE' {z : ℂ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1 / 2) (h : z ^ 3 - 3 * z = 4 * s) :
      z ∈ ({1, -1, 2, -2}ᶜ : Set ℂ) := by
    rw [← Polynomials.cubic_preimage]
    change Polynomials.cubic.eval z ∉ ({2, -2} : Set ℂ)
    rw [Polynomials.cubic_eval, h, mem_insert_iff, mem_singleton_iff]
    push Not
    constructor <;> intro h
    · have h : 4 * s = 2 := by exact_mod_cast h
      linarith
    · have h : 4 * s = -2 := by exact_mod_cast h
      linarith
  let D := Ico (0 : ℝ) (1 / 2)
  have : ConnectedSpace D := isConnected_iff_connectedSpace.1 (isConnected_Ico (by norm_num))
  let G (s : ℝ) : ℂ := (g (projIcc 0 1 zero_le_one s)).1
  have cG : Continuous G := continuous_subtypeVal.comp (g.continuous.comp continuous_projIcc)
  have eG (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : G s ^ 3 - 3 * G s = 4 * s := by
    have h := hg (projIcc 0 1 zero_le_one s)
    have e : ((projIcc 0 1 zero_le_one s : I) : ℝ) = s := by
      rw [projIcc_of_mem zero_le_one (show s ∈ Icc 0 1 from ⟨h0, by linarith⟩)]
    rw [e] at h
    exact h
  have eK (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : (k s : ℂ) ^ 3 - 3 * k s = 4 * s := by
    have := hk s h0 h1
    unfold r at this
    exact_mod_cast this
  let u : D → ({1, -1, 2, -2}ᶜ : Set ℂ) := fun s => ⟨G s, inE' s.2.1 s.2.2 (eG s s.2.1 s.2.2.le)⟩
  let v : D → ({1, -1, 2, -2}ᶜ : Set ℂ) := fun s => ⟨k s, inE' s.2.1 s.2.2 (eK s s.2.1 s.2.2.le)⟩
  have same : u = v := by
    refine Arche.Lessons.Coverings.UniqueLift.uniqueLift cov
      ((cG.comp continuous_subtypeVal).subtype_mk _)
      ((Complex.continuous_ofReal.comp (ck.comp continuous_subtypeVal)).subtype_mk _)
      (funext fun s => Subtype.ext ?_) ⟨0, by norm_num, by norm_num⟩ (Subtype.ext ?_)
    · change (q (u s) : ℂ) = q (v s)
      rw [hq, hq]
      exact (eG s s.2.1 s.2.2.le).trans (eK s s.2.1 s.2.2.le).symm
    · change (g (projIcc 0 1 zero_le_one 0)).1 = k 0
      rw [projIcc_left, k0]
      exact congrArg Subtype.val g0
  have half : (1 / 2 : ℝ) ∈ closure D := by
    rw [closure_Ico (by norm_num)]; exact ⟨by norm_num, le_rfl⟩
  have last : G (1 / 2) = k (1 / 2) :=
    closure_minimal (t := {s | G s = k s}) (fun s hs => congrArg Subtype.val (congrFun same ⟨s, hs⟩))
      (isClosed_eq cG (Complex.continuous_ofReal.comp ck)) half
  refine (mem_E.1 (g (projIcc 0 1 zero_le_one (1 / 2))).2).2 (last.trans ?_)
  rw [k1]; norm_num

lemma not_middle : ¬ Begins e₀ := by
  obtain ⟨k, ck, hk⟩ := middle_root
  have at' (v : ℝ) (h1 : -2 ≤ v) (h2 : v ≤ 2) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) (h : r x = v) :
      k v = x := r_anti.injOn (hk v h1 h2).1 hx ((hk v h1 h2).2.trans h.symm)
  refine stuck (k := fun s => k (4 * s)) (by fun_prop)
    (fun s h0 h1 => (hk _ (by linarith) (by linarith)).2) ?_ ?_
  · change ((k (4 * 0) : ℝ) : ℂ) = 0
    rw [at' (4 * 0) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num [r])]
    norm_num
  · exact at' (4 * (1 / 2)) (by norm_num) (by norm_num) (-1) (by norm_num) (by norm_num [r])

/-- As the map is odd, the root in `(-∞, -1]` over `v` is minus the root in `[1, ∞)` over `-v`. -/
lemma not_left : ¬ Begins e₂ := by
  obtain ⟨k, ck, hk⟩ := right_root
  have at' (v : ℝ) (h1 : -2 ≤ v) (x : ℝ) (hx : 1 ≤ x) (h : r x = v) :
      k v = x := r_mono.injOn (hk v h1).1 hx ((hk v h1).2.trans h.symm)
  refine stuck (k := fun s => -k (-(4 * s))) (by fun_prop)
    (fun s h0 h1 => ?_) ?_ ?_
  · have := (hk (-(4 * s)) (by linarith)).2
    unfold r at this ⊢
    linear_combination -this
  · change ((-k (-(4 * 0)) : ℝ) : ℂ) = -(√3 : ℝ)
    rw [at' (-(4 * 0)) (by norm_num) √3 s3.le (by
      have : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      unfold r; linear_combination √3 * this)]
    norm_num
  · rw [at' (-(4 * (1 / 2))) (by norm_num) 1 le_rfl (by norm_num [r])]

/-! ### Step 3 -/

theorem partC (w : C(I, ℂ)) (h2 : ∀ s, w s ≠ 2) (h2' : ∀ s, w s ≠ -2) (e : E) (he : f e = w 0) :
    ∃ g : C(I, E), g 0 = e ∧ ∀ s, f (g s) = w s := by
  obtain ⟨-, -, -, q, hq, cov, -⟩ := Polynomials.polynomials
  have mem : e.1 ∈ ({1, -1, 2, -2}ᶜ : Set ℂ) := by
    rw [← Polynomials.cubic_preimage]
    change Polynomials.cubic.eval e.1 ∉ ({2, -2} : Set ℂ)
    rw [Polynomials.cubic_eval, show e.1 ^ 3 - 3 * e.1 = w 0 from he]
    simp [h2, h2']
  have wB (s : I) : w s ∈ ({2, -2}ᶜ : Set ℂ) := by simp [h2, h2']
  let γ : C(I, ({2, -2}ᶜ : Set ℂ)) := ⟨fun s => ⟨w s, wB s⟩, w.continuous.subtype_mk wB⟩
  obtain ⟨g, ⟨pg, g0⟩, -⟩ := Arche.Lessons.Coverings.HomotopyLifting.path cov γ ⟨e.1, mem⟩
    (Subtype.ext ((hq _).trans he))
  have sub : ({1, -1, 2, -2}ᶜ : Set ℂ) ⊆ E := compl_subset_compl.2 (by
    rintro z (h | h) <;> simp_all)
  refine ⟨⟨fun s => ⟨(g s).1, sub (g s).2⟩, by fun_prop⟩, Subtype.ext ?_, fun s => ?_⟩
  · change (g 0).1 = e.1
    rw [g0]
  · exact (hq _).symm.trans (congrArg Subtype.val (congrFun pg s))

/-- `x.top.sheets.falls-off.solution`. -/
theorem fallsOff :
    -- the facts named in the exercise
    Function.Surjective f ∧ IsLocalHomeomorph f ∧
    -- (a)
    ¬ IsCoveringMap f ∧
    -- (b)
    (∀ z, f z = 0 ↔ z = e₀ ∨ z = e₁ ∨ z = e₂) ∧ (∀ e, f e = 0 → (Begins e ↔ e = e₁)) ∧
    -- (c)
    (∀ w : C(I, ℂ), w 0 = 0 → w 1 = 4 → (∀ s, w s ≠ 2) → (∀ s, w s ≠ -2) →
      ∀ e, f e = 0 → ∃ g : C(I, E), g 0 = e ∧ ∀ s, f (g s) = w s) := by
  refine ⟨fun b => ?_, f_local, partA, fibre_zero, fun e he => ⟨fun h => ?_, ?_⟩,
    fun w h0 _ h2 h2' e he => partC w h2 h2' e (he.trans h0.symm)⟩
  · by_cases hb : b = 2
    · exact ⟨⟨2, mem_E.2 (by norm_num)⟩, by rw [hb]; norm_num [f]⟩
    by_cases hb' : b = -2
    · exact ⟨⟨-2, mem_E.2 (by norm_num)⟩, by rw [hb']; norm_num [f]⟩
    have deg : 1 ≤ Polynomials.cubic.natDegree := by rw [Polynomials.cubic_degree]; omega
    have pos := Polynomials.fibre_pos deg b
    obtain ⟨z, hz⟩ : (Polynomials.cubic.eval ⁻¹' {b}).Nonempty :=
      nonempty_of_ncard_ne_zero (by omega)
    have hz : z ^ 3 - 3 * z = b := (Polynomials.cubic_eval z).symm.trans hz
    refine ⟨⟨z, mem_E.2 ⟨?_, ?_⟩⟩, hz⟩
    · rintro rfl; exact hb' (hz.symm.trans (by norm_num))
    · rintro rfl; exact hb (hz.symm.trans (by norm_num))
  · rcases (fibre_zero e).1 he with rfl | rfl | rfl
    · exact absurd h not_middle
    · rfl
    · exact absurd h not_left
  · rintro rfl; exact begins_right

end Arche.Lessons.Next.N4Sheets.FallsOff
