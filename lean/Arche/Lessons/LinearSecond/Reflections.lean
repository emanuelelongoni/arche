import Arche.Lessons.Forms.Reflections

/-! At most `n` reflections, over every field with `1 + 1 ≠ 0`. The quadratic form is
`q v = B v v` for a symmetric bilinear form `B`; `word [u₁, …, u_k]` is the product of the
reflections in `u₁, …, u_k`, with that in `u₁` applied first. -/

namespace Arche.Lessons.LinearSecond.Reflections
open LinearMap Module Arche.Lessons.Forms.Reflections
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {B : LinearMap.BilinForm K V}

/-! ### Reflections of a subspace act on the whole space -/

/-- A vector of `U` with `q ≠ 0`, seen in `V`. -/
def lift (U : Submodule K V) (u : Normal (B.restrict U)) : Normal B := ⟨u.val.val, u.property⟩

lemma lift_on (U : Submodule K V) (l : List (Normal (B.restrict U))) (x : U) :
    word (l.map (lift U)) x.val = (word l x).val := by
  induction l generalizing x with
  | nil => rfl
  | cons u l ih => exact ih (mirror u x)

/-- A product of reflections fixes what is orthogonal to all the vectors. -/
lemma word_fix (s : B.IsSymm) (l : List (Normal B)) (z : V)
    (h : ∀ u ∈ l, B z u = 0) : word l z = z := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change word l (mirror u z) = z
    rw [(reflection s u).2.2 z (h u (by simp)), ih fun w hw => h w (by simp [hw])]

lemma lift_whole (s : B.IsSymm) (Z U : Submodule K V) (sup : Z ⊔ U = ⊤)
    (orth : ∀ z ∈ Z, ∀ u ∈ U, B z u = 0) (A : V ≃ₗ[K] V) (fix : ∀ z ∈ Z, A z = z)
    (l : List (Normal (B.restrict U))) (h : ∀ x : U, (word l x).val = A x) :
    word (l.map (lift U)) = A := by
  ext v
  obtain ⟨z, hz, u, hu, rfl⟩ := Submodule.mem_sup.mp (show v ∈ Z ⊔ U by simp [sup])
  have off : word (l.map (lift U)) z = z := by
    apply word_fix s
    intro w hw
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    exact orth z hz _ x.val.property
  rw [map_add, map_add, off, fix z hz, lift_on U l ⟨u, hu⟩, h]

/-! ### Step 1. Good vectors -/

/-- Every `v` with `q(v) ≠ 0` is moved, by a difference with `q = 0`. -/
def Bad (B : LinearMap.BilinForm K V) (T : V ≃ₗ[K] V) : Prop :=
  ∀ v, B v v ≠ 0 → T v ≠ v ∧ B (T v - v) (T v - v) = 0

/-- The induction hypothesis for the subspaces of dimension `n`. -/
def Below (B : LinearMap.BilinForm K V) (n : ℕ) : Prop :=
  ∀ U : Submodule K V, finrank K U = n → (B.restrict U).Nondegenerate →
    ∀ R : U ≃ₗ[K] U, (∀ x, B.restrict U (R x) (R x) = B.restrict U x x) →
      ∃ l : List (Normal (B.restrict U)), l.length ≤ n ∧ word l = R

variable [Invertible (2 : K)] [FiniteDimensional K V]

/-- A fixed vector with `q(v) ≠ 0` saves one reflection. -/
lemma fixed_vector (s : B.IsSymm) (nd : B.Nondegenerate) {n : ℕ} (hn : finrank K V = n + 1)
    (ih : Below B n) (T : V ≃ₗ[K] V) (h : ∀ x, B (T x) (T x) = B x x)
    (v : V) (hv : B v v ≠ 0) (fix : T v = v) :
    ∃ l : List (Normal B), l.length ≤ n ∧ word l = T := by
  let U := perp B v
  let R := T.ofSubmodules U U (restrictIso s s T h fix)
  obtain ⟨l, hl, e⟩ := ih U (Nat.succ.inj ((dim hv).trans hn))
    (B.restrict_nondegenerate_orthogonal_spanSingleton nd s.isRefl hv) R (fun x => h x)
  refine ⟨l.map (lift U), by simpa using hl, ?_⟩
  refine lift_whole s (K ∙ v) U
    (BilinForm.isCompl_span_singleton_orthogonal hv).sup_eq_top
    (fun z hz u hu => hu z hz) T ?_ l (fun x => by rw [e]; rfl)
  intro z hz
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [map_smul, fix]

omit [Invertible (2 : K)] [FiniteDimensional K V] in
/-- If `u = Tv - v` has `q(u) ≠ 0`, the reflection in `u` sends `Tv` to `v`. -/
lemma return_vector (s : B.IsSymm) (v w : V) (e : B w w = B v v)
    (h : B (w - v) (w - v) ≠ 0) : mirror (B := B) ⟨w - v, h⟩ w = v := by
  have sym : B v w = B w v := s.eq _ _
  have val : 2 * B w (w - v) = B (w - v) (w - v) := by simp [e, sym]; ring
  change w - (2 * B w (w - v) / B (w - v) (w - v)) • (w - v) = v
  rw [val, div_self h, one_smul, sub_sub_cancel]

lemma good (s : B.IsSymm) (nd : B.Nondegenerate) {n : ℕ} (hn : finrank K V = n + 1)
    (ih : Below B n) (T : V ≃ₗ[K] V) (h : ∀ x, B (T x) (T x) = B x x) (nb : ¬ Bad B T) :
    ∃ l : List (Normal B), l.length ≤ n + 1 ∧ word l = T := by
  obtain ⟨v, hv, alt⟩ : ∃ v, B v v ≠ 0 ∧ (T v = v ∨ B (T v - v) (T v - v) ≠ 0) := by
    by_contra! c
    exact nb fun v hv => c v hv
  rcases alt with fix | hu
  · obtain ⟨l, hl, e⟩ := fixed_vector s nd hn ih T h v hv fix
    exact ⟨l, by omega, e⟩
  · let u : Normal B := ⟨T v - v, hu⟩
    obtain ⟨l, hl, e⟩ := fixed_vector s nd hn ih (T.trans (mirror u))
      (fun x => ((reflection s u).1 _).trans (h x)) v hv (return_vector s v (T v) (h v) hu)
    refine ⟨l ++ [u], by simpa using hl, ?_⟩
    ext x
    rw [join, e]
    exact invol u (T x)

/-! ### Step 2. Dimensions one and two -/

lemma bad_one (s : B.IsSymm) (nd : B.Nondegenerate) (hn : finrank K V = 1)
    (T : V ≃ₗ[K] V) (h : ∀ x, B (T x) (T x) = B x x) : ¬ Bad B T := by
  intro bad
  obtain ⟨v, hv⟩ := pick s nd (by omega)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hn
    (show v ≠ 0 by rintro rfl; simp at hv) (T v)
  have sq : c * c = 1 := by
    have e := h v
    rw [← hc] at e
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at e
    apply mul_right_cancel₀ hv
    linear_combination e
  obtain ⟨ne, zero⟩ := bad v hv
  rcases mul_self_eq_one_iff.mp sq with rfl | rfl
  · exact ne (by rw [← hc, one_smul])
  · have four : B (T v - v) (T v - v) = 2 * 2 * B v v := by rw [← hc]; simp; ring
    rw [four] at zero
    have t := Invertible.ne_zero (2 : K)
    exact mul_ne_zero (mul_ne_zero t t) hv zero

omit [FiniteDimensional K V] in
/-- In a plane with a nonzero null vector there is a basis of two null vectors with
product one. -/
lemma hyperbolic (s : B.IsSymm) (nd : B.Nondegenerate) (hn : finrank K V = 2)
    (e : V) (he : e ≠ 0) (z : B e e = 0) :
    ∃ b : Basis (Fin 2) K V, B (b 0) (b 0) = 0 ∧ B (b 1) (b 1) = 0 ∧ B (b 0) (b 1) = 1 := by
  obtain ⟨u, hu⟩ : ∃ u, B e u ≠ 0 := by
    by_contra! c
    exact he (nd.1 e c)
  let w := (B e u)⁻¹ • u
  have hw : B e w = 1 := by simp [w, hu]
  let f := w - (B w w / 2) • e
  have ef : B e f = 1 := by simp [f, hw, z]
  have fe : B f e = 1 := (s.eq _ _).trans ef
  have t := Invertible.ne_zero (2 : K)
  have ff : B f f = 0 := by
    have we : B w e = 1 := (s.eq _ _).trans hw
    simp only [f, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hw, we, z]
    field_simp
    ring
  have ind : LinearIndependent K ![e, f] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have x := congrArg (B e) h
    have y := congrArg (B f) h
    simp only [map_add, map_smul, smul_eq_mul, z, ef, fe, ff, map_zero, mul_zero, mul_one,
      zero_add, add_zero] at x y
    exact ⟨y, x⟩
  let b := basisOfLinearIndependentOfCardEqFinrank ind (by simp [hn])
  have b0 : b 0 = e := by simp [b]
  have b1 : b 1 = f := by simp [b]
  exact ⟨b, by rw [b0, z], by rw [b1, ff], by rw [b0, b1, ef]⟩

omit [FiniteDimensional K V] in
/-- The map `e ↦ af, f ↦ a⁻¹e` is the reflection in `e - af`. -/
lemma swap (s : B.IsSymm) (e f : V) (ee : B e e = 0) (ff : B f f = 0) (ef : B e f = 1)
    (a : K) (ha : a ≠ 0) :
    ∃ u : Normal B, mirror u e = a • f ∧ mirror u f = a⁻¹ • e := by
  have fe : B f e = 1 := (s.eq _ _).trans ef
  have t := Invertible.ne_zero (2 : K)
  have val : B (e - a • f) (e - a • f) = -(2 * a) := by simp [ee, ff, ef, fe]; ring
  have ne : B (e - a • f) (e - a • f) ≠ 0 := by
    rw [val]; exact neg_ne_zero.mpr (mul_ne_zero t ha)
  refine ⟨⟨e - a • f, ne⟩, ?_, ?_⟩
  · change e - (2 * B e (e - a • f) / B (e - a • f) (e - a • f)) • (e - a • f) = _
    rw [val, show 2 * B e (e - a • f) / -(2 * a) = 1 by
      rw [div_eq_iff (neg_ne_zero.mpr (mul_ne_zero t ha))]; simp [ee, ef]]
    module
  · change f - (2 * B f (e - a • f) / B (e - a • f) (e - a • f)) • (e - a • f) = _
    rw [val, show 2 * B f (e - a • f) / -(2 * a) = -a⁻¹ by
      rw [div_eq_iff (neg_ne_zero.mpr (mul_ne_zero t ha))]; simp [ff, fe]; field_simp,
      smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ ha]
    module

lemma bad_two (s : B.IsSymm) (nd : B.Nondegenerate) (hn : finrank K V = 2)
    (T : V ≃ₗ[K] V) (h : ∀ x, B (T x) (T x) = B x x) (bad : Bad B T) :
    ∃ l : List (Normal B), l.length ≤ 2 ∧ word l = T := by
  obtain ⟨v, hv⟩ := pick s nd (by omega)
  obtain ⟨ne, zero⟩ := bad v hv
  obtain ⟨b, ee, ff, ef⟩ := hyperbolic s nd hn (T v - v) (sub_ne_zero.mpr ne) zero
  set e := b 0
  set f := b 1
  have fe : B f e = 1 := (s.eq _ _).trans ef
  have t := Invertible.ne_zero (2 : K)
  have expand (x : V) : ∃ c d : K, x = c • e + d • f :=
    ⟨b.repr x 0, b.repr x 1, by
      have c := b.sum_repr x
      rw [Fin.sum_univ_two] at c
      exact c.symm⟩
  -- up to factors, `e` and `f` are the only null vectors
  have null (c d : K) (z : B (c • e + d • f) (c • e + d • f) = 0) : c = 0 ∨ d = 0 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ee, ff, ef, fe] at z
    apply mul_eq_zero.mp
    apply mul_left_cancel₀ t
    linear_combination z
  obtain ⟨c, d, hc⟩ := expand (T e)
  obtain ⟨x, y, hx⟩ := expand (T f)
  have n₁ := null c d (by rw [← hc, h, ee])
  have n₂ := null x y (by rw [← hx, h, ff])
  have cross : c * y + d * x = 1 := by
    have p := polar s s T h e f
    rw [hc, hx, ef] at p
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ee, ff, ef, fe] at p
    linear_combination p
  have same (l : List (Normal B)) (h0 : word l e = T e) (h1 : word l f = T f) : word l = T := by
    apply LinearEquiv.toLinearMap_injective
    apply b.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
  rcases n₁ with rfl | rfl
  · -- `e ↦ df`, `f ↦ d⁻¹e`: one reflection
    have hd : d ≠ 0 := by rintro rfl; simp at cross
    have xd : x = d⁻¹ := eq_inv_of_mul_eq_one_right (by simpa using cross)
    have y0 : y = 0 := n₂.resolve_left (by rw [xd]; exact inv_ne_zero hd)
    obtain ⟨u, ue, uf⟩ := swap s e f ee ff ef d hd
    refine ⟨[u], by simp, same _ ?_ ?_⟩
    · change mirror u e = _; rw [ue, hc]; simp
    · change mirror u f = _; rw [uf, hx, xd, y0]; simp
  · -- `e ↦ ce`, `f ↦ c⁻¹f`: two maps of the second kind
    have c0 : c ≠ 0 := by rintro rfl; simp at cross
    have yc : y = c⁻¹ := eq_inv_of_mul_eq_one_right (by simpa using cross)
    have x0 : x = 0 := n₂.resolve_right (by rw [yc]; exact inv_ne_zero c0)
    obtain ⟨u, ue, uf⟩ := swap s e f ee ff ef 1 one_ne_zero
    obtain ⟨w, we, wf⟩ := swap s e f ee ff ef c⁻¹ (inv_ne_zero c0)
    refine ⟨[u, w], by simp, same _ ?_ ?_⟩
    · change mirror w (mirror u e) = _
      rw [ue, map_smul, wf, hc]; simp
    · change mirror w (mirror u f) = _
      rw [uf, map_smul, we, hx, yc, x0]; simp

/-! ### Step 3. The bad case -/

omit [Invertible (2 : K)] [FiniteDimensional K V] in
/-- The displacement `D = T - 1`. -/
def disp (T : V ≃ₗ[K] V) : V →ₗ[K] V := T.toLinearMap - LinearMap.id

omit [Invertible (2 : K)] [FiniteDimensional K V] in
lemma disp_apply (T : V ≃ₗ[K] V) (v : V) : disp T v = T v - v := rfl

omit [FiniteDimensional K V] in
/-- If `q` vanishes on a subspace, so does the bilinear form. -/
lemma null_pair (s : B.IsSymm) (W : Submodule K V) (h : ∀ x ∈ W, B x x = 0)
    (x y : V) (hx : x ∈ W) (hy : y ∈ W) : B x y = 0 := by
  have e := h (x + y) (W.add_mem hx hy)
  simp only [map_add, LinearMap.add_apply, h x hx, h y hy, show B y x = B x y from s.eq _ _] at e
  apply mul_left_cancel₀ (Invertible.ne_zero (2 : K))
  linear_combination e

/-- For a null vector `v ≠ 0` and `n ≥ 3` some `w` orthogonal to `v` has `q(w) ≠ 0`. -/
lemma companion (s : B.IsSymm) (nd : B.Nondegenerate) (hn : 3 ≤ finrank K V)
    (v : V) (hv : v ≠ 0) : ∃ w, B v w = 0 ∧ B w w ≠ 0 := by
  by_contra! c
  have all : ∀ x ∈ perp B v, B x x = 0 := fun x hx => c x ((mem v x).mp hx)
  have le : perp B v ≤ K ∙ v := by
    rw [← BilinForm.orthogonal_orthogonal nd s.isRefl (K ∙ v)]
    intro x hx y hy
    exact null_pair s _ all y x hy hx
  have a := Submodule.finrank_mono le
  rw [BilinForm.finrank_orthogonal nd, finrank_span_singleton hv] at a
  omega

lemma disp_null (s : B.IsSymm) (nd : B.Nondegenerate) (hn : 3 ≤ finrank K V)
    (T : V ≃ₗ[K] V) (bad : Bad B T) (v : V) : B (disp T v) (disp T v) = 0 := by
  by_cases hv : B v v = 0
  · by_cases v0 : v = 0
    · simp [v0]
    obtain ⟨w, vw, ww⟩ := companion s nd hn v v0
    have wv : B w v = 0 := (s.eq _ _).trans vw
    have p := (bad (w + v) (by simpa [vw, wv, hv] using ww)).2
    have m := (bad (w - v) (by simpa [vw, wv, hv] using ww)).2
    have z := (bad w ww).2
    rw [← disp_apply] at p m z
    have sum : B (disp T (w + v)) (disp T (w + v)) + B (disp T (w - v)) (disp T (w - v)) =
        2 * B (disp T w) (disp T w) + 2 * B (disp T v) (disp T v) := by
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]; ring
    rw [p, m, z] at sum
    apply mul_left_cancel₀ (Invertible.ne_zero (2 : K))
    linear_combination -sum
  · exact (bad v hv).2

lemma bad_large (s : B.IsSymm) (nd : B.Nondegenerate) (hn : 3 ≤ finrank K V)
    (T : V ≃ₗ[K] V) (h : ∀ x, B (T x) (T x) = B x x) (bad : Bad B T) :
    Even (finrank K V) ∧ LinearMap.det T.toLinearMap = 1 := by
  let W := LinearMap.range (disp T)
  have nullW : ∀ x ∈ W, B x x = 0 := by
    rintro _ ⟨v, rfl⟩
    exact disp_null s nd hn T bad v
  have split (v : V) : T v = v + disp T v := by rw [disp_apply]; abel
  -- `T` fixes the orthogonal complement of `W`
  have fix : ∀ u ∈ B.orthogonal W, disp T u = 0 := by
    intro u hu
    apply nd.2
    intro v
    have p := polar s s T h v u
    rw [split v, split u] at p
    simp only [map_add, LinearMap.add_apply] at p
    have a : B (disp T v) (disp T u) = 0 := null_pair s W nullW _ _ ⟨v, rfl⟩ ⟨u, rfl⟩
    have b : B (disp T v) u = 0 := hu _ ⟨v, rfl⟩
    linear_combination p - a - b
  have nullP : ∀ x ∈ B.orthogonal W, B x x = 0 := by
    intro x hx
    by_contra c
    exact (bad x c).1 (sub_eq_zero.mp (fix x hx))
  have one : W ≤ B.orthogonal W := fun x hx y hy => null_pair s W nullW y x hy hx
  have two : B.orthogonal W ≤ W := by
    conv_rhs => rw [← BilinForm.orthogonal_orthogonal nd s.isRefl W]
    exact fun x hx y hy => null_pair s _ nullP y x hy hx
  have eq := le_antisymm one two
  constructor
  · have a := BilinForm.finrank_orthogonal nd W
    have b := W.finrank_le
    rw [← eq] at a
    exact ⟨finrank K W, by omega⟩
  · have inv : W ≤ W.comap T.toLinearMap := by
      intro x hx
      change T x ∈ W
      rw [split]
      exact W.add_mem hx ⟨x, rfl⟩
    rw [LinearMap.det_eq_det_mul_det W T.toLinearMap inv]
    have r : T.toLinearMap.restrict inv = LinearMap.id := by
      ext x
      exact sub_eq_zero.mp (fix x (one x.property))
    have m : W.mapQ W T.toLinearMap inv = LinearMap.id := by
      ext x
      exact (Submodule.Quotient.eq W).mpr ⟨x, rfl⟩
    rw [r, m, LinearMap.det_id, LinearMap.det_id, one_mul]

/-! ### Step 4. The count -/

omit [Invertible (2 : K)] in
/-- A reflection is `-1` on its line and the identity on the quotient. -/
lemma det_mirror (s : B.IsSymm) (u : Normal B) :
    LinearMap.det (mirror u).toLinearMap = -1 := by
  have u0 : (u : V) ≠ 0 := by
    intro z
    exact u.property (by rw [z]; simp)
  let L := K ∙ (u : V)
  have on (x : V) (hx : x ∈ L) : mirror u x = -x := by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, (reflection s u).2.1, smul_neg]
  have inv : L ≤ L.comap (mirror u).toLinearMap := by
    intro x hx
    change mirror u x ∈ L
    rw [on x hx]
    exact L.neg_mem hx
  rw [LinearMap.det_eq_det_mul_det L _ inv]
  have neg : LinearMap.restrict (p := L) (q := L) (mirror u).toLinearMap inv = (-1 : K) • LinearMap.id := by
    ext x
    simpa using on x x.property
  have m : L.mapQ L (mirror u).toLinearMap inv = LinearMap.id := by
    ext x
    refine (Submodule.Quotient.eq L).mpr ?_
    change r u x - x ∈ L
    rw [r, sub_sub_cancel_left]
    exact L.neg_mem (L.smul_mem _ (Submodule.mem_span_singleton_self _))
  rw [neg, m, LinearMap.det_smul, finrank_span_singleton u0]
  simp

omit [Invertible (2 : K)] in
lemma det_word (s : B.IsSymm) (l : List (Normal B)) :
    LinearMap.det (word l).toLinearMap = (-1) ^ l.length := by
  induction l with
  | nil => exact (LinearMap.det_id (A := K) (M := V)).trans (pow_zero _).symm
  | cons u l ih =>
    change LinearMap.det ((word l).toLinearMap ∘ₗ (mirror u).toLinearMap) = _
    rw [LinearMap.det_comp, ih, det_mirror s, List.length_cons, pow_succ]

lemma count (s : B.IsSymm) (nd : B.Nondegenerate) {n : ℕ} (hn : finrank K V = n + 1)
    (ih : Below B n) (T : V ≃ₗ[K] V) (h : ∀ x, B (T x) (T x) = B x x) (bad : Bad B T) :
    ∃ l : List (Normal B), l.length ≤ n + 1 ∧ word l = T := by
  have cases : n = 0 ∨ n = 1 ∨ 3 ≤ finrank K V := by omega
  rcases cases with rfl | rfl | big
  · exact (bad_one s nd hn T h bad).elim
  · exact bad_two s nd hn T h bad
  obtain ⟨even, det⟩ := bad_large s nd big T h bad
  have t : (-1 : K) ≠ 1 := by
    intro e
    exact Invertible.ne_zero (2 : K) (by linear_combination -e)
  obtain ⟨v, hv⟩ := pick s nd (by omega)
  let u : Normal B := ⟨v, hv⟩
  have iso (x) : B ((T.trans (mirror u)) x) ((T.trans (mirror u)) x) = B x x :=
    ((reflection s u).1 _).trans (h x)
  have neg : LinearMap.det (T.trans (mirror u)).toLinearMap = -1 := by
    change LinearMap.det ((mirror u).toLinearMap ∘ₗ T.toLinearMap) = _
    rw [LinearMap.det_comp, det, det_mirror s, mul_one]
  have nb : ¬ Bad B (T.trans (mirror u)) := fun c =>
    t (neg.symm.trans (bad_large s nd big _ iso c).2)
  obtain ⟨l, hl, e⟩ := good s nd hn ih _ iso nb
  have odd : Odd l.length := by
    rw [← Nat.not_even_iff_odd]
    intro c
    have d := det_word s l
    rw [e, neg, c.neg_one_pow] at d
    exact t d
  have less : l.length ≤ n := by
    rw [hn] at even
    obtain ⟨a, ha⟩ := even
    obtain ⟨b, hb⟩ := odd
    omega
  refine ⟨l ++ [u], by simpa using less, ?_⟩
  ext x
  rw [join, e]
  exact invol u (T x)

theorem atMost (s : B.IsSymm) (nd : B.Nondegenerate)
    (T : V ≃ₗ[K] V) (h : ∀ x, B (T x) (T x) = B x x) :
    ∃ l : List (Normal B), l.length ≤ finrank K V ∧ word l = T := by
  generalize hn : finrank K V = n
  induction n generalizing V with
  | zero =>
    have := finrank_zero_iff.mp hn
    exact ⟨[], by simp, by ext; apply Subsingleton.elim⟩
  | succ n ih =>
    have below : Below B n := fun U hU ndU R hR =>
      ih (B := B.restrict U) ⟨fun x y => s.eq x.val y.val⟩ ndU R hR hU
    by_cases bad : Bad B T
    · exact count s nd hn below T h bad
    · exact good s nd hn below T h bad

/-! ### Step 5. The bound is sharp -/

omit [Invertible (2 : K)] in
/-- The vectors orthogonal to `k` given ones have dimension at least `n - k`, and a product of
the `k` reflections fixes them. -/
lemma fixed_space (s : B.IsSymm) (nd : B.Nondegenerate) (l : List (Normal B)) :
    ∃ Z : Submodule K V, finrank K V ≤ l.length + finrank K Z ∧ ∀ z ∈ Z, word l z = z := by
  let g : Fin l.length → V := fun i => (l.get i : V)
  let S := Submodule.span K (Set.range g)
  refine ⟨B.orthogonal S, ?_, ?_⟩
  · have a : finrank K S ≤ l.length := by
      have c := finrank_range_le_card (R := K) g
      rw [Fintype.card_fin] at c
      exact c
    rw [BilinForm.finrank_orthogonal nd]
    omega
  · intro z hz
    apply word_fix s
    intro u hu
    obtain ⟨i, rfl⟩ := List.get_of_mem hu
    exact (s.eq _ _).trans (hz _ (Submodule.subset_span ⟨i, rfl⟩))

theorem sharp (s : B.IsSymm) (nd : B.Nondegenerate) (l : List (Normal B))
    (h : ∀ v, word l v = -v) : finrank K V ≤ l.length := by
  by_contra! c
  obtain ⟨Z, hZ, fix⟩ := fixed_space s nd l
  have : Nontrivial Z := finrank_pos_iff.mp (by omega : 0 < finrank K Z)
  obtain ⟨z, hz⟩ := exists_ne (0 : Z)
  apply hz
  apply Subtype.ext
  have e : z.val = -z.val := (fix z z.property).symm.trans (h z)
  have two : (2 : K) • z.val = 0 := by
    rw [two_smul]
    nth_rw 2 [e]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp two).resolve_left (Invertible.ne_zero (2 : K))

omit [Invertible (2 : K)] in
/-- lin.second.reflections.proof. Every isometry is a product of at most `n` reflections, and
`-1` is not a product of fewer than `n`. -/
theorem reflections (two : (1 : K) + 1 ≠ 0) (s : B.IsSymm) (nd : B.Nondegenerate) :
    (∀ T : V ≃ₗ[K] V, (∀ x, B (T x) (T x) = B x x) →
      ∃ l : List (Normal B), l.length ≤ finrank K V ∧ word l = T) ∧
    ∀ l : List (Normal B), word l = LinearEquiv.neg K → finrank K V ≤ l.length := by
  have : Invertible (2 : K) := invertibleOfNonzero (by rwa [← one_add_one_eq_two])
  exact ⟨atMost s nd, fun l e => sharp s nd l fun v => by rw [e]; rfl⟩

end
end Arche.Lessons.LinearSecond.Reflections
