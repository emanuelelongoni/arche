import Arche.Lessons.LinearSecond.Reflections
import Arche.Lessons.Forms.Alternating

/-! lin.second.reflection-length (Scherk): how many reflections an isometry needs, over every
field with `1 + 1 ≠ 0`. The quadratic form is `q v = B v v` for a symmetric nondegenerate `B`,
`moves T` is the space of all differences `Tv - v`, and `word l` is the product of a list of
reflections, as in `Reflections.lean`. -/

namespace Arche.Lessons.LinearSecond.ReflectionLength
open LinearMap Module Arche.Lessons.Forms.Reflections Arche.Lessons.LinearSecond.Reflections
noncomputable section
universe u
variable {K : Type*} {V : Type u} [Field K] [AddCommGroup V] [Module K V]
variable {B : LinearMap.BilinForm K V}

/-- The space `W` of all differences `Tv - v`. -/
def moves (T : V ≃ₗ[K] V) : Submodule K V := range (disp T)

/-- The space `F` of the fixed vectors. -/
def fixed (T : V ≃ₗ[K] V) : Submodule K V := ker (disp T)

lemma mem_moves (T : V ≃ₗ[K] V) (w : V) : w ∈ moves T ↔ ∃ v, T v - v = w := Iff.rfl

lemma mem_fixed (T : V ≃ₗ[K] V) (v : V) : v ∈ fixed T ↔ T v = v := sub_eq_zero

variable [FiniteDimensional K V]

lemma count_dim (T : V ≃ₗ[K] V) : finrank K (moves T) + finrank K (fixed T) = finrank K V :=
  finrank_range_add_finrank_ker (disp T)

/-- Orthogonality to one vector costs at most one dimension. -/
lemma cut_le (nd : B.Nondegenerate) (A : Submodule K V) (x : V) :
    finrank K A ≤ finrank K (A ⊓ perp B x : Submodule K V) + 1 := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq A (perp B x)
  have b := (A ⊔ perp B x).finrank_le
  have c := BilinForm.finrank_orthogonal nd (K ∙ x)
  have d : finrank K (K ∙ x) ≤ 1 := by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton hx).le
  change finrank K (perp B x) = _ at c
  omega

/-- It costs exactly one dimension if some vector of the space is not orthogonal. -/
lemma cut_eq (nd : B.Nondegenerate) (A : Submodule K V) (x a : V) (ha : a ∈ A)
    (hx : B x a ≠ 0) : finrank K (A ⊓ perp B x : Submodule K V) + 1 = finrank K A := by
  have lt : A ⊓ perp B x < A :=
    lt_of_le_of_ne inf_le_left fun e => hx ((mem x a).mp (e.ge ha).2)
  have := Submodule.finrank_lt_finrank_of_lt lt
  have := cut_le nd A x
  omega

/-! ### Step 1. What moves -/

/-- `W` is the orthogonal complement of `F`. -/
lemma moves_eq [Invertible (2 : K)] (s : B.IsSymm) (nd : B.Nondegenerate) (T : V ≃ₗ[K] V)
    (h : ∀ x, B (T x) (T x) = B x x) : moves T = B.orthogonal (fixed T) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, rfl⟩ u hu
    change B u (disp T v) = 0
    rw [disp_apply, map_sub]
    nth_rw 1 [← (mem_fixed T u).mp hu]
    rw [polar s s T h, sub_self]
  · have a := count_dim T
    rw [BilinForm.finrank_orthogonal nd]
    omega

lemma fixed_eq [Invertible (2 : K)] (s : B.IsSymm) (nd : B.Nondegenerate) (T : V ≃ₗ[K] V)
    (h : ∀ x, B (T x) (T x) = B x x) : B.orthogonal (moves T) = fixed T := by
  rw [moves_eq s nd T h, BilinForm.orthogonal_orthogonal nd s.isRefl]

/-- Part (a). -/
lemma lower (s : B.IsSymm) (nd : B.Nondegenerate) (l : List (Normal B)) :
    finrank K (moves (word l)) ≤ l.length := by
  obtain ⟨Z, hZ, fix⟩ := fixed_space s nd l
  have a := Submodule.finrank_mono
    (show Z ≤ fixed (word l) from fun z hz => (mem_fixed _ z).mpr (fix z hz))
  have b := count_dim (word l)
  omega

variable [Invertible (2 : K)]

/-! ### Step 2. One reflection -/

/-- `T` followed by the reflection in `Tv - v`. -/
def after (T : V ≃ₗ[K] V) (v : V) (hv : B (T v - v) (T v - v) ≠ 0) : V ≃ₗ[K] V :=
  T.trans (mirror (B := B) ⟨T v - v, hv⟩)

omit [FiniteDimensional K V] [Invertible (2 : K)] in
lemma after_iso (s : B.IsSymm) (T : V ≃ₗ[K] V) (h : ∀ x, B (T x) (T x) = B x x) (v : V)
    (hv : B (T v - v) (T v - v) ≠ 0) (x : V) :
    B (after T v hv x) (after T v hv x) = B x x :=
  ((reflection s _).1 _).trans (h x)

/-- `r_w T` fixes exactly `F + Kv`. -/
lemma after_fixed (s : B.IsSymm) (nd : B.Nondegenerate) (T : V ≃ₗ[K] V)
    (h : ∀ x, B (T x) (T x) = B x x) (v : V) (hv : B (T v - v) (T v - v) ≠ 0) :
    fixed (after T v hv) = fixed T ⊔ K ∙ v := by
  set w := T v - v with hw
  have wW : w ∈ moves T := ⟨v, rfl⟩
  have big : fixed T ⊔ K ∙ v ≤ fixed (after T v hv) := by
    apply sup_le
    · intro x hx
      rw [mem_fixed]
      change mirror _ (T x) = x
      rw [(mem_fixed T x).mp hx]
      rw [moves_eq s nd T h] at wW
      exact (reflection s _).2.2 x (wW x hx)
    · rw [Submodule.span_singleton_le_iff_mem, mem_fixed]
      exact return_vector s v (T v) (h v) hv
  have vF : v ∉ fixed T := by
    intro c
    apply hv
    rw [hw, (mem_fixed T v).mp c]
    simp
  have lt : fixed T < fixed T ⊔ K ∙ v :=
    lt_of_le_of_ne le_sup_left fun e =>
      vF (e.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  have small : fixed (after T v hv) ⊓ perp B w ≤ fixed T := by
    rintro x ⟨hx, hp⟩
    rw [mem_fixed]
    have e : mirror (B := B) ⟨w, hv⟩ (T x) = x := (mem_fixed _ x).mp hx
    have i := invol (B := B) ⟨w, hv⟩ (T x)
    change mirror (B := B) ⟨w, hv⟩ (mirror (B := B) ⟨w, hv⟩ (T x)) = T x at i
    rw [← i, e]
    exact (reflection s ⟨w, hv⟩).2.2 x ((s.eq _ _).trans ((mem w x).mp hp))
  have a := Submodule.finrank_lt_finrank_of_lt lt
  have b := Submodule.finrank_mono small
  have c := cut_le nd (fixed (after T v hv)) w
  exact (Submodule.eq_of_le_of_finrank_le big (by omega)).symm

lemma after_moves (s : B.IsSymm) (nd : B.Nondegenerate) (T : V ≃ₗ[K] V)
    (h : ∀ x, B (T x) (T x) = B x x) (v : V) (hv : B (T v - v) (T v - v) ≠ 0) :
    moves (after T v hv) = moves T ⊓ perp B v := by
  rw [moves_eq s nd _ (after_iso s T h v hv), after_fixed s nd T h v hv, moves_eq s nd T h]
  apply le_antisymm
  · exact fun x hx => ⟨fun y hy => hx y (Submodule.mem_sup_left hy),
      fun y hy => hx y (Submodule.mem_sup_right hy)⟩
  · rintro x ⟨hx, hy⟩ z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    change B (a + b) x = 0
    rw [map_add, LinearMap.add_apply, show B a x = 0 from hx a ha, show B b x = 0 from hy b hb,
      add_zero]

omit [FiniteDimensional K V] [Invertible (2 : K)] in
/-- `b(v, Tv - v) ≠ 0` if `q(Tv - v) ≠ 0`. -/
lemma pair_ne (s : B.IsSymm) (T : V ≃ₗ[K] V) (h : ∀ x, B (T x) (T x) = B x x) (v : V)
    (hv : B (T v - v) (T v - v) ≠ 0) : B v (T v - v) ≠ 0 := by
  intro c
  apply hv
  have e : B v (T v) = B (T v) v := s.eq _ _
  have i := h v
  simp only [map_sub, LinearMap.sub_apply] at c ⊢
  linear_combination i - 2 * c + e

lemma after_dim (s : B.IsSymm) (nd : B.Nondegenerate) (T : V ≃ₗ[K] V)
    (h : ∀ x, B (T x) (T x) = B x x) (v : V) (hv : B (T v - v) (T v - v) ≠ 0) :
    finrank K (moves (after T v hv)) + 1 = finrank K (moves T) := by
  rw [after_moves s nd T h v hv]
  exact cut_eq nd _ v _ ⟨v, rfl⟩ (pair_ne s T h v hv)

/-! ### Step 3. The exceptional case -/

lemma exceptional (s : B.IsSymm) (nd : B.Nondegenerate) (T : V ≃ₗ[K] V)
    (h : ∀ x, B (T x) (T x) = B x x) (null : ∀ w ∈ moves T, B w w = 0) :
    Even (finrank K (moves T)) ∧ 2 * finrank K (moves T) ≤ finrank K V ∧
      LinearMap.det T.toLinearMap = 1 := by
  have alt (v : V) : B v (disp T v) = 0 := by
    have e : B v (T v) = B (T v) v := s.eq _ _
    have i := h v
    have z := null _ ⟨v, rfl⟩
    rw [disp_apply] at z ⊢
    simp only [map_sub, LinearMap.sub_apply] at z ⊢
    apply mul_left_cancel₀ (Invertible.ne_zero (2 : K))
    linear_combination i - z + e
  have le : moves T ≤ fixed T := by
    rw [← fixed_eq s nd T h]
    exact fun x hx y hy => null_pair s _ null y x hy hx
  have a := count_dim T
  have b := Submodule.finrank_mono le
  refine ⟨?_, by omega, ?_⟩
  · -- the form `b(v, Dv')` on a complement of `F`
    obtain ⟨C, hC⟩ := (fixed T).exists_isCompl
    let β : LinearMap.BilinForm K C := LinearMap.BilinForm.restrict (B.compl₂ (disp T)) C
    have reg : ∀ c : C, (∀ x : C, β c x = 0) → c = 0 := by
      intro c hc
      have skew (x y : V) : B x (disp T y) = -B y (disp T x) := by
        have p := alt (x + y)
        simp only [map_add, LinearMap.add_apply, alt x, alt y] at p
        linear_combination p
      have all : disp T c = 0 := by
        apply nd.2
        intro v
        obtain ⟨f, hf, x, hx, rfl⟩ := Submodule.mem_sup.mp
          (show v ∈ fixed T ⊔ C by rw [hC.sup_eq_top]; trivial)
        have one : B f (disp T c) = 0 := by
          rw [skew, show disp T f = 0 from hf, map_zero, neg_zero]
        have two : B x (disp T c) = 0 := by
          rw [skew, show B c (disp T x) = 0 from hc ⟨x, hx⟩, neg_zero]
        rw [map_add, LinearMap.add_apply, one, two, add_zero]
      exact Subtype.ext ((Submodule.disjoint_def.mp hC.disjoint) c all c.property)
    have ev := (Forms.Alternating.alternating β (fun x => alt x) (fun c _ hc =>
      reg c fun x => hc x trivial)).2
    have d := Submodule.finrank_add_eq_of_isCompl hC
    rwa [show finrank K (moves T) = finrank K C by omega]
  · have inv : fixed T ≤ (fixed T).comap T.toLinearMap := by
      intro x hx
      change T x ∈ fixed T
      rwa [(mem_fixed T x).mp hx]
    rw [LinearMap.det_eq_det_mul_det (fixed T) T.toLinearMap inv]
    have r : T.toLinearMap.restrict inv = LinearMap.id := by
      ext x
      exact (mem_fixed T x).mp x.property
    have m : (fixed T).mapQ (fixed T) T.toLinearMap inv = LinearMap.id := by
      ext x
      exact (Submodule.Quotient.eq (fixed T)).mpr (le ⟨x, rfl⟩)
    rw [r, m, LinearMap.det_id, LinearMap.det_id, one_mul]

/-! ### Step 4. At most two bad lines -/

/-- `W ∩ v^⊥` determines the line of `Tv - v`. -/
lemma line_of (s : B.IsSymm) (nd : B.Nondegenerate) (T : V ≃ₗ[K] V)
    (h : ∀ x, B (T x) (T x) = B x x) (v x : V)
    (hv : B (T v - v) (T v - v) ≠ 0) (hx : B (T x - x) (T x - x) ≠ 0)
    (e : moves T ⊓ perp B v = moves T ⊓ perp B x) : ∃ c : K, T x - x = c • (T v - v) := by
  rw [← after_moves s nd T h v hv, ← after_moves s nd T h x hx] at e
  have f := congrArg B.orthogonal e
  rw [fixed_eq s nd _ (after_iso s T h v hv), fixed_eq s nd _ (after_iso s T h x hx),
    after_fixed s nd T h v hv, after_fixed s nd T h x hx] at f
  obtain ⟨a, ha, b, hb, sum⟩ := Submodule.mem_sup.mp
    (f.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
  refine ⟨c, ?_⟩
  rw [← disp_apply, ← disp_apply, ← sum, map_add, map_smul, show disp T a = 0 from ha, zero_add]

omit [FiniteDimensional K V] [Invertible (2 : K)] in
/-- If a product of two linear functions is `0` on a subspace, one of them is. -/
lemma one_vanishes (f g : V →ₗ[K] K) (S : Submodule K V) (h : ∀ z ∈ S, f z = 0 ∨ g z = 0) :
    (∀ z ∈ S, f z = 0) ∨ ∀ z ∈ S, g z = 0 := by
  by_contra! c
  obtain ⟨⟨a, ha, fa⟩, b, hb, gb⟩ := c
  have ga := (h a ha).resolve_left fa
  have fb := (h b hb).resolve_right gb
  rcases h (a + b) (S.add_mem ha hb) with e | e
  · exact fa (by rwa [map_add, fb, add_zero] at e)
  · exact gb (by rwa [map_add, ga, zero_add] at e)

/-- If `q` is not `0` on `W` and `dim W ≥ 2`, some `w = Tv - v` with `q(w) ≠ 0` leaves a space
`W ∩ v^⊥` on which `q` is not `0`. -/
lemma suitable (s : B.IsSymm) (nd : B.Nondegenerate) (T : V ≃ₗ[K] V)
    (h : ∀ x, B (T x) (T x) = B x x) (hd : 2 ≤ finrank K (moves T))
    (some : ∃ w ∈ moves T, B w w ≠ 0) :
    ∃ v, B (T v - v) (T v - v) ≠ 0 ∧ ∃ z ∈ moves T ⊓ perp B v, B z z ≠ 0 := by
  by_contra! bad
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := some
  rw [disp_apply] at hv
  have dimv := cut_eq nd (moves T) v _ ⟨v, rfl⟩ (pair_ne s T h v hv)
  rcases (show finrank K (moves T) = 2 ∨ 3 ≤ finrank K (moves T) by omega) with two | three
  · -- the odd number `1` is not possible
    have ev := (exceptional s nd _ (after_iso s T h v hv)
      (by rw [after_moves s nd T h v hv]; exact bad v hv)).1
    have d := after_dim s nd T h v hv
    rw [show finrank K (moves (after T v hv)) = 1 by omega] at ev
    exact absurd ev (by decide)
  set w := T v - v with hw
  have wW : w ∈ moves T := ⟨v, rfl⟩
  have vw := pair_ne s T h v hv
  -- a vector `u ≠ 0` of `U = W ∩ v^⊥` orthogonal to `w`
  have dimu := cut_le nd (moves T ⊓ perp B v) w
  have nz : moves T ⊓ perp B v ⊓ perp B w ≠ ⊥ := by
    intro c
    rw [c, finrank_bot] at dimu
    omega
  obtain ⟨u, ⟨⟨uW, uv⟩, uw⟩, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have uu : B u u = 0 := bad v hv u ⟨uW, uv⟩
  replace uv : B v u = 0 := (mem v u).mp uv
  replace uw : B w u = 0 := (mem w u).mp uw
  have wu : B u w = 0 := (s.eq _ _).trans uw
  obtain ⟨x, hx⟩ := uW
  rw [disp_apply] at hx
  have ep : T (v + x) - (v + x) = w + u := by rw [map_add, hw, ← hx]; abel
  have em : T (v - x) - (v - x) = w - u := by rw [map_sub, hw, ← hx]; abel
  have hp : B (T (v + x) - (v + x)) (T (v + x) - (v + x)) ≠ 0 := by
    rw [ep]; simpa [uu, uw, wu] using hv
  have hm : B (T (v - x) - (v - x)) (T (v - x) - (v - x)) ≠ 0 := by
    rw [em]; simpa [uu, uw, wu] using hv
  -- on `W` the form `q` is a product of two linear functions
  let ℓ : V →ₗ[K] K := B v
  let m : V →ₗ[K] K := (2 * B v w) • B w - B w w • B v
  have prod (z : V) (hz : z ∈ moves T) : B v w * B v w * B z z = ℓ z * m z := by
    have a := bad v hv (B v w • z - B v z • w)
      ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hz) (Submodule.smul_mem _ _ wW), (mem v _).mpr (by simp; ring)⟩
    have sym : B z w = B w z := s.eq _ _
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sym] at a
    simp only [ℓ, m, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination a
  have mw : m w ≠ 0 := by
    have e : m w = B v w * B w w := by
      simp only [m, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact mul_ne_zero vw hv
  have dimm : finrank K (moves T ⊓ ker m : Submodule K V) < finrank K (moves T) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun e => mw (e.ge wW).2)
  -- so `q` is `0` on at most two hyperplanes of `W`
  have either (y : V) (hy : B (T y - y) (T y - y) ≠ 0) :
      moves T ⊓ perp B y = moves T ⊓ perp B v ∨ moves T ⊓ perp B y = moves T ⊓ ker m := by
    have dimy := cut_eq nd (moves T) y _ ⟨y, rfl⟩ (pair_ne s T h y hy)
    have cover : ∀ z ∈ moves T ⊓ perp B y, ℓ z = 0 ∨ m z = 0 := by
      intro z hz
      have p := prod z hz.1
      rw [bad y hy z hz, mul_zero] at p
      exact mul_eq_zero.mp p.symm
    rcases one_vanishes ℓ m _ cover with c | c
    · left
      exact Submodule.eq_of_le_of_finrank_eq
        (fun z hz => ⟨hz.1, (mem v z).mpr (c z hz)⟩) (by omega)
    · right
      exact Submodule.eq_of_le_of_finrank_le (fun z hz => ⟨hz.1, c z hz⟩) (by omega)
  -- the lines of `w`, `w + u` and `w - u` are different
  have ne₁ : moves T ⊓ perp B (v + x) ≠ moves T ⊓ perp B v := by
    intro e
    obtain ⟨c, hc⟩ := line_of s nd T h v (v + x) hv hp e.symm
    rw [ep] at hc
    have p := congrArg (B v) hc
    rw [map_add, uv, add_zero, map_smul, smul_eq_mul] at p
    have c1 : c = 1 := (mul_eq_right₀ vw).mp p.symm
    rw [c1, one_smul] at hc
    exact u0 (add_eq_left.mp hc)
  have ne₂ : moves T ⊓ perp B (v - x) ≠ moves T ⊓ perp B v := by
    intro e
    obtain ⟨c, hc⟩ := line_of s nd T h v (v - x) hv hm e.symm
    rw [em] at hc
    have p := congrArg (B v) hc
    rw [map_sub, uv, sub_zero, map_smul, smul_eq_mul] at p
    have c1 : c = 1 := (mul_eq_right₀ vw).mp p.symm
    rw [c1, one_smul] at hc
    exact u0 (sub_eq_self.mp hc)
  have ne₃ : moves T ⊓ perp B (v + x) ≠ moves T ⊓ perp B (v - x) := by
    intro e
    obtain ⟨c, hc⟩ := line_of s nd T h (v + x) (v - x) hp hm e
    rw [em, ep] at hc
    have p := congrArg (B v) hc
    rw [map_sub, uv, sub_zero, map_smul, map_add, uv, add_zero, smul_eq_mul] at p
    have c1 : c = 1 := (mul_eq_right₀ vw).mp p.symm
    rw [c1, one_smul] at hc
    apply u0
    have t : (2 : K) • u = 0 := by
      rw [two_smul]
      calc u + u = (w + u) - (w - u) := by abel
        _ = 0 := by rw [hc, sub_self]
    exact (smul_eq_zero.mp t).resolve_left (Invertible.ne_zero (2 : K))
  exact ne₃ (((either _ hp).resolve_left ne₁).trans ((either _ hm).resolve_left ne₂).symm)

omit [FiniteDimensional K V] [Invertible (2 : K)] in
lemma eq_one (T : V ≃ₗ[K] V) (h : moves T = ⊥) : T = LinearEquiv.refl K V := by
  ext v
  exact sub_eq_zero.mp ((Submodule.eq_bot_iff _).mp h _ ⟨v, rfl⟩)

/-- Part (b), by induction on `d`. -/
lemma upper (s : B.IsSymm) (nd : B.Nondegenerate) (d : ℕ) : ∀ T : V ≃ₗ[K] V,
    (∀ x, B (T x) (T x) = B x x) → finrank K (moves T) = d →
    (moves T = ⊥ ∨ ∃ w ∈ moves T, B w w ≠ 0) →
    ∃ l : List (Normal B), l.length = d ∧ word l = T := by
  induction d with
  | zero =>
    intro T _ hd _
    exact ⟨[], rfl, (eq_one T (Submodule.finrank_eq_zero.mp hd)).symm⟩
  | succ d ih =>
    intro T h hd some
    have some := some.resolve_left (by intro c; rw [c, finrank_bot] at hd; omega)
    obtain ⟨v, hv, next⟩ : ∃ v, ∃ hv : B (T v - v) (T v - v) ≠ 0,
        moves (after T v hv) = ⊥ ∨ ∃ z ∈ moves (after T v hv), B z z ≠ 0 := by
      rcases Nat.eq_zero_or_pos d with rfl | pos
      · obtain ⟨_, ⟨v, rfl⟩, hv⟩ := some
        have a := after_dim s nd T h v hv
        exact ⟨v, hv, Or.inl (Submodule.finrank_eq_zero.mp (by omega))⟩
      · obtain ⟨v, hv, z, hz, zz⟩ := suitable s nd T h (by omega) some
        exact ⟨v, hv, Or.inr ⟨z, by rwa [after_moves s nd T h v hv], zz⟩⟩
    have a := after_dim s nd T h v hv
    obtain ⟨l, hl, e⟩ := ih _ (after_iso s T h v hv) (by omega) next
    refine ⟨l ++ [⟨T v - v, hv⟩], by simp [hl], ?_⟩
    ext x
    rw [join, e]
    exact invol _ (T x)

/-! ### Step 5. Two more -/

lemma two_more (s : B.IsSymm) (nd : B.Nondegenerate) (T : V ≃ₗ[K] V)
    (h : ∀ x, B (T x) (T x) = B x x) (ne : moves T ≠ ⊥) (null : ∀ w ∈ moves T, B w w = 0) :
    ∃ l : List (Normal B), l.length = finrank K (moves T) + 2 ∧ word l = T := by
  have pos := Submodule.one_le_finrank_iff.mpr ne
  have dimV := (moves T).finrank_le
  obtain ⟨u, hu⟩ := pick s nd (by omega)
  have uW : u ∉ moves T := fun c => hu (null u c)
  let R := T.trans (mirror (B := B) ⟨u, hu⟩)
  have iso (x) : B (R x) (R x) = B x x := ((reflection s _).1 _).trans (h x)
  -- `R` fixes exactly `F ∩ u^⊥`
  have fix : fixed R = fixed T ⊓ perp B u := by
    ext x
    rw [mem_fixed, Submodule.mem_inf, mem_fixed, mem]
    constructor
    · intro e
      have i := invol (B := B) ⟨u, hu⟩ (T x)
      change mirror (B := B) ⟨u, hu⟩ (R x) = T x at i
      rw [e] at i
      have d : T x - x = -(2 * B x u / B u u) • u := by
        rw [← i]
        change x - (2 * B x u / B u u) • u - x = _
        module
      have c0 : 2 * B x u / B u u = 0 := by
        by_contra c
        apply uW
        have m : T x - x ∈ moves T := ⟨x, rfl⟩
        rw [d] at m
        exact (Submodule.smul_mem_iff _ (neg_ne_zero.mpr c)).mp m
      rw [c0, neg_zero, zero_smul] at d
      refine ⟨sub_eq_zero.mp d, (s.eq _ _).trans ?_⟩
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp c0).resolve_right hu)).resolve_left
        (Invertible.ne_zero (2 : K))
    · rintro ⟨a, b⟩
      change mirror _ (T x) = x
      rw [a]
      exact (reflection s _).2.2 x ((s.eq _ _).trans b)
  have hit : u ∈ moves R := by
    rw [moves_eq s nd R iso, fix]
    exact fun x hx => (s.eq _ _).trans ((mem u x).mp hx.2)
  obtain ⟨a, ha, au⟩ : ∃ a ∈ fixed T, B u a ≠ 0 := by
    by_contra! c
    apply uW
    rw [moves_eq s nd T h]
    exact fun a ha => (s.eq _ _).trans (c a ha)
  have d := cut_eq nd (fixed T) u a ha au
  rw [← fix] at d
  have e := count_dim T
  have f := count_dim R
  obtain ⟨l, hl, e⟩ := upper s nd (finrank K (moves T) + 1) R iso (by omega) (Or.inr ⟨u, hit, hu⟩)
  refine ⟨l ++ [⟨u, hu⟩], by simp [hl], ?_⟩
  ext x
  rw [join, e]
  exact invol _ (T x)

lemma not_fewer (s : B.IsSymm) (nd : B.Nondegenerate) (l : List (Normal B))
    (ne : moves (word l) ≠ ⊥) (null : ∀ w ∈ moves (word l), B w w = 0) :
    finrank K (moves (word l)) + 2 ≤ l.length := by
  have iso := preserves s l
  have pos := Submodule.one_le_finrank_iff.mpr ne
  have low := lower s nd l
  obtain ⟨ev, -, det⟩ := exceptional s nd (word l) iso null
  have first : l.length ≠ finrank K (moves (word l)) := by
    intro c
    let g : Fin l.length → V := fun i => (l.get i : V)
    let S := Submodule.span K (Set.range g)
    have hS : ∀ u ∈ l, (u : V) ∈ S := by
      intro u hu
      obtain ⟨i, rfl⟩ := List.get_of_mem hu
      exact Submodule.subset_span ⟨i, rfl⟩
    have dimS : finrank K S ≤ l.length := by
      have c := finrank_range_le_card (R := K) g
      rwa [Fintype.card_fin] at c
    -- the vectors orthogonal to all `u_i` are exactly the fixed ones
    have le : B.orthogonal S ≤ fixed (word l) := fun z hz => (mem_fixed _ z).mpr
      (word_fix s l z fun u hu => (s.eq _ _).trans (hz _ (hS u hu)))
    have a := count_dim (word l)
    have b := BilinForm.finrank_orthogonal nd S
    have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
    have span : moves (word l) = S := by
      rw [moves_eq s nd _ iso, ← eq, BilinForm.orthogonal_orthogonal nd s.isRefl]
    obtain ⟨u, hu⟩ := List.exists_mem_of_length_pos (l := l) (by omega)
    exact u.property (null u (by rw [span]; exact hS u hu))
  have second : l.length ≠ finrank K (moves (word l)) + 1 := by
    intro c
    have d := det_word s l
    rw [det, c, ev.add_one.neg_one_pow] at d
    exact Invertible.ne_zero (2 : K) (by linear_combination d)
  omega

/-! ### The theorem -/

omit [Invertible (2 : K)] in
/-- lin.second.reflection-length.proof. Let `W` be the space of all `Tv - v`, and `d` its
dimension. (a) `T` is not a product of fewer than `d` reflections. (b) If `W = 0` or `q` is not
identically `0` on `W`, it is a product of `d`. (c) If `W ≠ 0` and `q` is `0` on `W`, then `d` is
even, `d + 2 ≤ n`, and `T` is a product of `d + 2` reflections but not of fewer. Also `W` is the
orthogonal complement of the space of the fixed vectors. -/
theorem reflectionLength (two : (1 : K) + 1 ≠ 0) (s : B.IsSymm) (nd : B.Nondegenerate)
    (T : V ≃ₗ[K] V) (h : ∀ x, B (T x) (T x) = B x x)
    (W F : Submodule K V) (hW : ∀ w, w ∈ W ↔ ∃ v, T v - v = w) (hF : ∀ v, v ∈ F ↔ T v = v) :
    W = B.orthogonal F ∧
    (∀ l : List (Normal B), word l = T → finrank K W ≤ l.length) ∧
    ((W = ⊥ ∨ ∃ w ∈ W, B w w ≠ 0) →
      ∃ l : List (Normal B), l.length = finrank K W ∧ word l = T) ∧
    (W ≠ ⊥ → (∀ w ∈ W, B w w = 0) →
      Even (finrank K W) ∧ finrank K W + 2 ≤ finrank K V ∧
      (∃ l : List (Normal B), l.length = finrank K W + 2 ∧ word l = T) ∧
      ∀ l : List (Normal B), word l = T → finrank K W + 2 ≤ l.length) := by
  have : Invertible (2 : K) := invertibleOfNonzero (by rwa [← one_add_one_eq_two])
  obtain rfl : W = moves T := Submodule.ext fun w => (hW w).trans (mem_moves T w).symm
  obtain rfl : F = fixed T := Submodule.ext fun v => (hF v).trans (mem_fixed T v).symm
  refine ⟨moves_eq s nd T h, ?_, upper s nd _ T h rfl, fun ne null => ?_⟩
  · rintro l rfl
    exact lower s nd l
  · obtain ⟨ev, half, -⟩ := exceptional s nd T h null
    have pos := Submodule.one_le_finrank_iff.mpr ne
    refine ⟨ev, ?_, two_more s nd T h ne null, ?_⟩
    · obtain ⟨k, hk⟩ := ev
      omega
    · rintro l rfl
      exact not_fewer s nd l ne null

/-! ### The remarks after the statement -/

omit [FiniteDimensional K V] [Invertible (2 : K)] in
/-- If `q` is `0` only at `0`, as for a positive definite form, case (c) never occurs. -/
theorem definite (def₀ : ∀ v, B v v = 0 → v = 0) (T : V ≃ₗ[K] V)
    (null : ∀ w ∈ moves T, B w w = 0) : moves T = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun w hw => def₀ w (null w hw)

/-- A rotation of space other than the identity has `d = 2`, and is a product of two reflections. -/
theorem rotation (s : B.IsSymm) (nd : B.Nondegenerate) (def₀ : ∀ v, B v v = 0 → v = 0)
    (hn : finrank K V = 3) (T : V ≃ₗ[K] V) (h : ∀ x, B (T x) (T x) = B x x)
    (det : LinearMap.det T.toLinearMap = 1) (ne : T ≠ LinearEquiv.refl K V) :
    finrank K (moves T) = 2 ∧ ∃ l : List (Normal B), l.length = 2 ∧ word l = T := by
  have W0 : moves T ≠ ⊥ := fun c => ne (eq_one T c)
  have pos := Submodule.one_le_finrank_iff.mpr W0
  have le := (moves T).finrank_le
  obtain ⟨l, hl, e⟩ := upper s nd _ T h rfl (by
    by_contra! c
    exact W0 (definite def₀ T c.2))
  have ev : Even l.length := by
    rw [← Nat.not_odd_iff_even]
    intro o
    have d := det_word s l
    rw [e, det, o.neg_one_pow] at d
    exact Invertible.ne_zero (2 : K) (by linear_combination d)
  rw [hl] at ev
  obtain ⟨k, hk⟩ := ev
  have two : finrank K (moves T) = 2 := by omega
  exact ⟨two, l, hl.trans two, e⟩

end
end Arche.Lessons.LinearSecond.ReflectionLength
