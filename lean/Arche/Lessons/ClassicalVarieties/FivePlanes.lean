import Arche.Lessons.ClassicalVarieties.ResidualConic
import Mathlib.FieldTheory.Separable

/-!
# Five planes through each line

Step 3 of geo.classical-varieties.twenty-seven.proof, for a symmetric trilinear map `T` on a
space of rank 4. The planes through `ℓ` are parametrised by `w = f + s e` and `e`, with
`Δ(e) ≠ 0`, and `Δ(f + s e)` is a polynomial of degree 5 in `s` with simple zeros.
-/

namespace Arche.Lessons.ClassicalVarieties.FivePlanes

open Module Submodule Shared CubicForms Frames PlaneSections ResidualConic Polynomial

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The lines on which the cubic of `T` is 0. -/
def lines (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) : Set (Submodule K V) :=
  {L | finrank K L = 2 ∧ ∀ x ∈ L, T x x x = 0}

/-- The planes through `ℓ` that contain a further line. -/
def planes (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (L : Submodule K V) : Set (Submodule K V) :=
  {E | finrank K E = 3 ∧ L ≤ E ∧ ∃ M ∈ lines T, M ≤ E ∧ M ≠ L}

/-- The further lines in the plane `E`. -/
def further (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (L E : Submodule K V) : Set (Submodule K V) :=
  {M ∈ lines T | M ≤ E ∧ M ≠ L}

variable {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K}

/-- `Δ(f + s e)` as a polynomial in `s`. -/
noncomputable def quintic (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (x y f e : V) : K[X] :=
  delta (C (3 * T x x f) + C (3 * T x x e) * X) (C (6 * T x y f) + C (6 * T x y e) * X)
    (C (3 * T y y f) + C (3 * T y y e) * X)
    (C (3 * T x f f) + C (6 * T x f e) * X + C (3 * T x e e) * X ^ 2)
    (C (3 * T y f f) + C (6 * T y f e) * X + C (3 * T y e e) * X ^ 2)
    (C (T f f f) + C (3 * T f f e) * X + C (3 * T f e e) * X ^ 2 + C (T e e e) * X ^ 3)

theorem expand (H : Sym T) (x f e : V) (s : K) :
    (∀ u, T x u (f + s • e) = T x u f + s * T x u e) ∧
    T x (f + s • e) (f + s • e) = T x f f + 2 * s * T x f e + s ^ 2 * T x e e ∧
    T (f + s • e) (f + s • e) (f + s • e) =
      T f f f + 3 * s * T f f e + 3 * s ^ 2 * T f e e + s ^ 3 * T e e e := by
  refine ⟨fun u => by simp, ?_, ?_⟩
  · rw [H.c, show f + s • e = (1 : K) • f + s • e by rw [one_smul], H.square2,
      ← H.c x f f, ← H.c x f e, ← H.c x e e]
    ring
  · rw [show f + s • e = (1 : K) • f + s • e by rw [one_smul], H.cube2]; ring

theorem quintic_eval (H : Sym T) (x y f e : V) (s : K) :
    (quintic T x y f e).eval s = disc T x y (f + s • e) := by
  obtain ⟨a1, a2, a3⟩ := expand H x f e s
  obtain ⟨b1, b2, -⟩ := expand H y f e s
  rw [disc, a1 x, a1 y, b1 y, a2, b2, a3]
  simp only [quintic, delta, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
  ring

theorem quintic_derivative (H : Sym T) (x y f e : V) (s : K) :
    (derivative (quintic T x y f e)).eval s = discD T x y (f + s • e) e := by
  obtain ⟨a1, a2, a3⟩ := expand H x f e s
  obtain ⟨b1, b2, -⟩ := expand H y f e s
  have c1 : T x (f + s • e) e = T x f e + s * T x e e := by simp
  have c2 : T y (f + s • e) e = T y f e + s * T y e e := by simp
  have c3 : T (f + s • e) (f + s • e) e = T f f e + 2 * s * T f e e + s ^ 2 * T e e e := by
    rw [show f + s • e = (1 : K) • f + s • e by rw [one_smul], H.square2]; ring
  rw [discD, a1 x, a1 y, b1 y, a2, b2, a3, c1, c2, c3]
  simp only [quintic, delta, deltaD, derivative_add, derivative_sub, derivative_mul,
    derivative_pow, derivative_C, derivative_X, derivative_ofNat, eval_add, eval_sub, eval_mul,
    eval_pow, eval_C, eval_X, eval_ofNat, eval_zero, eval_one, Nat.cast_ofNat]
  ring

theorem quintic_degree {x y f e : V} (h : disc T x y e ≠ 0) :
    (quintic T x y f e).natDegree = 5 := by
  have h1 : (quintic T x y f e).natDegree ≤ 5 := by
    unfold quintic delta
    compute_degree
  have h2 : (quintic T x y f e).coeff 5 = disc T x y e := by
    rw [disc, quintic, delta, delta]
    have : ∀ a a' b b' c c' d d' d'' h h' h'' g g' g'' g''' : K,
        4 * (C a + C a' * X) * (C c + C c' * X) *
            (C g + C g' * X + C g'' * X ^ 2 + C g''' * X ^ 3) +
          (C b + C b' * X) * (C d + C d' * X + C d'' * X ^ 2) *
            (C h + C h' * X + C h'' * X ^ 2) -
          (C a + C a' * X) * (C h + C h' * X + C h'' * X ^ 2) ^ 2 -
          (C c + C c' * X) * (C d + C d' * X + C d'' * X ^ 2) ^ 2 -
          (C b + C b' * X) ^ 2 * (C g + C g' * X + C g'' * X ^ 2 + C g''' * X ^ 3) =
        C (4 * a' * c' * g''' + b' * d'' * h'' - a' * h'' ^ 2 - c' * d'' ^ 2 - b' ^ 2 * g''')
          * X ^ 5 +
        (4 * (C a * C c * (C g + C g' * X + C g'' * X ^ 2 + C g''' * X ^ 3) +
            (C a * C c' + C a' * C c) * X * (C g + C g' * X + C g'' * X ^ 2 + C g''' * X ^ 3) +
            C a' * C c' * X ^ 2 * (C g + C g' * X + C g'' * X ^ 2)) +
          (C b * (C d + C d' * X + C d'' * X ^ 2) * (C h + C h' * X + C h'' * X ^ 2) +
            C b' * X * ((C d + C d' * X) * (C h + C h' * X + C h'' * X ^ 2) +
              C d'' * X ^ 2 * (C h + C h' * X))) -
          (C a * (C h + C h' * X + C h'' * X ^ 2) ^ 2 +
            C a' * X * ((C h + C h' * X) ^ 2 + 2 * (C h + C h' * X) * C h'' * X ^ 2)) -
          (C c * (C d + C d' * X + C d'' * X ^ 2) ^ 2 +
            C c' * X * ((C d + C d' * X) ^ 2 + 2 * (C d + C d' * X) * C d'' * X ^ 2)) -
          ((C b ^ 2 + 2 * C b * C b' * X) * (C g + C g' * X + C g'' * X ^ 2 + C g''' * X ^ 3) +
            C b' ^ 2 * X ^ 2 * (C g + C g' * X + C g'' * X ^ 2))) := by
      intros
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [this, coeff_add, coeff_C_mul, coeff_X_pow_self, mul_one, add_eq_left]
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt (b := 4) ?_ (by norm_num)
    compute_degree
  refine le_antisymm h1 (le_natDegree_of_ne_zero ?_)
  rwa [h2]

variable [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K V] in
/-- A basis of the space that starts with a basis of `ℓ`. -/
theorem complete (hV : finrank K V = 4) {x y : V} (li : LinearIndependent K ![x, y]) {e : V}
    (he : e ∉ span K {x, y}) : ∃ f, LinearIndependent K ![x, y, e, f] := by
  have h3 := li3 li he
  obtain ⟨f, hf⟩ : ∃ f, f ∉ span K {e, x, y} := by
    by_contra hc
    push Not at hc
    have : span K {e, x, y} = ⊤ := by ext v; simp [hc v]
    have h := finrank3 h3
    rw [this, finrank_top] at h
    omega
  have h4 := li4 h3 hf
  refine ⟨f, ?_⟩
  have := h4.comp ![2, 3, 1, 0] (by decide)
  convert this using 1
  ext i; fin_cases i <;> rfl

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K V] in
theorem perm3 {x y w u : V} (li : LinearIndependent K ![x, y, w, u]) (s : K) :
    LinearIndependent K ![x, y, u + s • w, w] ∧ LinearIndependent K ![x, y, u + s • w] ∧
      LinearIndependent K ![x, y, w] := by
  have key := Fintype.linearIndependent_iff.mp li
  have h1 : LinearIndependent K ![x, y, u + s • w, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have := key ![g 0, g 1, g 2 * s + g 3, g 2] (by
      simp [Fin.sum_univ_succ] at hg ⊢
      linear_combination (norm := module) hg)
    have h0 := this 0
    have h1 := this 1
    have h2 := this 2
    have h3 := this 3
    simp at h0 h1 h2 h3
    rw [h3, zero_mul, zero_add] at h2
    intro i; fin_cases i <;> assumption
  refine ⟨h1, ?_, ?_⟩
  · have := h1.comp ![0, 1, 2] (by decide)
    convert this using 1
    ext i; fin_cases i <;> rfl
  · have := li.comp ![0, 1, 2] (by decide)
    convert this using 1
    ext i; fin_cases i <;> rfl

/-- `Δ` is not the form 0. -/
theorem exists_disc_ne (hV : finrank K V = 4) (H : Sym T)
    (sm : ∀ x, (∀ v, T x x v = 0) → x = 0) {x y : V} (li : LinearIndependent K ![x, y])
    (z : T x x x = 0 ∧ T x x y = 0 ∧ T x y y = 0 ∧ T y y y = 0) :
    ∃ e, e ∉ span K {x, y} ∧ disc T x y e ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w ∉ span K {x, y} := by
    by_contra hc
    push Not at hc
    have : span K {x, y} = ⊤ := by ext v; simp [hc v]
    have h := finrank2 li
    rw [this, finrank_top] at h
    omega
  obtain ⟨u, l4⟩ := complete hV li hw
  -- `u + s w` is outside `ℓ`; one of its values is not 0
  by_contra hc
  push Not at hc
  have out : ∀ s : K, u + s • w ∉ span K {x, y} := by
    intro s hs
    obtain ⟨a, b, e⟩ := mem_span_pair.mp hs
    have := Fintype.linearIndependent_iff.mp (perm3 l4 s).2.1 ![a, b, -1] (by
      simp [Fin.sum_univ_succ]; linear_combination (norm := module) e) 2
    simp at this
  have q0 : quintic T x y u w = 0 := by
    apply Polynomial.funext
    intro s
    rw [quintic_eval H, hc _ (out s), eval_zero]
  have d0 := quintic_derivative H x y u w 0
  rw [q0, derivative_zero, eval_zero] at d0
  exact simple hV H sm (perm3 l4 0).2.1 (perm3 l4 0).1 z (hc _ (out 0)) d0.symm

/-- Part (b) for a trilinear map. -/
theorem five (hV : finrank K V = 4) (H : Sym T)
    (sm : ∀ x, (∀ v, T x x v = 0) → x = 0) {L : Submodule K V} (hL : L ∈ lines T) :
    (planes T L).ncard = 5 ∧ ∀ E ∈ planes T L, (further T L E).ncard = 2 := by
  obtain ⟨x, y, li, rfl⟩ := pair hL.1
  have z := H.zero2 x y fun a b => hL.2 _ (mem_span_pair.mpr ⟨a, b, rfl⟩)
  classical
  constructor
  · obtain ⟨e, he, de⟩ := exists_disc_ne hV H sm li z
    obtain ⟨f, l4⟩ := complete hV li he
    let q := quintic T x y f e
    let P : K → Submodule K V := fun s => span K {x, y, f + s • e}
    have fr : ∀ s, finrank K (P s) = 3 := fun s => finrank3 (perm3 l4 s).2.1
    have q0 : q ≠ 0 := by
      intro h
      have := quintic_degree (T := T) (f := f) de
      rw [show quintic T x y f e = 0 from h] at this
      simp at this
    have nd : q.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro s
      rw [count_roots]
      by_contra hn
      obtain ⟨r0, r1⟩ := (one_lt_rootMultiplicity_iff_isRoot q0).mp (not_le.mp hn)
      have e0 : disc T x y (f + s • e) = 0 := by rw [← quintic_eval H]; exact r0
      have e1 : discD T x y (f + s • e) e = 0 := by rw [← quintic_derivative H]; exact r1
      exact simple hV H sm (perm3 l4 s).2.1 (perm3 l4 s).1 z e0 e1
    have card : q.roots.toFinset.card = 5 := by
      rw [Multiset.toFinset_card_of_nodup nd, ← quintic_degree (T := T) (f := f) de]
      exact (IsAlgClosed.splits q).natDegree_eq_card_roots.symm
    have inj : Function.Injective P := by
      intro s t hst
      by_contra ne
      have h1 : f + s • e ∈ P s := subset_span (by simp)
      have h2 : f + t • e ∈ P s := hst ▸ subset_span (by simp)
      have h3 : e ∈ P s := by
        have := (P s).sub_mem h1 h2
        rw [show f + s • e - (f + t • e) = (s - t) • e by module] at this
        exact ((P s).smul_mem_iff (sub_ne_zero.mpr ne)).mp this
      have : (⊤ : Submodule K V) ≤ P s := by
        intro v _
        obtain ⟨a, b, c, d, rfl⟩ := coords4 hV (perm3 l4 s).1 v
        exact add_mem (add_mem (add_mem (smul_mem _ _ (subset_span (by simp)))
          (smul_mem _ _ (subset_span (by simp)))) (smul_mem _ _ h1)) (smul_mem _ _ h3)
      have := finrank_mono this
      rw [finrank_top, hV, fr] at this
      omega
    have : planes T (span K {x, y}) = P '' (q.roots.toFinset : Set K) := by
      ext E
      constructor
      · rintro ⟨hE, le, M, hM, ME, ne⟩
        -- `E` is spanned by `ℓ` and one more vector
        obtain ⟨v, vE, vL⟩ : ∃ v ∈ E, v ∉ span K {x, y} := by
          by_contra hc
          push Not at hc
          have := finrank_mono (show E ≤ span K {x, y} from hc)
          rw [hE, finrank2 li] at this
          omega
        have xE : x ∈ E := le (subset_span (by simp))
        have yE : y ∈ E := le (subset_span (by simp))
        have mk : ∀ w, w ∈ E → LinearIndependent K ![x, y, w] → E = span K {x, y, w} := by
          intro w wE l3
          symm
          apply eq_of_le_of_finrank_eq
          · rw [span_le]
            rintro u (rfl | rfl | rfl) <;> assumption
          · rw [finrank3 l3, hE]
        obtain ⟨a, b, c, d, hv⟩ := coords4 hV l4 v
        have v' : c • e + d • f ∈ E := by
          have := E.sub_mem (E.sub_mem vE (E.smul_mem a xE)) (E.smul_mem b yE)
          rw [hv] at this
          convert this using 1; module
        by_cases d0 : d = 0
        · -- the plane of `e` contains no further line
          have c0 : c ≠ 0 := by
            rintro rfl
            apply vL
            rw [hv, d0]
            exact mem_span_pair.mpr ⟨a, b, by module⟩
          rw [d0, zero_smul, add_zero] at v'
          have eE := (E.smul_mem_iff c0).mp v'
          have l3 := (perm3 l4 0).2.2
          exact absurd (disc_of_line H l3 li z hM.1 hM.2 (Ne.symm ne) (mk e eE l3 ▸ ME)) de
        · refine ⟨c / d, ?_, ?_⟩
          · have wE : f + (c / d) • e ∈ E := by
              have := E.smul_mem d⁻¹ v'
              convert this using 1
              rw [smul_add, smul_smul, inv_smul_smul₀ d0, add_comm, div_eq_inv_mul]
            have l3 := (perm3 l4 (c / d)).2.1
            have h := disc_of_line H l3 li z hM.1 hM.2 (Ne.symm ne) (mk _ wE l3 ▸ ME)
            simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots q0, IsRoot]
            rw [show q.eval (c / d) = _ from quintic_eval H x y f e _, h]
          · have wE : f + (c / d) • e ∈ E := by
              have := E.smul_mem d⁻¹ v'
              convert this using 1
              rw [smul_add, smul_smul, inv_smul_smul₀ d0, add_comm, div_eq_inv_mul]
            exact (mk _ wE (perm3 l4 (c / d)).2.1).symm
      · rintro ⟨s, hs, rfl⟩
        simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots q0, IsRoot] at hs
        rw [show q.eval s = _ from quintic_eval H x y f e _] at hs
        obtain ⟨l₁, l₂, l₃, h1, h⟩ := product_of_disc H (perm3 l4 s).2.1 z hs
        obtain ⟨all, n1, -, -⟩ := lines_of_product hV H sm (fr s) h
        have : zeros l₂ ∈ {M : Submodule K V | (finrank K M = 2 ∧ ∀ x ∈ M, T x x x = 0) ∧
            M ≤ P s} := by
          rw [all]; simp
        refine ⟨fr s, span_mono (by intro v; simp; tauto), zeros l₂, this.1, this.2, ?_⟩
        rw [← h1]; exact n1.symm
    rw [this, Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset, card]
  · -- the lines of a plane section
    rintro E ⟨hE, le, M, hM, ME, ne⟩
    obtain ⟨l₁, l₂, l₃, h1, -, h⟩ := split H hE hL.1 hM.1 hL.2 hM.2 (Ne.symm ne) le ME
    obtain ⟨all, n1, n2, n3⟩ := lines_of_product hV H sm hE h
    have : further T (span K {x, y}) E = {zeros l₂, zeros l₃} := by
      ext N
      have := Set.ext_iff.mp all N
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at this
      simp only [further, lines, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← and_assoc, this, ← h1]
      constructor
      · rintro ⟨rfl | rfl | rfl, n⟩
        exacts [absurd rfl n, .inl rfl, .inr rfl]
      · rintro (rfl | rfl)
        exacts [⟨.inr (.inl rfl), n1.symm⟩, ⟨.inr (.inr rfl), n2.symm⟩]
    rw [this, Set.ncard_pair n3]

end Arche.Lessons.ClassicalVarieties.FivePlanes
