import Mathlib

/-!
Certificates of claims of the inquiry on unique factorisation (batch UF3).
-/

namespace Arche.Lessons.Claims.UF3

open Complex

/-! ### The ring `ℤ[θ]` for a non-real root `θ` of `x² - t x + c` -/

/-- The ring `ℤ[θ]` inside the complex numbers. -/
abbrev R (θ : ℂ) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {θ}

lemma theta_mem (θ : ℂ) : θ ∈ R θ := Algebra.subset_adjoin rfl

lemma lin_mem (θ : ℂ) (a b : ℤ) : (a : ℂ) + b * θ ∈ R θ :=
  add_mem (intCast_mem _ a) (mul_mem (intCast_mem _ b) (theta_mem θ))

lemma mem_R {θ : ℂ} {t c : ℤ} (hθ : θ ^ 2 = t * θ - c) (x : ℂ) :
    x ∈ R θ ↔ ∃ a b : ℤ, x = a + b * θ := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      exact ⟨0, 1, by simp [hy]⟩
    | algebraMap r => exact ⟨r, 0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, b, rfl⟩ := hy
      obtain ⟨a', b', rfl⟩ := hz
      exact ⟨a + a', b + b', by push_cast; ring⟩
    | mul y z _ _ hy hz =>
      obtain ⟨a, b, rfl⟩ := hy
      obtain ⟨a', b', rfl⟩ := hz
      refine ⟨a * a' - c * (b * b'), a * b' + b * a' + t * (b * b'), ?_⟩
      push_cast
      linear_combination (b * b' : ℂ) * hθ
  · rintro ⟨a, b, rfl⟩
    exact lin_mem θ a b

lemma coords {θ : ℂ} (him : θ.im ≠ 0) {a b a' b' : ℤ}
    (h : (a : ℂ) + b * θ = a' + b' * θ) : a = a' ∧ b = b' := by
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp at h1 h2
  have hb : b = b' := by
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd h1 him
  subst hb
  exact ⟨by exact_mod_cast (show (a : ℝ) = a' by linarith), rfl⟩

lemma conj_theta {θ : ℂ} {t c : ℤ} (hθ : θ ^ 2 = t * θ - c) (him : θ.im ≠ 0) :
    (starRingEnd ℂ) θ = t - θ := by
  have h := congrArg (starRingEnd ℂ) hθ
  simp only [map_pow, map_sub, map_mul, map_intCast] at h
  have h0 : ((starRingEnd ℂ) θ - θ) * ((starRingEnd ℂ) θ + θ - t) = 0 := by
    linear_combination h - hθ
  rcases mul_eq_zero.mp h0 with e | e
  · exact absurd (Complex.conj_eq_iff_im.mp (sub_eq_zero.mp e)) him
  · linear_combination e

lemma normSq_lin {θ : ℂ} {t c : ℤ} (hθ : θ ^ 2 = t * θ - c) (him : θ.im ≠ 0) (a b : ℤ) :
    normSq ((a : ℂ) + b * θ) = ((a ^ 2 + t * a * b + c * b ^ 2 : ℤ) : ℝ) := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj]
  simp only [map_add, map_mul, map_intCast, conj_theta hθ him]
  push_cast
  linear_combination (-(b : ℂ) ^ 2) * hθ

/-- The grid `α(ℤ + ℤβ)`. -/
def grid (α β : ℂ) : Set ℂ := {z | ∃ a b : ℤ, z = α * (a + b * β)}

/-- The shape of an ideal: after division by a shortest member it has the basis
`1, (k + θ)/m` with `m ∣ k² + t k + c`, and no `(k + j m + θ)/m` is shorter than `1`. -/
lemma shape {θ : ℂ} {t c : ℤ} (hθ : θ ^ 2 = t * θ - c) (him : θ.im ≠ 0)
    (L : Ideal (R θ)) (hL : L ≠ ⊥) :
    ∃ α : R θ, α ∈ L ∧ (α : ℂ) ≠ 0 ∧ ∃ m k : ℤ, 0 < m ∧ m ∣ k ^ 2 + t * k + c ∧
      (∀ j : ℤ, 1 ≤ normSq ((((k + j * m : ℤ) : ℂ) + θ) / m)) ∧
      Subtype.val '' (L : Set (R θ)) = grid α (((k : ℂ) + θ) / m) := by
  classical
  have hint : ∀ x : R θ, ∃ n : ℕ, normSq (x : ℂ) = n := by
    intro x
    obtain ⟨a, b, h⟩ := (mem_R hθ _).mp x.2
    have h' := normSq_lin hθ him a b
    rw [← h] at h'
    have h0 : (0 : ℤ) ≤ a ^ 2 + t * a * b + c * b ^ 2 := by
      have := normSq_nonneg (x : ℂ)
      rw [h'] at this
      exact_mod_cast this
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    exact ⟨n, by rw [h', hn]; simp⟩
  have hex : ∃ n : ℕ, ∃ x : R θ, x ∈ L ∧ (x : ℂ) ≠ 0 ∧ normSq (x : ℂ) = n := by
    obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
    obtain ⟨n, hn⟩ := hint x
    exact ⟨n, x, hx, by simpa using x0, hn⟩
  obtain ⟨α, αL, α0, αN⟩ := Nat.find_spec hex
  refine ⟨α, αL, α0, ?_⟩
  set N := Nat.find hex with hN
  have Npos : 0 < N := by
    have h := normSq_pos.mpr α0
    rw [αN] at h
    exact_mod_cast h
  have NC : (N : ℂ) ≠ 0 := by exact_mod_cast Npos.ne'
  let P : ℂ → Prop := fun z => ∃ x : R θ, x ∈ L ∧ (x : ℂ) = z * α
  have Padd : ∀ z w, P z → P w → P (z + w) := by
    rintro z w ⟨x, hx, ex⟩ ⟨y, hy, ey⟩
    exact ⟨x + y, add_mem hx hy, by push_cast; rw [ex, ey]; ring⟩
  have Pmul : ∀ r z, r ∈ R θ → P z → P (r * z) := by
    rintro r z hr ⟨x, hx, ex⟩
    exact ⟨⟨r, hr⟩ * x, L.mul_mem_left _ hx, by push_cast; rw [ex]; ring⟩
  have Psub : ∀ z w, P z → P w → P (z - w) := by
    intro z w hz hw
    have := Padd z _ hz (Pmul (-1) w (neg_mem (one_mem _)) hw)
    rwa [neg_one_mul, ← sub_eq_add_neg] at this
  have P1 : P 1 := ⟨α, αL, by simp⟩
  have Pint : ∀ n : ℤ, P n := fun n => by
    simpa using Pmul n 1 (intCast_mem _ n) P1
  have Pθ : P θ := by simpa using Pmul θ 1 (theta_mem θ) P1
  have short : ∀ z, P z → normSq z < 1 → z = 0 := by
    rintro z ⟨x, hx, ex⟩ hz
    by_contra z0
    obtain ⟨n, hn⟩ := hint x
    have x0 : (x : ℂ) ≠ 0 := by rw [ex]; exact mul_ne_zero z0 α0
    have le : N ≤ n := Nat.find_min' hex ⟨x, hx, x0, hn⟩
    have e : (n : ℝ) = normSq z * N := by rw [← hn, ex, map_mul, αN]
    have : (n : ℝ) < N := by
      rw [e]
      have : (0 : ℝ) < N := by exact_mod_cast Npos
      nlinarith
    exact absurd le (not_le.mpr (by exact_mod_cast this))
  have rat : ∀ u : ℤ, P ((u : ℂ) / N) → ∃ n : ℤ, (u : ℂ) / N = n := by
    intro u hu
    refine ⟨⌊(u : ℝ) / N⌋, ?_⟩
    have h := Psub _ _ hu (Pint ⌊(u : ℝ) / N⌋)
    have e : (u : ℂ) / N - (⌊(u : ℝ) / N⌋ : ℂ) = ((Int.fract ((u : ℝ) / N) : ℝ) : ℂ) := by
      rw [Int.fract]
      push_cast
      ring
    have z := short _ h (by
      rw [e, normSq_ofReal]
      have h1 := Int.fract_nonneg ((u : ℝ) / N)
      have h2 := Int.fract_lt_one ((u : ℝ) / N)
      nlinarith)
    exact sub_eq_zero.mp z
  have repr : ∀ z, P z → ∃ u v : ℤ, z = ((u : ℂ) + v * θ) / N := by
    rintro z ⟨x, _, ex⟩
    obtain ⟨a, b, h⟩ := (mem_R hθ _).mp α.2
    have cα : (starRingEnd ℂ) (α : ℂ) ∈ R θ := by
      rw [h]
      simp only [map_add, map_mul, map_intCast, conj_theta hθ him]
      exact add_mem (intCast_mem _ a)
        (mul_mem (intCast_mem _ b) (sub_mem (intCast_mem _ t) (theta_mem θ)))
    obtain ⟨u, v, e⟩ := (mem_R hθ _).mp (mul_mem x.2 cα)
    refine ⟨u, v, ?_⟩
    rw [eq_div_iff NC, ← e, ex, mul_assoc, Complex.mul_conj, αN]
    simp
  let Y : AddSubgroup ℤ :=
    { carrier := {v | ∃ u : ℤ, P (((u : ℂ) + v * θ) / N)}
      zero_mem' := ⟨0, by simpa [P] using (show P 0 by simpa using Pint 0)⟩
      add_mem' := by
        rintro v w ⟨u, hu⟩ ⟨u', hu'⟩
        refine ⟨u + u', ?_⟩
        convert Padd _ _ hu hu' using 1
        push_cast
        ring
      neg_mem' := by
        rintro v ⟨u, hu⟩
        refine ⟨-u, ?_⟩
        convert Pmul (-1) _ (neg_mem (one_mem _)) hu using 1
        push_cast
        ring }
  obtain ⟨g0, hg0⟩ := (IsPrincipalIdealRing.principal (AddSubgroup.toIntSubmodule Y)).principal
  set g : ℤ := |g0| with hg
  have memY : ∀ v, v ∈ Y ↔ g ∣ v := by
    intro v
    change v ∈ AddSubgroup.toIntSubmodule Y ↔ _
    rw [hg0, Ideal.submodule_span_eq, Ideal.mem_span_singleton, hg, abs_dvd]
  have NY : (N : ℤ) ∈ Y := ⟨0, by
    have e : (((0 : ℤ) : ℂ) + ((N : ℤ) : ℂ) * θ) / N = θ := by
      push_cast
      field_simp
      ring
    rw [e]; exact Pθ⟩
  obtain ⟨m, hm⟩ := (memY _).mp NY
  have gpos : 0 < g := by
    refine lt_of_le_of_ne (abs_nonneg _) fun h => ?_
    rw [← h, zero_mul] at hm
    omega
  have mpos : 0 < m := by
    have : (0 : ℤ) < g * m := by rw [← hm]; exact_mod_cast Npos
    exact pos_of_mul_pos_right this gpos.le
  have mC : (m : ℂ) ≠ 0 := by exact_mod_cast mpos.ne'
  have gC : (g : ℂ) ≠ 0 := by exact_mod_cast gpos.ne'
  have NgmC : (N : ℂ) = g * m := by exact_mod_cast hm
  obtain ⟨u0, hu0⟩ := (memY g).mpr dvd_rfl
  have P2 : P (((m * u0 : ℤ) : ℂ) / N) := by
    have h := Psub _ _ (Pmul m _ (intCast_mem _ m) hu0) Pθ
    have e : (m : ℂ) * (((u0 : ℂ) + (g : ℂ) * θ) / N) - θ = ((m * u0 : ℤ) : ℂ) / N := by
      rw [NgmC]
      push_cast
      field_simp
      ring
    rwa [e] at h
  obtain ⟨k, hk⟩ := rat _ P2
  have zk : ((u0 : ℂ) + (g : ℂ) * θ) / N = ((k : ℂ) + θ) / m := by
    rw [← hk, NgmC]
    push_cast
    field_simp
  have Pz : P (((k : ℂ) + θ) / m) := zk ▸ hu0
  refine ⟨m, k, mpos, ?_, ?_, ?_⟩
  · have hr : (k : ℂ) + t - θ ∈ R θ :=
      sub_mem (add_mem (intCast_mem _ k) (intCast_mem _ t)) (theta_mem θ)
    have h := Pmul _ _ hr Pz
    have e : ((k : ℂ) + t - θ) * (((k : ℂ) + θ) / m) =
        (((k ^ 2 + t * k + c) * g : ℤ) : ℂ) / N := by
      rw [NgmC]
      push_cast
      field_simp
      linear_combination -hθ
    rw [e] at h
    obtain ⟨n, hn⟩ := rat _ h
    rw [div_eq_iff NC, NgmC] at hn
    refine ⟨n, ?_⟩
    have : (k ^ 2 + t * k + c) * g = (m * n) * g := by
      have h' : (((k ^ 2 + t * k + c) * g : ℤ) : ℂ) = ((m * n * g : ℤ) : ℂ) := by
        rw [hn]; push_cast; ring
      exact_mod_cast h'
    exact mul_right_cancel₀ gpos.ne' this
  · intro j
    have e : (((k + j * m : ℤ) : ℂ) + θ) / m = ((k : ℂ) + θ) / m + j := by
      push_cast
      field_simp
      ring
    have h : P ((((k + j * m : ℤ) : ℂ) + θ) / m) := by
      rw [e]; exact Padd _ _ Pz (Pint j)
    by_contra lt
    have z := short _ h (not_le.mp lt)
    have := congrArg Complex.im z
    rw [Complex.div_intCast_im] at this
    simp [him, mpos.ne'] at this
  · ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      have Px : P ((x : ℂ) / α) := ⟨x, hx, by field_simp⟩
      obtain ⟨u, v, e⟩ := repr _ Px
      obtain ⟨s, hs⟩ := (memY v).mp ⟨u, e ▸ Px⟩
      have h := Psub _ _ Px (Pmul s _ (intCast_mem _ s) Pz)
      have e2 : (x : ℂ) / α - s * (((k : ℂ) + θ) / m) = ((u - s * u0 : ℤ) : ℂ) / N := by
        rw [e, ← zk, hs]
        push_cast
        ring
      rw [e2] at h
      obtain ⟨a, ha⟩ := rat _ h
      refine ⟨a, s, ?_⟩
      rw [← ha, ← e2]
      field_simp
      ring
    · rintro ⟨a, b, e⟩
      obtain ⟨y, hy, ey⟩ := Padd _ _ (Pint a) (Pmul b _ (intCast_mem _ b) Pz)
      exact ⟨y, hy, by rw [e, ey, mul_comm]⟩

/-! ### The numbers `n² + n + q` -/

/-- `θ = (1 + √(1-4q))/2`. -/
noncomputable def th (q : ℕ) : ℂ := (1 + (Real.sqrt (4 * q - 1) : ℂ) * I) / 2

lemma th_sq {q : ℕ} (hq : 1 ≤ q) : th q ^ 2 = ((1 : ℤ) : ℂ) * th q - ((q : ℤ) : ℂ) := by
  have h : (0 : ℝ) ≤ 4 * q - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have s : ((Real.sqrt (4 * q - 1) : ℝ) : ℂ) ^ 2 = 4 * q - 1 := by
    rw [← ofReal_pow, Real.sq_sqrt h]
    push_cast
    ring
  unfold th
  push_cast
  linear_combination (I ^ 2 / 4) * s + ((4 * q - 1) / 4 : ℂ) * I_sq

lemma th_im {q : ℕ} (hq : 1 ≤ q) : (th q).im ≠ 0 := by
  have h : (0 : ℝ) < 4 * q - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have := Real.sqrt_pos.mpr h
  have e : (th q).im = Real.sqrt (4 * q - 1) / 2 := by
    simp [th]
  rw [e]
  positivity

/-- If the first few numbers are prime then every ideal of `ℤ[θ]` is principal. -/
lemma principal_of_few {q : ℕ} (hq : 2 ≤ q)
    (few : ∀ k : ℕ, 3 * (k + 1) ^ 2 ≤ 4 * q - 1 → (k ^ 2 + k + q).Prime) :
    IsPrincipalIdealRing (R (th q)) := by
  have hθ := th_sq (q := q) (by omega)
  have him := th_im (q := q) (by omega)
  constructor
  intro L
  by_cases hL : L = ⊥
  · subst hL; exact bot_isPrincipal
  obtain ⟨α, _, _, m, k, mpos, mdvd, long, img⟩ := shape hθ him L hL
  have mem : ∀ x : R (th q), x ∈ L ↔
      ∃ a b : ℤ, (x : ℂ) = α * (a + b * (((k : ℂ) + th q) / m)) := by
    intro x
    change _ ↔ (x : ℂ) ∈ grid α (((k : ℂ) + th q) / m)
    rw [← img]
    exact (Subtype.val_injective.mem_set_image (s := (L : Set (R (th q))))).symm
  have mC : (m : ℂ) ≠ 0 := by exact_mod_cast mpos.ne'
  have mR : (0 : ℝ) < m := by exact_mod_cast mpos
  have hm : 3 * m ^ 2 ≤ 4 * (q : ℤ) - 1 := by
    set j : ℤ := -((2 * k + 1 + m) / (2 * m)) with hj
    set k' := k + j * m with hk'
    have bnd : -m ≤ 2 * k' + 1 ∧ 2 * k' + 1 ≤ m := by
      have h1 := Int.emod_nonneg (2 * k + 1 + m) (show 2 * m ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos (2 * k + 1 + m) (show 0 < 2 * m by omega)
      have h3 := Int.emod_add_mul_ediv (2 * k + 1 + m) (2 * m)
      have e : 2 * k' + 1 = (2 * k + 1 + m) % (2 * m) - m := by
        rw [hk', hj]; linear_combination -h3
      omega
    have h := long j
    rw [← hk'] at h
    have e : (((k' : ℤ) : ℂ) + th q) / m = (((k' : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * th q) / m := by
      simp
    rw [e, map_div₀, normSq_lin hθ him, normSq_intCast,
      le_div_iff₀ (by positivity), one_mul] at h
    have h' : m * m ≤ k' ^ 2 + 1 * k' * 1 + (q : ℤ) * 1 ^ 2 := by exact_mod_cast h
    have sq : (2 * k' + 1) ^ 2 ≤ m ^ 2 := sq_le_sq' bnd.1 bnd.2
    nlinarith
  have mq : m < q := by
    have q2 : (2 : ℤ) ≤ q := by exact_mod_cast hq
    by_contra h
    push Not at h
    have : (q : ℤ) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by omega) h 2
    nlinarith
  have m1 : m = 1 := by
    set r := k % m with hr
    have r0 : 0 ≤ r := Int.emod_nonneg _ mpos.ne'
    have rm : r < m := Int.emod_lt_of_pos _ mpos
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le r0
    have pr := few n (by
      have : (n : ℤ) + 1 ≤ m := by omega
      have : ((n : ℤ) + 1) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by omega) this 2
      have h : 3 * ((n : ℤ) + 1) ^ 2 ≤ 4 * q - 1 := by omega
      have h' : ((3 * (n + 1) ^ 2 + 1 : ℕ) : ℤ) ≤ ((4 * q : ℕ) : ℤ) := by push_cast; omega
      have := Int.ofNat_le.mp h'
      omega)
    have dv : m ∣ r ^ 2 + 1 * r + q := by
      have d : m ∣ r - k := by
        refine ⟨-(k / m), ?_⟩
        have := Int.emod_add_mul_ediv k m
        rw [hr]; linear_combination this
      have e : r ^ 2 + 1 * r + q = (k ^ 2 + 1 * k + q) + (r - k) * (r + k + 1) := by ring
      rw [e]
      exact dvd_add mdvd (d.mul_right _)
    have dvn : m.toNat ∣ n ^ 2 + n + q := by
      have h : ((m.toNat : ℕ) : ℤ) ∣ ((n ^ 2 + n + q : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg mpos.le]
        push_cast
        rw [hn] at dv
        simpa using dv
      exact Int.natCast_dvd_natCast.mp h
    rcases (Nat.dvd_prime pr).mp dvn with h | h
    · omega
    · have : q ≤ m.toNat := h ▸ Nat.le_add_left _ _
      omega
  refine ⟨α, ?_⟩
  ext x
  rw [mem, Ideal.submodule_span_eq, Ideal.mem_span_singleton]
  subst m1
  constructor
  · rintro ⟨a, b, e⟩
    have hy : (a : ℂ) + b * (((k : ℂ) + th q) / ((1 : ℤ) : ℂ)) ∈ R (th q) := by
      simp only [Int.cast_one, div_one]
      exact add_mem (intCast_mem _ a)
        (mul_mem (intCast_mem _ b) (add_mem (intCast_mem _ k) (theta_mem _)))
    exact ⟨⟨_, hy⟩, Subtype.ext (by rw [e]; rfl)⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨a, b, h⟩ := (mem_R hθ _).mp y.2
    refine ⟨a - b * k, b, ?_⟩
    push_cast
    rw [h]
    ring

/-- If `ℤ[θ]` is a unique factorisation domain then all numbers of the row are prime. -/
lemma row_of_ufd {q : ℕ} (hq : 2 ≤ q) [UniqueFactorizationMonoid (R (th q))] :
    ∀ n : ℕ, n ≤ q - 2 → (n ^ 2 + n + q).Prime := by
  intro n hn
  have hθ := th_sq (q := q) (by omega)
  have him := th_im (q := q) (by omega)
  by_contra comp
  set M := n ^ 2 + n + q with hM
  have M2 : 2 ≤ M := by omega
  set p := M.minFac with hp
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have p2 := pp.two_le
  have psq : p ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega) comp
  have pq : p < q := by
    by_contra h
    push Not at h
    have h1 : q ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h 2
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
    have h2 : n ≤ r := by omega
    have h3 : n ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left h2 2
    nlinarith
  have irr : Irreducible ((p : ℕ) : R (th q)) := by
    have nrm : ∀ y : R (th q), ∃ a b : ℤ, (y : ℂ) = a + b * th q ∧
        normSq (y : ℂ) = ((a ^ 2 + 1 * a * b + q * b ^ 2 : ℤ) : ℝ) := by
      intro y
      obtain ⟨a, b, h⟩ := (mem_R hθ _).mp y.2
      exact ⟨a, b, h, by rw [h, normSq_lin hθ him]⟩
    have unit_of : ∀ y : R (th q), normSq (y : ℂ) = 1 → IsUnit y := by
      intro y hy
      obtain ⟨a, b, h⟩ := (mem_R hθ _).mp y.2
      have cy : (starRingEnd ℂ) (y : ℂ) ∈ R (th q) := by
        rw [h]
        simp only [map_add, map_mul, map_intCast, conj_theta hθ him]
        exact add_mem (intCast_mem _ a)
          (mul_mem (intCast_mem _ b) (sub_mem (intCast_mem _ 1) (theta_mem _)))
      refine IsUnit.of_mul_eq_one ⟨_, cy⟩ (Subtype.ext ?_)
      push_cast
      rw [Complex.mul_conj, hy, ofReal_one]
    refine ⟨fun h => ?_, fun y z hyz => ?_⟩
    · obtain ⟨w, hw⟩ := h.exists_right_inv
      have hw' := congrArg (fun v : R (th q) => (v : ℂ)) hw
      push_cast at hw'
      obtain ⟨a, b, e, _⟩ := nrm w
      rw [e] at hw'
      have := coords him (a := p * a) (b := p * b) (a' := 1) (b' := 0)
        (by push_cast; linear_combination hw')
      have h1 : (p : ℤ) ∣ 1 := ⟨a, this.1.symm⟩
      have := Int.le_of_dvd one_pos h1
      omega
    · obtain ⟨a, b, _, hy⟩ := nrm y
      obtain ⟨c, d, _, hz⟩ := nrm z
      have h := congrArg (fun v : R (th q) => normSq (v : ℂ)) hyz
      push_cast at h
      rw [map_mul, normSq_natCast, hy, hz] at h
      set A : ℤ := a ^ 2 + 1 * a * b + q * b ^ 2 with hA
      set B : ℤ := c ^ 2 + 1 * c * d + q * d ^ 2 with hB
      have hAB : (p : ℤ) * p = A * B := by exact_mod_cast h
      have A0 : 0 ≤ A := by
        have := normSq_nonneg (y : ℂ)
        rw [hy] at this
        exact_mod_cast this
      have Ane : A ≠ p := by
        intro e
        have four : 4 * (p : ℤ) = (2 * a + b) ^ 2 + (4 * q - 1) * b ^ 2 := by
          rw [← e, hA]; ring
        by_cases b0 : b = 0
        · have e' : (p : ℤ) = a ^ 2 := by rw [← e, hA, b0]; ring
          have e'' : p = a.natAbs ^ 2 := by
            have := congrArg Int.natAbs e'
            simpa [Int.natAbs_pow] using this
          have := pp
          rw [e''] at this
          exact Nat.Prime.not_prime_pow le_rfl this
        · have : 1 ≤ b ^ 2 := by
            have := sq_pos_of_ne_zero b0
            omega
          have pq' : (p : ℤ) + 1 ≤ q := by exact_mod_cast pq
          have q2 : (2 : ℤ) ≤ q := by exact_mod_cast hq
          have : (4 * (q : ℤ) - 1) * 1 ≤ (4 * q - 1) * b ^ 2 :=
            mul_le_mul_of_nonneg_left this (by omega)
          have := sq_nonneg (2 * a + b)
          omega
      have hAdvd : A.toNat ∣ p ^ 2 := by
        have h' : ((A.toNat : ℕ) : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg A0]
          push_cast
          exact ⟨B, by rw [sq]; exact hAB⟩
        exact Int.natCast_dvd_natCast.mp h'
      obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow pp).mp hAdvd
      have eA : A = (p : ℤ) ^ i := by
        rw [← Int.toNat_of_nonneg A0, e]; push_cast; rfl
      have p0 : (p : ℤ) ≠ 0 := by have := pp.ne_zero; exact_mod_cast this
      interval_cases i
      · left
        apply unit_of
        rw [hy, eA]; simp
      · exact absurd (by simpa using eA) Ane
      · right
        apply unit_of
        have : B = 1 := by
          have h2 : (p : ℤ) ^ 2 * 1 = (p : ℤ) ^ 2 * B := by
            rw [mul_one]
            conv_rhs => rw [← eA]
            rw [sq]; exact hAB
          exact (mul_left_cancel₀ (pow_ne_zero 2 p0) h2).symm
        rw [hz, this]; simp
  have pr : Prime ((p : ℕ) : R (th q)) := UniqueFactorizationMonoid.irreducible_iff_prime.mp irr
  let u : R (th q) := ⟨((n : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * th q, lin_mem _ _ _⟩
  let v : R (th q) := ⟨((n + 1 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * th q, lin_mem _ _ _⟩
  have uv : u * v = (M : R (th q)) := by
    apply Subtype.ext
    push_cast [u, v, hM]
    have := hθ
    push_cast at this
    linear_combination -this
  have dv : ((p : ℕ) : R (th q)) ∣ u * v := by
    rw [uv]
    exact Nat.cast_dvd_cast (Nat.minFac_dvd M)
  have no : ∀ (w : R (th q)) (a b : ℤ), (w : ℂ) = a + b * th q → b.natAbs = 1 →
      ¬ ((p : ℕ) : R (th q)) ∣ w := by
    rintro w a b hw hb ⟨z, hz⟩
    obtain ⟨c, d, e⟩ := (mem_R hθ _).mp z.2
    have h := congrArg (fun v : R (th q) => (v : ℂ)) hz
    push_cast at h
    rw [hw, e] at h
    have := coords him (a := a) (b := b) (a' := p * c) (b' := p * d)
      (by push_cast; linear_combination h)
    have h1 : (p : ℤ) ∣ b := ⟨d, this.2⟩
    have := Int.natAbs_dvd_natAbs.mpr h1
    rw [hb, Int.natAbs_natCast] at this
    have := Nat.le_of_dvd one_pos this
    omega
  rcases pr.dvd_or_dvd dv with h | h
  · exact no u n 1 rfl rfl h
  · exact no v (n + 1) (-1) rfl rfl h

/-- The only units of `ℤ[θ]` are `1` and `-1`. -/
lemma units_th {q : ℕ} (hq : 2 ≤ q) (u : (R (th q))ˣ) : u = 1 ∨ u = -1 := by
  have hθ := th_sq (q := q) (by omega)
  have him := th_im (q := q) (by omega)
  obtain ⟨a, b, ha⟩ := (mem_R hθ _).mp (u : R (th q)).2
  obtain ⟨c, d, hc⟩ := (mem_R hθ _).mp ((u⁻¹ : (R (th q))ˣ) : R (th q)).2
  have h1 : ((u : R (th q)) : ℂ) * (((u⁻¹ : (R (th q))ˣ) : R (th q)) : ℂ) = 1 := by
    rw [← MulMemClass.coe_mul, Units.mul_inv]; rfl
  have h2 := congrArg normSq h1
  rw [map_mul, map_one, ha, hc, normSq_lin hθ him, normSq_lin hθ him] at h2
  have h3 : (a ^ 2 + 1 * a * b + (q : ℤ) * b ^ 2) * (c ^ 2 + 1 * c * d + (q : ℤ) * d ^ 2) = 1 := by
    exact_mod_cast h2
  have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have pos : 0 ≤ a ^ 2 + 1 * a * b + (q : ℤ) * b ^ 2 := by
    nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  have n1 := Int.eq_one_of_mul_eq_one_right pos h3
  have b0 : b = 0 := by
    by_contra c0
    have hb : 0 < b ^ 2 := sq_pos_of_ne_zero c0
    nlinarith [sq_nonneg (2 * a + b)]
  subst b0
  have a1 : a ^ 2 = 1 := by
    have e : a ^ 2 + 1 * a * 0 + (q : ℤ) * 0 ^ 2 = a ^ 2 := by ring
    rw [e] at n1
    exact n1
  rcases sq_eq_one_iff.mp a1 with rfl | rfl
  · left
    apply Units.ext
    apply Subtype.ext
    rw [ha]; simp
  · right
    apply Units.ext
    apply Subtype.ext
    rw [ha]; simp

/-- primes-in-a-row -/
theorem primesInARow (q : ℕ) (hq : 2 ≤ q) :
    ((∀ n : ℕ, n ≤ q - 2 → (n ^ 2 + n + q).Prime) ↔
      UniqueFactorizationMonoid (Algebra.adjoin ℤ {th q})) ∧
    ((∀ n : ℕ, n ≤ q - 2 → (n ^ 2 + n + q).Prime) →
      IsPrincipalIdealRing (Algebra.adjoin ℤ {th q})) ∧
    (∀ u : (Algebra.adjoin ℤ {th q})ˣ, u = 1 ∨ u = -1) := by
  have pid : (∀ n : ℕ, n ≤ q - 2 → (n ^ 2 + n + q).Prime) →
      IsPrincipalIdealRing (R (th q)) := by
    intro h
    refine principal_of_few hq fun k hk => h k ?_
    have : k + 2 ≤ q := by
      by_contra c
      have h1 : q ≤ k + 1 := by omega
      have h2 : q * q ≤ (k + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
      have h3 : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
      omega
    omega
  refine ⟨⟨fun h => ?_, fun _ => row_of_ufd hq⟩, pid, units_th hq⟩
  have := pid h
  infer_instance

/-- The definition of `θ` in the text: it is a square root formula for `1 - 4q`. -/
lemma th_formula {q : ℕ} (hq : 1 ≤ q) : (2 * th q - 1) ^ 2 = 1 - 4 * (q : ℂ) := by
  have h := th_sq hq
  push_cast at h
  linear_combination 4 * h

/-- few-are-enough -/
theorem fewAreEnough (q : ℕ) (hq : 2 ≤ q) :
    ((∀ k : ℕ, 3 * (k + 1) ^ 2 ≤ 4 * q - 1 → (k ^ 2 + k + q).Prime) →
      ∀ n : ℕ, n ≤ q - 2 → (n ^ 2 + n + q).Prime) ∧
    (3 * 4 ^ 2 ≤ 4 * q - 1 ↔ 13 ≤ q) ∧
    (3 < {k : ℕ | 3 * (k + 1) ^ 2 ≤ 4 * q - 1}.ncard ↔ 13 ≤ q) := by
  refine ⟨fun few => ?_, by omega, ?_⟩
  · have := principal_of_few hq few
    exact row_of_ufd hq
  · have fin : {k : ℕ | 3 * (k + 1) ^ 2 ≤ 4 * q - 1}.Finite := by
      refine (Set.finite_Iio (4 * q)).subset fun k (hk : 3 * (k + 1) ^ 2 ≤ 4 * q - 1) => ?_
      have : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
      change k < 4 * q
      omega
    constructor
    · intro h
      by_contra c
      have sub : {k : ℕ | 3 * (k + 1) ^ 2 ≤ 4 * q - 1} ⊆ Set.Iio 3 := by
        intro k (hk : 3 * (k + 1) ^ 2 ≤ 4 * q - 1)
        change k < 3
        by_contra c'
        have : (3 + 1) ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have := Set.ncard_le_ncard sub (Set.finite_Iio 3)
      simp at this
      omega
    · intro h
      have sub : Set.Iio 4 ⊆ {k : ℕ | 3 * (k + 1) ^ 2 ≤ 4 * q - 1} := by
        intro k (hk : k < 4)
        have : (k + 1) ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        change 3 * (k + 1) ^ 2 ≤ 4 * q - 1
        omega
      have := Set.ncard_le_ncard sub fin
      simp at this
      omega

/-- row-ends -/
theorem rowEnds (q : ℕ) (hq : 2 ≤ q) :
    (q - 1) ^ 2 + (q - 1) + q = q ^ 2 ∧ ¬ ((q - 1) ^ 2 + (q - 1) + q).Prime := by
  have e : (q - 1) ^ 2 + (q - 1) + q = q ^ 2 := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  exact ⟨e, e ▸ Nat.Prime.not_prime_pow le_rfl⟩

/-! ### Nineteen and seven -/

/-- `√-19`. -/
noncomputable def v19 : ℂ := (Real.sqrt 19 : ℂ) * I

lemma v19_sq : v19 ^ 2 = -19 := by
  unfold v19
  rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- nineteen -/
theorem nineteen :
    (18 : ℤ) ^ 2 + 19 = 7 ^ 3 ∧
    (¬ ∃ a b : ℤ, (18 : ℂ) + v19 = ((a : ℂ) + b * v19) ^ 3) ∧
    ((3 + v19) / 2) ^ 3 = -18 + v19 := by
  have him : v19.im ≠ 0 := by
    have e : v19.im = Real.sqrt 19 := by simp [v19]
    rw [e]; positivity
  refine ⟨by norm_num, ?_, ?_⟩
  · rintro ⟨a, b, h⟩
    have e : ((a : ℂ) + b * v19) ^ 3 =
        ((a ^ 3 - 57 * a * b ^ 2 : ℤ) : ℂ) + ((3 * a ^ 2 * b - 19 * b ^ 3 : ℤ) : ℂ) * v19 := by
      push_cast
      linear_combination (3 * (a : ℂ) * b ^ 2 + (b : ℂ) ^ 3 * v19) * v19_sq
    rw [e] at h
    have := (coords him (a := 18) (b := 1) (a' := a ^ 3 - 57 * a * b ^ 2)
      (b' := 3 * a ^ 2 * b - 19 * b ^ 3) (by push_cast at h ⊢; linear_combination h)).2
    have hb : b * (3 * a ^ 2 - 19 * b ^ 2) = 1 := by linear_combination -this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at h2
      omega
    · rw [h1] at h2
      have h3 : a ^ 2 = 6 := by omega
      have l : a < 3 := by nlinarith
      have l' : -3 < a := by nlinarith
      interval_cases a <;> omega
  · linear_combination ((v19 + 9) / 8) * v19_sq

/-- `√-7`. -/
noncomputable def w7 : ℂ := (Real.sqrt 7 : ℂ) * I

lemma w7_sq : w7 ^ 2 = -7 := by
  unfold w7
  rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- seven-common-factor -/
theorem sevenCommonFactor :
    (1 : ℤ) ^ 2 + 7 = 2 ^ 3 ∧
    ∃ x y : Algebra.adjoin ℤ {(1 + w7) / 2},
      (x : ℂ) = 1 + w7 ∧ (y : ℂ) = 1 - w7 ∧ 2 ∣ x ∧ 2 ∣ y ∧
      ¬ ∃ z : Algebra.adjoin ℤ {(1 + w7) / 2}, z ^ 3 = x := by
  set θ : ℂ := (1 + w7) / 2 with hθdef
  have hθ : θ ^ 2 = ((1 : ℤ) : ℂ) * θ - ((2 : ℤ) : ℂ) := by
    rw [hθdef]
    push_cast
    linear_combination (1 / 4 : ℂ) * w7_sq
  have him : θ.im ≠ 0 := by
    have e : θ.im = Real.sqrt 7 / 2 := by simp [hθdef, w7]
    rw [e]; positivity
  have ex : 1 + w7 = 2 * θ := by rw [hθdef]; ring
  have ey : 1 - w7 = 2 * (1 - θ) := by rw [hθdef]; ring
  have m1 : θ ∈ R θ := theta_mem θ
  have m2 : 1 - θ ∈ R θ := sub_mem (one_mem _) m1
  refine ⟨by norm_num, ⟨2 * θ, mul_mem (ofNat_mem _ 2) m1⟩,
    ⟨2 * (1 - θ), mul_mem (ofNat_mem _ 2) m2⟩, ex.symm, ey.symm,
    ⟨⟨θ, m1⟩, rfl⟩, ⟨⟨1 - θ, m2⟩, rfl⟩, ?_⟩
  rintro ⟨⟨z, hz⟩, h⟩
  have h' : z ^ 3 = 2 * θ := congrArg (fun v : R θ => (v : ℂ)) h
  obtain ⟨a, b, e⟩ := (mem_R hθ _).mp hz
  have cube : ((a : ℂ) + b * θ) ^ 3 =
      ((a ^ 3 - 6 * a * b ^ 2 - 2 * b ^ 3 : ℤ) : ℂ) +
      ((3 * a ^ 2 * b + 3 * a * b ^ 2 - b ^ 3 : ℤ) : ℂ) * θ := by
    have h2 : θ ^ 2 = θ - 2 := by
      have := hθ
      push_cast at this
      linear_combination this
    push_cast
    linear_combination (3 * (a : ℂ) * b ^ 2 + (b : ℂ) ^ 3 * (θ + 1)) * h2
  rw [e, cube] at h'
  obtain ⟨c1, c2⟩ := coords him (a' := 0) (b' := 2)
    (h'.trans (by push_cast; ring))
  have nrm := congrArg normSq h'
  rw [← cube, map_pow, normSq_lin hθ him, map_mul] at nrm
  have n2 : normSq θ = 2 := by
    have := normSq_lin hθ him 0 1
    simpa using this
  rw [n2, normSq_ofNat] at nrm
  have N2 : a ^ 2 + 1 * a * b + 2 * b ^ 2 = 2 := by
    have h3 : (a ^ 2 + 1 * a * b + 2 * b ^ 2) ^ 3 = 2 ^ 3 := by
      have : (((a ^ 2 + 1 * a * b + 2 * b ^ 2) ^ 3 : ℤ) : ℝ) = ((2 ^ 3 : ℤ) : ℝ) := by
        push_cast at nrm ⊢
        linear_combination nrm
      exact_mod_cast this
    exact (Odd.pow_injective (n := 3) (by decide)) h3
  have four : (2 * a + b) ^ 2 + 7 * b ^ 2 = 8 := by linear_combination 4 * N2
  have b1 : b ≤ 1 := by nlinarith [sq_nonneg (2 * a + b)]
  have b2 : -1 ≤ b := by nlinarith [sq_nonneg (2 * a + b)]
  have a1 : a ≤ 2 := by nlinarith
  have a2 : -2 ≤ a := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

/-! ### The even numbers -/

/-- The monoid of `1` and all even positive integers. -/
def E : Submonoid ℕ where
  carrier := {n | n = 1 ∨ (Even n ∧ 0 < n)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | ⟨ea, pa⟩) hb
    · simpa using hb
    · rcases hb with rfl | ⟨_, pb⟩
      · simpa using Or.inr ⟨ea, pa⟩
      · exact Or.inr ⟨ea.mul_right b, Nat.mul_pos pa pb⟩

lemma E_unit (x : E) : IsUnit x ↔ (x : ℕ) = 1 := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    exact Nat.eq_one_of_mul_eq_one_right (congrArg Subtype.val hy)
  · intro h
    have : x = 1 := Subtype.ext h
    simp [this]

lemma E_irr (x : E) : Irreducible x ↔ ∃ u : ℕ, Odd u ∧ (x : ℕ) = 2 * u := by
  constructor
  · intro h
    have x1 : (x : ℕ) ≠ 1 := fun e => h.not_isUnit ((E_unit x).mpr e)
    obtain ⟨ev, pos⟩ := x.2.resolve_left x1
    obtain ⟨u, hu⟩ := even_iff_two_dvd.mp ev
    refine ⟨u, ?_, hu⟩
    by_contra odd
    rw [Nat.not_odd_iff_even] at odd
    have u0 : 0 < u := by omega
    let a : E := ⟨2, Or.inr ⟨even_two, two_pos⟩⟩
    let b : E := ⟨u, Or.inr ⟨odd, u0⟩⟩
    rcases h.isUnit_or_isUnit (a := a) (b := b) (Subtype.ext hu) with k | k
    · rw [E_unit] at k
      exact absurd k (by decide)
    · rw [E_unit] at k
      have k' : u = 1 := k
      rw [k'] at odd
      exact absurd odd (by decide)
  · rintro ⟨u, odd, e⟩
    refine ⟨fun k => ?_, fun a b hab => ?_⟩
    · rw [E_unit] at k
      omega
    · rw [E_unit, E_unit]
      by_contra c
      push Not at c
      obtain ⟨ea, _⟩ := a.2.resolve_left c.1
      obtain ⟨eb, _⟩ := b.2.resolve_left c.2
      have h : (x : ℕ) = a * b := congrArg Subtype.val hab
      obtain ⟨i, hi⟩ := even_iff_two_dvd.mp ea
      obtain ⟨j, hj⟩ := even_iff_two_dvd.mp eb
      have h2 : 2 * u = 2 * (2 * (i * j)) := by
        rw [← e, h, hi, hj]; ring
      have : Even u := ⟨i * j, by omega⟩
      exact (Nat.not_even_iff_odd.mpr odd) this

lemma E_count (f : Multiset E) (hf : ∀ x ∈ f, Irreducible x) :
    ((f.prod : E) : ℕ) ≠ 0 ∧ ((f.prod : E) : ℕ).factorization 2 = f.card := by
  induction f using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨n0, c⟩ := ih fun x hx => hf x (Multiset.mem_cons_of_mem hx)
    obtain ⟨u, odd, e⟩ := (E_irr a).mp (hf a (Multiset.mem_cons_self _ _))
    have u0 : u ≠ 0 := by rcases odd with ⟨k, hk⟩; omega
    have a0 : (a : ℕ) ≠ 0 := by omega
    have fa : (a : ℕ).factorization 2 = 1 := by
      rw [e, Nat.factorization_mul two_ne_zero u0, add_apply,
        Nat.Prime.factorization_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (by
          rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr odd)]
    rw [Multiset.prod_cons, Submonoid.coe_mul, Multiset.card_cons]
    refine ⟨mul_ne_zero a0 n0, ?_⟩
    rw [Nat.factorization_mul a0 n0, add_apply, fa, c, add_comm]

/-- even-world -/
theorem evenWorld :
    (∀ x : E, Irreducible x ↔ ∃ u : ℕ, Odd u ∧ (x : ℕ) = 2 * u) ∧
    (∀ f g : Multiset E, (∀ x ∈ f, Irreducible x) → (∀ x ∈ g, Irreducible x) →
      f.prod = g.prod → f.card = g.card) ∧
    ∃ a b c : E, (a : ℕ) = 2 ∧ (b : ℕ) = 18 ∧ (c : ℕ) = 6 ∧
      Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
      (a * b : ℕ) = 36 ∧ (c * c : ℕ) = 36 ∧ ({a, b} : Multiset E) ≠ {c, c} := by
  refine ⟨E_irr, fun f g hf hg h => ?_, ?_⟩
  · rw [← (E_count f hf).2, ← (E_count g hg).2, h]
  · refine ⟨⟨2, Or.inr ⟨even_two, two_pos⟩⟩, ⟨18, Or.inr ⟨by decide, by decide⟩⟩,
      ⟨6, Or.inr ⟨by decide, by decide⟩⟩, rfl, rfl, rfl,
      (E_irr _).mpr ⟨1, by decide, rfl⟩, (E_irr _).mpr ⟨9, by decide, rfl⟩,
      (E_irr _).mpr ⟨3, by decide, rfl⟩, rfl, rfl, fun h => ?_⟩
    have : (⟨2, Or.inr ⟨even_two, two_pos⟩⟩ : E) ∈ ({⟨6, Or.inr ⟨by decide, by decide⟩⟩,
        ⟨6, Or.inr ⟨by decide, by decide⟩⟩} : Multiset E) := by
      rw [← h]; simp
    simp [Subtype.ext_iff] at this

/-! ### Rulers of length `2^k` -/

/-- `(a, b) ↦ a + b` is a bijection `A × B → {0, …, n-1}`. -/
def Tiles (n : ℕ) (A B : Set ℕ) : Prop :=
  Set.BijOn (fun p : ℕ × ℕ => p.1 + p.2) (A ×ˢ B) (Set.Iio n)

lemma tiles_iff (n : ℕ) (A B : Set ℕ) : Tiles n A B ↔
    (∀ a ∈ A, ∀ b ∈ B, a + b < n) ∧ (∀ m < n, ∃ a ∈ A, ∃ b ∈ B, a + b = m) ∧
    (∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B, a + b = a' + b' → a = a' ∧ b = b') := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a ha b hb => h1 (show (a, b) ∈ A ×ˢ B from ⟨ha, hb⟩), fun m hm => ?_,
      fun a ha b hb a' ha' b' hb' e => ?_⟩
    · obtain ⟨p, ⟨hp1, hp2⟩, e⟩ := h3 hm
      exact ⟨p.1, hp1, p.2, hp2, e⟩
    · have := h2 (show (a, b) ∈ A ×ˢ B from ⟨ha, hb⟩) (show (a', b') ∈ A ×ˢ B from ⟨ha', hb'⟩) e
      exact Prod.ext_iff.mp this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun p hp => h1 _ hp.1 _ hp.2, fun p hp p' hp' e => ?_, fun m hm => ?_⟩
    · exact Prod.ext_iff.mpr (h3 _ hp.1 _ hp.2 _ hp'.1 _ hp'.2 e)
    · obtain ⟨a, ha, b, hb, e⟩ := h2 m hm
      exact ⟨(a, b), ⟨ha, hb⟩, e⟩

lemma tiles_swap {n A B} (h : Tiles n A B) : Tiles n B A := by
  rw [tiles_iff] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun b hb a ha => ?_, fun m hm => ?_, fun b hb a ha b' hb' a' ha' e => ?_⟩
  · rw [add_comm]; exact h1 a ha b hb
  · obtain ⟨a, ha, b, hb, e⟩ := h2 m hm
    exact ⟨b, hb, a, ha, by omega⟩
  · exact (h3 a ha b hb a' ha' b' hb' (by omega)).symm

lemma tiles_zero {n A B} (h : Tiles n A B) (hn : 0 < n) : 0 ∈ A ∧ 0 ∈ B := by
  obtain ⟨a, ha, b, hb, e⟩ := ((tiles_iff _ _ _).mp h).2.1 0 hn
  have a0 : a = 0 := by omega
  have b0 : b = 0 := by omega
  exact ⟨a0 ▸ ha, b0 ▸ hb⟩

/-- The block structure of a ruler: with `1` in `A`, there is `d ≥ 2` dividing `n` such that
`B` consists of multiples of `d` and `A` of whole blocks of length `d`. -/
lemma blocks {n : ℕ} {A B : Set ℕ} (h : Tiles n A B) (hn : 2 ≤ n) (h1 : 1 ∈ A) :
    ∃ d, 2 ≤ d ∧ d ∣ n ∧ (∀ b ∈ B, d ∣ b) ∧ (∀ x, x ∈ A ↔ d * (x / d) ∈ A) := by
  classical
  obtain ⟨z0A, z0B⟩ := tiles_zero h (by omega)
  obtain ⟨lt, cover, uniq⟩ := (tiles_iff _ _ _).mp h
  obtain ⟨d, d2, dn, dB, dsmall⟩ : ∃ d, 2 ≤ d ∧ d ≤ n ∧ (d < n → d ∈ B) ∧
      (∀ b ∈ B, b ≠ 0 → d ≤ b ∧ d ∈ B) := by
    by_cases ex : ∃ b, b ∈ B ∧ b ≠ 0
    · have sp := Nat.find_spec ex
      have db : Nat.find ex < n := by
        have := lt 0 z0A _ sp.1
        omega
      refine ⟨Nat.find ex, ?_, db.le, fun _ => sp.1,
        fun b hb b0 => ⟨Nat.find_min' ex ⟨hb, b0⟩, sp.1⟩⟩
      have n1 : Nat.find ex ≠ 1 := by
        intro e
        have h1B : 1 ∈ B := e ▸ sp.1
        have := uniq 1 h1 0 z0B 0 z0A 1 h1B rfl
        omega
      have := sp.2
      omega
    · exact ⟨n, hn, le_rfl, fun c => absurd c (lt_irrefl _),
        fun b hb b0 => absurd ⟨b, hb, b0⟩ ex⟩
  have low : ∀ r < d, r ∈ A := by
    intro r hr
    obtain ⟨a, ha, b, hb, e⟩ := cover r (by omega)
    by_cases b0 : b = 0
    · have : a = r := by omega
      exact this ▸ ha
    · have := (dsmall b hb b0).1
      omega
  have Q : ∀ j, d * j < n → d * j + d ≤ n ∧ (∀ r, 0 < r → r < d → d * j + r ∉ B) ∧
      (∀ r < d, (d * j + r ∈ A ↔ d * j ∈ A)) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | j0
      · simp only [mul_zero, zero_add]
        refine ⟨dn, fun r r0 rd hr => ?_, fun r hr => ⟨fun _ => z0A, fun _ => low r hr⟩⟩
        have := (dsmall r hr (by omega)).1
        omega
      have djd : d ≤ d * j := Nat.le_mul_of_pos_right d j0
      have prev : ∀ x < d * j, ∀ r, r = x % d →
          d * (x / d) < n ∧ x / d < j ∧ x = d * (x / d) + r ∧ r < d := by
        intro x hx r hr
        have e := Nat.div_add_mod x d
        refine ⟨by omega, Nat.div_lt_of_lt_mul hx, by omega, by rw [hr]; exact Nat.mod_lt _ (by omega)⟩
      have prevB : ∀ b ∈ B, b < d * j → d ∣ b := by
        intro b hb hlt
        obtain ⟨p1, p2, p3, p4⟩ := prev b hlt _ rfl
        by_contra nd
        have r0 : 0 < b % d := Nat.pos_of_ne_zero fun e => nd (Nat.dvd_of_mod_eq_zero e)
        exact (ih _ p2 p1).2.1 _ r0 p4 (p3 ▸ hb)
      obtain ⟨a, ha, b, hb, e⟩ := cover (d * j) hj
      by_cases a_lt : a < d * j
      · by_cases b_lt : b < d * j
        · -- both earlier
          have db := prevB b hb b_lt
          have da : d ∣ a := by
            have : d ∣ a + b := e ▸ dvd_mul_right d j
            exact (Nat.dvd_add_left db).mp this
          have blockA : ∀ r < d, a + r ∈ A := by
            intro r hr
            have q1 : d * (a / d) = a := Nat.mul_div_cancel' da
            have q2 := (ih (a / d) (Nat.div_lt_of_lt_mul a_lt) (by omega)).2.2 r hr
            rw [q1] at q2
            exact q2.mpr ha
          have full : d * j + d ≤ n := by
            have := lt _ (blockA (d - 1) (by omega)) b hb
            omega
          have noA : ∀ r < d, d * j + r ∉ A := by
            intro r hr c
            have := uniq _ c 0 z0B _ (blockA r hr) b hb (by omega)
            omega
          refine ⟨full, fun r r0 rd c => ?_, fun r hr => ?_⟩
          · have := uniq 0 z0A _ c _ (blockA r rd) b hb (by omega)
            omega
          · have h0 := noA 0 (by omega)
            rw [add_zero] at h0
            exact ⟨fun c => absurd c (noA r hr), fun c => absurd c h0⟩
        · -- the number itself is in `B`
          have b_eq : b = d * j := by omega
          rw [b_eq] at hb
          have full : d * j + d ≤ n := by
            have := lt _ (low (d - 1) (by omega)) _ hb
            omega
          have noA : ∀ r < d, d * j + r ∉ A := by
            intro r hr c
            have := uniq _ c 0 z0B r (low r hr) _ hb (by omega)
            omega
          refine ⟨full, fun r r0 rd c => ?_, fun r hr => ?_⟩
          · have := uniq 0 z0A _ c r (low r rd) _ hb (by omega)
            omega
          · have h0 := noA 0 (by omega)
            rw [add_zero] at h0
            exact ⟨fun c => absurd c (noA r hr), fun c => absurd c h0⟩
      · -- the number itself is in `A`
        have a_eq : a = d * j := by omega
        rw [a_eq] at ha
        have dB' : d ∈ B := by
          by_cases dlt : d < n
          · exact dB dlt
          · omega
        have full : d * j + d ≤ n := by
          have := lt _ ha _ dB'
          omega
        have noB : ∀ r, 0 < r → r < d → d * j + r ∉ B := by
          intro r r0 rd c
          have := uniq _ (low (d - r) (by omega)) _ c _ ha d dB' (by omega)
          omega
        refine ⟨full, noB, fun r hr => ⟨fun _ => ha, fun _ => ?_⟩⟩
        rcases Nat.eq_zero_or_pos r with rfl | r0
        · exact ha
        obtain ⟨a', ha', b', hb', e'⟩ := cover (d * j + r) (by omega)
        by_cases b0 : b' = 0
        · have : a' = d * j + r := by omega
          exact this ▸ ha'
        exfalso
        by_cases bl : b' < d * j
        · have db := prevB b' hb' bl
          have dle : d ≤ b' := Nat.le_of_dvd (by omega) db
          obtain ⟨s, hs⟩ := db
          have sj : s < j := Nat.lt_of_mul_lt_mul_left (hs ▸ bl)
          set i := j - s with hi
          have split : d * j = d * i + d * s := by
            rw [← Nat.mul_add]; congr 1; omega
          have a'e : a' = d * i + r := by omega
          have il : i < j := by
            have : s ≠ 0 := fun c => by rw [c, mul_zero] at hs; omega
            omega
          have q2 := (ih i il (by omega)).2.2 r hr
          have ai : d * i ∈ A := q2.mp (a'e ▸ ha')
          have := uniq _ ai b' hb' _ ha 0 z0B (by omega)
          omega
        · by_cases be : b' = d * j
          · have := uniq _ ha 0 z0B 0 z0A b' hb' (by omega)
            omega
          · have := noB (b' - d * j) (by omega) (by omega)
            have e2 : d * j + (b' - d * j) = b' := by omega
            exact this (e2.symm ▸ hb')
  have dvd_n : d ∣ n := by
    by_contra nd
    have m0 : n % d ≠ 0 := fun c => nd (Nat.dvd_of_mod_eq_zero c)
    have e := Nat.div_add_mod n d
    have := (Q (n / d) (by omega)).1
    have := Nat.mod_lt n (show 0 < d by omega)
    omega
  have Aiff : ∀ x, x ∈ A ↔ d * (x / d) ∈ A := by
    intro x
    have e := Nat.div_add_mod x d
    have r := Nat.mod_lt x (show 0 < d by omega)
    by_cases hx : d * (x / d) < n
    · have := (Q _ hx).2.2 _ r
      rwa [e] at this
    · constructor
      · intro c
        have := lt x c 0 z0B
        omega
      · intro c
        have := lt _ c 0 z0B
        omega
  refine ⟨d, d2, dvd_n, fun b hb => ?_, Aiff⟩
  have e := Nat.div_add_mod b d
  have r := Nat.mod_lt b (show 0 < d by omega)
  by_contra nd
  have r0 : 0 < b % d := Nat.pos_of_ne_zero fun c => nd (Nat.dvd_of_mod_eq_zero c)
  have bn : b < n := by
    have := lt 0 z0A b hb
    omega
  exact (Q (b / d) (by omega)).2.1 _ r0 r (e.symm ▸ hb)

/-- Append a lowest binary digit to the first set. -/
def step (p : Set ℕ × Set ℕ) : Set ℕ × Set ℕ := ({x | x / 2 ∈ p.1}, (2 * ·) '' p.2)

lemma step_tiles {n : ℕ} {X Y : Set ℕ} (h : Tiles n X Y) :
    Tiles (2 * n) (step (X, Y)).1 (step (X, Y)).2 := by
  obtain ⟨lt, cover, uniq⟩ := (tiles_iff _ _ _).mp h
  rw [tiles_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro a ha b ⟨y, hy, rfl⟩
    have := lt _ ha y hy
    dsimp only
    omega
  · intro m hm
    obtain ⟨x, hx, y, hy, e⟩ := cover (m / 2) (by omega)
    refine ⟨2 * x + m % 2, ?_, 2 * y, ⟨y, hy, rfl⟩, by omega⟩
    change (2 * x + m % 2) / 2 ∈ X
    have : (2 * x + m % 2) / 2 = x := by omega
    rwa [this]
  · rintro a ha b ⟨y, hy, rfl⟩ a' ha' b' ⟨y', hy', rfl⟩ e
    dsimp only at e ⊢
    obtain ⟨e1, e2⟩ := uniq _ ha y hy _ ha' y' hy' (by omega)
    omega

lemma step_inj : Function.Injective step := by
  rintro ⟨X, Y⟩ ⟨X', Y'⟩ h
  simp only [step, Prod.mk.injEq] at h ⊢
  refine ⟨?_, (Set.image_injective.mpr fun a b (e : 2 * a = 2 * b) => by omega) h.2⟩
  ext x
  have := Set.ext_iff.mp h.1 (2 * x)
  simpa using this

/-- The ordered pairs. -/
def T (k : ℕ) : Set (Set ℕ × Set ℕ) := {p | Tiles (2 ^ k) p.1 p.2}

lemma unstep {k : ℕ} {A B : Set ℕ} (h : Tiles (2 ^ (k + 1)) A B) (h1 : 1 ∈ A) :
    (A, B) ∈ step '' T k := by
  have two : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
  obtain ⟨d, d2, dn, dB, dA⟩ := blocks h two h1
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dn
  have i0 : i ≠ 0 := fun c => by rw [c] at d2; omega
  obtain ⟨e, he⟩ : 2 ∣ 2 ^ i := dvd_pow_self 2 i0
  have Ahalf : ∀ x, x ∈ A ↔ 2 * (x / 2) ∈ A := by
    intro x
    rw [dA x, dA (2 * (x / 2))]
    have : 2 * (x / 2) / 2 ^ i = x / 2 ^ i := by
      rw [he, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      congr 1
      omega
    rw [this]
  have Beven : ∀ b ∈ B, 2 * (b / 2) = b := fun b hb =>
    Nat.mul_div_cancel' (dvd_trans ⟨e, he⟩ (dB b hb))
  have pow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  obtain ⟨lt, cover, uniq⟩ := (tiles_iff _ _ _).mp h
  refine ⟨({x | 2 * x ∈ A}, {y | 2 * y ∈ B}), ?_, ?_⟩
  · change Tiles (2 ^ k) _ _
    rw [tiles_iff]
    refine ⟨fun x hx y hy => ?_, fun m hm => ?_, fun x hx y hy x' hx' y' hy' e => ?_⟩
    · have := lt _ hx _ hy
      omega
    · obtain ⟨a, ha, b, hb, e⟩ := cover (2 * m) (by omega)
      have be := Beven b hb
      have ae : 2 * (a / 2) = a := by omega
      refine ⟨a / 2, ?_, b / 2, ?_, by omega⟩
      · change 2 * (a / 2) ∈ A
        rwa [ae]
      · change 2 * (b / 2) ∈ B
        rwa [be]
    · obtain ⟨e1, e2⟩ := uniq _ hx _ hy _ hx' _ hy' (by omega)
      omega
  · refine Prod.ext ?_ ?_
    · ext x
      exact (Ahalf x).symm
    · ext b
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hb
        refine ⟨b / 2, ?_, Beven b hb⟩
        change 2 * (b / 2) ∈ B
        rwa [Beven b hb]

lemma T_succ (k : ℕ) : T (k + 1) = step '' T k ∪ Prod.swap '' (step '' T k) := by
  ext ⟨A, B⟩
  constructor
  · intro h
    have h : Tiles (2 ^ (k + 1)) A B := h
    have two : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
    obtain ⟨a, ha, b, hb, e⟩ := ((tiles_iff _ _ _).mp h).2.1 1 (by omega)
    rcases (show a = 1 ∨ b = 1 by omega) with rfl | rfl
    · exact Or.inl (unstep h ha)
    · exact Or.inr ⟨(B, A), unstep (tiles_swap h) hb, rfl⟩
  · have pow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    rintro (⟨⟨X, Y⟩, h, e⟩ | ⟨q, ⟨⟨X, Y⟩, h, rfl⟩, e⟩)
    · have := step_tiles h
      rw [e, ← pow] at this
      exact this
    · have := tiles_swap (step_tiles h)
      rw [← pow] at this
      change Tiles (2 ^ (k + 1)) A B
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [Prod.fst_swap, Prod.snd_swap] at e1 e2
      rwa [e1, e2] at this

lemma T_card (k : ℕ) : (T k).Finite ∧ (T k).ncard = 2 ^ k := by
  induction k with
  | zero =>
    have e : T 0 = {({0}, {0})} := by
      ext ⟨A, B⟩
      constructor
      · intro h
        have h : Tiles 1 A B := h
        obtain ⟨a0, b0⟩ := tiles_zero h one_pos
        have lt := ((tiles_iff _ _ _).mp h).1
        rw [Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · ext x
          refine ⟨fun hx => ?_, fun hx => hx ▸ a0⟩
          have := lt x hx 0 b0
          rw [Set.mem_singleton_iff]; omega
        · ext x
          refine ⟨fun hx => ?_, fun hx => hx ▸ b0⟩
          have := lt 0 a0 x hx
          rw [Set.mem_singleton_iff]; omega
      · intro h
        rw [Set.mem_singleton_iff, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        change Tiles 1 _ _
        rw [tiles_iff]
        simp
    simp [e]
  | succ k ih =>
    obtain ⟨fin, card⟩ := ih
    have disj : Disjoint (step '' T k) (Prod.swap '' (step '' T k)) := by
      rw [Set.disjoint_left]
      rintro p ⟨⟨X, Y⟩, h, rfl⟩ ⟨q, ⟨⟨X', Y'⟩, h', rfl⟩, e⟩
      have zX := (tiles_zero (show Tiles (2 ^ k) X Y from h) (by positivity)).1
      have e2 := congrArg Prod.snd e
      simp only [step, Prod.snd_swap] at e2
      have : 1 ∈ (2 * ·) '' Y := by
        rw [← e2]
        change 1 / 2 ∈ X'
        exact (tiles_zero (show Tiles (2 ^ k) X' Y' from h') (by positivity)).1
      obtain ⟨y, _, hy⟩ := this
      dsimp only at hy
      omega
    have f1 := fin.image step
    rw [T_succ]
    refine ⟨f1.union (f1.image _), ?_⟩
    rw [Set.ncard_union_eq disj f1 (f1.image _),
      Set.ncard_image_of_injective _ Prod.swap_injective,
      Set.ncard_image_of_injective _ step_inj, card, pow_succ]
    omega

/-- The numbers whose binary ones are only at places of `S`. -/
def digits (S : Set ℕ) : Set ℕ := {n | ∀ i, n.testBit i = true → i ∈ S}

lemma digits_empty : digits ∅ = {0} := by
  ext n
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.zero_testBit]
    exact Bool.eq_false_iff.mpr fun c => h i c
  · rintro rfl i hi
    simp at hi

lemma digits_half (S : Set ℕ) : {x | x / 2 ∈ digits S} = digits (insert 0 (Nat.succ '' S)) := by
  ext x
  constructor
  · intro h j hj
    cases j with
    | zero => exact Set.mem_insert _ _
    | succ i =>
      rw [Nat.testBit_succ] at hj
      exact Set.mem_insert_of_mem _ ⟨i, h i hj, rfl⟩
  · intro h i hi
    rw [← Nat.testBit_succ] at hi
    rcases h _ hi with c | ⟨j, hj, e⟩
    · omega
    · have : j = i := by omega
      exact this ▸ hj

lemma digits_double (S : Set ℕ) : (2 * ·) '' digits S = digits (Nat.succ '' S) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ j hj
    dsimp only at hj
    cases j with
    | zero =>
      rw [Nat.testBit_zero] at hj
      simp at hj
    | succ i =>
      rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ two_pos] at hj
      exact ⟨i, hy i hj, rfl⟩
  · intro h
    have even : x % 2 = 0 := by
      by_contra c
      have : x.testBit 0 = true := by
        rw [Nat.testBit_zero, decide_eq_true_eq]; omega
      obtain ⟨j, _, e⟩ := h 0 this
      omega
    refine ⟨x / 2, fun i hi => ?_, by dsimp only; omega⟩
    rw [← Nat.testBit_succ] at hi
    obtain ⟨j, hj, e⟩ := h _ hi
    have : j = i := by omega
    exact this ▸ hj

lemma step_digits (S S' : Set ℕ) :
    step (digits S, digits S') = (digits (insert 0 (Nat.succ '' S)), digits (Nat.succ '' S')) := by
  unfold step
  rw [digits_half, digits_double]

lemma compl_step (k : ℕ) (S : Set ℕ) :
    Set.Iio (k + 1) \ insert 0 (Nat.succ '' S) = Nat.succ '' (Set.Iio k \ S) := by
  ext j
  cases j with
  | zero => simp
  | succ i => simp

/-- The ordered pairs, described by the binary places. -/
lemma T_digits (k : ℕ) :
    T k = (fun S => (digits S, digits (Set.Iio k \ S))) '' {S : Set ℕ | S ⊆ Set.Iio k} := by
  induction k with
  | zero =>
    have e : {S : Set ℕ | S ⊆ Set.Iio 0} = {∅} := by
      ext S
      have z : Set.Iio (0 : ℕ) = ∅ := by ext; simp
      simp [Set.subset_empty_iff]
    have t : T 0 = {({0}, {0})} := by
      ext ⟨A, B⟩
      constructor
      · intro h
        have h : Tiles 1 A B := h
        obtain ⟨a0, b0⟩ := tiles_zero h one_pos
        have lt := ((tiles_iff _ _ _).mp h).1
        rw [Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · ext x
          refine ⟨fun hx => ?_, fun hx => hx ▸ a0⟩
          have := lt x hx 0 b0
          rw [Set.mem_singleton_iff]; omega
        · ext x
          refine ⟨fun hx => ?_, fun hx => hx ▸ b0⟩
          have := lt 0 a0 x hx
          rw [Set.mem_singleton_iff]; omega
      · intro h
        rw [Set.mem_singleton_iff, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        change Tiles 1 _ _
        rw [tiles_iff]
        simp
    rw [e, t, Set.image_singleton]
    simp [digits_empty]
  | succ k ih =>
    rw [T_succ, ih]
    have sub : ∀ S ⊆ Set.Iio k, insert 0 (Nat.succ '' S) ⊆ Set.Iio (k + 1) := by
      intro S hS j hj
      rcases hj with rfl | ⟨i, hi, rfl⟩
      · exact Nat.succ_pos k
      · exact Nat.succ_lt_succ (hS hi)
    ext p
    constructor
    · rintro (⟨q, ⟨S, hS, rfl⟩, rfl⟩ | ⟨r, ⟨q, ⟨S, hS, rfl⟩, rfl⟩, rfl⟩)
      · refine ⟨insert 0 (Nat.succ '' S), sub S hS, ?_⟩
        dsimp only
        rw [step_digits, compl_step]
      · refine ⟨Set.Iio (k + 1) \ insert 0 (Nat.succ '' S), Set.sdiff_subset, ?_⟩
        dsimp only
        rw [Set.sdiff_sdiff_cancel_left (sub S hS), step_digits, compl_step, Prod.swap_prod_mk]
    · rintro ⟨U, hU, rfl⟩
      have hU : U ⊆ Set.Iio (k + 1) := hU
      set S : Set ℕ := {i | i + 1 ∈ U} with hSdef
      by_cases h0 : 0 ∈ U
      · left
        have hS : S ⊆ Set.Iio k := fun i hi => Nat.lt_of_succ_lt_succ (hU hi)
        have eU : U = insert 0 (Nat.succ '' S) := by
          ext j
          cases j with
          | zero => simp [h0]
          | succ i => simp [hSdef]
        refine ⟨_, ⟨S, hS, rfl⟩, ?_⟩
        dsimp only
        rw [step_digits, eU, compl_step]
      · right
        have hS : Set.Iio k \ S ⊆ Set.Iio k := Set.sdiff_subset
        have e1 : Set.Iio (k + 1) \ U = insert 0 (Nat.succ '' (Set.Iio k \ S)) := by
          ext j
          cases j with
          | zero => simp [h0]
          | succ i => simp [hSdef]
        have e2 : U = Nat.succ '' S := by
          ext j
          cases j with
          | zero => simp [h0]
          | succ i => simp [hSdef]
        have e3 : Set.Iio k \ (Set.Iio k \ S) = S := by
          apply Set.sdiff_sdiff_cancel_left
          intro i hi
          exact Nat.lt_of_succ_lt_succ (hU hi)
        refine ⟨_, ⟨_, ⟨Set.Iio k \ S, hS, rfl⟩, rfl⟩, ?_⟩
        dsimp only
        rw [step_digits, e3, Prod.swap_prod_mk, e1, ← e2]

/-- row-of-two-power -/
theorem rowOfTwoPower (k : ℕ) (hk : 1 ≤ k) :
    {s : Sym2 (Set ℕ) | ∃ A B : Set ℕ, s = s(A, B) ∧
      Set.BijOn (fun p : ℕ × ℕ => p.1 + p.2) (A ×ˢ B) (Set.Iio (2 ^ k))}.ncard = 2 ^ (k - 1) ∧
    (∀ A B : Set ℕ, Set.BijOn (fun p : ℕ × ℕ => p.1 + p.2) (A ×ˢ B) (Set.Iio (2 ^ k)) ↔
      ∃ S : Set ℕ, S ⊆ Set.Iio k ∧ A = {n | ∀ i, n.testBit i = true → i ∈ S} ∧
        B = {n | ∀ i, n.testBit i = true → i ∈ Set.Iio k \ S}) ∧
    (Set.image2 (· + ·) ({0, 1} : Set ℕ) {0, 1, 2} = Set.Iio (2 ^ 2) ∧
      ¬ Set.BijOn (fun p : ℕ × ℕ => p.1 + p.2) (({0, 1} : Set ℕ) ×ˢ {0, 1, 2})
        (Set.Iio (2 ^ 2))) := by
  have descr : ∀ A B : Set ℕ, Set.BijOn (fun p : ℕ × ℕ => p.1 + p.2) (A ×ˢ B) (Set.Iio (2 ^ k)) ↔
      ∃ S : Set ℕ, S ⊆ Set.Iio k ∧ A = digits S ∧ B = digits (Set.Iio k \ S) := by
    intro A B
    change (A, B) ∈ T k ↔ _
    rw [T_digits]
    constructor
    · rintro ⟨S, hS, e⟩
      exact ⟨S, hS, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
    · rintro ⟨S, hS, rfl, rfl⟩
      exact ⟨S, hS, rfl⟩
  have sumset : Set.image2 (· + ·) ({0, 1} : Set ℕ) {0, 1, 2} = Set.Iio (2 ^ 2) := by
    ext n
    simp only [Set.mem_image2, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Iio]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      omega
    · intro h
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, rfl⟩
      · exact ⟨0, Or.inl rfl, 1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨0, Or.inl rfl, 2, Or.inr (Or.inr rfl), rfl⟩
      · exact ⟨1, Or.inr rfl, 2, Or.inr (Or.inr rfl), rfl⟩
  have notbij : ¬ Set.BijOn (fun p : ℕ × ℕ => p.1 + p.2) (({0, 1} : Set ℕ) ×ˢ {0, 1, 2})
      (Set.Iio (2 ^ 2)) := by
    intro h
    have := h.injOn (x₁ := (0, 1)) (x₂ := (1, 0)) (by simp) (by simp) rfl
    simp at this
  refine ⟨?_, descr, sumset, notbij⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : {s : Sym2 (Set ℕ) | ∃ A B : Set ℕ, s = s(A, B) ∧
      Set.BijOn (fun p : ℕ × ℕ => p.1 + p.2) (A ×ˢ B) (Set.Iio (2 ^ (j + 1)))}
      = (fun p : Set ℕ × Set ℕ => s(p.1, p.2)) '' (step '' T j) := by
    ext s
    constructor
    · rintro ⟨A, B, rfl, h⟩
      have h' : (A, B) ∈ T (j + 1) := h
      rw [T_succ] at h'
      rcases h' with h' | ⟨q, hq, e⟩
      · exact ⟨_, h', rfl⟩
      · refine ⟨q, hq, ?_⟩
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        simp only [Prod.fst_swap, Prod.snd_swap] at e1 e2
        dsimp only
        rw [e1, e2, Sym2.eq_swap]
    · rintro ⟨p, hp, rfl⟩
      have : p ∈ T (j + 1) := by rw [T_succ]; exact Or.inl hp
      exact ⟨p.1, p.2, rfl, this⟩
  have inj : Set.InjOn (fun p : Set ℕ × Set ℕ => s(p.1, p.2)) (step '' T j) := by
    rintro p ⟨⟨X, Y⟩, h, rfl⟩ q ⟨⟨X', Y'⟩, h', rfl⟩ e
    rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, _⟩
    · exact Prod.ext e1 e2
    · exfalso
      have : 1 ∈ (step (X, Y)).1 :=
        (tiles_zero (show Tiles (2 ^ j) X Y from h) (by positivity)).1
      rw [e1] at this
      obtain ⟨y, _, hy⟩ := this
      dsimp only at hy
      omega
  rw [e, inj.ncard_image, Set.ncard_image_of_injective _ step_inj,
    (T_card j).2, Nat.add_sub_cancel]

/-! ### Shapes for `√-6` -/

/-- `√-6`. -/
noncomputable def s6 : ℂ := (Real.sqrt 6 : ℂ) * I

lemma s6_sq : s6 ^ 2 = ((0 : ℤ) : ℂ) * s6 - ((6 : ℤ) : ℂ) := by
  unfold s6
  rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma s6_im : s6.im ≠ 0 := by
  have e : s6.im = Real.sqrt 6 := by simp [s6]
  rw [e]; positivity

lemma n6 (y : R s6) : ∃ a b : ℤ, (y : ℂ) = a + b * s6 ∧
    normSq (y : ℂ) = ((a ^ 2 + 6 * b ^ 2 : ℤ) : ℝ) := by
  obtain ⟨a, b, h⟩ := (mem_R s6_sq _).mp y.2
  exact ⟨a, b, h, by rw [h, normSq_lin s6_sq s6_im]; push_cast; ring⟩

lemma unit6 (y : R s6) (hy : normSq (y : ℂ) = 1) : IsUnit y := by
  obtain ⟨a, b, h⟩ := (mem_R s6_sq _).mp y.2
  have cy : (starRingEnd ℂ) (y : ℂ) ∈ R s6 := by
    rw [h]
    simp only [map_add, map_mul, map_intCast, conj_theta s6_sq s6_im]
    exact add_mem (intCast_mem _ a)
      (mul_mem (intCast_mem _ b) (sub_mem (intCast_mem _ 0) (theta_mem _)))
  refine IsUnit.of_mul_eq_one ⟨_, cy⟩ (Subtype.ext ?_)
  push_cast
  rw [Complex.mul_conj, hy, ofReal_one]

lemma irr6 (x : R s6) (N : ℕ) (hN : normSq (x : ℂ) = N) (N1 : N ≠ 1)
    (h : ∀ d e : ℕ, d * e = N → d = 1 ∨ e = 1 ∨ d = 2 ∨ d = 5) : Irreducible x := by
  have no : ∀ a b : ℤ, a ^ 2 + 6 * b ^ 2 ≠ 2 ∧ a ^ 2 + 6 * b ^ 2 ≠ 5 := by
    intro a b
    have key : a ^ 2 + 6 * b ^ 2 ≤ 5 → b = 0 ∧ -2 ≤ a ∧ a ≤ 2 := by
      intro hh
      have b0 : b = 0 := by
        by_contra c
        have := sq_pos_of_ne_zero c
        nlinarith [sq_nonneg a]
      subst b0
      refine ⟨rfl, by nlinarith, by nlinarith⟩
    constructor <;> intro c <;> obtain ⟨rfl, l, u⟩ := key (by omega) <;>
      interval_cases a <;> omega
  refine ⟨fun u => ?_, fun y z hyz => ?_⟩
  · obtain ⟨w, hw⟩ := u.exists_right_inv
    obtain ⟨a, b, _, hw1⟩ := n6 w
    have h' := congrArg (fun v : R s6 => normSq (v : ℂ)) hw
    push_cast at h'
    rw [map_mul, map_one, hN, hw1] at h'
    have : (N : ℤ) * (a ^ 2 + 6 * b ^ 2) = 1 := by exact_mod_cast h'
    have := Int.eq_one_of_mul_eq_one_right (by positivity) this
    omega
  · obtain ⟨a, b, _, hy⟩ := n6 y
    obtain ⟨c, d, _, hz⟩ := n6 z
    have h' := congrArg (fun v : R s6 => normSq (v : ℂ)) hyz
    push_cast at h'
    rw [map_mul, hN, hy, hz] at h'
    have hi : (N : ℤ) = (a ^ 2 + 6 * b ^ 2) * (c ^ 2 + 6 * d ^ 2) := by exact_mod_cast h'
    obtain ⟨A, hA⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ a ^ 2 + 6 * b ^ 2 by positivity)
    obtain ⟨B, hB⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ c ^ 2 + 6 * d ^ 2 by positivity)
    have hAB : A * B = N := by
      rw [hA, hB] at hi; exact_mod_cast hi.symm
    rcases h A B hAB with e | e | e | e
    · left; apply unit6; rw [hy, hA, e]; simp
    · right; apply unit6; rw [hz, hB, e]; simp
    · exact absurd (by rw [hA, e]; rfl) (no a b).1
    · exact absurd (by rw [hA, e]; rfl) (no a b).2

/-- shapes-minus-six -/
theorem shapesMinusSix :
    (∀ L : Ideal (Algebra.adjoin ℤ {s6}), L ≠ ⊥ →
      ∃ α : ℂ, α ≠ 0 ∧ (Subtype.val '' (L : Set (Algebra.adjoin ℤ {s6})) = grid α s6 ∨
        Subtype.val '' (L : Set (Algebra.adjoin ℤ {s6})) = grid α (s6 / 2))) ∧
    (∀ α β : ℂ, α ≠ 0 → β ≠ 0 → grid α s6 ≠ grid β (s6 / 2)) ∧
    (∃ L : Ideal (Algebra.adjoin ℤ {s6}), L ≠ ⊥ ∧ ∃ α : ℂ, α ≠ 0 ∧
      Subtype.val '' (L : Set (Algebra.adjoin ℤ {s6})) = grid α s6) ∧
    (∃ L : Ideal (Algebra.adjoin ℤ {s6}), L ≠ ⊥ ∧ ∃ α : ℂ, α ≠ 0 ∧
      Subtype.val '' (L : Set (Algebra.adjoin ℤ {s6})) = grid α (s6 / 2)) ∧
    ∃ two five p m : Algebra.adjoin ℤ {s6}, (two : ℂ) = 2 ∧ (five : ℂ) = 5 ∧
      (p : ℂ) = 2 + s6 ∧ (m : ℂ) = 2 - s6 ∧ Irreducible two ∧ Irreducible five ∧
      Irreducible p ∧ Irreducible m ∧
      (10 : Algebra.adjoin ℤ {s6}) = two * five ∧ two * five = p * m ∧
      ¬ Associated two p ∧ ¬ Associated two m ∧
      ¬ UniqueFactorizationMonoid (Algebra.adjoin ℤ {s6}) := by
  have sq : s6 ^ 2 = -6 := by
    have := s6_sq
    push_cast at this
    linear_combination this
  refine ⟨fun L hL => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨α, _, α0, m, k, mpos, mdvd, long, img⟩ := shape s6_sq s6_im L hL
    refine ⟨α, α0, ?_⟩
    have mC : (m : ℂ) ≠ 0 := by exact_mod_cast mpos.ne'
    have mR : (0 : ℝ) < m := by exact_mod_cast mpos
    set j : ℤ := -((2 * k + m) / (2 * m)) with hj
    set k' := k + j * m with hk'
    have bnd : -m ≤ 2 * k' ∧ 2 * k' ≤ m := by
      have h1 := Int.emod_nonneg (2 * k + m) (show 2 * m ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos (2 * k + m) (show 0 < 2 * m by omega)
      have h3 := Int.emod_add_mul_ediv (2 * k + m) (2 * m)
      have e : 2 * k' = (2 * k + m) % (2 * m) - m := by
        rw [hk', hj]; linear_combination -h3
      omega
    have h := long j
    rw [← hk'] at h
    have e : (((k' : ℤ) : ℂ) + s6) / m = (((k' : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * s6) / m := by
      simp
    rw [e, map_div₀, normSq_lin s6_sq s6_im, normSq_intCast,
      le_div_iff₀ (by positivity), one_mul] at h
    have h' : m * m ≤ k' ^ 2 + 0 * k' * 1 + 6 * 1 ^ 2 := by exact_mod_cast h
    have sq' : (2 * k') ^ 2 ≤ m ^ 2 := sq_le_sq' bnd.1 bnd.2
    have m2 : m ≤ 2 := by
      by_contra c
      have : 3 ≤ m := by omega
      nlinarith
    have : m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl
    · left
      rw [img]
      ext z
      constructor
      · rintro ⟨a, b, e⟩
        refine ⟨a + b * k, b, ?_⟩
        rw [e]; push_cast; ring
      · rintro ⟨a, b, e⟩
        refine ⟨a - b * k, b, ?_⟩
        rw [e]; push_cast; ring
    · right
      have : (2 : ℤ) ∣ k := by
        have h2 : (2 : ℤ) ∣ k ^ 2 := by
          obtain ⟨n, hn⟩ := mdvd
          exact ⟨n - 3, by omega⟩
        exact Int.prime_two.dvd_of_dvd_pow h2
      obtain ⟨l, rfl⟩ := this
      rw [img]
      ext z
      constructor
      · rintro ⟨a, b, e⟩
        refine ⟨a + b * l, b, ?_⟩
        rw [e]; push_cast; ring
      · rintro ⟨a, b, e⟩
        refine ⟨a - b * l, b, ?_⟩
        rw [e]; push_cast; ring
  · intro α β α0 β0 h
    set γ := β / α with hγ
    have βγ : β = α * γ := by rw [hγ]; field_simp
    have in1 : ∀ w, w ∈ grid β (s6 / 2) → ∃ a b : ℤ, w = α * (a + b * s6) := by
      intro w hw
      rw [← h] at hw
      exact hw
    have in2 : α ∈ grid β (s6 / 2) := by
      rw [← h]
      exact ⟨1, 0, by simp⟩
    obtain ⟨a, b, e1⟩ := in1 β ⟨1, 0, by simp⟩
    obtain ⟨c, d, e2⟩ := in2
    have g1 : γ = a + b * s6 := by
      apply mul_left_cancel₀ α0
      rw [← βγ, e1]
    have g2 : γ * (c + d * (s6 / 2)) = 1 := by
      apply mul_left_cancel₀ α0
      rw [← mul_assoc, ← βγ, ← e2, mul_one]
    have g3 : γ * (((2 * c : ℤ) : ℂ) + d * s6) = 2 := by
      push_cast
      linear_combination 2 * g2
    have nrm := congrArg normSq g3
    rw [map_mul, g1, normSq_lin s6_sq s6_im, normSq_lin s6_sq s6_im, normSq_ofNat] at nrm
    have hi : (a ^ 2 + 0 * a * b + 6 * b ^ 2) *
        ((2 * c) ^ 2 + 0 * (2 * c) * d + 6 * d ^ 2) = 2 * 2 := by exact_mod_cast nrm
    have hi' : (a ^ 2 + 6 * b ^ 2) * (2 * c ^ 2 + 3 * d ^ 2) = 2 := by
      have : 2 * ((a ^ 2 + 6 * b ^ 2) * (2 * c ^ 2 + 3 * d ^ 2)) = 2 * 2 := by
        rw [← hi]; ring
      omega
    have dv : a ^ 2 + 6 * b ^ 2 ∣ 2 := ⟨_, hi'.symm⟩
    have le := Int.le_of_dvd two_pos dv
    have b0 : b = 0 := by
      by_contra c'
      have := sq_pos_of_ne_zero c'
      nlinarith [sq_nonneg a]
    subst b0
    have l1 : -1 ≤ a := by nlinarith
    have l2 : a ≤ 1 := by nlinarith
    have a0 : a ≠ 0 := by
      rintro rfl
      simp at hi'
    have γ1 : γ = 1 ∨ γ = -1 := by
      have : a = 1 ∨ a = -1 := by omega
      rcases this with rfl | rfl <;> simp [g1]
    obtain ⟨x, y, e⟩ := in1 (β * (s6 / 2)) ⟨0, 1, by simp⟩
    rw [βγ, mul_assoc] at e
    have e' := mul_left_cancel₀ α0 e
    have him := s6_im
    rcases γ1 with g | g <;> rw [g] at e' <;>
    · have := congrArg Complex.im e'
      simp at this
      have h2 : ((2 * y : ℤ) : ℝ) * s6.im = ((1 : ℤ) : ℝ) * s6.im ∨
          ((2 * y : ℤ) : ℝ) * s6.im = ((-1 : ℤ) : ℝ) * s6.im := by
        first
          | left; push_cast; linear_combination (-2 : ℝ) * this
          | right; push_cast; linear_combination (-2 : ℝ) * this
      rcases h2 with h2 | h2 <;>
      · have := Int.cast_injective (mul_right_cancel₀ him h2)
        omega
  · refine ⟨⊤, top_ne_bot, 1, one_ne_zero, ?_⟩
    ext z
    constructor
    · rintro ⟨x, _, rfl⟩
      obtain ⟨a, b, e⟩ := (mem_R s6_sq _).mp x.2
      exact ⟨a, b, by rw [one_mul, e]⟩
    · rintro ⟨a, b, rfl⟩
      rw [one_mul]
      exact ⟨⟨_, lin_mem _ a b⟩, trivial, rfl⟩
  · let two : R s6 := ⟨2, ofNat_mem _ 2⟩
    let s : R s6 := ⟨s6, theta_mem _⟩
    have two0 : two ≠ 0 := fun h => by
      have := congrArg Subtype.val h
      exact two_ne_zero (α := ℂ) this
    refine ⟨Ideal.span {two, s}, fun h => ?_, 2, two_ne_zero, ?_⟩
    · have : two ∈ Ideal.span {two, s} := Ideal.subset_span (Set.mem_insert _ _)
      rw [h, Ideal.mem_bot] at this
      exact two0 this
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp hx
      obtain ⟨a, b, hu⟩ := (mem_R s6_sq _).mp u.2
      obtain ⟨c, d, hv⟩ := (mem_R s6_sq _).mp v.2
      refine ⟨a - 3 * d, 2 * b + c, ?_⟩
      rw [← e]
      have := s6_sq
      push_cast [two, s, hu, hv] at this ⊢
      linear_combination (d : ℂ) * this
    · rintro ⟨a, b, rfl⟩
      refine ⟨⟨_, lin_mem _ a 0⟩ * two + ⟨_, lin_mem _ b 0⟩ * s,
        Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩, ?_⟩
      push_cast [two, s]
      ring
  · let two : R s6 := ⟨2, ofNat_mem _ 2⟩
    let five : R s6 := ⟨5, ofNat_mem _ 5⟩
    let p : R s6 := ⟨((2 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * s6, lin_mem _ _ _⟩
    let m : R s6 := ⟨((2 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * s6, lin_mem _ _ _⟩
    have h10 : ∀ d e : ℕ, d * e = 10 → d = 1 ∨ e = 1 ∨ d = 2 ∨ d = 5 := by
      intro d e h
      have : d ∣ 10 := ⟨e, h.symm⟩
      have := Nat.le_of_dvd (by norm_num) this
      interval_cases d <;> omega
    have na : ∀ (z : R s6) (e : ℤ), (z : ℂ) = ((2 : ℤ) : ℂ) + (e : ℂ) * s6 →
        e = 1 ∨ e = -1 → ¬ Associated two z := by
      rintro z e hz he ⟨u, hu⟩
      obtain ⟨a, b, h⟩ := (mem_R s6_sq _).mp (u : R s6).2
      have h' := congrArg Subtype.val hu
      rw [MulMemClass.coe_mul, h, hz] at h'
      change (2 : ℂ) * ((a : ℂ) + (b : ℂ) * s6) = ((2 : ℤ) : ℂ) + (e : ℂ) * s6 at h'
      have h'' : ((2 * a : ℤ) : ℂ) + ((2 * b : ℤ) : ℂ) * s6 = ((2 : ℤ) : ℂ) + (e : ℂ) * s6 := by
        rw [← h']; push_cast; ring
      have := (coords s6_im h'').2
      omega
    have i2 : Irreducible two := by
      refine irr6 two 4 (by simp [two]; norm_num) (by norm_num) fun d e h => ?_
      have : d ∣ 4 := ⟨e, h.symm⟩
      have := Nat.le_of_dvd (by norm_num) this
      interval_cases d <;> omega
    have i5 : Irreducible five := by
      refine irr6 five 25 (by simp [five]; norm_num) (by norm_num) fun d e h => ?_
      have : d ∣ 25 := ⟨e, h.symm⟩
      have := Nat.le_of_dvd (by norm_num) this
      interval_cases d <;> omega
    have ip : Irreducible p := by
      refine irr6 p 10 ?_ (by norm_num) h10
      rw [show (p : ℂ) = ((2 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * s6 from rfl, normSq_lin s6_sq s6_im]
      norm_num
    have im' : Irreducible m := by
      refine irr6 m 10 ?_ (by norm_num) h10
      rw [show (m : ℂ) = ((2 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * s6 from rfl, normSq_lin s6_sq s6_im]
      norm_num
    have prod : two * five = p * m := by
      apply Subtype.ext
      have := s6_sq
      push_cast [two, five, p, m] at this ⊢
      linear_combination this
    have np : ¬ Associated two p := na p 1 rfl (Or.inl rfl)
    have nm : ¬ Associated two m := na m (-1) rfl (Or.inr rfl)
    have nufd : ¬ UniqueFactorizationMonoid (R s6) := by
      intro _
      have pr : Prime two := UniqueFactorizationMonoid.irreducible_iff_prime.mp i2
      rcases pr.dvd_or_dvd (prod ▸ dvd_mul_right two five) with h | h
      · exact np (i2.associated_of_dvd ip h)
      · exact nm (i2.associated_of_dvd im' h)
    refine ⟨two, five, p, m, rfl, rfl, by simp [p], by simp [m, sub_eq_add_neg],
      i2, i5, ip, im', ?_, prod, np, nm, nufd⟩
    apply Subtype.ext
    change (10 : ℂ) = 2 * 5
    norm_num

end Arche.Lessons.Claims.UF3
