import Arche.Lessons.Amenable.Grigorchuk
import Mathlib.Data.Set.Finite.List
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Arche.Lessons.Amenable.IntermediateGrowth

open GrigorchukHalves Grigorchuk Filter Topology
open scoped Classical

noncomputable section

lemma finite_words (n : ℕ) : {g | ∃ w : List L, w.length ≤ n ∧ ev w = g}.Finite :=
  (List.finite_length_le L n).image ev

/-- The products of at most `n` letters. -/
def ball (n : ℕ) : Finset (Equiv.Perm Om) := (finite_words n).toFinset

lemma mem_ball {n g} : g ∈ ball n ↔ ∃ w : List L, w.length ≤ n ∧ ev w = g := by simp [ball]

/-- The growth function. -/
def gam (n : ℕ) : ℕ := (ball n).card

lemma ball_mono {m n : ℕ} (h : m ≤ n) : ball m ⊆ ball n := fun g hg => by
  obtain ⟨w, hw, e⟩ := mem_ball.mp hg
  exact mem_ball.mpr ⟨w, hw.trans h, e⟩

lemma one_ball (n) : 1 ∈ ball n := mem_ball.mpr ⟨[], by simp, rfl⟩

lemma ball_mul {m n g h} (hg : g ∈ ball m) (hh : h ∈ ball n) : g * h ∈ ball (m + n) := by
  obtain ⟨v, hv, rfl⟩ := mem_ball.mp hg
  obtain ⟨w, hw, rfl⟩ := mem_ball.mp hh
  exact mem_ball.mpr ⟨v ++ w, by simp; omega, by simp⟩

lemma ball_inv {n g} (hg : g ∈ ball n) : g⁻¹ ∈ ball n := by
  obtain ⟨v, hv, rfl⟩ := mem_ball.mp hg
  exact mem_ball.mpr ⟨v.reverse, by simpa, ev_reverse v⟩

lemma ball_Gam {n g} (hg : g ∈ ball n) : g ∈ Gam := by
  obtain ⟨v, hv, rfl⟩ := mem_ball.mp hg; exact ev_mem v

lemma Gam_ball {g} (hg : g ∈ Gam) : ∃ n, g ∈ ball n := by
  obtain ⟨w, h⟩ := (mem_iff g).mp hg; exact ⟨_, mem_ball.mpr ⟨w, le_rfl, h⟩⟩

lemma gam_pos (n) : 0 < gam n := Finset.card_pos.mpr ⟨1, one_ball n⟩

/-- The growth function is submultiplicative. -/
lemma gam_add (m n : ℕ) : gam (m + n) ≤ gam m * gam n := by
  have : ball (m + n) ⊆ Finset.image₂ (· * ·) (ball m) (ball n) := by
    intro g hg
    obtain ⟨w, hw, rfl⟩ := mem_ball.mp hg
    exact Finset.mem_image₂.mpr ⟨ev (w.take m), mem_ball.mpr ⟨_, by simp, rfl⟩,
      ev (w.drop m), mem_ball.mpr ⟨_, by simp; omega, rfl⟩, by
        simp [← ev_append]⟩
  exact (Finset.card_le_card this).trans (Finset.card_image₂_le _ _ _)

/-! Step 1: three divisions. -/

/-- The motion keeps the first `k` digits. -/
def Keep (k : ℕ) (g : Equiv.Perm Om) : Prop := ∀ w, ∀ i < k, g w i = w i

lemma keep_pair {k x y} (h : Keep (k+1) (pair (x, y))) : Keep k x ∧ Keep k y :=
  ⟨fun w i hi => h (cons false w) (i+1) (by omega), fun w i hi => h (cons true w) (i+1) (by omega)⟩

/-- One division of an alternating word, with a shortening of both halves by `r` letters. -/
lemma cut {k : ℕ} {v : List L} (hv : Alt v) (hk : Keep (k+1) (ev v)) :
    ∃ X Y r, Alt X ∧ Alt Y ∧ ev v = pair (ev X, ev Y) ∧ Keep k (ev X) ∧ Keep k (ev Y) ∧
      X.length + Y.length + r + v.count .d ≤ v.length + 1 ∧
      v.count .c ≤ X.count .d + Y.count .d + r ∧ v.count .b ≤ X.count .c + Y.count .c + r := by
  have he : Even (v.count .a) := by
    by_contra ho
    have := (digit_odd ho fun _ => true).symm.trans (hk (fun _ => true) 0 (by omega))
    simp at this
  obtain ⟨X, r, eX, hX, lX, dX, cX⟩ := reduce (halves v).1
  obtain ⟨Y, s, eY, hY, lY, dY, cY⟩ := reduce (halves v).2
  have e : ev v = pair (ev X, ev Y) := by rw [ev_even he, eX, eY]; rfl
  obtain ⟨k1, k2⟩ := keep_pair (e ▸ hk)
  have := halves_count v
  have := alt_count v hv
  exact ⟨X, Y, r + s, hX, hY, e, k1, k2, by omega, by omega, by omega⟩

/-- The motion that is given by eight motions on the eighths. -/
def glue (F : Fin 8 → Equiv.Perm Om) : Equiv.Perm Om :=
  pair (pair (pair (F 0, F 1), pair (F 2, F 3)), pair (pair (F 4, F 5), pair (F 6, F 7)))

/-- Step 1: eight parts with three quarters of the length. -/
lemma eighths {n : ℕ} {g} (hg : g ∈ ball n) (hk : Keep 3 g) :
    ∃ (F : Fin 8 → Equiv.Perm Om) (m : Fin 8 → ℕ), g = glue F ∧ (∀ i, F i ∈ ball (m i)) ∧
      4 * ∑ i, m i ≤ 3 * n + 32 := by
  obtain ⟨w, hw, rfl⟩ := mem_ball.mp hg
  obtain ⟨v, r0, e, hv, hr, -, -⟩ := reduce w
  rw [← e] at hk ⊢
  have total := letters v
  have most := (alt_count v hv).2.1
  obtain ⟨X, Y, r, hX, hY, e, kX, kY, l, d, c⟩ := cut hv hk
  obtain ⟨X0, X1, r1, h0, h1, e1, k0, k1, l1, d1, c1⟩ := cut hX kX
  obtain ⟨Y0, Y1, r2, h2, h3, e2, k2, k3, l2, d2, c2⟩ := cut hY kY
  obtain ⟨Z0, Z1, s0, -, -, f0, -, -, m0, -, -⟩ := cut h0 k0
  obtain ⟨Z2, Z3, s1, -, -, f1, -, -, m1, -, -⟩ := cut h1 k1
  obtain ⟨Z4, Z5, s2, -, -, f2, -, -, m2, -, -⟩ := cut h2 k2
  obtain ⟨Z6, Z7, s3, -, -, f3, -, -, m3, -, -⟩ := cut h3 k3
  let W : Fin 8 → List L := ![Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7]
  refine ⟨fun i => ev (W i), fun i => (W i).length, ?_,
    fun i => mem_ball.mpr ⟨_, le_rfl, rfl⟩, ?_⟩
  · rw [e, e1, e2, f0, f1, f2, f3]; rfl
  · have : ∑ i, (W i).length = Z0.length + Z1.length + Z2.length + Z3.length + Z4.length +
        Z5.length + Z6.length + Z7.length := by simp [W, Fin.sum_univ_eight]
    rw [this]
    -- the two bounds of the text and their mean
    have b1 : Z0.length + Z1.length + Z2.length + Z3.length + Z4.length + Z5.length +
      Z6.length + Z7.length + (v.count .b + v.count .c + v.count .d) ≤ v.length + 7 + r := by
      linarith
    have b2 : Z0.length + Z1.length + Z2.length + Z3.length + Z4.length + Z5.length +
      Z6.length + Z7.length + r ≤ v.length + 7 := by
      linarith
    omega

/-! Step 2: slow growth. -/

/-- A subgroup of finite index contains a fixed part of each ball, up to a constant `l`. -/
lemma coset_count (K : Subgroup Gam) [K.FiniteIndex] : ∃ l, ∀ n,
    gam n ≤ K.index * ((ball (n + l)).filter fun g => ∃ h : g ∈ Gam, (⟨g, h⟩ : Gam) ∈ K).card := by
  have := Fintype.ofFinite (Gam ⧸ K)
  let r : Gam ⧸ K → Gam := Quotient.out
  choose f hf using fun q => Gam_ball (r q).2
  refine ⟨Finset.univ.sup f, fun n => ?_⟩
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_product]
  let c : Equiv.Perm Om → Gam ⧸ K := fun g => if h : g ∈ Gam then ((⟨g, h⟩ : Gam) : Gam ⧸ K) else
    ((1 : Gam) : Gam ⧸ K)
  apply Finset.card_le_card_of_injOn (fun g => (c g, (r (c g)).1⁻¹ * g))
  · intro g hg
    have hG := ball_Gam hg
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [add_comm]
      exact ball_mul (ball_inv (ball_mono (Finset.le_sup (Finset.mem_univ _)) (hf _))) hg
    · refine ⟨mul_mem (inv_mem (r (c g)).2) hG, ?_⟩
      have : ((r (c g) : Gam) : Gam ⧸ K) = ((⟨g, hG⟩ : Gam) : Gam ⧸ K) := by
        simp only [c, dite_eq_left hG]
        exact Quotient.out_eq _
      exact QuotientGroup.eq.mp this
  · intro g _ h _ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp e
    simp only at e1 e2
    rw [e1] at e2
    exact mul_left_cancel e2

lemma act_local (n : ℕ) : ∀ l w w', (∀ i ≤ n, w i = w' i) → act l w n = act l w' n := by
  induction n with
  | zero => intro l w w' h; cases l <;> simp [act, h 0]
  | succ n ih =>
    intro l w w' h
    have t := fun l => ih l (tail w) (tail w') (fun i hi => h (i+1) (by omega))
    cases l <;> simp [act, h 0, t, h (n+1)]

lemma local_Gam {g} (hg : g ∈ Gam) (k : ℕ) : ∀ w w', (∀ i < k, w i = w' i) →
    ∀ i < k, g w i = g w' i := by
  obtain ⟨v, rfl⟩ := (mem_iff g).mp hg
  clear hg
  induction v with
  | nil => intro w w' h; simpa using h
  | cons l v ih =>
    intro w w' h i hi
    rw [ev_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact act_local i l _ _ fun j hj => ih w w' h j (by omega)

/-- The subgroup of the elements that keep the first three digits. -/
def K3 : Subgroup Gam where
  carrier := {g | Keep 3 g.1}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := fun h k w i hi => (h _ i hi).trans (k w i hi)
  inv_mem' := fun {g} h w i hi => by
    have := h (g.1⁻¹ w) i hi
    simpa using this.symm

/-- It has finite index: an element acts on the first three digits. -/
instance : K3.FiniteIndex := by
  let put : (Fin 3 → Bool) → Om := fun p i => if h : i < 3 then p ⟨i, h⟩ else false
  let f : Gam → (Fin 3 → Bool) → Fin 3 → Bool := fun g p i => g.1 (put p) i
  have key (g h : Gam) (e : f g = f h) : g⁻¹ * h ∈ K3 := by
    intro w i hi
    let p : Fin 3 → Bool := fun i => w i
    have near : ∀ i < 3, w i = put p i := fun i hi => by simp [put, p, hi]
    have same : ∀ i < 3, h.1 w i = g.1 w i := fun i hi => by
      rw [local_Gam h.2 3 _ _ near i hi, local_Gam g.2 3 _ _ near i hi]
      exact (congrFun (congrFun e p) ⟨i, hi⟩).symm
    have := local_Gam (inv_mem g.2) 3 _ _ same i hi
    simpa using this
  have : Finite (Gam ⧸ K3) := by
    apply Finite.of_injective (fun q : Gam ⧸ K3 => f q.out)
    intro p q e
    rw [← Quotient.out_eq p, ← Quotient.out_eq q]
    exact QuotientGroup.eq.mpr (key _ _ e)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The number of families of eight elements with total length at most `N`. -/
lemma families (N : ℕ) (c s : ℝ) (hs : 0 ≤ s)
    (hb : ∀ m, (gam m : ℝ) ≤ Real.exp (c + s * m)) (T : Finset (Fin 8 → Equiv.Perm Om))
    (hT : ∀ F ∈ T, ∃ m : Fin 8 → ℕ, (∀ i, F i ∈ ball (m i)) ∧ ∑ i, m i ≤ N) :
    (T.card : ℝ) ≤ (N + 1) ^ 8 * Real.exp (8 * c + s * N) := by
  let M := (Fintype.piFinset fun _ : Fin 8 => Finset.range (N + 1)).filter fun m => ∑ i, m i ≤ N
  have sub : T ⊆ M.biUnion fun m => Fintype.piFinset fun i => ball (m i) := by
    intro F hF
    obtain ⟨m, hm, hN⟩ := hT F hF
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      fun i => Finset.mem_range.mpr ?_, hN⟩, Fintype.mem_piFinset.mpr hm⟩
    have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have one : ∀ m ∈ M, ((Fintype.piFinset fun i => ball (m i)).card : ℝ) ≤
      Real.exp (8 * c + s * N) := by
    intro m hm
    rw [Fintype.card_piFinset, Nat.cast_prod]
    calc _ ≤ ∏ i, Real.exp (c + s * m i) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => hb (m i)
      _ = Real.exp (8 * c + s * (∑ i, m i : ℕ)) := by
          rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      _ ≤ _ := by
          have : ((∑ i, m i : ℕ) : ℝ) ≤ N := by exact_mod_cast (Finset.mem_filter.mp hm).2
          exact Real.exp_le_exp.mpr (by nlinarith)
  have hM : (M.card : ℝ) ≤ (N + 1) ^ 8 := by
    have := Finset.card_filter_le (Fintype.piFinset fun _ : Fin 8 => Finset.range (N + 1))
      fun m => ∑ i, m i ≤ N
    rw [Fintype.card_piFinset] at this
    simp at this
    exact_mod_cast this
  calc (T.card : ℝ) ≤ ∑ m ∈ M, ((Fintype.piFinset fun i => ball (m i)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le
    _ ≤ M.card * Real.exp (8 * c + s * N) := by
        rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ one
    _ ≤ _ := by gcongr

lemma subadd : Subadditive fun n => Real.log (gam n) := fun m n => by
  have p (n) : (0 : ℝ) < gam n := by exact_mod_cast gam_pos n
  rw [← Real.log_mul (p m).ne' (p n).ne']
  exact Real.log_le_log (p _) (by exact_mod_cast gam_add m n)

lemma log_nonneg (n) : 0 ≤ Real.log (gam n) := Real.log_nonneg (by exact_mod_cast gam_pos n)

lemma has_lim : Tendsto (fun n : ℕ => Real.log (gam n) / n) atTop (𝓝 subadd.lim) :=
  subadd.tendsto_lim ⟨0, by
    rintro _ ⟨n, rfl⟩; exact div_nonneg (log_nonneg n) (Nat.cast_nonneg n)⟩

lemma log_small (A : ℕ) : Tendsto (fun n : ℕ => Real.log (n + A) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := h1.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat A))
  have h3 : Tendsto (fun n : ℕ => 1 + (A : ℝ) / n) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  have h4 := h2.mul h3
  rw [zero_mul] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, Nat.cast_add]
  field_simp

/-- Step 2: the exponent of growth is at most three quarters of every larger number. -/
lemma shrink {s : ℝ} (hs : subadd.lim < s) : subadd.lim ≤ 3 / 4 * s := by
  have nonneg : 0 ≤ subadd.lim := ge_of_tendsto' has_lim fun n =>
    div_nonneg (log_nonneg n) (Nat.cast_nonneg n)
  have hs0 : 0 ≤ s := nonneg.trans hs.le
  obtain ⟨c, hc⟩ : ∃ c, ∀ m : ℕ, (gam m : ℝ) ≤ Real.exp (c + s * m) := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((has_lim.eventually (gt_mem_nhds hs)).and
      (eventually_ge_atTop 1))
    refine ⟨∑ i ∈ Finset.range M, Real.log (gam i), fun m => ?_⟩
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast gam_pos m)]
    by_cases hm : m < M
    · have := Finset.single_le_sum (f := fun i => Real.log (gam i)) (fun i _ => log_nonneg i)
        (Finset.mem_range.mpr hm)
      have : 0 ≤ s * m := by positivity
      linarith
    · obtain ⟨h1, h2⟩ := hM m (by omega)
      rw [div_lt_iff₀ (by exact_mod_cast h2)] at h1
      have := Finset.sum_nonneg (s := Finset.range M) fun i _ => log_nonneg i
      linarith
  obtain ⟨l, hl⟩ := coset_count K3
  have bound (n : ℕ) : Real.log (gam n) ≤
      (Real.log K3.index + 8 * c + s * (3 / 4 * l + 8)) + 8 * Real.log (n + (l + 9 : ℕ)) +
        3 / 4 * s * n := by
    let N := (3 * (n + l) + 32) / 4
    have hN : (N : ℝ) ≤ 3 / 4 * (n + l) + 8 := by
      have : (4 * N : ℕ) ≤ ((3 * (n + l) + 32 : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_div_le _ _
      push_cast at this; linarith
    let E := (ball (n + l)).filter fun g => ∃ h : g ∈ Gam, (⟨g, h⟩ : Gam) ∈ K3
    have fam (g) (hg : g ∈ E) : ∃ F : Fin 8 → Equiv.Perm Om, g = glue F ∧
        ∃ m : Fin 8 → ℕ, (∀ i, F i ∈ ball (m i)) ∧ ∑ i, m i ≤ N := by
      obtain ⟨hb, _, hk⟩ := Finset.mem_filter.mp hg
      obtain ⟨F, m, e, h1, h2⟩ := eighths hb hk
      exact ⟨F, e, m, h1, by omega⟩
    choose! F hF hm using fam
    have inj : Set.InjOn F E := fun g hg h hh e => by rw [hF g hg, hF h hh, e]
    have cardE := families N c s hs0 hc (E.image F) (by
      intro _ h; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h; exact hm g hg)
    rw [Finset.card_image_of_injOn inj] at cardE
    have hq : (0 : ℝ) < K3.index := by exact_mod_cast Nat.pos_of_ne_zero K3.index_ne_zero_of_finite
    have hN1 : (0 : ℝ) < N + 1 := by positivity
    have all : (gam n : ℝ) ≤ K3.index * ((N + 1) ^ 8 * Real.exp (8 * c + s * N)) :=
      le_trans (by exact_mod_cast hl n) (mul_le_mul_of_nonneg_left cardE hq.le)
    have := Real.log_le_log (by exact_mod_cast gam_pos n) all
    rw [Real.log_mul hq.ne' (by positivity), Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp] at this
    have h1 : Real.log (N + 1) ≤ Real.log (n + (l + 9 : ℕ)) :=
      Real.log_le_log hN1 (by
        push_cast
        have : (0 : ℝ) ≤ n + l := by positivity
        linarith)
    have h2 := mul_le_mul_of_nonneg_left hN hs0
    push_cast at this h1 h2 ⊢
    linarith
  have lim : Tendsto (fun n : ℕ => (Real.log K3.index + 8 * c + s * (3 / 4 * l + 8)) / n +
      8 * (Real.log (n + (l + 9 : ℕ)) / n) + 3 / 4 * s) atTop (𝓝 (0 + 8 * 0 + 3 / 4 * s)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat _).add ((log_small _).const_mul 8)).add_const _
  have := le_of_tendsto_of_tendsto has_lim lim (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn]
    refine (bound n).trans (le_of_eq ?_)
    field_simp)
  linarith

lemma lim_zero : subadd.lim = 0 := by
  have nonneg : 0 ≤ subadd.lim := ge_of_tendsto' has_lim fun n =>
    div_nonneg (log_nonneg n) (Nat.cast_nonneg n)
  have : subadd.lim ≤ 3 / 4 * subadd.lim := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    have := shrink (s := 4 / 3 * t) (by linarith)
    linarith
  linarith

/-- Step 2, part (a). -/
lemma slow : Tendsto (fun n : ℕ => (gam n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have := (Real.continuous_exp.tendsto _).comp has_lim
  rw [lim_zero, Real.exp_zero] at this
  refine this.congr fun n => ?_
  rw [Real.rpow_def_of_pos (by exact_mod_cast gam_pos n)]
  simp [div_eq_mul_inv]

end

end Arche.Lessons.Amenable.IntermediateGrowth
