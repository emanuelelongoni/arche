import Arche.Lessons.GeoRiemannRoch.RootOrders

/-! `geo.riemann-roch.eg-hyperelliptic`: the holomorphic forms on the surface of `y² = F(x)`, and for
genus two the functions whose only pole is `P_∞`. -/

open Set Module Complex Filter Topology Polynomial
open scoped Manifold
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Hyperelliptic
open Shared Lift Mero Laurent Arche.Lessons.GeoRiemannRoch.Finite Spaces Canonical GenusTwo
  RiemannRoch SquareRoot RootOrders

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

variable {F : ℂ[X]} {x y : Chart X → ℂ → ℂ} {g : ℕ}

/-- Functions or forms with different orders at a point are linearly independent. -/
lemma independent {ι : Type*} {k : ℤ} {s : ι → Chart X → ℂ → ℂ} (hs : ∀ i, s i ∈ Mer X k) (p : X)
    (n : ι → ℤ) (hn : Function.Injective n) (o : ∀ i, ord (s i) p = n i) :
    LinearIndependent ℂ s := by
  classical
  rw [linearIndependent_iff']
  intro T c h i hi
  by_contra ci
  obtain ⟨j, hj, least⟩ := (T.filter fun i => c i ≠ 0).exists_min_image n
    ⟨i, Finset.mem_filter.2 ⟨hi, ci⟩⟩
  rw [Finset.mem_filter] at hj
  have m : ∀ i, MeromorphicAt (s i (ph p)) (pt p) := fun i => (hs i).1.1 _ _ (pt_mem p)
  have e := cf_sum T c (fun i _ => m i) (n j) (a := fun i => s i (ph p)) (p := pt p)
  have z : (fun z => ∑ i ∈ T, c i * s i (ph p) z) = fun _ => 0 := by
    ext z
    have := congrFun (congrFun h (ph p)) z
    simpa [Finset.sum_apply] using this
  rw [z, cf_lt (n := n j + 1) (MeromorphicAt.const 0 _) (by omega) (by
    rw [show (fun _ : ℂ => (0:ℂ)) = 0 from rfl, meromorphicOrderAt_eq_top_iff.2 (by simp)]
    exact le_top), Finset.sum_eq_single_of_mem j hj.1 fun i hi ne => ?_] at e
  · have := (cf_ord (n := n j) (m j) (o j).ge).not.2 (by
      change ¬ _ ≤ ord (s j) p
      rw [o j]; intro l
      have : n j + 1 ≤ n j := by exact_mod_cast l
      omega)
    exact mul_ne_zero hj.2 this e.symm
  · by_cases ci : c i = 0
    · rw [ci, zero_mul]
    · have l := least i (Finset.mem_filter.2 ⟨hi, ci⟩)
      have l : n j < n i := lt_of_le_of_ne l fun k => ne (hn k.symm)
      rw [cf_lt (m i) l (o i).ge, mul_zero]

/-- The power `xᵏ`. -/
def pow (x : Chart X → ℂ → ℂ) : ℕ → Chart X → ℂ → ℂ
  | 0 => one
  | k + 1 => Mero.prod x (pow x k)

lemma dv_one : dv (one : Chart X → ℂ → ℂ) = 0 := by
  ext p
  have := one_ord p
  rw [dv_spec one_mem one_ne] at this; exact_mod_cast this

lemma pow_spec {x : Chart X → ℂ → ℂ} (hx : x ∈ Mer X 0) (x0 : x ≠ 0) (k : ℕ) :
    pow x k ∈ Mer X 0 ∧ pow x k ≠ 0 ∧ ∀ p, dv (pow x k) p = k * dv x p := by
  induction k with
  | zero => exact ⟨one_mem, one_ne, fun p => by simp [pow, dv_one]⟩
  | succ k ih =>
    obtain ⟨a, b, c⟩ := ih
    obtain ⟨d, e⟩ := dv_prod hx a x0 b
    refine ⟨by have := Mero.prod_mem hx a; rwa [add_zero] at this, d, fun p => ?_⟩
    change dv (Mero.prod x (pow x k)) p = _
    rw [e, _root_.add_apply, c]; push_cast; ring

/-- The form `xᵏ dx / y`. -/
def form (x y : Chart X → ℂ → ℂ) (k : ℕ) : Chart X → ℂ → ℂ :=
  Mero.prod (pow x k) (Mero.prod (inv y) (ddx x))

lemma form_spec (R : Root F x y) (dF : F.natDegree = 2 * g + 1) (nd : F.roots.Nodup) (k : ℕ) :
    form x y k ∈ Mer X 1 ∧ form x y k ≠ 0 ∧
      ∀ p, dv (form x y k) p = k * dv x p + (-dv y p + dv (ddx x) p) := by
  have F0 : F ≠ 0 := by rintro rfl; simp at dF
  have y0 := (R.sum F0 nd).1
  obtain ⟨a, b, c⟩ := pow_spec R.memx (degree_ne R.memx R.nc).1 k
  obtain ⟨i1, i2⟩ := dv_inv R.memy y0
  have d0 := (ram_eq R.memx R.nc).1
  have m : Mero.prod (inv y) (ddx x) ∈ Mer X 1 := by
    simpa using Mero.prod_mem (inv_mem R.memy) (ddx_mem R.memx)
  obtain ⟨j1, j2⟩ := dv_prod (inv_mem R.memy) (ddx_mem R.memx) i1 d0
  obtain ⟨l1, l2⟩ := dv_prod a m b j1
  exact ⟨by have := Mero.prod_mem a m; rwa [zero_add] at this, l1, fun p => by
    rw [form, l2, j2, i2, _root_.add_apply, _root_.add_apply, _root_.neg_apply, c]⟩

/-- The divisor of `dx / y`. -/
lemma form_zero (R : Root F x y) (dF : F.natDegree = 2 * g + 1) (nd : F.roots.Nodup) {Q : X}
    (hQ : dv x Q = -2) (off : ∀ p, p ≠ Q → 0 ≤ dv x p) :
    dv (form x y 0) = Finsupp.single Q (2 * g - 2 : ℤ) := by
  classical
  ext p
  rw [(form_spec R dF nd 0).2.2 p, Finsupp.single_apply]
  obtain ⟨a, b, c⟩ := local_orders R dF nd p
  by_cases h : p = Q
  · subst h
    rw [ite_eq_left rfl, (a (by omega)).2.1, (a (by omega)).2.2]; push_cast; ring
  · rw [ite_eq_right h]
    have n := off p h
    by_cases z : F.eval (val x p) = 0
    · rw [(b n z).2.1, (b n z).2.2]; simp
    · rw [(c n z).1, (c n z).2]; simp

/-- The forms `xᵏ dx / y`, `k < g`, are a basis of the holomorphic forms, and their number is the
genus. -/
theorem forms (R : Root F x y) (dF : F.natDegree = 2 * g + 1) (nd : F.roots.Nodup) {Q : X}
    (hQ : dv x Q = -2) (off : ∀ p, p ≠ Q → 0 ≤ dv x p) :
    finrank ℂ (Ω X) = g ∧ (∀ k < g, form x y k ∈ Ω X) ∧
      LinearIndependent ℂ (fun k : Fin g => form x y k) ∧
      Submodule.span ℂ (range fun k : Fin g => form x y k) = Ω X := by
  classical
  have z := form_zero R dF nd hQ off
  have dim : finrank ℂ (Ω X) = g := by
    have := canonical.2 _ (form_spec R dF nd 0).1 (form_spec R dF nd 0).2.1
    rw [z, deg, Finsupp.sum_single_index rfl] at this; omega
  have d : ∀ k p, dv (form x y k) p = k * dv x p + (if p = Q then (2 * g - 2 : ℤ) else 0) := by
    intro k p
    have h := (form_spec R dF nd 0).2.2 p
    rw [z, Finsupp.single_apply] at h
    rw [(form_spec R dF nd k).2.2 p]; push_cast at h; simp only [zero_mul, zero_add] at h; rw [← h]
  have mem : ∀ k < g, form x y k ∈ Ω X := fun k hk => by
    rw [← omega_eq]
    refine ⟨(form_spec R dF nd k).1, fun p => ?_⟩
    rw [dv_spec (form_spec R dF nd k).1 (form_spec R dF nd k).2.1, d]
    have : 0 ≤ k * dv x p + (if p = Q then (2 * g - 2 : ℤ) else 0) := by
      by_cases h : p = Q
      · rw [ite_eq_left h, h, hQ]; omega
      · rw [ite_eq_right h, add_zero]; exact mul_nonneg (by positivity) (off p h)
    rw [_root_.zero_apply, neg_zero]; exact_mod_cast this
  have li : LinearIndependent ℂ (fun k : Fin g => form x y k) :=
    independent (k := 1) (fun k => (form_spec R dF nd k).1) Q (fun k => dv (form x y k) Q)
      (fun a b h => by
        simp only [d, hQ] at h; ext; omega)
      fun k => dv_spec (form_spec R dF nd k).1 (form_spec R dF nd k).2.1 Q
  refine ⟨dim, mem, li, ?_⟩
  have fin : FiniteDimensional ℂ (Ω X) := by
    have := fin_I (0 : X →₀ ℤ)
    rwa [I', neg_zero, omega_eq] at this
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨k, rfl⟩; exact mem k k.2
  · rw [finrank_span_eq_card li, dim, Fintype.card_fin]

/-- For `g = 2` the dimensions `ℓ(nP_∞)`, `n ≤ 6`, and `i(2P_∞)`. A function in `L(4P_∞)` is a
combination of `1, x, x²`, and `y` is in `L(5P_∞)` but not in `L(4P_∞)`. -/
theorem special (R : Root F x y) (dF : F.natDegree = 2 * 2 + 1) (nd : F.roots.Nodup) {Q : X}
    (hQ : dv x Q = -2) (off : ∀ p, p ≠ Q → 0 ≤ dv x p) :
    (∀ n : Fin 7, finrank ℂ (L (Finsupp.single Q (n : ℤ))) = ![1, 1, 2, 2, 3, 4, 5] n) ∧
    finrank ℂ (I' (Finsupp.single Q (2 : ℤ))) = 1 ∧
    L (Finsupp.single Q (4 : ℤ)) = Submodule.span ℂ (range fun k : Fin 3 => pow x k) ∧
    y ∈ L (Finsupp.single Q (5 : ℤ)) ∧ y ∉ L (Finsupp.single Q (4 : ℤ)) := by
  classical
  have dim := (forms R dF nd hQ off).1
  have x0 := (degree_ne R.memx R.nc).1
  have F0 : F ≠ 0 := by rintro rfl; simp at dF
  have y0 := (R.sum F0 nd).1
  have dd : ∀ n : ℤ, deg (Finsupp.single Q n) = n := fun n => by
    rw [deg, Finsupp.sum_single_index rfl]
  obtain ⟨rr, -, low⟩ := riemann_roch X
  have big : ∀ n : ℤ, 3 ≤ n → (finrank ℂ (L (Finsupp.single Q n)) : ℤ) = n - 1 := fun n hn => by
    have := (low (Finsupp.single Q n)).2 (by rw [dd, dim]; push_cast; omega)
    rw [this, dd, dim]; push_cast; ring
  have mono : ∀ m n : ℤ, m ≤ n → L (Finsupp.single Q m) ≤ L (Finsupp.single Q n) :=
    fun m n h s hs => ⟨hs.1, fun p => le_trans (by
      have : -(Finsupp.single Q n p) ≤ -(Finsupp.single Q m p) := by
        rw [Finsupp.single_apply, Finsupp.single_apply]; split_ifs <;> omega
      exact_mod_cast this) (hs.2 p)⟩
  -- membership by the order at `Q`
  have mem : ∀ {s : Chart X → ℂ → ℂ} {n : ℤ}, s ∈ Mer X 0 → s ≠ 0 → -n ≤ dv s Q →
      (∀ p, p ≠ Q → 0 ≤ dv s p) → s ∈ L (Finsupp.single Q n) := fun {s n} h h0 a b =>
    ⟨h, fun p => by
      rw [dv_spec h h0]
      have : -(Finsupp.single Q n p) ≤ dv s p := by
        rw [Finsupp.single_apply]
        split_ifs with k
        · rw [k]; exact a
        · simpa using b p k
      exact_mod_cast this⟩
  have pm : ∀ k : ℕ, pow x k ∈ L (Finsupp.single Q (2 * k : ℤ)) := fun k => by
    obtain ⟨a, b, c⟩ := pow_spec R.memx x0 k
    exact mem a b (by rw [c, hQ]; omega) fun p hp => by
      rw [c]; exact mul_nonneg (by positivity) (off p hp)
  have li : ∀ m : ℕ, LinearIndependent ℂ (fun k : Fin m => pow x k) := fun m =>
    independent (k := 0) (fun k => (pow_spec R.memx x0 k).1) Q (fun k => dv (pow x k) Q)
      (fun a b h => by simp only [(pow_spec R.memx x0 _).2.2, hQ] at h; ext; omega)
      fun k => dv_spec (pow_spec R.memx x0 k).1 (pow_spec R.memx x0 k).2.1 Q
  have sp : ∀ m : ℕ, ∀ n : ℤ, 2 * (m : ℤ) - 2 ≤ n →
      Submodule.span ℂ (range fun k : Fin m => pow x k) ≤ L (Finsupp.single Q n) := fun m n h => by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    exact mono _ _ (by have := k.2; omega) (pm k)
  have low' : ∀ m : ℕ, ∀ n : ℤ, 2 * (m : ℤ) - 2 ≤ n → m ≤ finrank ℂ (L (Finsupp.single Q n)) :=
    fun m n h => by
      have := (rr (Finsupp.single Q n)).1
      have := Submodule.finrank_mono (sp m n h)
      rwa [finrank_span_eq_card (li m), Fintype.card_fin] at this
  have l0 : finrank ℂ (L (Finsupp.single Q (0 : ℤ))) = 1 := by
    rw [Finsupp.single_zero]; exact const_rank
  -- no function has one simple pole
  have l1 : L (Finsupp.single Q (1 : ℤ)) = B 0 (0 : X →₀ ℤ) := by
    refine le_antisymm (fun f hf => ?_) (by simpa using mono 0 1 (by norm_num))
    rw [const_eq]
    by_contra nc
    obtain ⟨f0, pos⟩ := degree_ne hf.1 nc
    have ne := no_degree_one (by omega) hf.1
    have : poles f ≤ Finsupp.single Q 1 := fun p => by
      have h := hf.2 p
      rw [dv_spec hf.1 f0] at h
      have h : -(Finsupp.single Q (1:ℤ) p) ≤ dv f p := by exact_mod_cast h
      have h' : 0 ≤ Finsupp.single Q (1:ℤ) p := by rw [Finsupp.single_apply]; split_ifs <;> norm_num
      simp only [poles, Finsupp.mapRange_apply]; omega
    have := deg_mono this
    rw [dd] at this; rw [GenusTwo.degree] at pos ne; omega
  have l1' : finrank ℂ (L (Finsupp.single Q (1 : ℤ))) = 1 := by rw [l1]; exact const_rank
  have l3 := big 3 (by norm_num)
  have l2 : finrank ℂ (L (Finsupp.single Q (2 : ℤ))) = 2 := by
    have := (rr (Finsupp.single Q (3:ℤ))).1
    have h1 := Submodule.finrank_mono (mono 2 3 (by norm_num))
    have h2 := low' 2 2 (by norm_num)
    omega
  have l4 := big 4 (by norm_num)
  obtain ⟨-, yQ, -⟩ := (local_orders R dF nd Q).1 (by omega)
  have yoff : ∀ p, p ≠ Q → 0 ≤ dv y p := fun p hp => by
    obtain ⟨-, b, c⟩ := local_orders R dF nd p
    by_cases z : F.eval (val x p) = 0
    · rw [(b (off p hp) z).2.1]; norm_num
    · rw [(c (off p hp) z).1]
  refine ⟨fun n => ?_, ?_, ?_, mem R.memy y0 (by rw [yQ]; norm_num) yoff, fun h => ?_⟩
  · have l5 := big 5 (by norm_num)
    have l6 := big 6 (by norm_num)
    fin_cases n
    · exact l0
    · exact l1'
    · exact l2
    · change finrank ℂ (L (Finsupp.single Q (3 : ℤ))) = 2; omega
    · change finrank ℂ (L (Finsupp.single Q (4 : ℤ))) = 3; omega
    · change finrank ℂ (L (Finsupp.single Q (5 : ℤ))) = 4; omega
    · change finrank ℂ (L (Finsupp.single Q (6 : ℤ))) = 5; omega
  · have := (rr (Finsupp.single Q (2:ℤ))).2.2
    rw [l2, dd, dim] at this; push_cast at this; omega
  · have := (rr (Finsupp.single Q (4:ℤ))).1
    refine (Submodule.eq_of_le_of_finrank_eq (sp 3 4 (by norm_num)) ?_).symm
    rw [finrank_span_eq_card (li 3), Fintype.card_fin]; omega
  · have := h.2 Q
    rw [dv_spec R.memy y0, yQ, Finsupp.single_eq_same] at this
    have : -(4:ℤ) ≤ -(2 * ((2:ℕ):ℤ) + 1) := by exact_mod_cast this
    norm_num at this

/-- `geo.riemann-roch.eg-hyperelliptic`. Let `F` have the degree `2g + 1` and only simple zeros, and
let `X` be the compact surface of `y² = F(x)`. -/
theorem hyperelliptic (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] {F : ℂ[X]} {x y : Chart X → ℂ → ℂ} {g : ℕ}
    (R : Root F x y) (dF : F.natDegree = 2 * g + 1) (nd : F.roots.Nodup) :
    ∃ Q : X,
      -- the points and the orders
      (dv x Q = -2 ∧ dv y Q = -(2 * g + 1) ∧ dv (ddx x) Q = -3 ∧ ∀ p, p ≠ Q → 0 ≤ dv x p) ∧
      (∀ a, F.eval a = 0 → ∃! p, p ≠ Q ∧ val x p = a) ∧
      (∀ p, p ≠ Q → F.eval (val x p) = 0 → dv y p = 1 ∧ dv (ddx x) p = 1) ∧
      (∀ p, p ≠ Q → F.eval (val x p) ≠ 0 → dv y p = 0 ∧ dv (ddx x) p = 0) ∧
      -- the forms
      dv (form x y 0) = Finsupp.single Q (2 * g - 2 : ℤ) ∧
      (finrank ℂ (Ω X) = g ∧ (∀ k < g, form x y k ∈ Ω X) ∧
        LinearIndependent ℂ (fun k : Fin g => form x y k) ∧
        Submodule.span ℂ (range fun k : Fin g => form x y k) = Ω X) ∧
      -- genus two
      (g = 2 →
        (∀ n : Fin 7, finrank ℂ (L (Finsupp.single Q (n : ℤ))) = ![1, 1, 2, 2, 3, 4, 5] n) ∧
        finrank ℂ (I' (Finsupp.single Q (2 : ℤ))) = 1 ∧
        L (Finsupp.single Q (4 : ℤ)) = Submodule.span ℂ (range fun k : Fin 3 => pow x k) ∧
        y ∈ L (Finsupp.single Q (5 : ℤ)) ∧ y ∉ L (Finsupp.single Q (4 : ℤ))) := by
  obtain ⟨Q, hQ, off⟩ := infinity R dF nd
  have iff : ∀ p, p ≠ Q ↔ 0 ≤ dv x p := fun p => ⟨off p, by rintro h rfl; omega⟩
  obtain ⟨-, b, c⟩ := (local_orders R dF nd Q).1 (by omega)
  refine ⟨Q, ⟨hQ, b, c, off⟩, fun a ha => ?_, fun p hp z => ((local_orders R dF nd p).2.1 (off p hp) z).2,
    fun p hp => (local_orders R dF nd p).2.2 (off p hp), form_zero R dF nd hQ off,
    forms R dF nd hQ off, ?_⟩
  · simpa only [iff] using branch R dF nd ha
  · rintro rfl; exact special R dF nd hQ off

end Arche.Lessons.GeoRiemannRoch.Hyperelliptic
