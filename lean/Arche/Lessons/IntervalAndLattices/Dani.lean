import Arche.Lessons.IntervalAndLattices.Mahler

open Module Matrix Set Filter Submodule
open scoped Topology
noncomputable section
namespace Arche.Lessons.IntervalAndLattices.Dani
open Mahler

/-- The vector of `Λ_t(x)` that belongs to `p` and `q`. -/
def vec (x t : ℝ) (p q : ℤ) : V 2 := !₂[Real.exp t * (q*x-p), Real.exp (-t) * q]

/-- The lattice `Λ_t(x)`. -/
def Lam (x t : ℝ) : Submodule ℤ (V 2) where
  carrier := {v | ∃ p q : ℤ, v = vec x t p q}
  zero_mem' := ⟨0,0,by ext i; fin_cases i <;> simp [vec]⟩
  add_mem' := by
    rintro _ _ ⟨p,q,rfl⟩ ⟨p',q',rfl⟩
    exact ⟨p+p',q+q',by ext i; fin_cases i <;> simp [vec] <;> ring⟩
  smul_mem' := by
    rintro c _ ⟨p,q,rfl⟩
    refine ⟨c*p,c*q,?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ]
    ext i; fin_cases i <;> simp [vec] <;> ring

def Bad (x : ℝ) := ∃ κ > (0:ℝ), ∀ p q : ℤ, 1 ≤ q → κ/q ≤ |q*x-p|

lemma vec_mem (x t : ℝ) (p q : ℤ) : vec x t p q ∈ Lam x t := ⟨p,q,rfl⟩

lemma vec_smul (x t : ℝ) (c p q : ℤ) : vec x t (c*p) (c*q) = (c:ℝ) • vec x t p q := by
  ext i; fin_cases i <;> simp [vec] <;> ring

lemma norm_vec (x t : ℝ) (p q : ℤ) :
    ‖vec x t p q‖^2 = (Real.exp t * (q*x-p))^2 + (Real.exp (-t) * q)^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [vec, Real.norm_eq_abs, sq_abs]
  rfl

lemma ee (t : ℝ) : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp

lemma vec_zero {x t : ℝ} {p q : ℤ} (h : vec x t p q = 0) : p = 0 ∧ q = 0 := by
  have h0 := congrArg (fun v : V 2 => v 0) h
  have h1 := congrArg (fun v : V 2 => v 1) h
  simp only [vec, PiLp.zero_apply] at h0 h1
  have q0 : (q:ℝ) = 0 := (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne'
  have p0 : (q:ℝ)*x-p = 0 := (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
  rw [q0] at p0
  exact ⟨by exact_mod_cast (show (p:ℝ) = 0 by linarith), by exact_mod_cast q0⟩

/-- `Λ_t(x)` is a lattice with the covolume `1`. -/
lemma covol (x t : ℝ) : HasCovol (Lam x t) 1 := by
  let w : Fin 2 → V 2 := ![vec x t 1 0, vec x t 0 1]
  have d : (box w).det = -1 := by
    rw [det_fin_two]
    simp [box, w, vec, ee]
  obtain ⟨li,sp⟩ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.is_basis_iff_det.mpr
    (show IsUnit (_ : ℝ) by rw [← box_det w, d]; exact isUnit_one.neg)
  refine ⟨Basis.mk li sp.ge, ?_, by rw [Basis.coe_mk, d]; simp⟩
  rw [Basis.coe_mk]
  ext v
  rw [mem_span_range_iff_exists_fun]
  have key (p q : ℤ) : p • vec x t 1 0 + q • vec x t 0 1 = vec x t p q := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
    ext i; fin_cases i <;> simp [vec] <;> ring
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c 0,c 1,by rw [Fin.sum_univ_two]; exact key _ _⟩
  · rintro ⟨p,q,rfl⟩
    exact ⟨![p,q],by rw [Fin.sum_univ_two]; exact key _ _⟩

lemma lat (x t : ℝ) : IsLattice (Lam x t) := let ⟨b,hb,_⟩ := covol x t; ⟨b,hb⟩

/-- `Λ_t(x)` is the image of `Λ_0(x)` under the diagonal matrix. -/
lemma flow (x t : ℝ) : (Lam x t : Set (V 2)) =
    (fun v => WithLp.toLp 2 (!![Real.exp t, 0; 0, Real.exp (-t)] *ᵥ v.ofLp)) '' (Lam x 0 : Set (V 2)) := by
  have key (p q : ℤ) : WithLp.toLp 2 (!![Real.exp t, 0; 0, Real.exp (-t)] *ᵥ (vec x 0 p q).ofLp) =
      vec x t p q := by
    ext i; fin_cases i <;> simp [vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ext v
  constructor
  · rintro ⟨p,q,rfl⟩; exact ⟨_,vec_mem x 0 p q,key p q⟩
  · rintro ⟨_,⟨p,q,rfl⟩,rfl⟩; exact ⟨p,q,key p q⟩

/-- Every sequence of times has a subsequence along which the lattices converge. -/
def StayCompact (x : ℝ) := ∀ t : ℕ → ℝ, (∀ k, 0 ≤ t k) →
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ M, IsLattice M ∧ Converges (fun k => Lam x (t (φ k))) M

/-- For times that tend to infinity no subsequence converges. -/
def Leave (x : ℝ) := ∀ t : ℕ → ℝ, (∀ k, 0 ≤ t k) → Tendsto t atTop atTop →
  ∀ φ : ℕ → ℕ, StrictMono φ → ¬∃ M, Converges (fun k => Lam x (t (φ k))) M

/-- Step 1, the first claim. -/
lemma compact_iff (x : ℝ) : StayCompact x ↔ ∃ δ > 0, ∀ t, 0 ≤ t → δ ≤ lam (Lam x t) := by
  have m := (cert 2 (by norm_num) 1 one_pos (Lam x '' Ici 0) (by
    rintro _ ⟨t,_,rfl⟩; exact covol x t)).1
  simp only [forall_mem_image] at m
  refine Iff.trans ?_ m
  constructor
  · intro h L hL
    choose t ht e using hL
    obtain rfl : (fun k => Lam x (t k)) = L := funext e
    exact h t ht
  · intro h t ht
    exact h (fun k => Lam x (t k)) fun k => ⟨t k,ht k,rfl⟩

/-- Step 1, the second claim. -/
lemma escape_iff (x : ℝ) (t : ℕ → ℝ) :
    (∀ φ : ℕ → ℕ, StrictMono φ → ¬∃ M, Converges (fun k => Lam x (t (φ k))) M) ↔
      Tendsto (fun k => lam (Lam x (t k))) atTop (𝓝 0) := by
  constructor
  · intro h
    by_contra nt
    rw [Metric.tendsto_atTop] at nt
    push Not at nt
    obtain ⟨ε,hε,far⟩ := nt
    obtain ⟨φ,hφ,low⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr far)
    obtain ⟨ψ,hψ,M,_,hM⟩ := (cert 2 (by norm_num) 1 one_pos
      (range fun k => Lam x (t (φ k))) (by rintro _ ⟨k,rfl⟩; exact covol _ _)).1.mpr
      ⟨ε,hε,by
        rintro _ ⟨k,rfl⟩
        have := low k
        rwa [Real.dist_eq, sub_zero, abs_of_pos (lam_pos (lat _ _))] at this⟩
      (fun k => Lam x (t (φ k))) fun k => ⟨k,rfl⟩
    exact h (φ ∘ ψ) (hφ.comp hψ) ⟨M,hM⟩
  · intro h φ hφ ⟨M,hM⟩
    exact notShort hM (h.comp hφ.tendsto_atTop)

/-- Step 2. -/
lemma step2 {x κ : ℝ} (_hκ : 0 < κ) (h : ∀ p q : ℤ, 1 ≤ q → κ/q ≤ |q*x-p|) {t : ℝ} (ht : 0 ≤ t) :
    min 1 √(2*κ) ≤ lam (Lam x t) := by
  have pos (p q : ℤ) (hq : 1 ≤ q) : min 1 √(2*κ) ≤ ‖vec x t p q‖ := by
    refine (min_le_right _ _).trans (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩)
    have q0 : (0:ℝ) < q := by exact_mod_cast hq
    have b := h p q hq
    rw [div_le_iff₀ q0] at b
    have am := two_mul_le_add_sq (Real.exp t * |q*x-p|) (Real.exp (-t) * q)
    rw [norm_vec, mul_pow, ← sq_abs (q*x-p : ℝ), ← mul_pow]
    calc 2*κ ≤ 2*(|q*x-p| * q) := by linarith
      _ = 2*(Real.exp t * |q*x-p|)*(Real.exp (-t) * q) := by
          linear_combination (-2*|q*x-p| * q) * ee t
      _ ≤ _ := am
  rw [le_lam (lat x t)]
  rintro _ ⟨p,q,rfl⟩ nz
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · have := pos (-p) (-q) (by omega)
    rwa [← neg_one_mul p, ← neg_one_mul q, vec_smul, norm_smul, Int.cast_neg, Int.cast_one,
      norm_neg, norm_one, one_mul] at this
  · refine (min_le_left _ _).trans ?_
    have p0 : p ≠ 0 := by rintro rfl; exact nz (by ext i; fin_cases i <;> simp [vec])
    have p1 : (1:ℝ) ≤ |(p:ℝ)| := by exact_mod_cast Int.one_le_abs p0
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_vec]
    have e1 : 1 ≤ Real.exp t := Real.one_le_exp ht
    have : 1 ≤ Real.exp t * |(p:ℝ)| := one_le_mul_of_one_le_of_one_le e1 p1
    calc (1:ℝ)^2 ≤ (Real.exp t * |(p:ℝ)|)^2 := pow_le_pow_left₀ zero_le_one this 2
      _ = _ := by rw [mul_pow, sq_abs]; push_cast; ring
  · exact pos p q hq

/-- Step 3. The two coordinates are balanced at the time with `e^{2t} = q/u`. -/
lemma step3 {x δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (h : ∀ t, 0 ≤ t → δ ≤ lam (Lam x t))
    (p q : ℤ) (hq : 1 ≤ q) : δ^2/2/q ≤ |q*x-p| := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have low (t : ℝ) (ht : 0 ≤ t) : δ^2 ≤ ‖vec x t p q‖^2 := by
    refine pow_le_pow_left₀ h0.le ((le_lam (lat x t)).mp (h t ht) _ (vec_mem x t p q) ?_) 2
    intro z
    have := (vec_zero z).2
    omega
  set u := |q*x-p| with hu
  have sq (t : ℝ) : ‖vec x t p q‖^2 = (Real.exp t * u)^2 + (Real.exp (-t) * q)^2 := by
    rw [norm_vec, mul_pow, ← sq_abs (q*x-p : ℝ), ← mul_pow]
  have u0 : 0 < u := by
    refine (abs_nonneg _).lt_of_ne fun z => ?_
    have z : u = 0 := z.symm
    have lim : Tendsto (fun t : ℝ => (Real.exp (-t) * q)^2) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (q:ℝ)).pow 2)
    obtain ⟨t,ht,ht0⟩ := ((lim.eventually (gt_mem_nhds (show 0 < δ^2 by positivity))).and
      (eventually_ge_atTop 0)).exists
    have := low t ht0
    rw [sq, z] at this
    simp only [mul_zero] at this
    linarith
  rw [div_le_iff₀ q0]
  rcases lt_or_ge (q:ℝ) u with big | small
  · nlinarith
  · let t := Real.log (q/u)/2
    have t0 : 0 ≤ t := div_nonneg (Real.log_nonneg ((one_le_div u0).mpr small)) (by norm_num)
    have e2 : Real.exp t ^ 2 = q/u := by
      rw [← Real.exp_natCast_mul, show ((2:ℕ):ℝ)*t = Real.log (q/u) by unfold t; push_cast; ring,
        Real.exp_log (by positivity)]
    have e2' : Real.exp (-t) ^ 2 = u/q := by
      rw [Real.exp_neg, inv_pow, e2, inv_div]
    have := low t t0
    rw [sq, mul_pow, mul_pow, e2, e2'] at this
    have e : (q/u)*u^2 + (u/q)*(q:ℝ)^2 = 2*(u*q) := by field_simp; ring
    linarith

/-- Steps 2 and 3, part (a). -/
theorem partA (x : ℝ) : Bad x ↔ StayCompact x := by
  rw [compact_iff]
  constructor
  · rintro ⟨κ,hκ,h⟩
    exact ⟨min 1 √(2*κ), lt_min one_pos (Real.sqrt_pos.mpr (by positivity)),
      fun t ht => step2 hκ h ht⟩
  · rintro ⟨δ,hδ,h⟩
    have d : 0 < min δ 1 := lt_min hδ one_pos
    exact ⟨(min δ 1)^2/2, by positivity, step3 d (min_le_right _ _)
      fun t ht => (min_le_left _ _).trans (h t ht)⟩

/-- Step 4. -/
lemma step4 {x : ℝ} {p q : ℤ} (hq : 1 ≤ q) (h : x = p/q) :
    Tendsto (fun t => lam (Lam x t)) atTop (𝓝 0) := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have lim : Tendsto (fun t : ℝ => Real.exp (-t) * q) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (q:ℝ)
  refine squeeze_zero (fun t => (lam_pos (lat x t)).le) (fun t => ?_) lim
  have nz : vec x t p q ≠ 0 := fun z => by have := (vec_zero z).2; omega
  refine ((le_lam (lat x t)).mp le_rfl _ (vec_mem x t p q) nz).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_vec, h, mul_div_cancel₀ _ q0.ne']
  simp

/-- Two pairs without common divisors and with determinant `0` are equal up to the sign. -/
lemma parallel {p q p' q' : ℤ} (h : IsCoprime p q) (h' : IsCoprime p' q') (e : p*q' = p'*q) :
    (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) := by
  obtain ⟨a,b,ab⟩ := h
  obtain ⟨c,d,cd⟩ := h'
  let s := a*p' + b*q'
  have hp : p' = s*p := by unfold s; linear_combination (-p')*ab - b*e
  have hq : q' = s*q := by unfold s; linear_combination (-q')*ab + a*e
  have us : s*(c*p+d*q) = 1 := by rw [hp,hq] at cd; linear_combination cd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one us with h | h
  · left; rw [h] at hp hq; constructor <;> linarith
  · right; rw [h] at hp hq; constructor <;> linarith

/-- Two short vectors have the determinant `0`. -/
lemma det_zero {x t : ℝ} {p q p' q' : ℤ} (h : ‖vec x t p q‖ < 1) (h' : ‖vec x t p' q'‖ < 1) :
    p*q' = p'*q := by
  have a := norm_vec x t p q
  have b := norm_vec x t p' q'
  set A := Real.exp t * (q*x-p)
  set B := Real.exp (-t) * q
  set A' := Real.exp t * (q'*x-p')
  set B' := Real.exp (-t) * q'
  have e : A*B' - B*A' = ((p'*q - p*q' : ℤ) : ℝ) := by
    push_cast
    unfold A B A' B'
    linear_combination ((q*x-p)*q' - q*(q'*x-p')) * ee t
  have s : (A*B' - B*A')^2 < 1 := by
    calc _ ≤ (A^2+B^2)*(A'^2+B'^2) := by nlinarith [sq_nonneg (A*A'+B*B')]
      _ = (‖vec x t p q‖ * ‖vec x t p' q'‖)^2 := by
        rw [mul_pow (‖vec x t p q‖), a, b]
      _ < 1 := by
        have := (mul_le_of_le_one_right (norm_nonneg (vec x t p q)) h'.le).trans_lt h
        exact pow_lt_one₀ (by positivity) this two_ne_zero
  rw [e] at s
  have s' : (p'*q - p*q')^2 < 1 := by exact_mod_cast s
  have : p'*q - p*q' = 0 := by
    by_contra ne
    have := Int.one_le_abs ne
    nlinarith [sq_abs (p'*q - p*q'), abs_nonneg (p'*q-p*q')]
  linarith

/-- A shortest vector has no common divisor in `p` and `q`. -/
lemma primitive (x t : ℝ) : ∃ p q : ℤ, IsCoprime p q ∧ ‖vec x t p q‖ = lam (Lam x t) := by
  obtain ⟨v,⟨⟨p,q,rfl⟩,v0,hv⟩,e⟩ := (lat x t).short
  refine ⟨p,q,?_,e⟩
  have g0 : Int.gcd p q ≠ 0 := fun g => v0 (by
    obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp g
    ext i; fin_cases i <;> simp [vec])
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left p q
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right p q
  rw [Int.isCoprime_iff_gcd_eq_one]
  have ev : vec x t p q = ((Int.gcd p q : ℤ) : ℝ) • vec x t a b := by
    rw [← vec_smul, ← ha, ← hb]
  have w0 : vec x t a b ≠ 0 := fun z => v0 (by rw [ev, z, smul_zero])
  have le := hv _ (vec_mem x t a b) w0
  rw [ev, norm_smul] at le
  have := le_of_mul_le_mul_right (le.trans_eq (one_mul _).symm) (norm_pos_iff.mpr w0)
  have g1 : Int.gcd p q ≤ 1 := by
    rw [Int.cast_natCast, Real.norm_natCast] at this
    exact_mod_cast this
  omega

lemma vec_continuous (x : ℝ) (p q : ℤ) : Continuous fun t => ‖vec x t p q‖ := by
  have : Continuous fun t => vec x t p q := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  exact this.norm

/-- Step 5. One vector is short at all late times, because an interval is connected. -/
lemma step5 {x : ℝ} (h : Tendsto (fun t => lam (Lam x t)) atTop (𝓝 0)) :
    ∃ p q : ℤ, 1 ≤ q ∧ x = p/q := by
  obtain ⟨t₀,h₀⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds one_pos))
  let U (v : ℤ × ℤ) : Set ℝ := {t | ‖vec x t v.1 v.2‖ < 1}
  have op (v) : IsOpen (U v) := isOpen_lt (vec_continuous x v.1 v.2) continuous_const
  obtain ⟨p,q,cop,e₀⟩ := primitive x t₀
  let W : Set ℝ := ⋃ v ∈ {v : ℤ × ℤ | IsCoprime v.1 v.2 ∧ v ≠ (p,q) ∧ v ≠ (-p,-q)}, U v
  have dis : Disjoint (U (p,q)) W := by
    rw [Set.disjoint_left]
    intro t ht hW
    obtain ⟨⟨p',q'⟩,⟨c',n1,n2⟩,ht'⟩ := mem_iUnion₂.mp hW
    rcases parallel cop c' (det_zero ht ht') with ⟨a,b⟩ | ⟨a,b⟩
    · exact n1 (Prod.ext a b)
    · exact n2 (Prod.ext a b)
  have cover : Ici t₀ ⊆ U (p,q) ∪ W := by
    intro t ht
    obtain ⟨a,b,cab,e⟩ := primitive x t
    have s : t ∈ U (a,b) := e.trans_lt (h₀ t ht)
    by_cases h1 : (a,b) = (p,q)
    · exact .inl (h1 ▸ s)
    by_cases h2 : (a,b) = (-p,-q)
    · left
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h2
      have s : ‖vec x t (-p) (-q)‖ < 1 := s
      rwa [← neg_one_mul p, ← neg_one_mul q, vec_smul, norm_smul, Int.cast_neg, Int.cast_one,
        norm_neg, norm_one, one_mul] at s
    · exact .inr (mem_biUnion (show (a,b) ∈ {v : ℤ × ℤ | _} from ⟨cab,h1,h2⟩) s)
  have all := isPreconnected_Ici.subset_left_of_subset_union (op _)
    (isOpen_biUnion fun v _ => op v) dis cover
    ⟨t₀,self_mem_Ici,e₀.trans_lt (h₀ t₀ le_rfl)⟩
  -- so `e ^ t * |q x - p| < 1` for all late `t`
  have zero : (q:ℝ)*x-p = 0 := by
    by_contra ne
    have pos := abs_pos.mpr ne
    obtain ⟨t,ht,big⟩ := ((eventually_ge_atTop t₀).and
      ((Real.tendsto_exp_atTop.atTop_mul_const pos).eventually_ge_atTop 1)).exists
    have s : ‖vec x t p q‖ < 1 := all ht
    have s2 := pow_lt_one₀ (norm_nonneg _) s two_ne_zero
    rw [norm_vec, mul_pow, ← sq_abs (q*x-p : ℝ), ← mul_pow] at s2
    nlinarith [sq_nonneg (Real.exp (-t) * q)]
  have q0 : q ≠ 0 := by
    rintro rfl
    have p0 : p = 0 := by exact_mod_cast (show (p:ℝ) = 0 by simpa using zero)
    subst p0
    have := cop.isUnit_of_dvd' (dvd_zero 2) (dvd_zero 2)
    exact absurd this (by decide)
  have qr : (q:ℝ) ≠ 0 := by exact_mod_cast q0
  have hx : x = p/q := by rw [eq_div_iff qr]; linarith
  rcases lt_or_gt_of_ne q0 with neg | pos
  · exact ⟨-p,-q,by omega,by rw [hx]; push_cast; rw [neg_div_neg_eq]⟩
  · exact ⟨p,q,pos,hx⟩

lemma rational_iff (x : ℝ) : ¬Irrational x ↔ ∃ p q : ℤ, 1 ≤ q ∧ x = p/q := by
  rw [irrational_iff_ne_rational]
  push Not
  constructor
  · rintro ⟨p,q,q0,h⟩
    rcases lt_or_gt_of_ne q0 with neg | pos
    · exact ⟨-p,-q,by omega,by rw [h]; push_cast; rw [neg_div_neg_eq]⟩
    · exact ⟨p,q,pos,h⟩
  · rintro ⟨p,q,hq,h⟩
    exact ⟨p,q,by omega,h⟩

/-- Part (b). -/
theorem partB (x : ℝ) : ¬Irrational x ↔ Leave x := by
  rw [rational_iff]
  constructor
  · rintro ⟨p,q,hq,h⟩ t _ ht
    exact (escape_iff x t).mpr ((step4 hq h).comp ht)
  · intro h
    apply step5
    by_contra nt
    -- a sequence of times along which the shortest vectors stay long
    have : ∃ ε > 0, ∃ᶠ t in atTop, ε ≤ lam (Lam x t) := by
      rw [Metric.tendsto_nhds] at nt
      push Not at nt
      obtain ⟨ε,hε,f⟩ := nt
      refine ⟨ε,hε,f.mono fun t ht => ?_⟩
      rwa [Real.dist_eq, sub_zero, abs_of_pos (lam_pos (lat _ _))] at ht
    obtain ⟨ε,hε,f⟩ := this
    choose t ht low using fun k : ℕ => frequently_atTop.mp f k
    have t0 := (escape_iff x t).mp (h t (fun k => (Nat.cast_nonneg k).trans (ht k))
      (tendsto_atTop_mono ht tendsto_natCast_atTop_atTop))
    obtain ⟨k,hk⟩ := (t0.eventually (gt_mem_nhds hε)).exists
    exact absurd (low k) (not_le.mpr hk)

/-- `geo.lattice.dani.proof`, with the two facts on `Λ_t(x)` in the statement. -/
theorem cert (x : ℝ) :
    (∀ t, HasCovol (Lam x t) 1 ∧ (Lam x t : Set (V 2)) =
      (fun v => WithLp.toLp 2 (!![Real.exp t, 0; 0, Real.exp (-t)] *ᵥ v.ofLp)) '' (Lam x 0 : Set (V 2))) ∧
    (Bad x ↔ StayCompact x) ∧ (¬Irrational x ↔ Leave x) :=
  ⟨fun t => ⟨covol x t,flow x t⟩,partA x,partB x⟩

/-! ### The examples of the statement -/

/-- The golden ratio is badly approximable: its norm form has no zero. -/
theorem golden : Bad ((1+√5)/2) ∧ StayCompact ((1+√5)/2) := by
  have b : Bad ((1+√5)/2) := by
    refine ⟨1/4,by norm_num,fun p q hq => ?_⟩
    have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    have q0 : (0:ℝ) < q := by linarith
    have s := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    have s3 : √5 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
    set u := (q:ℝ)*((1+√5)/2)-p with hu
    set w := (q:ℝ)*((1-√5)/2)-p with hw
    have uw : u*w = ((p^2-p*q-q^2 : ℤ) : ℝ) := by
      push_cast; rw [hu,hw]; linear_combination (-(q:ℝ)^2/4)*s
    have nz : p^2-p*q-q^2 ≠ 0 := by
      intro z
      rw [z, Int.cast_zero, mul_eq_zero] at uw
      have qq : (q:ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      rcases uw with h | h
      · exact Real.goldenRatio_irrational.ne_rat (p/q) (by
          unfold Real.goldenRatio; push_cast; rw [eq_div_iff q0.ne']; linarith)
      · exact Real.goldenConj_irrational.ne_rat (p/q) (by
          unfold Real.goldenConj; push_cast; rw [eq_div_iff q0.ne']; linarith)
    have one : 1 ≤ |u| * |w| := by
      rw [← abs_mul, uw]; exact_mod_cast Int.one_le_abs nz
    rw [div_le_iff₀ q0]
    by_cases big : 1 ≤ |u|
    · nlinarith
    have wb : |w| ≤ 4*q := by
      have : w = u - q*√5 := by rw [hu,hw]; ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (show 0 ≤ q*√5 by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left wb (abs_nonneg u)]
  exact ⟨b,(partA _).mp b⟩

/-- The lattices at bounded times have no very short vectors. -/
lemma early (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) * lam (Lam x 0) ≤ lam (Lam x t) := by
  rw [le_lam (lat x t)]
  rintro _ ⟨p,q,rfl⟩ nz
  have nz0 : vec x 0 p q ≠ 0 := fun z => by
    obtain ⟨rfl,rfl⟩ := vec_zero z
    exact nz (by ext i; fin_cases i <;> simp [vec])
  refine (mul_le_mul_of_nonneg_left ((le_lam (lat x 0)).mp le_rfl _ (vec_mem x 0 p q) nz0)
    (Real.exp_pos _).le).trans ?_
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have e : Real.exp (-t)^2 ≤ Real.exp t^2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) 2
  rw [mul_pow, norm_vec, norm_vec, mul_pow (Real.exp t), mul_pow (Real.exp (-t)) (q:ℝ)]
  simp only [Real.exp_zero, neg_zero, one_mul, mul_add]
  gcongr

/-- If `x` is irrational and not badly approximable, the lattices converge along a sequence of
times that tends to infinity, and along another sequence no subsequence converges. -/
theorem returns {x : ℝ} (hi : Irrational x) (hb : ¬Bad x) :
    (∃ t : ℕ → ℝ, (∀ k, 0 ≤ t k) ∧ Tendsto t atTop atTop ∧ ∃ M, Converges (fun k => Lam x (t k)) M) ∧
    ∃ t : ℕ → ℝ, (∀ k, 0 ≤ t k) ∧ Tendsto t atTop atTop ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ¬∃ M, Converges (fun k => Lam x (t (φ k))) M := by
  constructor
  · have := mt (partB x).mpr (not_not.mpr hi)
    unfold Leave at this
    push Not at this
    obtain ⟨t,t0,lim,φ,hφ,hM⟩ := this
    exact ⟨t ∘ φ,fun k => t0 _,lim.comp hφ.tendsto_atTop,hM⟩
  · have small := mt (partA x).mpr hb
    rw [compact_iff] at small
    push Not at small
    have l0 := lam_pos (lat x 0)
    choose t t0 ht using fun k : ℕ => small (Real.exp (-k) * lam (Lam x 0)) (by positivity)
    have late (k : ℕ) : (k:ℝ) ≤ t k := by
      have := lt_of_mul_lt_mul_right ((early x (t0 k)).trans_lt (ht k)) l0.le
      linarith [Real.exp_lt_exp.mp this]
    refine ⟨t,t0,tendsto_atTop_mono late tendsto_natCast_atTop_atTop,(escape_iff x t).mpr ?_⟩
    apply squeeze_zero (fun k => (lam_pos (lat x _)).le) (fun k => (ht k).le)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (lam (Lam x 0))

/-- The number `∑ 10 ^ (-k!)`, `k ≥ 1`, of the statement: it is irrational and not badly
approximable, so its lattices return and go away again. Liouville's estimate is Mathlib's. -/
theorem liouville : let x : ℝ := ∑' k : ℕ, 1/(10:ℝ)^(k+1).factorial
    Irrational x ∧ ¬Bad x := by
  intro x
  have hx : liouvilleNumber 10 = 1/10 + x := by
    have s : Summable fun k : ℕ => 1/(10:ℝ)^k.factorial := LiouvilleNumber.summable (by norm_num)
    rw [liouvilleNumber, s.tsum_eq_zero_add]
    simp [x]
  have L : Liouville (1/10 + x) := by
    rw [← hx]; exact_mod_cast liouville_liouvilleNumber (m := 10) (by norm_num)
  constructor
  · have := L.irrational.add_ratCast (-1/10)
    convert this using 1
    push_cast; ring
  · rintro ⟨κ,hκ,h⟩
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (100/κ) (one_lt_two (α := ℝ))
    obtain ⟨a,b,hb,ne,lt⟩ := L (n+2)
    have b2 : (2:ℝ) ≤ b := by exact_mod_cast (show (2:ℤ) ≤ b by omega)
    have b0 : (0:ℝ) < b := by linarith
    have low := h (10*a-b) (10*b) (by omega)
    have e : ((10*b : ℤ):ℝ)*x-((10*a-b : ℤ):ℝ) = 10*b*(1/10+x-a/b) := by
      push_cast; field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 10*b)] at low
    push_cast at low
    rw [div_le_iff₀ (by positivity)] at low
    -- `κ ≤ 100 b² |…| < 100 / b ^ n ≤ 100 / 2 ^ n < κ`
    have pw : (2:ℝ)^n ≤ b^n := pow_le_pow_left₀ (by norm_num) b2 n
    have up : |1/10+x-a/b| * b^2 * b^n < 1 := by
      rw [lt_div_iff₀ (by positivity)] at lt
      rw [mul_assoc, ← pow_add, add_comm 2 n]; exact lt
    rw [div_lt_iff₀ hκ] at hn
    have : κ*b^n ≤ 100*(|1/10+x-a/b| * b^2 * b^n) := by
      have := mul_le_mul_of_nonneg_right low (show (0:ℝ) ≤ b^n by positivity)
      linarith
    nlinarith
end Arche.Lessons.IntervalAndLattices.Dani
