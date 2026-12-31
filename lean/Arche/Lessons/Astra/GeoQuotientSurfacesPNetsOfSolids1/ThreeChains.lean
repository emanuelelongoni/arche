import Mathlib

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.ThreeChains

open Filter Topology Polynomial

/-- A local holomorphic factor by a power of the first coordinate, at (0,q). -/
def DivAt (F : ℂ × ℂ → ℂ) (q : ℂ) (r : ℕ) : Prop :=
  ∃ H : ℂ × ℂ → ℂ, ∀ᶠ p in 𝓝 ((0 : ℂ), q), DifferentiableAt ℂ H p ∧ F p = p.1 ^ r * H p

variable {ι : Type*} [Fintype ι]

def expansion (c : ι → ℂ) (a b : ι → ℕ) (p : ℂ × ℂ) :=
  ∑ i, c i * p.1 ^ a i * p.2 ^ b i

lemma coefficients (c : ι → ℂ) (a : ι → ℕ) {q : ℂ}
    (h : ∀ᶠ x in 𝓝 q, ∑ i, c i * x ^ a i = 0) (k : ℕ) :
    (∑ i, if k = a i then c i else 0) = 0 := by
  let P : ℂ[X] := ∑ i, C (c i) * X ^ a i
  have he : P = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply infinite_of_mem_nhds q
    filter_upwards [h] with x hx
    simpa [IsRoot, P, eval_finsetSum] using hx
  simpa [P, finsetSum_coeff, coeff_C_mul_X_pow] using congrArg (fun p : ℂ[X] => p.coeff k) he

lemma isolate {c : ι → ℂ} {a b : ι → ℕ} (inj : Function.Injective fun i => (a i,b i))
    {q : ℂ} {j : ι}
    (h : ∀ᶠ t in 𝓝 q, (∑ i, (if a j = a i then c i else 0) * t ^ b i) = 0) :
    c j = 0 := by
  have e := coefficients _ _ h (b j)
  rw [Finset.sum_eq_single j] at e
  · simpa using e
  · intro i _ ne
    split_ifs with h₁ h₂
    · exact (ne (inj (Prod.ext h₂.symm h₁.symm))).elim
    all_goals rfl
  · simp

lemma unique_coeff {c d : ι → ℂ} {a b : ι → ℕ} (inj : Function.Injective fun i => (a i,b i))
    (h : ∀ p, expansion c a b p = expansion d a b p) (j : ι) : c j = d j := by
  apply sub_eq_zero.mp
  apply isolate (j := j) (c := fun i => c i - d i) (q := 0) inj
  apply Eventually.of_forall
  intro t
  have h' : ∀ᶠ x in 𝓝 (0 : ℂ), ∑ i, ((c i - d i) * t ^ b i) * x ^ a i = 0 := by
    apply Eventually.of_forall
    intro x
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    simpa only [expansion, mul_right_comm _ (x ^ _) (t ^ _)] using h (x,t)
  simpa [ite_mul] using coefficients _ _ h' (a j)

lemma factor (c : ι → ℂ) (a b : ι → ℕ) (r : ℕ) (h : ∀ i, r ≤ a i) (p : ℂ × ℂ) :
    expansion c a b p = p.1 ^ r * expansion c (fun i => a i - r) b p := by
  unfold expansion
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [← Nat.add_sub_of_le (h i), pow_add]
  ring

lemma order (c : ι → ℂ) (a b : ι → ℕ) (inj : Function.Injective fun i => (a i,b i))
    (nz : ∀ i, c i ≠ 0) (j : ι) (h : ∀ i, a j ≤ a i) (q : ℂ) :
    IsGreatest {r | DivAt (expansion c a b) q r} (a j) := by
  let H := expansion c (fun i => a i - a j) b
  have hd : Differentiable ℂ H := by unfold H expansion; fun_prop
  refine ⟨⟨H, Eventually.of_forall fun p => ⟨hd p, factor c a b _ h p⟩⟩, ?_⟩
  rintro r ⟨G, hG⟩
  by_contra! hlt
  apply nz j
  apply isolate (q := q) inj
  rw [nhds_prod_eq] at hG
  obtain ⟨s, hs, u, hu, sub⟩ := Filter.mem_prod_iff.mp hG
  filter_upwards [hu] with t ht
  have hc : ContinuousAt (fun x => G (x,t)) (0 : ℂ) :=
    (sub (show ((0 : ℂ), t) ∈ s ×ˢ u from ⟨mem_of_mem_nhds hs,ht⟩)).1.continuousAt.comp (f := fun x => (x,t))
      (by fun_prop : ContinuousAt (fun x : ℂ => (x,t)) 0)
  have he : (fun x => H (x,t)) =ᶠ[𝓝[≠] (0 : ℂ)] (fun x => x ^ (r - a j) * G (x,t)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin] with x hx hx0
    apply mul_left_cancel₀ (pow_ne_zero (a j) (show x ≠ 0 from hx0))
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
    exact (factor c a b _ h (x,t)).symm.trans (sub (show (x,t) ∈ s ×ˢ u from ⟨hx,ht⟩)).2
  have h₁ : ContinuousAt (fun x => H (x,t)) (0 : ℂ) := by unfold H expansion; fun_prop
  have h₂ : ContinuousAt (fun x => x ^ (r - a j) * G (x,t)) (0 : ℂ) :=
    (continuousAt_id.pow _).mul hc
  have e := tendsto_nhds_unique_of_eventuallyEq (h₁.tendsto.mono_left nhdsWithin_le_nhds)
    (h₂.tendsto.mono_left nhdsWithin_le_nhds) he
  simp only [zero_pow (show r - a j ≠ 0 by omega), zero_mul] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro i _
  by_cases hi : a j = a i
  · simp [hi]
  · simp [hi, zero_pow (show a i - a j ≠ 0 by have := h i; omega)]


/-- The quotient of the blow-up chart by the central involution. -/
def square (p : ℂ × ℂ) := (p.1 ^ 2, p.2)

lemma square_proper : IsProperMap square := by
  have hc : Continuous square := by unfold square; fun_prop
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, ?_⟩
  intro K hK
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK.isClosed.preimage hc,
    isBounded_iff_forall_norm_le.mpr ⟨r+1, ?_⟩⟩
  intro p hp
  have h := hr (square p) hp
  simp only [square, Prod.norm_def, norm_pow, max_le_iff] at h ⊢
  constructor
  · nlinarith [h.1, sq_nonneg (‖p.1‖ - 1)]
  · linarith [h.2]

lemma square_quotient : Topology.IsQuotientMap square := by
  refine square_proper.isClosedMap.isQuotientMap square_proper.continuous ?_
  rintro ⟨w,t⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0 < 2 by decide)
  exact ⟨(x,t), Prod.ext hx rfl⟩

lemma square_fibres (p q : ℂ × ℂ) :
    square p = square q ↔ (p.1 = q.1 ∨ p.1 = -q.1) ∧ p.2 = q.2 := by
  simp [square, sq_eq_sq_iff_eq_or_eq_neg]

def swap (p : ℂ × ℂ) := (p.1 * p.2 ^ 2, p.2⁻¹)

lemma swap_chart (p : ℂ × ℂ) (h : p.2 ≠ 0) :
    swap (square p) = square (p.1 * p.2, p.2⁻¹) ∧
    swap (swap p) = p ∧ DifferentiableAt ℂ swap p := by
  refine ⟨by simp [swap,square,mul_pow], ?_, ?_⟩
  · ext <;> simp [swap]; field_simp
  · unfold swap; fun_prop (disch := assumption)

lemma pole_chart {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2*n))
    (p : ℂ × ℂ) :
    IsPrimitiveRoot (ζ^2) n ∧
    square (ζ*p.1,(ζ^2)⁻¹*p.2) = (ζ^2*(square p).1,(ζ^2)⁻¹*(square p).2) ∧
    (ζ*p.1)*((ζ^2)⁻¹*p.2) = ζ⁻¹*(p.1*p.2) := by
  have hn' : 0 < 2*n := by omega
  have hz := hζ.ne_zero hn'.ne'
  exact ⟨hζ.pow hn' rfl, by simp [square,mul_pow], by field_simp⟩


def half (a b : ι → ℕ) (i : ι) := (a i + b i)/2

lemma sign {c : ι → ℂ} {a b : ι → ℕ} (inj : Function.Injective fun i => (a i,b i))
    (nz : ∀ i, c i ≠ 0)
    (h : ∀ x y, expansion c a b (-x,-y) = expansion c a b (x,y)) (i : ι) :
    2 * half a b i = a i + b i := by
  let d := fun j => c j * (-1 : ℂ) ^ (a j + b j)
  have he : ∀ p, expansion d a b p = expansion c a b p := by
    rintro ⟨x,y⟩
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [d]
    rw [neg_pow, neg_pow, pow_add]
    ring
  have hh : (-1 : ℂ) ^ (a i + b i) = 1 :=
    mul_left_cancel₀ (nz i) ((unique_coeff inj he i).trans (mul_one _).symm)
  have hd := (IsPrimitiveRoot.neg_one 0 (R := ℂ) (by decide)).dvd_of_pow_eq_one _ hh
  exact Nat.mul_div_cancel' hd

lemma middle {c : ι → ℂ} {a b : ι → ℕ} (inj : Function.Injective fun i => (a i,b i))
    (nz : ∀ i, c i ≠ 0)
    (h : ∀ x y, expansion c a b (-x,-y) = expansion c a b (x,y)) :
    Function.Injective (fun i => (half a b i,b i)) ∧
    (∀ x t, expansion c (half a b) b (x^2,t) = expansion c a b (x,x*t)) ∧
    ∀ j, (∀ i, a j + b j ≤ a i + b i) → ∀ q,
      IsGreatest {r | DivAt (expansion c (half a b) b) q r} ((a j+b j)/2) := by
  have hs := sign inj nz h
  have inj' : Function.Injective (fun i => (half a b i,b i)) := by
    intro i j eq
    simp only [Prod.mk.injEq] at eq
    exact inj (Prod.ext (by dsimp only; have hi := hs i; have hj := hs j; omega) eq.2)
  refine ⟨inj', ?_, fun j hj q => order c _ _ inj' nz j (fun i => Nat.div_le_div_right (hj i)) q⟩
  intro x t
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [← pow_mul, hs i, pow_add, mul_pow]
  ring

lemma cyclic {n : ℕ} (hn : 0 < n) {η : ℂ} (hη : IsPrimitiveRoot η n)
    {c : ι → ℂ} {u b : ι → ℕ} (inj : Function.Injective fun i => (u i,b i))
    (nz : ∀ i, c i ≠ 0)
    (h : ∀ s t, expansion c u b (η*s,η⁻¹*t) = expansion c u b (s,t)) (i : ι) :
    u i ≡ b i [MOD n] := by
  let d := fun j => c j * (η ^ u j / η ^ b j)
  have he : ∀ p, expansion d u b p = expansion c u b p := by
    rintro ⟨s,t⟩
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [d]
    rw [mul_pow, mul_pow, inv_pow, div_eq_mul_inv]
    ring
  have hh : η ^ u i / η ^ b i = 1 :=
    mul_left_cancel₀ (nz i) ((unique_coeff inj he i).trans (mul_one _).symm)
  have hm := (div_eq_one_iff_eq (pow_ne_zero _ (hη.ne_zero hn.ne'))).mp hh
  exact hη.pow_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (by
    rw [hη.eq_orderOf, pow_mod_orderOf, pow_mod_orderOf, hm])

def weight (n m u b : ℕ) := (m*u + (n-m)*b)/n

lemma scaled {n m u b : ℕ} (hm : m ≤ n) (h : u ≡ b [MOD n]) :
    n * weight n m u b = m*u + (n-m)*b := by
  apply Nat.mul_div_cancel'
  have e := (h.mul_left m).add_right ((n-m)*b)
  rw [← add_mul, Nat.add_sub_of_le hm] at e
  exact Nat.dvd_of_mod_eq_zero (e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))


lemma recover {n m u b : ℕ} (hm : m < n) (h : u ≡ b [MOD n]) :
    (n-m) * weight n (m+1) u b = u + (n-m-1)*weight n m u b ∧
    (m+1)*weight n m u b = b + m*weight n (m+1) u b := by
  have a := scaled hm.le h
  have d := scaled (show m+1 ≤ n from hm) h
  rw [show n-m = n-(m+1)+1 by omega] at a ⊢
  simp only [Nat.add_sub_cancel]
  have e : n = n-(m+1) + m + 1 := by omega
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
    rw [← mul_assoc, mul_comm n _, mul_assoc, d, mul_add n, mul_left_comm n (n-(m+1)), a]
    rw [show n*u = (n-(m+1)+m+1)*u from congrArg (· * u) e]
    ring
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
    rw [← mul_assoc, mul_comm n _, mul_assoc, a, mul_add n, mul_left_comm n m, d]
    rw [show n*b = (n-(m+1)+m+1)*b from congrArg (· * b) e]
    ring

def chainChart (n m : ℕ) (s t : ℂ) :=
  (t^(m+1) / s^(n-m-1), s^(n-m) / t^m)

lemma chain_pull {n m u b : ℕ} (hm : m < n) (h : u ≡ b [MOD n])
    {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    (chainChart n m s t).1 ^ weight n m u b *
      (chainChart n m s t).2 ^ weight n (m+1) u b = s^u * t^b := by
  obtain ⟨e,f⟩ := recover hm h
  simp only [chainChart, div_pow, ← pow_mul, e, f]
  rw [pow_add, pow_add]
  field_simp

omit [Fintype ι] in
lemma chain_inj {n m : ℕ} (hm : m < n) {u b : ι → ℕ}
    (inj : Function.Injective fun i => (u i,b i)) (h : ∀ i, u i ≡ b i [MOD n]) :
    Function.Injective fun i => (weight n m (u i) (b i), weight n (m+1) (u i) (b i)) := by
  intro i j e
  simp only [Prod.mk.injEq] at e
  obtain ⟨x,y⟩ := recover hm (h i)
  obtain ⟨v,w⟩ := recover hm (h j)
  rw [e.1,e.2] at x y
  exact inj (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

lemma homogeneous_root {c : ι → ℂ} {a b : ι → ℕ}
    (inj : Function.Injective fun i => (a i,b i)) (nz : ∀ i, c i ≠ 0)
    {d : ℕ} (hd : ∀ i, a i + b i = d) {j : ι} (hj : ∀ i, b j ≤ b i) :
    rootMultiplicity 0 (∑ i, C (c i) * X ^ b i) = b j := by
  let P := ∑ i, C (c i) * X ^ b i
  have hc : P.coeff (b j) ≠ 0 := by
    unfold P
    rw [finsetSum_coeff, Finset.sum_eq_single j]
    · simpa [coeff_C_mul_X_pow] using nz j
    · intro i _ ne
      have e : b j ≠ b i := fun e => ne (inj (Prod.ext
        (by dsimp only; have x := hd i; have y := hd j; omega) e.symm))
      simp [e]
    · simp
  rw [rootMultiplicity_eq_natTrailingDegree]
  simp only [map_zero,add_zero,comp_X]
  apply le_antisymm (natTrailingDegree_le_of_ne_zero hc)
  by_contra! h
  have hP : P ≠ 0 := fun e => hc (by rw [e, coeff_zero])
  apply (coeff_natTrailingDegree_eq_zero.not.mpr hP)
  change (∑ i, C (c i) * X ^ b i).coeff P.natTrailingDegree = 0
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  exact (coeff_C_mul_X_pow _ _ _).trans (ite_eq_right (h.trans_le (hj i)).ne)


def arm (n m : ℕ) (a b : ι → ℕ) (i : ι) := weight n m (half a b i) (b i)

def localLift (n m : ℕ) (c : ι → ℂ) (a b : ι → ℕ) :=
  expansion c (arm n m a b) (arm n (m+1) a b)

theorem local_order {c : ι → ℂ} {a b : ι → ℕ} (inj : Function.Injective fun i => (a i,b i))
    (nz : ∀ i, c i ≠ 0)
    (h : ∀ x y, expansion c a b (-x,-y) = expansion c a b (x,y))
    {n m : ℕ} (hm : m < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2*n))
    (hp : ∀ x y, expansion c a b (ζ*x,ζ⁻¹*y) = expansion c a b (x,y)) :
    (∀ x t : ℂ, x ≠ 0 → t ≠ 0 →
      localLift n m c a b (chainChart n m (x^2) t) = expansion c a b (x,x*t)) ∧
    (∀ i, 2*n*arm n m a b i = m*a i + (2*n-m)*b i) ∧
    (∀ j, (∀ i, m*a j + (2*n-m)*b j ≤ m*a i + (2*n-m)*b i) → ∀ q,
      IsGreatest {r | DivAt (localLift n m c a b) q r} (arm n m a b j)) ∧
    (∀ d, (∀ i, a i + b i = d) → ∀ j, (∀ i, b j ≤ b i) →
      let e := rootMultiplicity 0 (∑ i, C (c i) * X ^ b i)
      (arm n m a b j : ℚ) = e + m * ((d : ℚ) - 2*e)/(2*n) ∧
      ∀ q, IsGreatest {r | DivAt (localLift n m c a b) q r} (arm n m a b j)) := by
  have hn : 0 < n := by omega
  obtain ⟨mid, eq, _⟩ := middle inj nz h
  have cyc : ∀ i, half a b i ≡ b i [MOD n] := by
    apply cyclic hn (hζ.pow (by omega) rfl) mid nz
    intro s t
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq s (show 0 < 2 by decide)
    rw [← mul_pow, eq, eq, ← hp x (x*t), (pole_chart hn hζ (x,t)).2.2]
  have hi := chain_inj hm mid cyc
  have e (i : ι) : 2*n*arm n m a b i = m*a i + (2*n-m)*b i := by
    unfold arm
    rw [mul_assoc, scaled hm.le (cyc i), mul_add, mul_left_comm, sign inj nz h i]
    rw [show 2*n-m = m + 2*(n-m) by omega]
    ring
  refine ⟨?_, e, ?_, ?_⟩
  · intro x t hx ht
    rw [← eq]
    apply Finset.sum_congr rfl
    intro i _
    unfold arm
    rw [mul_assoc, chain_pull hm (cyc i) (pow_ne_zero _ hx) ht, mul_assoc]
  · intro j hj q
    apply order c _ _ hi nz j
    intro i
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*n by omega)
    unfold arm at e
    rw [e,e]
    exact hj i
  · intro d hd j hj
    dsimp only
    rw [homogeneous_root inj nz hd hj]
    constructor
    · have hq : (2:ℚ)*n*arm n m a b j = m*(a j : ℚ)+(2*n-m : ℕ)*(b j : ℚ) := by
        exact_mod_cast e j
      have hd' : (a j : ℚ) + b j = d := by exact_mod_cast hd j
      rw [Nat.cast_sub (show m ≤ 2*n by omega), Nat.cast_mul, Nat.cast_ofNat] at hq
      have : (n : ℚ) ≠ 0 := by positivity
      field_simp
      nlinarith [congrArg (fun z : ℚ => m*z) hd']
    · intro q
      apply order c _ _ hi nz j
      intro i
      unfold weight half
      rw [hd j, hd i]
      exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hj i)) _)


section Gluing
open TopologicalSpace Set

variable {B I : Type*} [TopologicalSpace B] {Y : I → Type*} [∀ i, TopologicalSpace (Y i)]

/-- Regular piece and corner resolutions. Different pieces overlap only on
the locus where no exceptional fibre has to be inserted. -/
structure Pieces (B I : Type*) [TopologicalSpace B] (Y : I → Type*) [∀ i, TopologicalSpace (Y i)] where
  regular : Set B
  U : I → Opens B
  cover : IsOpenCover U
  overlap : ∀ i j, i ≠ j → ∀ x, x ∈ U i → x ∈ U j → x ∈ regular
  f : ∀ i, Y i → U i
  proper : ∀ i, IsProperMap (f i)
  onto : ∀ i, Function.Surjective (f i)
  single : ∀ i (x y : Y i), (f i x).1 ∈ regular → f i x = f i y → x = y
  opens : ∀ i (s : Set (Y i)), IsOpen s → IsOpen ((fun y => (f i y).1) '' s ∩ regular)

namespace Pieces
variable (P : Pieces B I Y)

def base (x : Σ i, Y i) := (P.f x.1 x.2).1

def rel : Setoid (Σ i, Y i) where
  r x y := x = y ∨ P.base x = P.base y ∧ P.base x ∈ P.regular
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl|⟨e,h⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨e.symm,e ▸ h⟩
    · rintro x y z (rfl|⟨e,h⟩) hyz
      · exact hyz
      · rcases hyz with rfl|⟨e',_⟩
        · exact Or.inr ⟨e,h⟩
        · exact Or.inr ⟨e.trans e',h⟩

abbrev X := Quotient P.rel

def inc (i : I) (y : Y i) : P.X := Quotient.mk P.rel ⟨i,y⟩

def π : P.X → B := Quotient.lift P.base (by
  rintro x y (rfl|⟨e,_⟩)
  · rfl
  · exact e)


lemma inc_inj (i : I) : Function.Injective (P.inc i) := by
  intro x y he
  rcases Quotient.exact he with e|⟨e,h⟩
  · simpa using e
  · exact P.single i x y h (Subtype.ext e)

lemma cont (i : I) : Continuous (fun x => (P.f i x).1) :=
  continuous_subtypeVal.comp (P.proper i).continuous

lemma projection : Continuous P.π := by
  apply continuous_quot_lift
  exact continuous_sigma_iff.mpr P.cont

lemma piece (i : I) : IsOpenEmbedding (P.inc i) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp continuous_sigmaMk) (P.inc_inj i) ?_
  intro s hs
  change IsOpen (Quotient.mk P.rel ⁻¹' (P.inc i '' s))
  rw [isOpen_sigma_iff]
  intro j
  change IsOpen (P.inc j ⁻¹' (P.inc i '' s))
  by_cases h : i = j
  · subst j
    rwa [preimage_image_eq _ (P.inc_inj i)]
  have he : P.inc j ⁻¹' (P.inc i '' s) =
      (fun z => (P.f j z).1) ⁻¹' ((fun z => (P.f i z).1) '' s ∩ P.regular) := by
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      rcases Quotient.exact e with e'|⟨e',h'⟩
      · exact (h (congrArg Sigma.fst e')).elim
      · exact ⟨⟨y,hy,e'⟩,show P.base ⟨j,x⟩ ∈ P.regular from e' ▸ h'⟩
    · rintro ⟨⟨y,hy,e⟩,h'⟩
      refine ⟨y,hy,Quotient.sound (Or.inr ⟨e,?_⟩)⟩
      change (P.f i y).1 ∈ P.regular
      rw [show (P.f i y).1 = (P.f j x).1 from e]
      exact h'
  rw [he]
  exact (P.opens i s hs).preimage (P.cont j)

lemma lift {i : I} (x : P.X) (hx : P.π x ∈ P.U i) : ∃ y, P.inc i y = x := by
  induction x using Quotient.inductionOn with
  | _ z =>
    obtain ⟨j,z⟩ := z
    by_cases h : i = j
    · subst j; exact ⟨z,rfl⟩
    obtain ⟨y,hy⟩ := P.onto i ⟨_,hx⟩
    have e : (P.f i y).1 = (P.f j z).1 := congrArg Subtype.val hy
    refine ⟨y,Quotient.sound (Or.inr ⟨e,?_⟩)⟩
    exact P.overlap i j h _ (P.f i y).2 (by change (P.f i y).1 ∈ _; rw [e]; exact (P.f j z).2)

lemma separated [T2Space B] [∀ i, T2Space (Y i)] : T2Space P.X := by
  rw [t2Space_iff]
  intro x y ne
  by_cases h : P.π x = P.π y
  · obtain ⟨i,hi⟩ := P.cover.exists_mem (P.π x)
    obtain ⟨v,rfl⟩ := P.lift y (h ▸ hi)
    obtain ⟨u,rfl⟩ := P.lift x hi
    obtain ⟨s,t,hs,ht,hu,hv,hd⟩ := t2_separation (show u ≠ v from fun e => ne (by rw [e]))
    have op := (P.piece i).isOpenMap
    refine ⟨_,_,op s hs,op t ht,mem_image_of_mem _ hu,mem_image_of_mem _ hv, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,e⟩
    exact Set.disjoint_left.mp hd ha ((P.inc_inj i e) ▸ hb)
  · obtain ⟨s,t,hs,ht,hu,hv,hd⟩ := t2_separation h
    exact ⟨_,_,hs.preimage P.projection,ht.preimage P.projection,hu,hv, hd.preimage _⟩

lemma proper_projection : IsProperMap P.π := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨P.projection, ?_, ?_⟩
  · intro s hs
    rw [P.cover.isClosed_iff_coe_preimage]
    intro i
    have he : (Subtype.val ⁻¹' (P.π '' s) : Set (P.U i)) = P.f i '' (P.inc i ⁻¹' s) := by
      ext z
      constructor
      · rintro ⟨x,hx,e⟩
        obtain ⟨y,rfl⟩ := P.lift (i := i) x (by rw [e]; exact z.2)
        exact ⟨y,hx,Subtype.ext e⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨P.inc i y,hy,rfl⟩
    rw [he]
    exact (P.proper i).isClosedMap _ (hs.preimage (P.piece i).continuous)
  · intro z
    obtain ⟨i,hi⟩ := P.cover.exists_mem z
    have he : P.π ⁻¹' {z} = P.inc i '' (P.f i ⁻¹' {⟨z,hi⟩}) := by
      ext x
      constructor
      · intro hx
        change P.π x = z at hx
        obtain ⟨y,rfl⟩ := P.lift (i := i) x (by rw [hx]; exact hi)
        exact ⟨y,Subtype.ext hx,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact congrArg Subtype.val (show P.f i y = ⟨z,hi⟩ from hy)
    rw [he]
    exact ((P.proper i).isCompact_preimage isCompact_singleton).image (P.piece i).continuous

end Pieces
end Gluing

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.ThreeChains

