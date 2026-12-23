import Mathlib

namespace Arche.Lessons.RealLine.Unique
variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

variable (K) in
def Complete := ∀ S : Set K, S.Nonempty → BddAbove S → ∃ s, IsLUB S s

-- Step 1. Recover the Archimedean consequence of the completeness forms.
private theorem arch (h : Complete K) : Archimedean K := by
  apply archimedean_iff_nat_lt.mpr
  intro x
  by_contra! bd
  obtain ⟨s,hs⟩ := h (Set.range fun n : ℕ => (n : K)) (Set.range_nonempty _)
    ⟨x, by rintro _ ⟨n,rfl⟩; exact bd n⟩
  obtain ⟨_,⟨n,rfl⟩,hn,_⟩ := hs.exists_between (sub_lt_self s zero_lt_one)
  have hn' : (↑(n+1) : K) ≤ s := hs.1 ⟨n+1,rfl⟩
  push_cast at hn'
  linarith

private theorem denseQ [Archimedean K] {x y : K} (lt : x < y) :
    ∃ q : ℚ, x < q ∧ (q : K) < y := by
  let := Archimedean.floorRing K
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr lt)
  have hp : (0 : K) < n+1 := by positivity
  rw [div_lt_iff₀ hp] at hn
  refine ⟨(⌊x*(n+1)⌋ + 1 : ℚ) / (n+1), ?_⟩
  push_cast
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  exact ⟨Int.lt_floor_add_one _, by linarith [Int.floor_le (x*(n+1))]⟩

private theorem extQ [Archimedean K] {x y : K}
    (h : ∀ q : ℚ, (q : K) < x ↔ (q : K) < y) : x = y := by
  rcases lt_trichotomy x y with l | e | l
  · obtain ⟨q,a,b⟩ := denseQ l
    exact (a.asymm ((h q).mpr b)).elim
  · exact e
  · obtain ⟨q,a,b⟩ := denseQ l
    exact (a.asymm ((h q).mp b)).elim

def Matches (f : K → L) := ∀ (x : K) (q : ℚ), (q : K) < x ↔ (q : L) < f x

-- Step 2. Construct both directions by the same supremum recipe.
private theorem cuts [Archimedean K] [Archimedean L] (h : Complete L) :
    ∃ f : K → L, StrictMono f ∧ (∀ q : ℚ, f q = q) ∧ Matches f := by
  let S := fun x : K => {y : L | ∃ q : ℚ, (q : K) < x ∧ y = q}
  have bound (x : K) (r : ℚ) (hr : x ≤ r) : (r : L) ∈ upperBounds (S x) := by
    rintro _ ⟨q,hq,rfl⟩
    exact Rat.cast_le.mpr (Rat.cast_le.mp (hq.le.trans hr))
  have lub (x : K) : ∃ s, IsLUB (S x) s := by
    obtain ⟨q,_,hq⟩ := denseQ (sub_lt_self x zero_lt_one)
    obtain ⟨r,hr,_⟩ := denseQ (lt_add_one x)
    exact h _ ⟨q,q,hq,rfl⟩ ⟨r,bound x r hr.le⟩
  choose f hf using lub
  have mono : StrictMono f := by
    intro x y l
    obtain ⟨q,a,b⟩ := denseQ l
    obtain ⟨r,c,d⟩ := denseQ b
    exact lt_of_le_of_lt ((hf x).2 (bound x q a.le))
      (lt_of_lt_of_le (Rat.cast_lt.mpr (Rat.cast_lt.mp c)) ((hf y).1 ⟨r,d,rfl⟩))
  have fixQ (q : ℚ) : f q = q := by
    refine le_antisymm ((hf _).2 (bound _ q le_rfl)) ?_
    by_contra! l
    obtain ⟨r,a,b⟩ := denseQ l
    exact a.not_ge ((hf _).1 ⟨r,Rat.cast_lt.mpr (Rat.cast_lt.mp b),rfl⟩)
  exact ⟨f,mono,fixQ,fun x q => by rw [← fixQ q, mono.lt_iff_lt]⟩

omit [IsStrictOrderedRing L] in
private theorem inverse [Archimedean K] {f : K → L} {g : L → K}
    (hf : Matches f) (hg : Matches g) : Function.LeftInverse g f :=
  fun x => extQ fun q => ((hf x q).trans (hg (f x) q)).symm

-- Step 3. Rational decompositions of sums and positive products.
private theorem sumCut [Archimedean K] (x y : K) (r : ℚ) :
    (r : K) < x+y ↔ ∃ s t : ℚ, (s : K) < x ∧ (t : K) < y ∧ r = s+t := by
  constructor
  · intro l
    obtain ⟨s,a,b⟩ := denseQ (show (r : K)-y < x by linarith)
    exact ⟨s,r-s,b,by push_cast; linarith,by ring⟩
  · rintro ⟨s,t,a,b,rfl⟩
    rw [Rat.cast_add]
    exact add_lt_add a b

private theorem prodCut [Archimedean K] {x y : K} (hy : 0 < y) {r : ℚ} (hr : 0 < r) :
    (r : K) < x*y ↔ ∃ s t : ℚ, 0 < s ∧ 0 < t ∧ (s : K) < x ∧ (t : K) < y ∧ r = s*t := by
  constructor
  · intro l
    obtain ⟨s,a,b⟩ := denseQ ((div_lt_iff₀ hy).mpr l)
    have sp : (0 : K) < s := lt_trans (by positivity) a
    have ps : 0 < s := by exact_mod_cast sp
    refine ⟨s,r/s,ps,div_pos hr ps,b,?_,by field_simp⟩
    rw [Rat.cast_div, div_lt_iff₀ sp, mul_comm]
    exact (div_lt_iff₀ hy).mp a
  · rintro ⟨s,t,ps,pt,a,b,rfl⟩
    rw [Rat.cast_mul]
    exact (mul_lt_mul_of_pos_left b (by positivity : (0 : K) < s)).trans (mul_lt_mul_of_pos_right a hy)

def Laws (f : K → L) := Function.Bijective f ∧
  (∀ x y, f (x+y) = f x + f y) ∧ (∀ x y, f (x*y) = f x * f y)

private theorem arithmetic [Archimedean K] [Archimedean L] {f : K → L}
    (bij : Function.Bijective f) (mono : StrictMono f)
    (fixQ : ∀ q : ℚ, f q = q) (hf : Matches f) : Laws f := by
  have add (x y : K) : f (x+y) = f x + f y := by
    apply extQ
    intro r
    rw [← hf, sumCut, sumCut]
    simp only [hf x, hf y]
  have zero : f 0 = 0 := by simpa using fixQ 0
  have pos {x : K} (h : 0 < x) : 0 < f x := zero ▸ mono h
  have prod {x y : K} (hx : 0 < x) (hy : 0 < y) : f (x*y) = f x * f y := by
    apply extQ
    intro r
    rw [← hf]
    by_cases hr : 0 < r
    · rw [prodCut hy hr, prodCut (pos hy) hr]
      simp only [hf x, hf y]
    · have h := le_of_not_gt hr
      exact iff_of_true (lt_of_le_of_lt (by exact_mod_cast h) (mul_pos hx hy))
        (lt_of_le_of_lt (by exact_mod_cast h) (mul_pos (pos hx) (pos hy)))
  have neg (x : K) : f (-x) = -f x := by
    have e := add (-x) x
    rw [neg_add_cancel, zero] at e
    exact eq_neg_of_add_eq_zero_left e.symm
  refine ⟨bij,add,?_⟩
  intro x y
  rcases lt_trichotomy 0 x with hx | hx | hx
  · rcases lt_trichotomy 0 y with hy | hy | hy
    · exact prod hx hy
    · subst y; simp [zero]
    · simpa only [mul_neg,neg,neg_inj] using prod hx (neg_pos.mpr hy)
  · subst x; simp [zero]
  · rcases lt_trichotomy 0 y with hy | hy | hy
    · simpa only [neg_mul,neg,neg_inj] using prod (neg_pos.mpr hx) hy
    · subst y; simp [zero]
    · simpa only [neg_mul_neg,neg] using prod (neg_pos.mpr hx) (neg_pos.mpr hy)

-- Step 4. Supply the square-root fact used by the order argument.
private theorem square (h : Complete K) {x : K} (hx : 0 < x) :
    ∃ z : K, z ≠ 0 ∧ x = z^2 := by
  let S := {y : K | 0 ≤ y ∧ y^2 ≤ x}
  have z : (0 : K) ∈ S := ⟨le_rfl,by simpa using hx.le⟩
  have bd : x+1 ∈ upperBounds S := by
    intro y hy
    nlinarith [hy.2, sq_nonneg (y-1)]
  obtain ⟨s,hs⟩ := h S ⟨0,z⟩ ⟨_,bd⟩
  have sn := hs.1 z
  have up : x ≤ s^2 := by
    by_contra! l
    let d := min 1 ((x-s^2)/(2*s+2))
    have dp : 0 < d := lt_min zero_lt_one (div_pos (sub_pos.mpr l) (by linarith))
    have dl : d ≤ 1 := min_le_left _ _
    have dg : d*(2*s+2) ≤ x-s^2 :=
      (le_div_iff₀ (by linarith : 0 < 2*s+2)).mp (min_le_right _ _)
    have mem : s+d ∈ S := ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left dl dp.le]⟩
    linarith [hs.1 mem]
  have down : s^2 ≤ x := by
    by_contra! l
    have sp : 0 < s := lt_of_le_of_ne sn (by intro e; rw [← e] at l; nlinarith)
    let d := min s ((s^2-x)/(2*s))
    have dp : 0 < d := lt_min sp (div_pos (sub_pos.mpr l) (by positivity))
    have dl : d ≤ s := min_le_left _ _
    have dg : d*(2*s) ≤ s^2-x :=
      (le_div_iff₀ (by positivity : 0 < 2*s)).mp (min_le_right _ _)
    have ub : s-d ∈ upperBounds S := by
      intro y hy
      by_contra! gt
      have g : (s-d)^2 < y^2 := by nlinarith [mul_pos (sub_pos.mpr gt) (show 0 < y+(s-d) by linarith)]
      nlinarith [hy.2, sq_nonneg d]
    linarith [hs.2 ub]
  exact ⟨s,by intro e; rw [e] at up; nlinarith,le_antisymm up down⟩

private theorem forced [Archimedean L] (h : Complete K) {f θ : K → L}
    (hf : Matches f) (ht : Laws θ) : θ = f := by
  let e : K ≃+* L := ⟨Equiv.ofBijective θ ht.1,ht.2.2,ht.2.1⟩
  have _one : e 1 = 1 := map_one e
  have fixQ (r : ℚ) : e r = r := map_ratCast e r
  have pos {x : K} (hx : 0 < x) : 0 < e x := by
    obtain ⟨z,hz,rfl⟩ := square h hx
    rw [map_pow]
    exact sq_pos_of_ne_zero ((map_ne_zero_iff e e.injective).mpr hz)
  have mono : StrictMono e := by
    intro x y l
    have p := pos (sub_pos.mpr l)
    rwa [map_sub,sub_pos] at p
  funext x
  change e x = f x
  apply extQ
  intro r
  rw [← hf, ← fixQ r, mono.lt_iff_lt]

/-- ana.line.unique.proof. Uniqueness ranges over all additive multiplicative
bijections, including those for which no order hypothesis was given. -/
theorem unique (hk : Complete K) (hl : Complete L) :
    (∃! f : K → L, Laws f) ∧ ∀ f : K → L, Laws f → StrictMono f := by
  let : Archimedean K := arch hk
  let : Archimedean L := arch hl
  obtain ⟨f,mono,fixQ,hf⟩ := cuts (K := K) hl
  obtain ⟨g,_,_,hg⟩ := cuts (K := L) hk
  have bij : Function.Bijective f := ⟨(inverse hf hg).injective,(inverse hg hf).surjective⟩
  have laws := arithmetic bij mono fixQ hf
  exact ⟨⟨f,laws,fun _ ht => forced hk hf ht⟩,fun θ ht => (forced hk hf ht).symm ▸ mono⟩

end Arche.Lessons.RealLine.Unique
