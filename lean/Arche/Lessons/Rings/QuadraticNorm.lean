import Arche.Lessons.Rings.Euclid

namespace Arche.QuadraticNorm
open Arche.Lessons.Rings.Euclid

abbrev L (n : ℕ) := Zsqrtd (-(n:ℤ))

def N {n : ℕ} (a : L n) : ℤ := a.re^2 + n*a.im^2

noncomputable def embed (n : ℕ) : L n →+* ℂ :=
  Zsqrtd.lift ⟨(Real.sqrt n : ℂ)*Complex.I, by
    rw [mul_mul_mul_comm, Complex.I_mul_I, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
    simp⟩

variable {n : ℕ}

theorem coord (a : L n) :
    (embed n a).re = a.re ∧ (embed n a).im = a.im * Real.sqrt n := by
  simp [embed,Zsqrtd.lift_apply_apply]

theorem formula (a : L n) : (N a : ℝ) = ‖embed n a‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply,(coord a).1,(coord a).2,
    mul_mul_mul_comm (a.im:ℝ), Real.mul_self_sqrt (by positivity)]
  unfold N
  push_cast
  ring

theorem positive (hn : 0 < n) {a : L n} (ha : a ≠ 0) : 0 < N a := by
  unfold N
  by_cases hr : a.re = 0
  · have hi : a.im ≠ 0 := by
      intro hi
      apply ha
      ext <;> simp [hr,hi]
    positivity
  positivity

theorem mulN (a b : L n) : N (a*b) = N a * N b := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul,formula,formula,formula,map_mul,norm_mul,mul_pow]

theorem injective (hn : 0 < n) : Function.Injective (embed n) := by
  intro a b hab
  have hre := congrArg Complex.re hab
  have him := congrArg Complex.im hab
  rw [(coord a).1,(coord b).1] at hre
  rw [(coord a).2,(coord b).2] at him
  have h := mul_right_cancel₀ (show Real.sqrt (n:ℝ) ≠ 0 by positivity) him
  ext
  · exact_mod_cast hre
  · exact_mod_cast h

theorem domain (hn : 0 < n) : IsDomain (L n) := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  refine ⟨⟨?_⟩,inferInstance⟩
  intro a b hab
  have h := congrArg (embed n) hab
  rw [map_mul,map_zero,mul_eq_zero] at h
  exact h.imp (fun ha => injective hn (ha.trans (map_zero _).symm))
    (fun hb => injective hn (hb.trans (map_zero _).symm))

def delta (n : ℕ) (a : Nonzero (L n)) : ℕ := (N a.val).toNat

theorem deltaCast (hn : 0 < n) (a : Nonzero (L n)) :
    (delta n a : ℤ) = N a.val :=
  Int.toNat_of_nonneg (positive hn a.property).le

theorem normLaw (hn : 0 < n) : letI := domain hn; IsNorm (delta n) := by
  let _ := domain hn
  intro a b
  apply Int.ofNat_le.mp
  rw [deltaCast hn,deltaCast hn,mulN]
  exact le_mul_of_one_le_right (positive hn a.property).le
    (show (1:ℤ) ≤ N b.val from positive hn b.property)

theorem oddSquare (a : ℤ) : 1 ≤ (1-2*a)^2 := by
  rcases le_or_gt a 0 with h|h
  · nlinarith
  · have : 1 ≤ a := by omega
    nlinarith

theorem obstruction (hn : 3 ≤ n) (q : L n) :
    (1:ℤ)+n ≤ N ((⟨1,1⟩ : L n)-q*2) := by
  have h : (1:ℤ)+n ≤ (1-2*q.re)^2 + n*(1-2*q.im)^2 :=
    add_le_add (oddSquare _) (le_mul_of_one_le_right (by positivity) (oddSquare _))
  simp [N,Zsqrtd.re_mul,Zsqrtd.im_mul,mul_comm _ (2:ℤ)]
  nlinarith

theorem fails (hn : 3 ≤ n) : ¬ HasDivision (delta n) := by
  intro hd
  have hp : 0 < n := by omega
  have h2 : (2 : L n) ≠ 0 := by
    intro he
    have := congrArg Zsqrtd.re he
    norm_num at this
  obtain ⟨q,r,he,hr⟩ := hd ⟨2,h2⟩ ⟨1,1⟩
  have hh := obstruction hn q
  have h4 : N (2 : L n) ≤ (1:ℤ)+n := by norm_num [N]; omega
  replace hh := h4.trans hh
  change (⟨1,1⟩ : L n) = q*2 + r at he
  rw [he,add_sub_cancel_left] at hh
  rcases hr with h|⟨h,lt⟩
  · rw [h] at hh
    norm_num [N] at hh
  · have hi := Int.ofNat_lt.mpr lt
    rw [deltaCast hp,deltaCast hp] at hi
    exact (not_lt.mpr hh) hi

noncomputable def near (n : ℕ) (z : ℂ) : L n := ⟨round z.re,round (z.im / Real.sqrt n)⟩

theorem distance (hn : 0 < n) (z : ℂ) (q : L n) :
    ‖z-embed n q‖^2 = (z.re-q.re)^2 + n*(z.im / Real.sqrt n - q.im)^2 := by
  have hs : 0 < Real.sqrt (n:ℝ) := by positivity
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    (coord q).1,(coord q).2,← sq,← sq,
    show z.im-(q.im:ℝ)*Real.sqrt n = (z.im / Real.sqrt n - q.im)*Real.sqrt n by
      rw [sub_mul,div_mul_cancel₀ _ hs.ne'],mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem nearest (hn : 0 < n) (z : ℂ) :
    (∀ p : L n, ‖z-embed n (near n z)‖^2 ≤ ‖z-embed n p‖^2) ∧
    ‖z-embed n (near n z)‖^2 ≤ (1+(n:ℝ))/4 := by
  have hs (x : ℝ) : (x-round x)^2 ≤ (1/2:ℝ)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round x) 2
  have hl (x : ℝ) (k : ℤ) : (x-round x)^2 ≤ (x-k)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (round_le x k) 2
  rw [distance hn]
  constructor
  · intro p
    rw [distance hn]
    exact add_le_add (hl _ _) (mul_le_mul_of_nonneg_left (hl _ _) (by positivity))
  · exact (add_le_add (hs _) (mul_le_mul_of_nonneg_left (hs _) (Nat.cast_nonneg n))).trans
      (by right; ring)

theorem divideSmall (hn : 0 < n) (hn' : n ≤ 2) (a b : L n) (ha : a ≠ 0) :
    ∃ q r : L n, b = q*a+r ∧ N r < N a := by
  let z := embed n b / embed n a
  let q := near n z
  have hpos : 0 < ‖embed n a‖^2 := by
    rw [← formula]
    exact_mod_cast positive hn ha
  have hne : embed n a ≠ 0 := by intro h; simp [h] at hpos
  have hdist : ‖z-embed n q‖^2 < 1 := by
    have hn2 : (n:ℝ) ≤ 2 := by exact_mod_cast hn'
    exact (nearest hn z).2.trans_lt (by linarith)
  refine ⟨q,b-q*a,(add_sub_cancel _ _).symm,?_⟩
  apply (Int.cast_lt (R := ℝ)).mp
  rw [formula,formula,map_sub,map_mul,
    show embed n b-embed n q*embed n a = (z-embed n q)*embed n a by
      unfold z; rw [sub_mul,div_mul_cancel₀ _ hne],norm_mul,mul_pow]
  simpa using mul_lt_mul_of_pos_right hdist hpos

theorem holds (hn : 0 < n) (hn' : n ≤ 2) :
    letI := domain hn; IsPair (delta n) := by
  let _ := domain hn
  refine ⟨normLaw hn,?_⟩
  intro a b
  obtain ⟨q,r,h,hr⟩ := divideSmall hn hn' a.val b a.property
  refine ⟨q,r,h,?_⟩
  by_cases he : r = 0
  · exact Or.inl he
  refine Or.inr ⟨he,Int.ofNat_lt.mp ?_⟩
  rw [deltaCast hn,deltaCast hn]
  exact hr

theorem midpoint (hn : 0 < n) :
    ∀ q : L n, (1+(n:ℝ))/4 ≤ ‖(⟨1/2,Real.sqrt n/2⟩:ℂ)-embed n q‖^2 := by
  intro q
  have hs : Real.sqrt (n:ℝ) ≠ 0 := by positivity
  have lower (x : ℤ) : (1:ℝ)/4 ≤ (1/2-x)^2 := by
    have h : (1:ℝ) ≤ (1-2*(x:ℝ))^2 := by exact_mod_cast oddSquare x
    linarith
  rw [distance hn]
  change _ ≤ (1/2-(q.re:ℝ))^2 + n*(Real.sqrt n/2/Real.sqrt n-q.im)^2
  rw [show Real.sqrt (n:ℝ)/2/Real.sqrt n = 1/2 by field_simp]
  nlinarith [lower q.re, mul_le_mul_of_nonneg_left (lower q.im) (Nat.cast_nonneg (α := ℝ) n)]

abbrev G := L 1

theorem principal : IsPrincipalIdealRing G := by
  let _ : IsDomain G := domain (by decide : 0 < 1)
  constructor
  intro I
  obtain ⟨a,ha,_⟩ := (generator G).2 ⟨delta 1,holds (by decide) (by decide)⟩ I
  exact ⟨a,ha⟩

theorem unique : UniqueFactorizationMonoid G := by
  let _ : IsDomain G := domain (by decide : 0 < 1)
  let _ := principal
  exact PrincipalIdealRing.to_uniqueFactorizationMonoid

theorem finiteQuotient (I : Ideal G) (hI : I ≠ ⊥) : Finite (G ⧸ I) := by
  obtain ⟨a,ha⟩ := (principal.principal I).principal
  change I = Ideal.span {a} at ha
  have hne : a ≠ 0 := by
    intro he
    rw [he,Ideal.span_singleton_eq_bot.mpr rfl] at ha
    exact hI ha
  have hin : a ∈ I := by rw [ha]; exact Ideal.mem_span_singleton_self _
  let M := N a
  let box := Set.Icc (-M) M
  have hb : box.Finite := Set.finite_Icc _ _
  let f : ℤ × ℤ → G ⧸ I := fun p => Ideal.Quotient.mk I ⟨p.1,p.2⟩
  suffices Set.univ ⊆ f '' (box ×ˢ box) from
    Set.finite_univ_iff.mp (((hb.prod hb).image f).subset this)
  intro x _
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q,r,he,hr⟩ := divideSmall (by decide : 0 < 1) (by decide) a b hne
  have bound : r.re^2 + r.im^2 < M := by simpa [N,M] using hr
  have h1 : r.re ∈ box := by
    change -M ≤ r.re ∧ r.re ≤ M
    constructor <;> nlinarith [sq_nonneg r.im]
  have h2 : r.im ∈ box := by
    change -M ≤ r.im ∧ r.im ≤ M
    constructor <;> nlinarith [sq_nonneg r.re]
  refine ⟨(r.re,r.im),⟨h1,h2⟩,?_⟩
  change Ideal.Quotient.mk I r = Ideal.Quotient.mk I b
  rw [he,map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hin,mul_zero,zero_add]

theorem normProperties (hn : 0 < n) :
    Function.Injective (embed n) ∧ IsDomain (L n) ∧
    (∀ a : L n, (N a : ℝ) = ‖embed n a‖^2) ∧
    (∀ a : L n, a ≠ 0 → 0 < N a) ∧
    (∀ a b : L n, N (a*b) = N a*N b) ∧
    (letI := domain hn; IsNorm (delta n)) :=
  ⟨injective hn,domain hn,formula,fun _ ha => positive hn ha,mulN,normLaw hn⟩

theorem criterion (hn : 0 < n) :
    letI := domain hn; IsPair (delta n) ↔ n = 1 ∨ n = 2 := by
  let _ := domain hn
  constructor
  · intro h
    by_contra he
    exact fails (by omega : 3 ≤ n) h.2
  · intro h
    exact holds hn (by omega)

theorem exampleTwo : (⟨3,2⟩ : L 2) = 1 * 5 + ⟨-2,2⟩ ∧
    N (⟨-2,2⟩ : L 2) = 12 ∧ N (5 : L 2) = 25 := by decide

theorem anyNearest (hn : 0 < n) (z : ℂ) (q : L n)
    (hx : ∀ a : ℤ, |z.re - q.re| ≤ |z.re - a|)
    (hy : ∀ b : ℤ, |z.im / Real.sqrt n - q.im| ≤ |z.im / Real.sqrt n - b|) :
    (∀ p : L n, ‖z-embed n q‖^2 ≤ ‖z-embed n p‖^2) ∧
    ‖z-embed n q‖^2 ≤ (1+(n:ℝ))/4 := by
  have h (p : L n) : ‖z-embed n q‖^2 ≤ ‖z-embed n p‖^2 := by
    rw [distance hn,distance hn]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hx p.re) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hy p.im) 2
    simp only [sq_abs] at h1 h2
    exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact ⟨h,(h (near n z)).trans (nearest hn z).2⟩

theorem allCentres (hn : 0 < n) (v : L n) :
    let z : ℂ := ⟨1/2,Real.sqrt n/2⟩;
    (∀ p : L n, (1+(n:ℝ))/4 ≤ ‖(z+embed n v)-embed n p‖^2) ∧
      ‖(z+embed n v)-embed n (near n z + v)‖^2 = (1+(n:ℝ))/4 := by
  intro z
  have h := midpoint hn
  refine ⟨fun p => ?_,?_⟩
  · have hh := h (p-v)
    change _ ≤ ‖z-embed n (p-v)‖^2 at hh
    rw [map_sub,show z-(embed n p-embed n v) = z+embed n v-embed n p by ring] at hh
    exact hh
  · rw [map_add,add_sub_add_right_eq_sub]
    exact le_antisymm (nearest hn z).2 (h _)

theorem gaussian : IsDomain G ∧ IsPrincipalIdealRing G ∧ ∀ I : Ideal G, Parts (delta 1) I := by
  let hd := domain (by decide : 0 < 1)
  exact ⟨hd, principal, (generator G).1 (delta 1) (holds (by decide) (by decide))⟩

theorem obstructionFull (hn : 3 ≤ n) :
    (∀ q : L n, let r := (⟨1,1⟩ : L n)-q*2;
                 r ≠ 0 ∧ (1:ℤ)+n ≤ N r) ∧
    N (2 : L n) = 4 ∧ 4 ≤ (1:ℤ)+n ∧ ¬ HasDivision (delta n) := by
  refine ⟨fun q => ⟨?_,obstruction hn q⟩,by norm_num [N],by omega,fails hn⟩
  intro he
  have h := obstruction hn q
  rw [he] at h
  simp [N] at h; omega

theorem lattice (hn : 0 < n) :
    (∀ (z : ℂ) (q : L n),
      (∀ a : ℤ, |z.re - q.re| ≤ |z.re - a|) →
      (∀ b : ℤ, |z.im / Real.sqrt n - q.im| ≤ |z.im / Real.sqrt n - b|) →
      (∀ p : L n, ‖z-embed n q‖^2 ≤ ‖z-embed n p‖^2) ∧
      ‖z-embed n q‖^2 ≤ (1+(n:ℝ))/4) ∧
    (∀ v : L n, let z : ℂ := ⟨1/2,Real.sqrt n/2⟩;
                 (∀ p : L n, (1+(n:ℝ))/4 ≤ ‖(z+embed n v)-embed n p‖^2) ∧
                 ‖(z+embed n v)-embed n (near n z + v)‖^2 = (1+(n:ℝ))/4) :=
  ⟨anyNearest hn, allCentres hn⟩

end Arche.QuadraticNorm
