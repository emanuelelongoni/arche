import Mathlib
import Arche.Lessons.GenusTheory.Shared

/-! Composition of forms. -/

namespace Arche.Lessons.GenusTheory.Composition
open QuadraticAlgebra Ideal
open Arche.Lessons.QuadraticIdeals
open Arche.Lessons.QuadraticIdeals.Forms (Form eval equivalent)
open Shared
variable {d k : ℤ} [Disc d k]

/-- Step 1. The coefficients of `X` and `Y` come from the products of the basis elements. -/
lemma general {I J : Ideal (R d k)} {f g h : Form (d ^ 2 - 4 * k)}
    (hf : Belongs f I) (hg : Belongs g J) (hh : Belongs h (I * J)) :
    ∃ p q : Fin 4 → ℤ, ∀ x y u v : ℤ, eval f x y * eval g u v =
      eval h (p 0 * (x * u) + p 1 * (x * v) + p 2 * (y * u) + p 3 * (y * v))
        (q 0 * (x * u) + q 1 * (x * v) + q 2 * (y * u) + q 3 * (y * v)) := by
  have hI := hf.ne_bot
  have hJ := hg.ne_bot
  obtain ⟨α, β, b1, e1⟩ := hf
  obtain ⟨α', β', b2, e2⟩ := hg
  obtain ⟨α'', β'', b3, e3⟩ := hh
  have mα : α ∈ I := (b1.1 α).mpr ⟨1, 0, by simp⟩
  have mβ : β ∈ I := (b1.1 β).mpr ⟨0, 1, by simp⟩
  have mα' : α' ∈ J := (b2.1 α').mpr ⟨1, 0, by simp⟩
  have mβ' : β' ∈ J := (b2.1 β').mpr ⟨0, 1, by simp⟩
  obtain ⟨p0, q0, h0⟩ := (b3.1 _).mp (Ideal.mul_mem_mul mα mα')
  obtain ⟨p1, q1, h1⟩ := (b3.1 _).mp (Ideal.mul_mem_mul mα mβ')
  obtain ⟨p2, q2, h2⟩ := (b3.1 _).mp (Ideal.mul_mem_mul mβ mα')
  obtain ⟨p3, q3, h3⟩ := (b3.1 _).mp (Ideal.mul_mem_mul mβ mβ')
  refine ⟨![p0, p1, p2, p3], ![q0, q1, q2, q3], fun x y u v => ?_⟩
  have pos : (absNorm (I * J) : ℤ) ≠ 0 := by
    exact_mod_cast (absNorm_pos (mul_ne_zero hI hJ)).ne'
  apply mul_left_cancel₀ pos
  have prod : ((x : R d k) * α + (y : R d k) * β) * ((u : R d k) * α' + (v : R d k) * β') =
      ((p0 * (x * u) + p1 * (x * v) + p2 * (y * u) + p3 * (y * v) : ℤ) : R d k) * α'' +
      ((q0 * (x * u) + q1 * (x * v) + q2 * (y * u) + q3 * (y * v) : ℤ) : R d k) * β'' := by
    push_cast
    linear_combination (x * u : R d k) * h0 + (x * v : R d k) * h1 + (y * u : R d k) * h2 +
      (y * v : R d k) * h3
  have n := congrArg nm prod
  rw [nm, map_mul, e3] at n
  change _ = (absNorm (I * J) : ℤ) * eval h _ _
  rw [show ![p0, p1, p2, p3] 0 = p0 from rfl, show ![p0, p1, p2, p3] 1 = p1 from rfl,
    show ![p0, p1, p2, p3] 2 = p2 from rfl, show ![p0, p1, p2, p3] 3 = p3 from rfl,
    show ![q0, q1, q2, q3] 0 = q0 from rfl, show ![q0, q1, q2, q3] 1 = q1 from rfl,
    show ![q0, q1, q2, q3] 2 = q2 from rfl, show ![q0, q1, q2, q3] 3 = q3 from rfl, ← n,
    show QuadraticAlgebra.norm ((x : R d k) * α + (y : R d k) * β) = _ from e1 x y,
    show QuadraticAlgebra.norm ((u : R d k) * α' + (v : R d k) * β') = _ from e2 u v, map_mul]
  push_cast; ring

/-- `F = (a, b, a'c)`, `G = (a', b, ac)` and `H = (aa', b, c)`. -/
structure Dirichlet {D : ℤ} (F G H : Form D) : Prop where
  b1 : G.b = F.b
  b2 : H.b = F.b
  c1 : F.c = G.a * H.c
  c2 : G.c = F.a * H.c
  a : H.a = F.a * G.a

/-- Step 2. That `a` and `a'` are coprime is not used. -/
lemma dirichlet {F G H : Form (d ^ 2 - 4 * k)} (h : Dirichlet F G H) :
    (∃ I J : Ideal (R d k), Belongs F I ∧ Belongs G J ∧ Belongs H (I * J)) ∧
    ∀ x y u v : ℤ, eval F x y * eval G u v =
      eval H (x * u - H.c * y * v) (F.a * x * v + G.a * y * u + F.b * y * v) := by
  obtain ⟨t, ht⟩ := parity F
  let β : R d k := ⟨t, 1⟩
  obtain ⟨bF, nF, sF, eF⟩ := lattice F β rfl ht
  obtain ⟨bG, nG, -, eG⟩ := lattice G β rfl (h.b1.trans ht)
  obtain ⟨bH, nH, sH, eH⟩ := lattice H β rfl (h.b2.trans ht)
  let I : Ideal (R d k) := span {(F.a : R d k), β}
  let J : Ideal (R d k) := span {(G.a : R d k), β}
  let L : Ideal (R d k) := span {(H.a : R d k), β}
  have aa : (H.a : R d k) = F.a * G.a := by rw [h.a]; push_cast; rfl
  have mA : (H.a : R d k) ∈ L := subset_span (by simp)
  have mβ : β ∈ L := subset_span (by simp)
  -- the four generators of `IJ` lie in `L`
  have le : I * J ≤ L := by
    rw [span_pair_mul_span_pair, span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    change z ∈ L
    rcases hz with rfl | rfl | rfl | rfl
    · rw [← aa]; exact mA
    · exact L.mul_mem_left _ mβ
    · exact L.mul_mem_right _ mβ
    · rw [sH]
      exact L.sub_mem (L.mul_mem_left _ mβ) (L.mul_mem_right _ mA)
  have nz (z : ℤ) (I : Ideal (R d k)) (e : (absNorm I : ℤ) = z) (p : 0 < z) : I ≠ ⊥ := by
    rintro rfl; simp at e; omega
  have eq : I * J = L := by
    refine eq_of_le le ?_ (nz _ _ nH H.pos)
    have : ((absNorm (I * J) : ℕ) : ℤ) = (absNorm L : ℕ) := by
      rw [map_mul, Nat.cast_mul, nF, nG, nH, h.a]
    exact_mod_cast this
  refine ⟨⟨I, J, ⟨_, _, bF, fun x y => by rw [nF]; exact eF x y⟩,
    ⟨_, _, bG, fun x y => by rw [nG]; exact eG x y⟩, ?_⟩, fun x y u v => ?_⟩
  · rw [eq]; exact ⟨_, _, bH, fun x y => by rw [nH]; exact eH x y⟩
  · have prod : ((x : R d k) * (F.a : R d k) + (y : R d k) * β) *
        ((u : R d k) * (G.a : R d k) + (v : R d k) * β) =
        ((x * u - H.c * y * v : ℤ) : R d k) * (H.a : R d k) +
          ((F.a * x * v + G.a * y * u + F.b * y * v : ℤ) : R d k) * β := by
      rw [h.b2] at sH
      push_cast
      linear_combination (y * v : R d k) * sH - (x * u : R d k) * aa
    have n := congrArg nm prod
    rw [nm, map_mul, eH] at n
    apply mul_left_cancel₀ H.pos.ne'
    rw [← n, show QuadraticAlgebra.norm ((x : R d k) * (F.a : R d k) + (y : R d k) * β) = _ from eF x y,
      show QuadraticAlgebra.norm ((u : R d k) * (G.a : R d k) + (v : R d k) * β) = _ from eG u v, h.a]
    ring

omit [Disc d k] in
lemma eval_scale {D : ℤ} (f : Form D) (g x y : ℤ) :
    eval f (g * x) (g * y) = g ^ 2 * eval f x y := by unfold eval; ring

lemma eval_pos (f : Form (d ^ 2 - 4 * k)) {x y : ℤ} (h : ¬ (x = 0 ∧ y = 0)) : 0 < eval f x y := by
  have neg := (inferInstance : Disc d k).neg
  have p := f.pos
  have e : 4 * f.a * eval f x y = (2 * f.a * x + f.b * y) ^ 2 - (d ^ 2 - 4 * k) * y ^ 2 := by
    unfold eval; linear_combination (-y ^ 2) * f.disc
  have : 0 < 4 * f.a * eval f x y := by
    rw [e]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := fun hx => h ⟨hx, hy⟩
      have : 0 < (2 * f.a * x) ^ 2 := by positivity
      rw [hy]; linarith
    · have := mul_pos (neg_pos.mpr neg) (sq_pos_of_ne_zero hy)
      nlinarith [sq_nonneg (2 * f.a * x + f.b * y)]
  exact pos_of_mul_pos_right this (by linarith)

/-- Step 3, first half: no prime divides the three coefficients. -/
lemma primitive (f : Form (d ^ 2 - 4 * k)) (l : ℕ) (hl : l.Prime)
    (ha : (l : ℤ) ∣ f.a) (hb : (l : ℤ) ∣ f.b) (hc : (l : ℤ) ∣ f.c) : False := by
  obtain ⟨a, ea⟩ := ha
  obtain ⟨b, eb⟩ := hb
  obtain ⟨c, ec⟩ := hc
  have fund := (inferInstance : Disc d k).fund
  have e : d ^ 2 - 4 * k = (l : ℤ) ^ 2 * (b ^ 2 - 4 * a * c) := by
    rw [← f.disc, ea, eb, ec]; ring
  rcases hl.eq_two_or_odd' with rfl | odd
  · have := fund.2.1 (b ^ 2 - 4 * a * c) (by rw [e]; norm_num)
    have s : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
      have : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
    have e4 : b ^ 2 - 4 * a * c = b ^ 2 - 4 * (a * c) := by ring
    rw [e4] at this
    omega
  · exact fund.2.2 l hl odd ⟨_, e⟩

/-- Step 3. -/
lemma values (f : Form (d ^ 2 - 4 * k)) (M : ℕ) (hM : 1 ≤ M) :
    ∃ x y : ℤ, IsCoprime x y ∧ 0 < eval f x y ∧ IsCoprime (eval f x y) M := by
  classical
  -- a pair for each prime number
  have local_ (l : ℕ) (hl : l.Prime) : ∃ p : ℤ × ℤ, ¬ (l : ℤ) ∣ eval f p.1 p.2 := by
    by_contra! h
    have h1 := h (1, 0)
    have h2 := h (0, 1)
    have h3 := h (1, 1)
    simp [eval] at h1 h2 h3
    exact primitive f l hl h1 ((Int.dvd_add_right h1).mp ((Int.dvd_add_left h2).mp h3)) h2
  choose! p hp using local_
  -- the Chinese remainder theorem
  have crt (g : ℕ → ℤ) : ∃ x : ℤ, ∀ l ∈ M.primeFactors, x ≡ g l [ZMOD l] := by
    refine Shared.crt M.primeFactors (fun l => (l : ℤ)) (fun i hi j hj ne => ?_) g
    exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr ne)
  obtain ⟨x0, hx⟩ := crt fun l => (p l).1
  obtain ⟨y0, hy⟩ := crt fun l => (p l).2
  have good : ∃ x y : ℤ, ¬ (x = 0 ∧ y = 0) ∧ ∀ l ∈ M.primeFactors, ¬ (l : ℤ) ∣ eval f x y := by
    by_cases one : M = 1
    · exact ⟨1, 0, by simp, by simp [one]⟩
    · have key : ∀ l ∈ M.primeFactors, ¬ (l : ℤ) ∣ eval f x0 y0 := by
        intro l hl hd
        refine hp l (Nat.prime_of_mem_primeFactors hl) ?_
        have c : eval f x0 y0 ≡ eval f (p l).1 (p l).2 [ZMOD l] := by
          unfold eval
          exact ((((hx l hl).pow 2).mul_left _).add (((hx l hl).mul_left _).mul (hy l hl))).add
            (((hy l hl).pow 2).mul_left _)
        exact c.dvd_iff.mp hd
      refine ⟨x0, y0, ?_, key⟩
      rintro ⟨rfl, rfl⟩
      obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd one
      exact key l (Nat.mem_primeFactors.mpr ⟨hl, hd, by omega⟩) (by simp [eval])
  obtain ⟨x, y, ne, ok⟩ := good
  -- divide by the greatest common divisor
  have g0 : 0 < Int.gcd x y := Int.gcd_pos_iff.mpr (by tauto)
  obtain ⟨x', y', cop, ex, ey⟩ := Int.exists_gcd_one g0
  have ev : eval f x y = (Int.gcd x y : ℤ) ^ 2 * eval f x' y' := by
    rw [← eval_scale, mul_comm _ x', mul_comm _ y', ← ex, ← ey]
  refine ⟨x', y', Int.isCoprime_iff_gcd_eq_one.mpr cop, eval_pos f ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩; simp at cop
  · rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd hg
    have h1 : (l : ℤ) ∣ eval f x' y' := (Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_left _ _)
    have h2 : (l : ℤ) ∣ M := (Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_right _ _)
    exact ok l (Nat.mem_primeFactors.mpr ⟨hl, by exact_mod_cast h2, by omega⟩)
      (ev ▸ Dvd.dvd.mul_left h1 _)

/-- The substitution `x ↦ x + ty`. -/
lemma shift {D : ℤ} (f : Form D) (t : ℤ) :
    ∃ g : Form D, equivalent g f ∧ g.a = f.a ∧ g.b = f.b + 2 * f.a * t := by
  refine ⟨⟨f.a, f.b + 2 * f.a * t, f.a * t ^ 2 + f.b * t + f.c, f.pos, ?_⟩,
    ⟨⟨1, 0, t, 1⟩, by simp [Forms.det], fun x y => ?_⟩, rfl, rfl⟩
  · linear_combination f.disc
  · simp only [eval]; ring

lemma trans_equiv {D : ℤ} {f g h : Form D} (a : equivalent f g) (b : equivalent g h) :
    equivalent f h := by
  obtain ⟨m, dm, em⟩ := a
  obtain ⟨n, dn, en⟩ := b
  refine ⟨Forms.change n m, ?_, fun x y => ?_⟩
  · have : Forms.det (Forms.change n m) = Forms.det n * Forms.det m := by
      simp only [Forms.det, Forms.change]; ring
    rw [this, dm, dn, one_mul]
  · rw [em, en]; simp only [Forms.change]; congr 1 <;> ring

/-- Step 4. -/
lemma united (f g : Form (d ^ 2 - 4 * k)) :
    ∃ F G H : Form (d ^ 2 - 4 * k), Dirichlet F G H ∧ IsCoprime F.a G.a ∧
      equivalent F f ∧ equivalent G g := by
  have fa := f.pos
  obtain ⟨x, y, cop, pos, cp⟩ := values g (2 * f.a).natAbs (by omega)
  -- a matrix of determinant one with the first column `(x, y)`
  obtain ⟨s, r, hrs⟩ := cop
  let g₁ : Form (d ^ 2 - 4 * k) := ⟨eval g x y, 2 * g.a * x * (-r) + g.b * (x * s + y * (-r)) + 2 * g.c * y * s,
    eval g (-r) s, pos, by
      unfold eval
      linear_combination g.disc + (g.b ^ 2 - 4 * g.a * g.c) * (s * x + r * y + 1) * hrs⟩
  have e₁ : equivalent g₁ g := by
    refine ⟨⟨x, y, -r, s⟩, by simp only [Forms.det]; linarith, fun X Y => ?_⟩
    simp only [g₁, eval]; ring
  have cp' : IsCoprime (eval g x y) (2 * f.a) := by
    rwa [Int.natCast_natAbs, abs_of_pos (by linarith)] at cp
  have cpa : IsCoprime f.a g₁.a := (cp'.of_mul_right_right).symm
  -- a common middle coefficient
  obtain ⟨p, hp⟩ := parity f
  obtain ⟨q, hq⟩ := parity g₁
  obtain ⟨u, v, huv⟩ := cpa
  obtain ⟨F, eF, aF, bF⟩ := shift f ((q - p) * u)
  obtain ⟨G, eG, aG, bG⟩ := shift g₁ (-((q - p) * v))
  have bb : G.b = F.b := by
    rw [bF, bG, hp, hq]; linear_combination -2 * (q - p) * huv
  -- `4aa'` divides `b² - D`
  have ac : F.a * F.c = G.a * G.c := by
    have h1 := F.disc
    have h2 := G.disc
    rw [bb] at h2; linarith
  have cFG : IsCoprime F.a G.a := by rw [aF, aG]; exact ⟨u, v, huv⟩
  obtain ⟨c, hc⟩ : G.a ∣ F.c := cFG.symm.dvd_of_dvd_mul_left ⟨_, ac⟩
  have hc' : G.c = F.a * c := by
    apply mul_left_cancel₀ G.pos.ne'
    rw [← ac, hc]; ring
  exact ⟨F, G, ⟨F.a * G.a, F.b, c, mul_pos F.pos G.pos, by
    linear_combination F.disc + 4 * F.a * hc⟩, ⟨bb, rfl, hc, hc', rfl⟩, cFG, eF, trans_equiv eG e₁⟩

/-- nt.genus.composition.proof. Parts (a), (b), (c) for the ring of integers of the quadratic field
of discriminant `D = d² - 4k < 0`. -/
theorem composition :
    (∀ I J : Ideal (R d k), I ≠ ⊥ → J ≠ ⊥ →
      (∃ f g h : Form (d ^ 2 - 4 * k), Belongs f I ∧ Belongs g J ∧ Belongs h (I * J)) ∧
      ∀ f g h : Form (d ^ 2 - 4 * k), Belongs f I → Belongs g J → Belongs h (I * J) →
      ∃ p q : Fin 4 → ℤ, ∀ x y u v : ℤ, eval f x y * eval g u v =
        eval h (p 0 * (x * u) + p 1 * (x * v) + p 2 * (y * u) + p 3 * (y * v))
          (q 0 * (x * u) + q 1 * (x * v) + q 2 * (y * u) + q 3 * (y * v))) ∧
    (∀ a a' b c : ℤ, ∀ (ha : 0 < a) (ha' : 0 < a') (hD : b ^ 2 - 4 * (a * a') * c = d ^ 2 - 4 * k),
      (∃ I J : Ideal (R d k),
        Belongs (⟨a, b, a' * c, ha, by rw [← hD]; ring⟩ : Form (d ^ 2 - 4 * k)) I ∧
        Belongs (⟨a', b, a * c, ha', by rw [← hD]; ring⟩ : Form (d ^ 2 - 4 * k)) J ∧
        Belongs (⟨a * a', b, c, mul_pos ha ha', hD⟩ : Form (d ^ 2 - 4 * k)) (I * J)) ∧
      ∀ x y u v : ℤ, (a * x ^ 2 + b * x * y + a' * c * y ^ 2) * (a' * u ^ 2 + b * u * v + a * c * v ^ 2) =
        a * a' * (x * u - c * y * v) ^ 2 +
          b * (x * u - c * y * v) * (a * x * v + a' * y * u + b * y * v) +
          c * (a * x * v + a' * y * u + b * y * v) ^ 2) ∧
    (∀ f : Form (d ^ 2 - 4 * k), ∀ M : ℕ, 1 ≤ M →
      ∃ x y : ℤ, IsCoprime x y ∧ 0 < eval f x y ∧ IsCoprime (eval f x y) M) ∧
    ∀ f g : Form (d ^ 2 - 4 * k), ∃ F G : Form (d ^ 2 - 4 * k), ∃ c : ℤ,
      equivalent F f ∧ equivalent G g ∧ IsCoprime F.a G.a ∧ G.b = F.b ∧ F.c = G.a * c ∧
      G.c = F.a * c := by
  refine ⟨fun I J hI hJ => ⟨?_, fun f g h => general⟩, fun a a' b c ha ha' hD => ?_, values,
    fun f g => ?_⟩
  · obtain ⟨f, hf⟩ := exists_form I hI
    obtain ⟨g, hg⟩ := exists_form J hJ
    obtain ⟨h, hh⟩ := exists_form (I * J) (mul_ne_zero hI hJ)
    exact ⟨f, g, h, hf, hg, hh⟩
  · exact dirichlet (F := ⟨a, b, a' * c, ha, _⟩) (G := ⟨a', b, a * c, ha', _⟩)
      (H := ⟨a * a', b, c, mul_pos ha ha', hD⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨F, G, H, h, cop, e1, e2⟩ := united f g
    exact ⟨F, G, H.c, e1, e2, cop, h.b1, h.c1, h.c2⟩

end Arche.Lessons.GenusTheory.Composition

