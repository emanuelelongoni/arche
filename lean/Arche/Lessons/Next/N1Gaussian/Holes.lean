import Arche.Lessons.Rings.GaussianAxes

/-! # Discs without Gaussian primes -/

namespace Arche.Lessons.Next.N1Gaussian.Holes
open Arche.Gauss

/-- There are finitely many Gaussian integers in a disc about `0`. -/
theorem finite_disc (R : ℝ) : {d : G | ‖(d : ℂ)‖ ≤ R}.Finite := by
  have inj : Function.Injective fun d : G => (d.re, d.im) := fun a b h =>
    Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine Set.Finite.of_finite_image (f := fun d : G => (d.re, d.im)) ?_ inj.injOn
  refine ((Set.finite_Icc (-⌈R⌉) ⌈R⌉).prod (Set.finite_Icc (-⌈R⌉) ⌈R⌉)).subset ?_
  rintro _ ⟨d, hd, rfl⟩
  have key : ∀ x : ℤ, |(x : ℝ)| ≤ R → x ∈ Set.Icc (-⌈R⌉) ⌈R⌉ := fun x hx => by
    have : |x| ≤ ⌈R⌉ := by exact_mod_cast hx.trans (Int.le_ceil R)
    exact abs_le.mp this
  refine ⟨key _ ?_, key _ ?_⟩
  · rw [GaussianInt.intCast_re]; exact (Complex.abs_re_le_norm _).trans hd
  · rw [GaussianInt.intCast_im]; exact (Complex.abs_im_le_norm _).trans hd

/-- Step 1: Gaussian primes that divide different prime numbers generate the unit ideal. -/
theorem step1 {ρ σ : G} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (dp : ρ ∣ (p : G)) (dq : σ ∣ (q : G)) : IsCoprime (Ideal.span {ρ}) (Ideal.span {σ}) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  -- the sum of the two ideals has one generator `g`
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Ideal.span {ρ} ⊔ Ideal.span {σ})).principal
  change _ = Ideal.span {g} at hg
  have gρ : g ∣ ρ := Ideal.span_singleton_le_span_singleton.mp (hg ▸ le_sup_left)
  have gσ : g ∣ σ := Ideal.span_singleton_le_span_singleton.mp (hg ▸ le_sup_right)
  rw [hg, Ideal.span_singleton_eq_top]
  by_contra nu
  have g0 : g ≠ 0 := fun h => by
    have := zero_dvd_iff.mp (h ▸ gρ.trans dp)
    exact hp.ne_zero (by exact_mod_cast this)
  obtain ⟨τ, hτ, d⟩ := WfDvdMonoid.exists_irreducible_factor nu g0
  exact ne ((onePrime hτ.prime).unique ⟨hp, d.trans (gρ.trans dp)⟩ ⟨hq, d.trans (gσ.trans dq)⟩)

/-- `ring.gauss.holes.proof`, with the statement `ring.gauss.holes`. -/
theorem holes (R : ℝ) (_ : 0 < R) :
    ∃ w : G, ¬ ∃ z : G, Prime z ∧ ‖(z : ℂ) - (w : ℂ)‖ ≤ R := by
  -- the Gaussian integers `d` of the disc, a prime number `p d` for each, and `ρ d ∣ p d`
  let D := {d : G // ‖(d : ℂ)‖ ≤ R}
  have : Finite D := (finite_disc R).to_subtype
  have : Fintype D := Fintype.ofFinite D
  have : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  let p : D ↪ {p : ℕ // p.Prime} :=
    (Fintype.equivFin D).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding _))
  have ex : ∀ d : D, ∃ ρ : G, Prime ρ ∧ ρ ∣ ((p d : ℕ) : G) := fun d => by
    have h := (p d).2
    obtain ⟨ρ, hρ, dv⟩ := WfDvdMonoid.exists_irreducible_factor (a := ((p d : ℕ) : G))
      (fun u => h.ne_one ((castUnit _).mp u)) (by exact_mod_cast h.ne_zero)
    exact ⟨ρ, hρ.prime, dv⟩
  choose ρ hρ dv using ex
  have cop : Pairwise (Function.onFun IsCoprime fun d => Ideal.span {ρ d}) := fun a b ne =>
    step1 (p a).2 (p b).2 (fun h => ne (p.injective (Subtype.ext h))) (dv a) (dv b)
  -- Step 2: the Chinese remainder theorem, then a multiple of `p₁ ⋯ p_m`
  obtain ⟨w₀, hw₀⟩ := Ideal.exists_forall_sub_mem_ideal cop fun d => -(d : G)
  let M : ℕ := ∏ d, (p d : ℕ)
  have M1 : 1 ≤ M := Finset.prod_pos fun d _ => (p d).2.pos
  let B : ℝ := R + ∑ d, ‖(ρ d : ℂ)‖
  have hB : ∀ d, R + ‖(ρ d : ℂ)‖ ≤ B := fun d => by
    have := Finset.single_le_sum (f := fun d => ‖(ρ d : ℂ)‖) (fun d _ => norm_nonneg _)
      (Finset.mem_univ d)
    simp only [B]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (B + ‖(w₀ : ℂ)‖)
  let w : G := w₀ + ((k * M : ℕ) : G)
  have large : B < ‖(w : ℂ)‖ := by
    have e : (w : ℂ) = (w₀ : ℂ) + ((k * M : ℕ) : ℂ) := by simp only [w, map_add, map_natCast]
    have a : ‖((k * M : ℕ) : ℂ)‖ ≤ ‖(w : ℂ)‖ + ‖(w₀ : ℂ)‖ := by
      rw [show ((k * M : ℕ) : ℂ) = (w : ℂ) - w₀ by rw [e]; ring]; exact norm_sub_le _ _
    rw [Complex.norm_natCast] at a
    have b : (k : ℝ) ≤ ((k * M : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right k M1
    linarith
  have cong : ∀ d : D, ρ d ∣ w + d := fun d => by
    have a : ρ d ∣ w₀ + d := by simpa using Ideal.mem_span_singleton.mp (hw₀ d)
    have b : ρ d ∣ ((k * M : ℕ) : G) := by
      push_cast
      refine Dvd.dvd.mul_left ((dv d).trans ?_) _
      exact_mod_cast Nat.cast_dvd_cast (α := G) (Finset.dvd_prod_of_mem _ (Finset.mem_univ d))
    have := dvd_add a b
    rwa [show w₀ + (d : G) + ((k * M : ℕ) : G) = w + d by simp only [w]; ring] at this
  -- Step 3
  refine ⟨w, ?_⟩
  rintro ⟨z, hz, near⟩
  let d : D := ⟨z - w, by rw [map_sub]; exact near⟩
  obtain ⟨q, hq⟩ : ρ d ∣ z := by simpa [d] using cong d
  have big : ‖(ρ d : ℂ)‖ < ‖(z : ℂ)‖ := by
    have : ‖(w : ℂ)‖ ≤ ‖(z : ℂ)‖ + ‖(z : ℂ) - w‖ := by
      have := norm_sub_le (z : ℂ) ((z : ℂ) - w)
      simpa using this
    have := hB d
    linarith
  have q1 : 1 < ‖(q : ℂ)‖ := by
    rw [hq, map_mul, norm_mul] at big
    by_contra c
    nlinarith [norm_nonneg (ρ d : ℂ)]
  have nu : ¬ IsUnit q := fun u => by
    have n : q.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) q).mpr u
    have : ‖(q : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm, n]; norm_num
    nlinarith
  exact (hz.irreducible.isUnit_or_isUnit hq).elim (hρ d).not_isUnit nu

end Arche.Lessons.Next.N1Gaussian.Holes
