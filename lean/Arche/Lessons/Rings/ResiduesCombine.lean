import Arche.Lessons.Rings.Residues
import Arche.Lessons.Products.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false

namespace Arche.Residues

open Arche.Lessons.Products.ChineseRemainder

/-- x.ring.residues.combine.solution, step 1 (determined). -/
theorem classAtPrimes (n : Modulus)
    (c : ∀ p : ℕ, p.Prime → p ∣ n.val → ZMod (p ^ n.val.factorization p)) :
    ∃! y : ZMod n.val, ∀ (p : ℕ) (hp : p.Prime) (h : p ∣ n.val),
      ZMod.castHom (Nat.ordProj_dvd n.val p) (ZMod (p ^ n.val.factorization p)) y = c p hp h := by
  by_cases one : n.val = 1
  · refine ⟨0, ?_, ?_⟩
    · intro p hp h
      rw [one] at h
      exact (hp.not_dvd_one h).elim
    · intro y hy
      clear hy; revert y
      rw [one]
      exact fun y => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ y.isLt))
  let m := fun p : ℕ => p ^ n.val.factorization p
  have prod : ∏ p ∈ n.val.primeFactors, m p = n.val :=
    (Nat.prod_primeFactors_pow_factorization n.property.ne').symm
  have pos : ∀ p ∈ n.val.primeFactors, 0 < m p :=
    fun _ h => pow_pos (Nat.prime_of_mem_primeFactors h).pos _
  have cop : (n.val.primeFactors : Set ℕ).Pairwise (fun p q => (m p).Coprime (m q)) :=
    fun _ hp _ hq h => Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) h
  have reps : ∀ p, ∃ z : ℤ, ∀ (hp : Nat.Prime p) (h : p ∣ n.val),
      (z : ZMod (m p)) = c p hp h := by
    intro p
    by_cases h : p.Prime ∧ p ∣ n.val
    · obtain ⟨z, hz⟩ := ZMod.intCast_surjective (c p h.1 h.2)
      exact ⟨z, fun _ _ => hz⟩
    exact ⟨0, fun hp hd => (h ⟨hp, hd⟩).elim⟩
  choose a ha using reps
  obtain ⟨t, ht⟩ := finiteCongruencesByModulusInduction n.val.primeFactors m a pos cop
  rw [prod] at ht
  refine ⟨t, ?_, ?_⟩
  · intro p hp h
    rw [map_intCast]
    exact ((ht t).mpr rfl p (Nat.mem_primeFactors.mpr ⟨hp, h, n.property.ne'⟩)).trans
      (ha p hp h)
  · intro y hy
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective y
    apply (ht x).mp
    intro p h
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
    have e := hy p hp hd
    rw [map_intCast] at e
    exact e.trans (ha p hp hd).symm

/-- x.ring.residues.combine.solution, reductions used in steps 4 and 5. -/
theorem reduceThrough (k m n : Modulus) (h : k.val ∣ m.val) (d : m.val ∣ n.val)
    (y : ZMod n.val) :
    reduceAll k m h (reduceAll m n d y) = reduceAll k n (h.trans d) y := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
  rw [map_intCast, map_intCast, map_intCast]

/-- x.ring.residues.combine.solution, steps 2–7, without commutativity. -/
theorem combineAny {B : Type*} [Ring B]
    (f : ∀ p r : ℕ, p.Prime → 0 < r → B →+* ZMod (p ^ r))
    (compat : ∀ (p : ℕ) (hp : p.Prime) (s r : ℕ) (hs : 0 < s) (hr : 0 < r) (h : s ≤ r) (b : B),
      reducePower p s r h (f p r hp hr b) = f p s hp hs b) :
    ∃! g : ∀ n : Modulus, B →+* ZMod n.val,
      (∀ (m n : Modulus) (h : m.val ∣ n.val) (b : B), reduceAll m n h (g n b) = g m b) ∧
      ∀ (p r : ℕ) (hp : p.Prime) (hr : 0 < r), g ⟨p ^ r, pow_pos hp.pos r⟩ = f p r hp hr := by
  let level (p r : ℕ) (hp : p.Prime) : Modulus := ⟨p ^ r, pow_pos hp.pos r⟩
  have positive (n : Modulus) (p : ℕ) (hp : p.Prime) (h : p ∣ n.val) :
      0 < n.val.factorization p := (hp.dvd_iff_one_le_factorization n.property.ne').mp h
  let localMap (n : Modulus) (p : ℕ) (hp : p.Prime) (h : p ∣ n.val) :=
    f p (n.val.factorization p) hp (positive n p hp h)
  let solution (n : Modulus) (b : B) :=
    classAtPrimes n (fun p hp h => localMap n p hp h b)
  let F (n : Modulus) (b : B) := (solution n b).exists.choose
  have maps (n : Modulus) (b : B) (p : ℕ) (hp : p.Prime) (h : p ∣ n.val) :
      ZMod.castHom (Nat.ordProj_dvd n.val p) (ZMod (p ^ n.val.factorization p)) (F n b) =
        localMap n p hp h b :=
    (solution n b).exists.choose_spec p hp h
  have operations (n : Modulus) : ∃ g : B →+* ZMod n.val, ∀ b, g b = F n b := by
    have add (a b : B) : F n (a + b) = F n a + F n b := by
      apply (solution n (a + b)).unique (maps n (a + b))
      intro p hp h
      rw [map_add, maps n a p hp h, maps n b p hp h, map_add]
    have mul (a b : B) : F n (a * b) = F n a * F n b := by
      apply (solution n (a * b)).unique (maps n (a * b))
      intro p hp h
      rw [map_mul, maps n a p hp h, maps n b p hp h, map_mul]
    have unit : F n 1 = 1 := by
      apply (solution n 1).unique (maps n 1)
      intro p hp h
      rw [map_one, map_one]
    have zero : F n 0 = 0 := by
      apply (solution n 0).unique (maps n 0)
      intro p hp h
      rw [map_zero, map_zero]
    exact ⟨{ toFun := F n, map_add' := add, map_mul' := mul, map_one' := unit,
             map_zero' := zero }, fun _ => rfl⟩
  choose G evalG using operations
  have powers (n : Modulus) (p s : ℕ) (hp : p.Prime) (hs : 0 < s) (d : p ^ s ∣ n.val)
      (b : B) : reduceAll (level p s hp) n d (G n b) = f p s hp hs b := by
    have hd := (dvd_pow_self p hs.ne').trans d
    have le := (hp.pow_dvd_iff_le_factorization n.property.ne').mp d
    rw [evalG, ← reduceThrough (level p s hp) (level p (n.val.factorization p) hp) n
      (pow_dvd_pow p le) (Nat.ordProj_dvd n.val p)]
    change reducePower p s _ le (ZMod.castHom (Nat.ordProj_dvd n.val p) _ (F n b)) = _
    rw [maps n b p hp hd]
    exact compat p hp s _ hs (positive n p hp hd) le b
  have compatible (m n : Modulus) (h : m.val ∣ n.val) (b : B) :
      reduceAll m n h (G n b) = G m b := by
    rw [evalG m]
    refine (solution m b).unique ?_ (maps m b)
    intro p hp hd
    exact (reduceThrough (level p (m.val.factorization p) hp) m n
      (Nat.ordProj_dvd m.val p) h (G n b)).trans
        (powers n p _ hp (positive m p hp hd) ((Nat.ordProj_dvd m.val p).trans h) b)
  have «extends» (p r : ℕ) (hp : p.Prime) (hr : 0 < r) :
      G (level p r hp) = f p r hp hr := by
    apply RingHom.ext
    intro b
    have e := powers (level p r hp) p r hp hr dvd_rfl b
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (G (level p r hp) b)
    rw [← hz, map_intCast] at e
    exact hz.symm.trans e
  have unique (g : ∀ n : Modulus, B →+* ZMod n.val)
      (hg : ∀ (m n : Modulus) (h : m.val ∣ n.val) (b : B), reduceAll m n h (g n b) = g m b)
      (he : ∀ (p r : ℕ) (hp : p.Prime) (hr : 0 < r), g (level p r hp) = f p r hp hr) :
      g = G := by
    funext n
    apply RingHom.ext
    intro b
    rw [evalG]
    refine (solution n b).unique ?_ (maps n b)
    intro p hp h
    exact (hg (level p (n.val.factorization p) hp) n (Nat.ordProj_dvd n.val p) b).trans
      (DFunLike.congr_fun (he p _ hp (positive n p hp h)) b)
  exact ⟨G, ⟨compatible, «extends»⟩, fun g h => unique g h.1 h.2⟩

/-- x.ring.residues.combine.solution, steps 1–7 for the stated commutative ring. -/
theorem combine {B : Type*} [CommRing B]
    (f : ∀ p r : ℕ, p.Prime → 0 < r → B →+* ZMod (p ^ r))
    (compat : ∀ (p : ℕ) (hp : p.Prime) (s r : ℕ) (hs : 0 < s) (hr : 0 < r) (h : s ≤ r) (b : B),
      reducePower p s r h (f p r hp hr b) = f p s hp hs b) :
    ∃! g : ∀ n : Modulus, B →+* ZMod n.val,
      (∀ (m n : Modulus) (h : m.val ∣ n.val) (b : B), reduceAll m n h (g n b) = g m b) ∧
      ∀ (p r : ℕ) (hp : p.Prime) (hr : 0 < r), g ⟨p ^ r, pow_pos hp.pos r⟩ = f p r hp hr :=
  combineAny f compat

end Arche.Residues
