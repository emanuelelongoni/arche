import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Tactic

/-! # Primary decomposition in a Noetherian ring (`ring.primary.decomposition.proof`) -/

namespace Arche.Lessons.MissingAlgebra.Primary.Decomposition

variable {R : Type*} [CommRing R]

/-- `Q ≠ R` is primary if `ab ∈ Q` implies `a ∈ Q` or `bⁿ ∈ Q` for some `n ≥ 1`. -/
def PrimaryIdeal (Q : Ideal R) : Prop :=
  Q ≠ ⊤ ∧ ∀ a b, a * b ∈ Q → a ∈ Q ∨ ∃ n ≥ 1, b ^ n ∈ Q

/-- The ideal `(I : x)`. -/
def quot (I : Ideal R) (x : R) : Ideal R where
  carrier := {a | a * x ∈ I}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    change (a + b) * x ∈ I
    rw [add_mul]
    exact I.add_mem ha hb
  smul_mem' := fun c a ha => by
    change c * a * x ∈ I
    rw [mul_assoc]
    exact I.mul_mem_left c ha

lemma mem_quot {I : Ideal R} {x a : R} : a ∈ quot I x ↔ a * x ∈ I := Iff.rfl

/-- The decomposition `I = ⋂ Qᵢ` is minimal: the `Qᵢ` are primary, their radicals are different, and
no `Qᵢ` contains the intersection of the others. -/
structure Minimal {ι : Type*} (I : Ideal R) (Q : ι → Ideal R) : Prop where
  primary : ∀ i, PrimaryIdeal (Q i)
  eq : I = ⨅ i, Q i
  radical : ∀ i j, (Q i).radical = (Q j).radical → i = j
  irredundant : ∀ i, ¬ (⨅ j, ⨅ _ : j ≠ i, Q j) ≤ Q i

/-- In the radical one may ask for a positive exponent. -/
lemma mem_radical {Q : Ideal R} {b : R} : b ∈ Q.radical ↔ ∃ n ≥ 1, b ^ n ∈ Q := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by omega, by rw [pow_succ]; exact Q.mul_mem_right b hn⟩
  · rintro ⟨n, -, hn⟩
    exact ⟨n, hn⟩

/-- The radical of a primary ideal is prime. -/
theorem radical_prime {Q : Ideal R} (h : PrimaryIdeal Q) : Q.radical.IsPrime := by
  refine ⟨fun e => h.1 (Ideal.radical_eq_top.1 e), fun {a b} hab => ?_⟩
  obtain ⟨n, hn⟩ := hab
  rw [mul_pow] at hn
  rcases h.2 _ _ hn with h1 | ⟨m, -, hm⟩
  · exact Or.inl ⟨n, h1⟩
  · exact Or.inr ⟨n * m, by rwa [pow_mul]⟩

/-- Step 1. In a Noetherian ring an ideal that is not an intersection of two larger ideals is
primary. The ideals `aR + Q` and `bⁿR + Q` stand for the ideals `aR` and `bⁿR` of `R/Q`. -/
theorem irreducible_primary [IsNoetherianRing R] {Q : Ideal R} (hQ : Q ≠ ⊤)
    (h : ∀ A B : Ideal R, Q < A → Q < B → Q ≠ A ⊓ B) : PrimaryIdeal Q := by
  refine ⟨hQ, fun a b hab => ?_⟩
  by_contra! hcon
  obtain ⟨ha, hb⟩ := hcon
  -- the ideals `{c : c bⁿ ∈ Q}` grow, so two consecutive ones agree
  let f : ℕ →o Ideal R := ⟨fun n => quot Q (b ^ n), monotone_nat_of_le_succ fun n c hc => by
    rw [mem_quot] at hc ⊢
    rw [pow_succ, ← mul_assoc]
    exact Q.mul_mem_right b hc⟩
  obtain ⟨n₀, hn₀⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherianRing R› f
  set n := n₀ + 1 with hn
  have hstab : ∀ c, c * b ^ (n + 1) ∈ Q → c * b ^ n ∈ Q := fun c hc => by
    have e : f n = f (n + 1) := (hn₀ n (by omega)).symm.trans (hn₀ (n + 1) (by omega))
    have : c ∈ f (n + 1) := hc
    rwa [← e] at this
  have hlt : ∀ z, z ∉ Q → Q < Q ⊔ Ideal.span {z} := fun z hz =>
    lt_of_le_of_ne le_sup_left fun e =>
      hz (e ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self z))
  refine h _ _ (hlt a ha) (hlt (b ^ n) (hb n (by omega)))
    (le_antisymm (le_inf le_sup_left le_sup_left) ?_)
  -- an element `y` of both has `yb ∈ Q`
  rintro y ⟨hy1, hy2⟩
  obtain ⟨q, hq, u, hu, rfl⟩ := Submodule.mem_sup.1 hy1
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  obtain ⟨q', hq', v, hv, e⟩ := Submodule.mem_sup.1 hy2
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hv
  have hyb : (q + r * a) * b ∈ Q := by
    rw [add_mul, mul_assoc]
    exact Q.add_mem (Q.mul_mem_right b hq) (Q.mul_mem_left r hab)
  rw [← e] at hyb ⊢
  refine Q.add_mem hq' (hstab d ?_)
  have : d * b ^ (n + 1) = (q' + d * b ^ n) * b - q' * b := by ring
  rw [this]
  exact Q.sub_mem hyb (Q.mul_mem_right b hq')

/-- Step 2. Every proper ideal is a finite intersection of primary ideals, by a maximal
counterexample. -/
theorem exists_decomposition [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ s : Finset (Ideal R), (∀ Q ∈ s, PrimaryIdeal Q) ∧ I = s.inf id := by
  classical
  by_contra hcon
  obtain ⟨I, ⟨hI, hno⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 ‹IsNoetherianRing R›
    {I : Ideal R | I ≠ ⊤ ∧ ¬ ∃ s : Finset (Ideal R), (∀ Q ∈ s, PrimaryIdeal Q) ∧ I = s.inf id}
    ⟨I, hI, hcon⟩
  have hnp : ¬ PrimaryIdeal I := fun hp => hno ⟨{I}, by simpa using hp, by simp⟩
  have : ∃ A B : Ideal R, I < A ∧ I < B ∧ I = A ⊓ B := by
    by_contra! h
    exact hnp (irreducible_primary hI h)
  obtain ⟨A, B, hA, hB, e⟩ := this
  have hA' : A ≠ ⊤ := by rintro rfl; rw [top_inf_eq] at e; exact hB.ne e
  have hB' : B ≠ ⊤ := by rintro rfl; rw [inf_top_eq] at e; exact hA.ne e
  have dec : ∀ J : Ideal R, I < J → J ≠ ⊤ →
      ∃ s : Finset (Ideal R), (∀ Q ∈ s, PrimaryIdeal Q) ∧ J = s.inf id := fun J hJ hJ' => by
    by_contra h
    exact hmax J ⟨hJ', h⟩ hJ
  obtain ⟨s, hs, es⟩ := dec A hA hA'
  obtain ⟨t, ht, et⟩ := dec B hB hB'
  refine hno ⟨s ∪ t, fun Q hQ => ?_, ?_⟩
  · rcases Finset.mem_union.1 hQ with h | h
    exacts [hs Q h, ht Q h]
  · rw [Finset.inf_union, ← es, ← et, e]

/-- Step 3, first part. Two primary ideals with the same radical have a primary intersection with
this radical. -/
theorem inf_primary {Q Q' : Ideal R} (h : PrimaryIdeal Q) (h' : PrimaryIdeal Q')
    (e : Q.radical = Q'.radical) : PrimaryIdeal (Q ⊓ Q') ∧ (Q ⊓ Q').radical = Q.radical := by
  have hr : (Q ⊓ Q').radical = Q.radical := by rw [Ideal.radical_inf, ← e, inf_idem]
  refine ⟨⟨fun ht => h.1 (top_le_iff.1 (ht ▸ inf_le_left)), fun a b hab => ?_⟩, hr⟩
  by_cases ha : a ∈ Q ⊓ Q'
  · exact Or.inl ha
  refine Or.inr (mem_radical.1 ?_)
  rw [hr]
  by_cases h1 : a ∈ Q
  · have h2 : a ∉ Q' := fun h2 => ha ⟨h1, h2⟩
    rw [e]
    exact mem_radical.2 ((h'.2 a b hab.2).resolve_left h2)
  · exact mem_radical.2 ((h.2 a b hab.1).resolve_left h1)

/-- Step 3. A decomposition with the smallest number of components is minimal: otherwise one could
collect two components or leave one out. -/
theorem exists_minimal [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ (r : ℕ) (Q : Fin r → Ideal R), Minimal I Q := by
  classical
  have hex : ∃ n, ∃ s : Finset (Ideal R), s.card = n ∧ (∀ Q ∈ s, PrimaryIdeal Q) ∧ I = s.inf id := by
    obtain ⟨s, hs⟩ := exists_decomposition I hI
    exact ⟨_, s, rfl, hs⟩
  obtain ⟨s, hcard, hs, e⟩ := Nat.find_spec hex
  have hmin : ∀ t : Finset (Ideal R), (∀ Q ∈ t, PrimaryIdeal Q) → I = t.inf id → s.card ≤ t.card :=
    fun t h1 h2 => hcard ▸ Nat.find_min' hex ⟨t, rfl, h1, h2⟩
  have hrad : ∀ Q ∈ s, ∀ Q' ∈ s, Q.radical = Q'.radical → Q = Q' := by
    intro Q hQ Q' hQ' hr
    by_contra hne
    have h2 : Q' ∈ s.erase Q := Finset.mem_erase.2 ⟨Ne.symm hne, hQ'⟩
    have hle := hmin (insert (Q ⊓ Q') ((s.erase Q).erase Q')) (fun T hT => by
      rcases Finset.mem_insert.1 hT with rfl | hT
      · exact (inf_primary (hs Q hQ) (hs Q' hQ') hr).1
      · exact hs T (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hT))) (by
      rw [Finset.inf_insert, id, inf_assoc, e]
      conv_lhs => rw [← Finset.insert_erase hQ, ← Finset.insert_erase h2]
      rw [Finset.inf_insert, Finset.inf_insert, id, id])
    have h3 := Finset.card_insert_le (Q ⊓ Q') ((s.erase Q).erase Q')
    have h4 := Finset.card_erase_add_one hQ
    have h5 := Finset.card_erase_add_one h2
    omega
  have hirr : ∀ Q ∈ s, ¬ (s.erase Q).inf id ≤ Q := by
    intro Q hQ hle
    have := hmin (s.erase Q) (fun T hT => hs T (Finset.mem_of_mem_erase hT)) (by
      rw [e]
      conv_lhs => rw [← Finset.insert_erase hQ]
      rw [Finset.inf_insert, id, inf_eq_right]
      exact hle)
    have h4 := Finset.card_erase_add_one hQ
    omega
  let q := s.equivFin.symm
  refine ⟨s.card, fun i => (q i : Ideal R), fun i => hs _ (q i).2, ?_, fun i j h => ?_,
    fun i hle => hirr _ (q i).2 (le_trans ?_ hle)⟩
  · rw [e]
    apply le_antisymm
    · exact le_iInf fun i => Finset.inf_le (f := id) (q i).2
    · refine Finset.le_inf fun Q hQ => ?_
      have := iInf_le (fun i => (q i : Ideal R)) (q.symm ⟨Q, hQ⟩)
      simpa using this
  · exact q.injective (Subtype.ext (hrad _ (q i).2 _ (q j).2 h))
  · refine le_iInf fun j => le_iInf fun hj => Finset.inf_le (f := id) ?_
    exact Finset.mem_erase.2 ⟨fun h => hj (q.injective (Subtype.ext h)), (q j).2⟩

/-- Step 4. The ideal `(Q : x)` is `R` for `x ∈ Q` and lies in the radical for `x ∉ Q`. -/
theorem quot_primary {Q : Ideal R} (h : PrimaryIdeal Q) (x : R) :
    (x ∈ Q → quot Q x = ⊤) ∧ (x ∉ Q → quot Q x ≤ Q.radical) := by
  refine ⟨fun hx => ?_, fun hx a ha => ?_⟩
  · rw [Ideal.eq_top_iff_one, mem_quot, one_mul]
    exact hx
  · rw [mem_quot, mul_comm] at ha
    exact mem_radical.2 ((h.2 x a ha).resolve_left hx)

/-- Step 5, first direction. If `(I : x)` is prime, it is one of the radicals. -/
theorem associated_of_quot {ι : Type*} [Finite ι] {I : Ideal R} {Q : ι → Ideal R}
    (hm : Minimal I Q) {x : R} (hP : (quot I x).IsPrime) : ∃ i, quot I x = (Q i).radical := by
  classical
  have := Fintype.ofFinite ι
  have e : quot I x = Finset.univ.inf fun i => quot (Q i) x := by
    ext a
    simp [mem_quot, hm.eq, Submodule.mem_finsetInf]
  obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.inf_le' hP).1 e.ge
  have heq : quot I x = quot (Q i) x := le_antisymm (e.le.trans (Finset.inf_le (Finset.mem_univ i))) hi
  have hx : x ∉ Q i := fun hx => hP.ne_top (heq.trans ((quot_primary (hm.primary i) x).1 hx))
  refine ⟨i, le_antisymm (heq.le.trans ((quot_primary (hm.primary i) x).2 hx)) ?_⟩
  refine (hP.radical_le_iff).2 fun a ha => ?_
  rw [heq, mem_quot]
  exact (Q i).mul_mem_right x ha

/-- Step 5, second direction. Every radical has the form `(I : y)`. -/
theorem exists_quot [IsNoetherianRing R] {ι : Type*} {I : Ideal R} {Q : ι → Ideal R}
    (hm : Minimal I Q) (i : ι) : ∃ y, quot I y = (Q i).radical := by
  classical
  obtain ⟨x, hx, hxi⟩ := not_le_iff_exists_mem_notMem.1 (hm.irredundant i)
  simp only [Submodule.mem_iInf] at hx
  have hI : ∀ z, z ∈ I ↔ ∀ j, z ∈ Q j := fun z => by rw [hm.eq, Submodule.mem_iInf]
  -- a power of the finitely generated radical lies in `Qᵢ`
  have hex : ∃ m, ∀ p ∈ (Q i).radical ^ m, p * x ∈ I := by
    obtain ⟨m, h⟩ := Ideal.exists_radical_pow_le_of_fg (Q i)
      (IsNoetherian.noetherian (Q i).radical)
    refine ⟨m, fun p hp => (hI _).2 fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      exact (Q j).mul_mem_right x (h hp)
    · exact (Q j).mul_mem_left p (hx j hj)
  have h0 : Nat.find hex ≠ 0 := fun h0 => by
    have := Nat.find_spec hex
    rw [h0] at this
    have h1 := this 1 (by simp)
    rw [one_mul] at h1
    exact hxi ((hI x).1 h1 i)
  obtain ⟨m, hmm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hnot := Nat.find_min hex (m := m) (by omega)
  push Not at hnot
  obtain ⟨p, hp, hpI⟩ := hnot
  -- `y = p x` with `p ∈ Pᵢ^(m-1)`
  have hyj : ∀ j, j ≠ i → p * x ∈ Q j := fun j hj => (Q j).mul_mem_left p (hx j hj)
  have hyi : p * x ∉ Q i := fun h => hpI ((hI _).2 fun j => by
    by_cases hj : j = i
    · exact hj ▸ h
    · exact hyj j hj)
  refine ⟨p * x, le_antisymm (fun a ha => ?_) fun a ha => ?_⟩
  · exact (quot_primary (hm.primary i) (p * x)).2 hyi ((hI _).1 ha i)
  · rw [mem_quot, ← mul_assoc]
    refine Nat.find_spec hex _ ?_
    rw [hmm, Nat.succ_eq_add_one, pow_succ, mul_comm a p]
    exact Ideal.mul_mem_mul hp ha

/-- Step 6. An isolated component consists of the `a` with `sa ∈ I` for some `s ∉ Pᵢ`. -/
theorem isolated {ι : Type*} [Finite ι] {I : Ideal R} {Q : ι → Ideal R} (hm : Minimal I Q) (i : ι)
    (hi : ∀ j, j ≠ i → ¬ (Q j).radical ≤ (Q i).radical) (a : R) :
    a ∈ Q i ↔ ∃ s, s ∉ (Q i).radical ∧ s * a ∈ I := by
  classical
  have := Fintype.ofFinite ι
  have hI : ∀ z, z ∈ I ↔ ∀ j, z ∈ Q j := fun z => by rw [hm.eq, Submodule.mem_iInf]
  constructor
  · intro ha
    have : ∀ j, ∃ s, s ∉ (Q i).radical ∧ (j ≠ i → s ∈ Q j) := fun j => by
      by_cases hj : j = i
      · exact ⟨1, (Ideal.ne_top_iff_one _).1 (radical_prime (hm.primary i)).ne_top,
          fun h => absurd hj h⟩
      · obtain ⟨s, ⟨n, hn⟩, hs⟩ := not_le_iff_exists_mem_notMem.1 (hi j hj)
        exact ⟨s ^ n, fun h => hs ((radical_prime (hm.primary i)).mem_of_pow_mem n h),
          fun _ => hn⟩
    choose s hs hsj using this
    refine ⟨∏ j, s j, fun h => ?_, (hI _).2 fun j => ?_⟩
    · obtain ⟨j, -, hj⟩ := ((radical_prime (hm.primary i)).prod_mem_iff).1 h
      exact hs j hj
    · by_cases hj : j = i
      · exact hj ▸ (Q i).mul_mem_left _ ha
      · exact (Q j).mul_mem_right a
          ((Q j).mem_of_dvd (Finset.dvd_prod_of_mem s (Finset.mem_univ j)) (hsj j hj))
  · rintro ⟨s, hs, hsa⟩
    have h1 := (hI _).1 hsa i
    rw [mul_comm] at h1
    exact ((hm.primary i).2 a s h1).resolve_right fun h => hs (mem_radical.2 h)

/-- `ring.primary.decomposition.proof`. The radical of a primary ideal is prime; every proper ideal
has a minimal primary decomposition; its radicals are exactly the prime ideals `(I : x)`; and the
isolated components are determined by `I`. -/
theorem decomposition [IsNoetherianRing R] :
    (∀ Q : Ideal R, PrimaryIdeal Q → Q.radical.IsPrime) ∧
    ∀ I : Ideal R, I ≠ ⊤ →
      (∃ (r : ℕ) (Q : Fin r → Ideal R), Minimal I Q) ∧
      ∀ (r : ℕ) (Q : Fin r → Ideal R), Minimal I Q →
        (Set.range (fun i => (Q i).radical) = {P : Ideal R | P.IsPrime ∧ ∃ x, P = quot I x}) ∧
        ∀ i, (∀ j, j ≠ i → ¬ (Q j).radical ≤ (Q i).radical) →
          (Q i : Set R) = {a | ∃ s, s ∉ (Q i).radical ∧ s * a ∈ I} := by
  refine ⟨fun Q => radical_prime, fun I hI => ⟨exists_minimal I hI, fun r Q hm => ⟨?_, ?_⟩⟩⟩
  · ext P
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨y, hy⟩ := exists_quot hm i
      exact ⟨radical_prime (hm.primary i), y, hy.symm⟩
    · rintro ⟨hP, x, rfl⟩
      obtain ⟨i, hi⟩ := associated_of_quot hm hP
      exact ⟨i, hi.symm⟩
  · exact fun i hi => Set.ext fun a => isolated hm i hi a

end Arche.Lessons.MissingAlgebra.Primary.Decomposition
