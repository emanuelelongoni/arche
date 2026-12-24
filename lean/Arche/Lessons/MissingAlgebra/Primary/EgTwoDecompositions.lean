import Arche.Lessons.MissingAlgebra.Primary.Decomposition
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic

/-! # An ideal with many minimal decompositions (`ring.primary.eg-two-decompositions`) -/

namespace Arche.Lessons.MissingAlgebra.Primary.EgTwoDecompositions

open MvPolynomial Decomposition

variable (K : Type*) [Field K]

/-- The ring `K[x, y]`. -/
abbrev A := MvPolynomial (Fin 2) K
/-- The variable `x`. -/
noncomputable abbrev x : A K := X 0
/-- The variable `y`. -/
noncomputable abbrev y : A K := X 1
/-- `I = (x², xy)`. -/
noncomputable def I : Ideal (A K) := Ideal.span {x K ^ 2, x K * y K}
/-- The prime ideal `(x)`. -/
noncomputable def L : Ideal (A K) := Ideal.span {x K}
/-- The maximal ideal `(x, y)`. -/
noncomputable def M : Ideal (A K) := Ideal.span {x K, y K}
/-- `(x², xy, y²)`. -/
noncomputable def J : Ideal (A K) := Ideal.span {x K ^ 2, x K * y K, y K ^ 2}
/-- `(x², y + cx)`. -/
noncomputable def Q (c : K) : Ideal (A K) := Ideal.span {x K ^ 2, y K + C c * x K}

variable {K}

lemma mem_L {f : A K} : f ∈ L K ↔ x K ∣ f := Ideal.mem_span_singleton

lemma x_prime : Prime (x K) := prime_X

lemma L_prime : (L K).IsPrime := (Ideal.span_singleton_prime x_prime.ne_zero).2 x_prime

lemma not_dvd : ¬ x K ∣ y K := by
  rintro ⟨g, hg⟩
  have := congrArg (eval (![0, 1] : Fin 2 → K)) hg
  simp at this

/-- `K[x, y] → K[ε]`, `x ↦ ε`, `y ↦ -cε`, reads off the coordinates modulo `(x², y + cx)`. -/
noncomputable def δ (c : K) : A K →+* DualNumber K :=
  eval₂Hom (algebraMap K (DualNumber K)) ![DualNumber.eps, -(algebraMap K _ c * DualNumber.eps)]

lemma δ_Q (c : K) : ∀ f ∈ Q K c, δ c f = 0 := by
  intro f hf
  have : Q K c ≤ RingHom.ker (δ c) := by
    rw [Q, Ideal.span_le]
    rintro g (rfl | rfl)
    · simp [δ, RingHom.mem_ker, pow_two]
    · simp [δ, RingHom.mem_ker]
  exact this hf

/-! ### Two decompositions -/

lemma I_le_L : I K ≤ L K := by
  rw [I, Ideal.span_le]
  rintro g (rfl | rfl)
  · exact mem_L.2 (dvd_pow_self _ two_ne_zero)
  · exact mem_L.2 (dvd_mul_right _ _)

lemma I_le_J : I K ≤ J K := Ideal.span_mono (by
  rintro g (rfl | rfl) <;> simp)

lemma J_le_Q (c : K) : J K ≤ Q K c := by
  have h1 : x K ^ 2 ∈ Q K c := Ideal.subset_span (by simp)
  have h2 : y K + C c * x K ∈ Q K c := Ideal.subset_span (by simp)
  rw [J, Ideal.span_le]
  rintro g (rfl | rfl | rfl)
  · exact h1
  · have : x K * y K = x K * (y K + C c * x K) - C c * x K ^ 2 := by ring
    rw [this]
    exact sub_mem (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ h1)
  · have : y K ^ 2 = (y K - C c * x K) * (y K + C c * x K) + C c ^ 2 * x K ^ 2 := by ring
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ h1)

/-- A polynomial `x²a + yb` that is divisible by `x` lies in `(x², xy)`. -/
theorem second : I K = L K ⊓ Q K 0 := by
  apply le_antisymm (le_inf I_le_L (I_le_J.trans (J_le_Q 0)))
  rintro f ⟨hL, hf⟩
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hf
  simp only [map_zero, zero_mul, add_zero] at hL ⊢
  have h1 : x K ∣ b * y K :=
    (dvd_add_right ((dvd_pow_self _ two_ne_zero).mul_left a)).1 (mem_L.1 hL)
  obtain ⟨b', rfl⟩ := (x_prime.dvd_or_dvd h1).resolve_right not_dvd
  exact Ideal.mem_span_pair.2 ⟨a, b', by ring⟩

/-- The first equality follows, since `(x², xy, y²) ⊆ (x², y)`. -/
theorem first : I K = L K ⊓ J K :=
  le_antisymm (le_inf I_le_L I_le_J) ((inf_le_inf_left _ (J_le_Q 0)).trans second.ge)

/-! ### They are minimal -/

lemma sub_const_mem (f : A K) : f - C (constantCoeff f) ∈ M K := by
  have key : ∀ f : A K, ∃ a, f - C a ∈ M K := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨a, by simp⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [C_add, add_sub_add_comm]; exact add_mem ha hb⟩
    | mul_X p i _ =>
      refine ⟨0, ?_⟩
      rw [C_0, sub_zero]
      refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      fin_cases i <;> simp
  obtain ⟨a, ha⟩ := key f
  have h0 : ∀ g ∈ M K, constantCoeff g = 0 := by
    intro g hg
    have : M K ≤ RingHom.ker (constantCoeff (R := K) (σ := Fin 2)) := by
      rw [M, Ideal.span_le]
      rintro g (rfl | rfl) <;> simp [RingHom.mem_ker]
    exact this hg
  have := h0 _ ha
  rw [map_sub, constantCoeff_C, sub_eq_zero] at this
  rwa [this]

lemma M_eq_ker : M K = RingHom.ker (constantCoeff (R := K) (σ := Fin 2)) := by
  apply le_antisymm
  · rw [M, Ideal.span_le]
    rintro g (rfl | rfl) <;> simp [RingHom.mem_ker]
  · intro f hf
    have := sub_const_mem f
    rwa [(RingHom.mem_ker).1 hf, C_0, sub_zero] at this

lemma M_prime : (M K).IsPrime := M_eq_ker (K := K) ▸ RingHom.ker_isPrime _

lemma sq_mem {f : A K} (hf : f ∈ M K) : f ^ 2 ∈ J K := by
  obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.1 hf
  have h1 : x K ^ 2 ∈ J K := Ideal.subset_span (by simp)
  have h2 : x K * y K ∈ J K := Ideal.subset_span (by simp)
  have h3 : y K ^ 2 ∈ J K := Ideal.subset_span (by simp)
  have : (u * x K + v * y K) ^ 2 = u ^ 2 * x K ^ 2 + 2 * u * v * (x K * y K) + v ^ 2 * y K ^ 2 := by
    ring
  rw [this]
  exact add_mem (add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2))
    (Ideal.mul_mem_left _ _ h3)

/-- An ideal between `(x², xy, y²)` and `(x, y)` is primary with the radical `(x, y)`: modulo it an
element is a constant plus an element of square `0`, so it is nilpotent or a unit. -/
theorem primary_between {P : Ideal (A K)} (h1 : J K ≤ P) (h2 : P ≤ M K) :
    PrimaryIdeal P ∧ P.radical = M K := by
  refine ⟨⟨fun h => M_prime.ne_top (top_le_iff.1 (h ▸ h2)), fun a b hab => ?_⟩, ?_⟩
  · by_cases hb : b ∈ M K
    · exact Or.inr ⟨2, by norm_num, h1 (sq_mem hb)⟩
    left
    set c := constantCoeff b with hc
    have hc0 : c ≠ 0 := fun h => hb (M_eq_ker (K := K) ▸ h)
    set m := b - C c with hm
    have hm2 : m ^ 2 ∈ P := h1 (sq_mem (sub_const_mem b))
    have hcc : (C (c⁻¹) : A K) * C c = 1 := by rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
    have e : a = C (c⁻¹) ^ 2 * ((a * b) * (C c - m) + a * m ^ 2) := by
      have hb' : b = C c + m := by rw [hm]; ring
      rw [hb']
      linear_combination (-a * (C (c⁻¹) * C c + 1)) * hcc
    rw [e]
    exact Ideal.mul_mem_left _ _ (add_mem (Ideal.mul_mem_right _ _ hab) (Ideal.mul_mem_left _ _ hm2))
  · exact le_antisymm (M_prime.radical_le_iff.2 h2) fun f hf => ⟨2, h1 (sq_mem hf)⟩

lemma Q_le_M (c : K) : Q K c ≤ M K := by
  have hx : x K ∈ M K := Ideal.subset_span (by simp)
  have hy : y K ∈ M K := Ideal.subset_span (by simp)
  rw [Q, Ideal.span_le]
  rintro g (rfl | rfl)
  · exact Ideal.pow_mem_of_mem _ hx 2 two_pos
  · exact add_mem hy (Ideal.mul_mem_left _ _ hx)

lemma x_notMem_Q (c : K) : x K ∉ Q K c := fun h => by
  have := congrArg TrivSqZeroExt.snd (δ_Q c _ h)
  simp [δ] at this

lemma L_radical : (L K).radical = L K := L_prime.radical

/-- The two radicals are different, and no component can be left out, because `x ∉ I` and
`y² ∉ I`. -/
theorem minimal_of {P : Ideal (A K)} (h1 : J K ≤ P) (h2 : P ≤ M K) (h : I K = L K ⊓ P)
    (hx : x K ∉ I K) : Minimal (I K) ![L K, P] := by
  have hne : L K ≠ M K := fun e => not_dvd (mem_L.1 (e.ge (Ideal.subset_span (by simp))))
  have hxP : x K ∉ P := fun h' => hx (h ▸ ⟨mem_L.2 dvd_rfl, h'⟩)
  have hy : y K ^ 2 ∉ I K := fun h' => not_dvd (x_prime.dvd_of_dvd_pow (mem_L.1 (I_le_L h')))
  refine ⟨fun i => ?_, ?_, fun i j => ?_, fun i => ?_⟩
  · fin_cases i
    · refine ⟨L_prime.ne_top, fun a b hab => ?_⟩
      exact (L_prime.mem_or_mem hab).imp id fun hb => ⟨1, le_rfl, by simpa using hb⟩
    · exact (primary_between h1 h2).1
  · rw [h]
    apply le_antisymm
    · refine le_iInf fun i => ?_
      fin_cases i
      exacts [inf_le_left, inf_le_right]
    · exact le_inf (iInf_le _ (0 : Fin 2)) (iInf_le _ (1 : Fin 2))
  · have e := (primary_between h1 h2).2
    fin_cases i <;> fin_cases j
    · simp
    · intro h'
      exact absurd (L_radical.symm.trans (h'.trans e)) hne
    · intro h'
      exact absurd (L_radical.symm.trans (h'.symm.trans e)) hne
    · simp
  · intro hle
    fin_cases i
    · refine hy (h ▸ ⟨hle ?_, h1 (Ideal.subset_span (by simp))⟩)
      simp only [Submodule.mem_iInf]
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · exact h1 (Ideal.subset_span (by simp))
    · refine hxP (hle ?_)
      simp only [Submodule.mem_iInf]
      intro j hj
      fin_cases j
      · exact mem_L.2 dvd_rfl
      · exact absurd rfl hj

lemma x_notMem_I : x K ∉ I K := fun h => x_notMem_Q 0 ((I_le_J.trans (J_le_Q 0)) h)

/-! ### Infinitely many -/

/-- The substitution `y ↦ y + cx`. -/
noncomputable def σ (c : K) : A K →ₐ[K] A K := aeval ![x K, y K + C c * x K]

lemma σ_comp (c : K) : (σ c).comp (σ (-c)) = AlgHom.id K (A K) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [σ]
  · simp [σ, algHom_C]

lemma σ_σ (c : K) (f : A K) : σ c (σ (-c) f) = f := DFunLike.congr_fun (σ_comp c) f

lemma σ_x (c : K) : σ c (x K) = x K := by simp [σ]
lemma σ_y (c : K) : σ c (y K) = y K + C c * x K := by simp [σ]
lemma σ_C (c a : K) : σ c (C a) = C a := algHom_C _ _

/-- The image of an ideal is seen on generators. -/
lemma σ_span (c : K) {S : Set (A K)} {T : Ideal (A K)} (h : ∀ s ∈ S, σ c s ∈ T) {f : A K}
    (hf : f ∈ Ideal.span S) : σ c f ∈ T := by
  have : Ideal.span S ≤ T.comap (σ c) := Ideal.span_le.2 fun s hs => h s hs
  exact this hf

lemma σ_L (c : K) {f : A K} (hf : f ∈ L K) : σ c f ∈ L K :=
  σ_span c (by rintro g rfl; rw [σ_x]; exact mem_L.2 dvd_rfl) hf

/-- `I` is mapped to itself, because `x(y + cx) = xy + cx²`. -/
lemma σ_I (c : K) {f : A K} (hf : f ∈ I K) : σ c f ∈ I K := by
  refine σ_span c ?_ hf
  rintro g (rfl | rfl)
  · rw [map_pow, σ_x]
    exact Ideal.subset_span (by simp)
  · rw [map_mul, σ_x, σ_y]
    exact Ideal.mem_span_pair.2 ⟨C c, 1, by ring⟩

lemma σ_Q (c d : K) {f : A K} (hf : f ∈ Q K d) : σ c f ∈ Q K (c + d) := by
  refine σ_span c ?_ hf
  rintro g (rfl | rfl)
  · rw [map_pow, σ_x]
    exact Ideal.subset_span (by simp)
  · rw [map_add, map_mul, σ_C, σ_x, σ_y]
    refine Ideal.subset_span (Or.inr ?_)
    rw [Set.mem_singleton_iff, C_add]
    ring

/-- The automorphism maps `(x)` and `I` to themselves and `(x², y)` to `(x², y + cx)`, so it maps
the second decomposition to `I = (x) ∩ (x², y + cx)`. -/
theorem shifted (c : K) : I K = L K ⊓ Q K c := by
  ext f
  constructor
  · intro hf
    have h : σ (-c) f ∈ L K ⊓ Q K 0 := second (K := K) ▸ σ_I (-c) hf
    have h2 := σ_Q c 0 h.2
    rw [σ_σ, add_zero] at h2
    exact ⟨σ_σ c f ▸ σ_L c h.1, h2⟩
  · rintro ⟨h1, h2⟩
    have h2 := σ_Q (-c) c h2
    rw [neg_add_cancel] at h2
    have h : σ (-c) f ∈ I K := second (K := K) ▸ ⟨σ_L (-c) h1, h2⟩
    exact σ_σ c f ▸ σ_I c h

/-- The classes of `1` and `x` are a basis of the quotient by `(x², y + cx)`. -/
theorem basis (c : K) (f : A K) : ∃! p : K × K, f - (C p.1 + C p.2 * x K) ∈ Q K c := by
  have h1 : x K ^ 2 ∈ Q K c := Ideal.subset_span (by simp)
  have h2 : y K + C c * x K ∈ Q K c := Ideal.subset_span (by simp)
  have ex : ∃ p : K × K, f - (C p.1 + C p.2 * x K) ∈ Q K c := by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨(a, 0), by simp⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      refine ⟨a + b, ?_⟩
      convert add_mem ha hb using 1
      simp only [Prod.fst_add, Prod.snd_add, C_add]
      ring
    | mul_X p i hp =>
      obtain ⟨⟨a, b⟩, hab⟩ := hp
      fin_cases i
      · refine ⟨(0, a), ?_⟩
        convert add_mem (Ideal.mul_mem_right (x K) _ hab) (Ideal.mul_mem_left _ (C b) h1) using 1
        simp only [C_0, Fin.zero_eta]
        ring
      · refine ⟨(0, -(c * a)), ?_⟩
        convert add_mem (Ideal.mul_mem_right (y K) _ hab)
          (sub_mem (Ideal.mul_mem_left _ (C a + C b * x K) h2)
            (Ideal.mul_mem_left _ (C b * C c) h1)) using 1
        simp only [C_0, C_neg, C_mul, Fin.mk_one]
        ring
  obtain ⟨p, hp⟩ := ex
  refine ⟨p, hp, fun q hq => ?_⟩
  have h := δ_Q c _ (sub_mem hp hq)
  have e : f - (C p.1 + C p.2 * x K) - (f - (C q.1 + C q.2 * x K))
      = C (q.1 - p.1) + C (q.2 - p.2) * x K := by simp only [C_sub]; ring
  rw [e] at h
  have h3 := congrArg TrivSqZeroExt.fst h
  have h4 := congrArg TrivSqZeroExt.snd h
  simp [δ, TrivSqZeroExt.algebraMap_eq_inl] at h3 h4
  exact Prod.ext (sub_eq_zero.1 h3) (sub_eq_zero.1 h4)

/-- The ideals `(x², y + cx)` are different: a common one contains `(c - c')x`. -/
theorem Q_injective : Function.Injective (Q K) := by
  intro c c' h
  by_contra hne
  have h1 : y K + C c * x K ∈ Q K c := Ideal.subset_span (by simp)
  have h2 : y K + C c' * x K ∈ Q K c := h ▸ Ideal.subset_span (by simp)
  have h3 : C (c - c') * x K ∈ Q K c := by
    convert sub_mem h1 h2 using 1
    rw [C_sub]; ring
  have h4 := (basis c 0).unique (y₁ := (0, 0)) (y₂ := (0, c - c')) (by simp) (by simpa using h3)
  exact hne (sub_eq_zero.1 (congrArg Prod.snd h4).symm)

/-! ### What does not change -/

theorem quot_y : quot (I K) (y K) = L K := by
  ext f
  rw [mem_quot, mem_L]
  constructor
  · intro h
    exact (x_prime.dvd_or_dvd (mem_L.1 (I_le_L h))).resolve_right not_dvd
  · rintro ⟨g, rfl⟩
    exact Ideal.mem_span_pair.2 ⟨0, g, by ring⟩

theorem quot_x : quot (I K) (x K) = M K := by
  ext f
  rw [mem_quot]
  constructor
  · intro h
    obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.1 h
    refine Ideal.mem_span_pair.2 ⟨a, b, mul_right_cancel₀ (x_prime (K := K)).ne_zero ?_⟩
    linear_combination e
  · intro h
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 h
    exact Ideal.mem_span_pair.2 ⟨a, b, by ring⟩

/-- In every minimal decomposition the radicals are `(x)` and `(x, y)`, and the component for `(x)`
is `(x)`. -/
theorem unchanged {r : ℕ} {P : Fin r → Ideal (A K)} (hP : Minimal (I K) P) :
    Set.range (fun i => (P i).radical) = {L K, M K} ∧ ∀ i, (P i).radical = L K → P i = L K := by
  have hD := (Decomposition.decomposition (R := A K)).2 (I K) fun h =>
    x_notMem_I (h ▸ Submodule.mem_top)
  have h0 := minimal_of (J_le_Q (0 : K)) (Q_le_M 0) second x_notMem_I
  have e0 := (hD.2 2 _ h0)
  have eP := hD.2 r P hP
  have hr0 : Set.range (fun i => ((![L K, Q K 0] : Fin 2 → Ideal (A K)) i).radical)
      = {L K, M K} := by
    ext T
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, L_radical,
      (primary_between (J_le_Q (0 : K)) (Q_le_M 0)).2, eq_comm]
  have hrange := eP.1.trans (e0.1.symm.trans hr0)
  refine ⟨hrange, fun i hi => ?_⟩
  have hML : ¬ M K ≤ L K := fun h => not_dvd (mem_L.1 (h (Ideal.subset_span (by simp))))
  have h1 := eP.2 i fun j hj hle => by
    have : (P j).radical ∈ ({L K, M K} : Set (Ideal (A K))) := hrange ▸ ⟨j, rfl⟩
    rcases this with h | h
    · exact hj (hP.radical j i (h.trans hi.symm))
    · rw [h, hi] at hle
      exact hML hle
  have h2 := e0.2 (0 : Fin 2) fun j hj hle => by
    fin_cases j
    · exact hj rfl
    · refine hML ?_
      have := hle
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, L_radical,
        (primary_between (J_le_Q (0 : K)) (Q_le_M 0)).2] at this
      exact this
  simp only [Matrix.cons_val_zero, L_radical] at h2
  rw [hi] at h1
  exact SetLike.coe_injective (h1.trans h2.symm)

/-- `ring.primary.eg-two-decompositions`. The two decompositions of `I = (x², xy)`, both minimal;
the decompositions with `(x², y + cx)`, which are different for different `c`; and what all minimal
decompositions have in common. -/
theorem egTwoDecompositions (K : Type*) [Field K] :
    -- two decompositions
    (I K = L K ⊓ J K ∧ I K = L K ⊓ Q K 0 ∧ Q K 0 = Ideal.span {x K ^ 2, y K}) ∧
    -- they are minimal, with the radicals `(x)` and `(x, y)`
    (Minimal (I K) ![L K, J K] ∧ Minimal (I K) ![L K, Q K 0] ∧ (L K).radical = L K ∧
      (J K).radical = M K ∧ (Q K 0).radical = M K) ∧
    -- infinitely many
    ((∀ c, I K = L K ⊓ Q K c ∧ Minimal (I K) ![L K, Q K c]) ∧ Function.Injective (Q K) ∧
      (∀ c f, ∃! p : K × K, f - (C p.1 + C p.2 * x K) ∈ Q K c) ∧
      (Infinite K → (Set.range (Q K)).Infinite)) ∧
    -- what does not change
    (quot (I K) (y K) = L K ∧ quot (I K) (x K) = M K ∧
      ∀ (r : ℕ) (P : Fin r → Ideal (A K)), Minimal (I K) P →
        Set.range (fun i => (P i).radical) = {L K, M K} ∧
        ∀ i, (P i).radical = L K → P i = L K) ∧
    -- the solutions of `x² = xy = 0` in the plane
    ∀ a b : K, a ^ 2 = 0 ∧ a * b = 0 ↔ a = 0 := by
  refine ⟨⟨first, second, by simp [Q]⟩, ⟨?_, ?_, L_radical, ?_, ?_⟩, ⟨fun c => ⟨shifted c, ?_⟩,
    Q_injective, basis, fun _ => Set.infinite_range_of_injective Q_injective⟩,
    ⟨quot_y, quot_x, fun r P => unchanged⟩, fun a b => ⟨fun h => pow_eq_zero_iff two_ne_zero |>.1 h.1, ?_⟩⟩
  · exact minimal_of le_rfl ((J_le_Q 0).trans (Q_le_M 0)) first x_notMem_I
  · exact minimal_of (J_le_Q 0) (Q_le_M 0) second x_notMem_I
  · exact (primary_between le_rfl ((J_le_Q 0).trans (Q_le_M 0))).2
  · exact (primary_between (J_le_Q 0) (Q_le_M 0)).2
  · exact minimal_of (J_le_Q c) (Q_le_M c) (shifted c) x_notMem_I
  · rintro rfl
    simp

end Arche.Lessons.MissingAlgebra.Primary.EgTwoDecompositions
