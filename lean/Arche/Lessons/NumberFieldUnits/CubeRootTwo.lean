import Arche.Lessons.NumberFieldUnits.RealQuadratic

/-!
The field `K = ℚ(∛2)`, as a subfield of `ℝ`: every ideal of `ℤ[∛2]` is principal, and the units are
`±ε^k`. The problem allows the use of the fact that `ℤ[∛2]` is the ring of integers; it is proved
here, from the traces and the norm of an integral element.
-/

open NumberField NumberField.InfinitePlace Module
open scoped IntermediateField nonZeroDivisors

namespace Arche.Lessons.NumberFieldUnits.CubeRootTwo

open Integers Minkowski RealQuadratic

/-- The real cube root of `2`. -/
noncomputable def θ : ℝ := (2:ℝ)^((1:ℝ)/3)

lemma θ_cube : θ^3 = 2 := by
  rw [θ, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num

lemma θ_pos : 0 < θ := Real.rpow_pos_of_pos two_pos _

lemma θ_unique {x : ℝ} (h : x^3 = 2) : x = θ :=
  (Odd.strictMono_pow (by decide : Odd 3)).injective (by simp only [h, θ_cube])

/-- `K = ℚ(θ)`. -/
noncomputable abbrev K : IntermediateField ℚ ℝ := ℚ⟮θ⟯

lemma θ_integral : IsIntegral ℤ θ := IsIntegral.of_pow (n := 3) (by norm_num) (by
  rw [θ_cube]; exact_mod_cast isIntegral_algebraMap (A := ℝ) (x := (2:ℤ)))

lemma θ_integralQ : IsIntegral ℚ θ := θ_integral.tower_top

instance : NumberField K where
  to_finiteDimensional := IntermediateField.adjoin.finiteDimensional θ_integralQ

/-- The number `θ` as an element of `K`. -/
noncomputable def t : K := IntermediateField.AdjoinSimple.gen ℚ θ

lemma t_real : ((t : K) : ℝ) = θ := rfl
lemma t_cube : t^3 = 2 := Subtype.ext (by push_cast; rw [t_real, θ_cube]; rfl)

/-- The polynomial `X³ - 2` is irreducible, since `2` is not the cube of a rational number. -/
lemma minimal : (minpoly ℚ θ).natDegree = 3 := by
  have irr : Irreducible (Polynomial.X^3 - Polynomial.C (2:ℚ)) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_three fun b hb => by
      have I : Irrational ((b:ℚ):ℝ) := irrational_nrt_of_notint_nrt 3 2 (by exact_mod_cast hb) (by
        rintro ⟨y, hy⟩
        have : y^3 = 2 := by
          have : (b:ℝ)^3 = 2 := by exact_mod_cast hb
          rw [hy] at this; exact_mod_cast this
        have h1 : 1 < y := by by_contra! H; nlinarith [sq_nonneg y, sq_nonneg (y+1)]
        nlinarith [sq_nonneg y]) (by norm_num)
      exact I ⟨b, rfl⟩
  rw [← minpoly.eq_of_irreducible_of_monic irr (by simp [θ_cube])
    (Polynomial.monic_X_pow_sub_C _ (by norm_num)), Polynomial.natDegree_X_pow_sub_C]

/-- The basis `1, θ, θ²` of `K`. -/
noncomputable def B : Basis (Fin 3) ℚ K :=
  (IntermediateField.adjoin.powerBasis θ_integralQ).basis.reindex
    (finCongr (by rw [IntermediateField.adjoin.powerBasis_dim, minimal]))

lemma B_apply (i : Fin 3) : B i = t^(i:ℕ) := by
  simp [B, t, IntermediateField.adjoin.powerBasis_gen]

/-- The element `a + bθ + cθ²`. -/
noncomputable def el (a b c : ℚ) : K := a + b*t + c*t^2

lemma B_repr (a b c : ℚ) (i : Fin 3) : B.repr (el a b c) i = ![a, b, c] i := by
  have : el a b c = ∑ i, ![a, b, c] i • B i := by
    simp [Fin.sum_univ_three, B_apply, el, Rat.smul_def]
  rw [this, Basis.repr_sum_self]

lemma elements (z : K) : ∃ a b c : ℚ, z = el a b c :=
  ⟨B.repr z 0, B.repr z 1, B.repr z 2, by
    conv_lhs => rw [← B.sum_repr z]
    simp [Fin.sum_univ_three, B_apply, el, Rat.smul_def]⟩

lemma el_mul (a b c a' b' c' : ℚ) : el a b c*el a' b' c' =
    el (a*a'+2*b*c'+2*c*b') (a*b'+b*a'+2*c*c') (a*c'+b*b'+c*a') := by
  unfold el; push_cast; linear_combination ((b:K)*c'+c*b'+c*c'*t)*t_cube

/-- The matrix of the multiplication by `a + bθ + cθ²`. -/
lemma multiplication (a b c : ℚ) :
    Algebra.leftMulMatrix B (el a b c) = !![a, 2*c, 2*b; b, a, 2*c; c, b, a] := by
  have B0 : B 0 = el 1 0 0 := by simp [B_apply, el]
  have B1 : B 1 = el 0 1 0 := by simp [B_apply, el]
  have B2 : B 2 = el 0 0 1 := by simp [B_apply, el]
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases j
  · change B.repr (el a b c*B 0) i = _
    rw [B0, el_mul, B_repr]; fin_cases i <;> simp
  · change B.repr (el a b c*B 1) i = _
    rw [B1, el_mul, B_repr]; fin_cases i <;> simp
  · change B.repr (el a b c*B 2) i = _
    rw [B2, el_mul, B_repr]; fin_cases i <;> simp

lemma trace_el (a b c : ℚ) : Algebra.trace ℚ K (el a b c) = 3*a := by
  rw [Algebra.trace_eq_matrix_trace B, multiplication, Matrix.trace_fin_three]
  simp; ring

/-- The norm is the product of the conjugates; here it is computed as a determinant. -/
lemma norm_el (a b c : ℚ) : Algebra.norm ℚ (el a b c) = a^3+2*b^3+4*c^3-6*a*b*c := by
  rw [Algebra.norm_eq_matrix_det B, multiplication, Matrix.det_fin_three]
  simp; ring

/-! ### The integers of `K` -/

/-- An integer of `K` has the form `(A + Bθ + Cθ²)/6`, by the traces of `z`, `zθ`, `zθ²`. -/
lemma sixths {z : K} (hz : IsIntegral ℤ z) : ∃ a b c : ℤ, z = el (a/3) (b/6) (c/6) := by
  have ht : IsIntegral ℤ t := (isIntegral_algHom_iff ((algebraMap K ℝ).toIntAlgHom)
    Subtype.val_injective).mp θ_integral
  have tr {x : K} (hx : IsIntegral ℤ x) : ∃ n : ℤ, Algebra.trace ℚ K x = n :=
    ⟨_, (Algebra.coe_trace_int (⟨x, hx⟩ : 𝓞 K)).symm⟩
  obtain ⟨a, b, c, rfl⟩ := elements z
  have t1 : t = el 0 1 0 := by simp [el]
  have t2 : t^2 = el 0 0 1 := by simp [el]
  obtain ⟨n0, h0⟩ := tr hz
  obtain ⟨n1, h1⟩ := tr (hz.mul ht)
  obtain ⟨n2, h2⟩ := tr (hz.mul (ht.pow 2))
  rw [trace_el] at h0
  rw [t1, el_mul, trace_el] at h1
  rw [t2, el_mul, trace_el] at h2
  refine ⟨n0, n2, n1, ?_⟩
  rw [← h0, ← h1, ← h2]
  congr 1 <;> ring

/-- If the norm of `A + Bθ + Cθ²` is divisible by `8`, then `A, B, C` are even. -/
lemma allEven {a b c n : ℤ} (h : a^3+2*b^3+4*c^3-6*a*b*c = 8*n) : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have cube {x : ℤ} (hx : 2 ∣ x^3) : 2 ∣ x := Int.prime_two.dvd_of_dvd_pow hx
  obtain ⟨a, rfl⟩ := cube (x := a) ⟨4*n-b^3-2*c^3+3*a*b*c, by linear_combination h⟩
  obtain ⟨b, rfl⟩ := cube (x := b) ⟨2*n-2*a^3-c^3+3*a*b*c, by linarith⟩
  obtain ⟨c, rfl⟩ := cube (x := c) ⟨n-a^3-2*b^3+3*a*b*c, by linarith⟩
  exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩

/-- If it is divisible by `27`, then `A, B, C` are divisible by `3`. Use the powers of `θ + 1`. -/
lemma allThree {a b c n : ℤ} (h : a^3+2*b^3+4*c^3-6*a*b*c = 27*n) : 3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c := by
  have cube {x : ℤ} (hx : 3 ∣ x^3) : 3 ∣ x := Int.prime_three.dvd_of_dvd_pow hx
  obtain ⟨u, hu⟩ : ∃ u, u = a-b+c := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = b-2*c := ⟨_, rfl⟩
  obtain rfl : a = u+v+c := by linarith
  obtain rfl : b = v+2*c := by linarith
  obtain ⟨u, rfl⟩ := cube (x := u) ⟨9*n-(v^3+3*c^3+u^2*v+u^2*c+u*v^2-3*u*c^2+3*v^2*c+3*v*c^2),
    by linear_combination h⟩
  obtain ⟨v, rfl⟩ := cube (x := v) ⟨3*n-(3*u^3+c^3+3*u^2*v+3*u^2*c+u*v^2-3*u*c^2+v^2*c+v*c^2),
    by linarith⟩
  obtain ⟨c, rfl⟩ := cube (x := c) ⟨n-(u^3+3*v^3+3*u^2*v+u^2*c+3*u*v^2-u*c^2+3*v^2*c+v*c^2),
    by linarith⟩
  exact ⟨⟨u+v+c, by ring⟩, ⟨v+2*c, by ring⟩, ⟨c, rfl⟩⟩

/-- The integers of `K` are the numbers `A + Bθ + Cθ²` with integers `A, B, C`. -/
theorem integers {z : K} (hz : IsIntegral ℤ z) : ∃ a b c : ℤ, z = el a b c := by
  obtain ⟨a, b, c, rfl⟩ := sixths hz
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Algebra.norm ℚ (el (a/3) (b/6) (c/6)) = n :=
    ⟨_, (Algebra.coe_norm_int (⟨_, hz⟩ : 𝓞 K)).symm⟩
  rw [norm_el] at hn
  have h : (2*a)^3+2*b^3+4*c^3-6*(2*a)*b*c = 216*n := by
    have : (2*a:ℚ)^3+2*b^3+4*c^3-6*(2*a)*b*c = 216*n := by linear_combination 216*hn
    exact_mod_cast this
  obtain ⟨-, b2, c2⟩ := allEven (n := 27*n) (h.trans (by ring))
  obtain ⟨a3, b3, c3⟩ := allThree (n := 8*n) (h.trans (by ring))
  obtain ⟨a', rfl⟩ : 3 ∣ a := by omega
  obtain ⟨b', rfl⟩ : 6 ∣ b := by omega
  obtain ⟨c', rfl⟩ : 6 ∣ c := by omega
  exact ⟨a', b', c', by congr 1 <;> push_cast <;> ring⟩

/-- `θ` as an integer of `K`. -/
noncomputable def τ : 𝓞 K := ⟨t, (isIntegral_algHom_iff ((algebraMap K ℝ).toIntAlgHom)
  Subtype.val_injective).mp θ_integral⟩

lemma τ_coe : ((τ : 𝓞 K) : K) = t := rfl

lemma τ_cube : τ^3 = 2 := RingOfIntegers.ext (by
  change t^3 = _; rw [t_cube]; rfl)

lemma integerForm (z : 𝓞 K) : ∃ a b c : ℤ, z = a + b*τ + c*τ^2 := by
  obtain ⟨a, b, c, h⟩ := integers z.isIntegral_coe
  refine ⟨a, b, c, RingOfIntegers.ext ?_⟩
  refine h.trans ?_
  simp [el, τ_coe]

/-- The basis `1, θ, θ²` of `𝓞` over `ℤ`. -/
noncomputable def W : Basis (Fin 3) ℤ (𝓞 K) :=
  Basis.mk (v := fun i : Fin 3 => τ^(i:ℕ)) (by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Fin.sum_univ_three, zsmul_eq_mul] at hg
    have := congrArg (fun z : 𝓞 K => (z : K)) hg
    have E : el (g 0) (g 1) (g 2) = el 0 0 0 := by
      simp only [el]
      simpa [τ_coe] using this
    have R := congrArg (fun z => B.repr z i) E
    simp only [B_repr] at R
    fin_cases i <;> simpa using R) (by
    rintro z -
    obtain ⟨a, b, c, rfl⟩ := integerForm z
    have m (i : Fin 3) : τ^(i:ℕ) ∈ Submodule.span ℤ (Set.range fun i : Fin 3 => τ^(i:ℕ)) :=
      Submodule.subset_span ⟨i, rfl⟩
    have := add_mem (add_mem (Submodule.smul_mem _ a (m 0)) (Submodule.smul_mem _ b (m 1)))
      (Submodule.smul_mem _ c (m 2))
    simpa using this)

/-! ### Step 1. The bound -/

/-- `d = -108`, from the traces of `1, θ, θ², θ³, θ⁴`. -/
theorem discriminant : discr K = -108 := by
  have D := intTraces_cast (fun i => W i)
  rw [determinantDiscr W] at D
  have T : traces (fun i => ((W i : 𝓞 K) : K)) = !![3, 0, 0; 0, 0, 6; 0, 6, 0] := by
    have W' (i : Fin 3) : ((W i : 𝓞 K) : K) = t^(i:ℕ) := by
      rw [W, Basis.mk_apply]; simp [τ_coe]
    have p0 : (1:K) = el 1 0 0 := by simp [el]
    have p1 : t = el 0 1 0 := by simp [el]
    have p2 : t^2 = el 0 0 1 := by simp [el]
    have p3 : t^3 = el 2 0 0 := by rw [t_cube]; simp [el]
    have p4 : t^4 = el 0 2 0 := by rw [pow_succ, t_cube]; simp [el]
    ext i j
    simp only [traces, Matrix.of_apply, W', ← pow_add]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Nat.reduceAdd, pow_zero, pow_one] <;>
      first
        | (rw [p0, trace_el]; norm_num)
        | (rw [p2, trace_el]; norm_num)
        | (rw [p3, trace_el]; norm_num)
        | (rw [p4, trace_el]; norm_num)
        | (rw [p1, trace_el]; norm_num)
  rw [T, Matrix.det_fin_three] at D
  have : ((discr K : ℤ) : ℚ) = -108 := by rw [D]; norm_num
  exact_mod_cast this

lemma degree : finrank ℚ K = 3 := by rw [finrank_eq_card_basis B, Fintype.card_fin]

/-- `r₁ = r₂ = 1`: if all homomorphisms were real, they would all send `θ` to the only real root of
`X³ - 2`, so there would be only one. -/
theorem signature : nrRealPlaces K = 1 ∧ nrComplexPlaces K = 1 := by
  classical
  have S := card_add_two_mul_card_eq_rank K
  rw [degree] at S
  have : nrComplexPlaces K ≠ 0 := by
    intro h
    rw [nrComplexPlaces, Fintype.card_eq_zero_iff] at h
    have root (φ : K →+* ℂ) : φ t = (θ:ℂ) := by
      have r : ComplexEmbedding.IsReal φ := by
        by_contra H
        exact h.false (InfinitePlace.mkComplex ⟨φ, H⟩)
      have im : (φ t).im = 0 := Complex.conj_eq_iff_im.mp
        (congrArg (fun f : K →+* ℂ => f t) (ComplexEmbedding.isReal_iff.mp r))
      have re : φ t = ((φ t).re : ℂ) := Complex.ext rfl (by simpa using im)
      have c : (φ t)^3 = 2 := by rw [← map_pow, t_cube, map_ofNat]
      rw [re] at c ⊢
      rw [θ_unique (x := (φ t).re) (by exact_mod_cast c)]
    have sub : Subsingleton (K →+* ℂ) := ⟨fun φ ψ => RingHom.ext fun z => by
      obtain ⟨a, b, c, rfl⟩ := elements z
      simp only [el, map_add, map_mul, map_pow, map_ratCast, root]⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr sub
    rw [Embeddings.card, degree] at this
    omega
  omega

/-- `M = (4/π) (6/27) √108 < 3`. -/
theorem boundSmall : M K < 3 := by
  rw [M, signature.2, degree, discriminant]
  have r : √|((-108:ℤ):ℝ)| < 10.4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have p := Real.pi_gt_d2
  have q : 4/Real.pi < 1.28 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
  have q0 : 0 < 4/Real.pi := by positivity
  have F : ((Nat.factorial 3 : ℕ):ℝ)/((3:ℕ):ℝ)^3 = 6/27 := by norm_num [Nat.factorial]
  rw [F, pow_one]
  have r0 := Real.sqrt_nonneg |((-108:ℤ):ℝ)|
  nlinarith

/-- Step 1. Every ideal class contains an ideal of norm `1` or `2`. -/
theorem classRepresentative (c : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = c ∧
      (N (J : Ideal (𝓞 K)) = 1 ∨ N (J : Ideal (𝓞 K)) = 2) := by
  obtain ⟨J, e, b⟩ := smallIdeal c
  have p := N_pos (nonZeroDivisors.coe_ne_zero J)
  have : N (J : Ideal (𝓞 K)) < 3 := by exact_mod_cast b.trans_lt boundSmall
  exact ⟨J, e, by omega⟩

/-! ### Step 2. Ideals of norm two -/

lemma τ_ne : τ ≠ 0 := by
  intro h; have := τ_cube; rw [h] at this; norm_num at this

/-- `N((θ)) = |N(θ)| = 2`. -/
lemma indexTheta : N (Ideal.span {τ}) = 2 := by
  have P := principalIndex τ_ne
  rw [show ((τ : 𝓞 K) : K) = el 0 1 0 by simp [τ_coe, el], norm_el] at P
  have : (N (Ideal.span {τ}) : ℝ) = 2 := by rw [P]; norm_num
  exact_mod_cast this

/-- Step 2, first half. The only ideal of norm `2` is `(θ)`. -/
theorem normTwo {I : Ideal (𝓞 K)} (h : N I = 2) : I = Ideal.span {τ} := by
  -- `𝓞/I` has only the elements `0` and `1`, and `θ³ = 2` is `0` in it
  have two : (2 : 𝓞 K) ∈ I := by have := N_mem I; rw [h] at this; exact_mod_cast this
  have fin : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (by rw [show Nat.card _ = 2 from h]; simp)
  have nt : Nontrivial (𝓞 K ⧸ I) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [show Nat.card _ = 2 from h]; norm_num)
  have mem : τ ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    by_contra ne
    obtain ⟨x, y, xy, univ⟩ := Nat.card_eq_two_iff.mp (show Nat.card (𝓞 K ⧸ I) = 2 from h)
    have all (z : 𝓞 K ⧸ I) : z = x ∨ z = y := by
      have : z ∈ ({x, y} : Set (𝓞 K ⧸ I)) := by rw [univ]; trivial
      exact this
    have one : Ideal.Quotient.mk I τ = 1 := by
      rcases all 0 with a | a <;> rcases all 1 with b | b <;>
        rcases all (Ideal.Quotient.mk I τ) with c | c <;>
        first
          | exact absurd (a.trans b.symm) zero_ne_one
          | exact absurd (c.trans a.symm) ne
          | exact c.trans b.symm
    have : Ideal.Quotient.mk I (τ^3) = 0 := by
      rw [τ_cube]; exact Ideal.Quotient.eq_zero_iff_mem.mpr two
    rw [map_pow, one, one_pow] at this
    exact one_ne_zero this
  -- two ideals of the same index, one inside the other
  have le : Ideal.span {τ} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr mem
  have := AddSubgroup.relIndex_mul_index (H := (Ideal.span {τ}).toAddSubgroup)
    (K := I.toAddSubgroup) le
  rw [show I.toAddSubgroup.index = 2 from h,
    show (Ideal.span {τ}).toAddSubgroup.index = 2 from indexTheta] at this
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp
    (Nat.eq_of_mul_eq_mul_right two_pos (this.trans (one_mul 2).symm))) le

/-- Step 2. Every ideal is principal. -/
theorem principal (I : Ideal (𝓞 K)) : I.IsPrincipal := by
  by_cases h : I = ⊥
  · subst h; infer_instance
  have hI := mem_nonZeroDivisors_of_ne_zero h
  obtain ⟨⟨J, hJ⟩, e, n⟩ := classRepresentative (ClassGroup.mk0 ⟨I, hI⟩)
  have pJ : Submodule.IsPrincipal J := by
    rcases n with n | n
    · have : J = ⊤ := by
        have : Subsingleton (𝓞 K ⧸ J) := (Nat.card_eq_one_iff_unique.mp n).1
        exact Ideal.Quotient.subsingleton_iff.mp this
      rw [this]; infer_instance
    · rw [show J = _ from normTwo n]; exact ⟨⟨τ, rfl⟩⟩
  rw [(ClassGroup.mk0_eq_one_iff hJ).mpr pJ] at e
  exact (ClassGroup.mk0_eq_one_iff hI).mp e.symm

/-! ### Step 3. Units, and the ring `ℤ[θ]` -/

/-- `ℤ[θ]`, as a subring of `ℝ`. -/
noncomputable abbrev Z : Subalgebra ℤ ℝ := Algebra.adjoin ℤ {θ}

/-- The inclusion of `𝓞` in `ℝ`. -/
noncomputable def incl : 𝓞 K →ₐ[ℤ] ℝ :=
  ((algebraMap K ℝ).comp (algebraMap (𝓞 K) K)).toIntAlgHom

lemma incl_injective : Function.Injective incl :=
  Subtype.val_injective.comp RingOfIntegers.coe_injective

lemma incl_range : incl.range = Z := by
  have hθ : incl τ = θ := rfl
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨a, b, c, rfl⟩ := integerForm z
    have m : θ ∈ Z := Algebra.self_mem_adjoin_singleton ℤ θ
    change incl _ ∈ Z
    rw [map_add, map_add, map_mul, map_mul, map_pow, hθ, map_intCast, map_intCast, map_intCast]
    exact add_mem (add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) m))
      (mul_mem (intCast_mem _ _) (pow_mem m 2))
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨τ, hθ⟩)

/-- `ℤ[θ]` is the ring of integers. -/
noncomputable def iso : 𝓞 K ≃ₐ[ℤ] Z :=
  (AlgEquiv.ofInjective incl incl_injective).trans (Subalgebra.equivOfEq _ _ incl_range)

/-- The rank is `r₁ + r₂ - 1 = 1`, so one unit generates all others up to sign. -/
theorem unitsZ : ∃ ε : Zˣ, ∀ u : Zˣ, ∃ k : ℤ, u = ε^k ∨ u = -ε^k := by
  obtain ⟨ε, gen, -⟩ := oneGenerator (algebraMap K ℝ) (by
    rw [signature.1, signature.2])
  let j : (𝓞 K)ˣ ≃* Zˣ := Units.mapEquiv iso.toMulEquiv
  refine ⟨j ε, fun u => ?_⟩
  obtain ⟨k, h⟩ := gen (j.symm u)
  refine ⟨k, h.imp (fun h => ?_) fun h => ?_⟩
  · rw [← map_zpow, ← h, j.apply_symm_apply]
  · have n : j (-ε^k) = -j (ε^k) := Units.ext (map_neg iso _)
    rw [← map_zpow, ← n, ← h, j.apply_symm_apply]

/-- `(θ - 1)(θ² + θ + 1) = θ³ - 1 = 1`. -/
noncomputable def unit : Zˣ where
  val := ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩ - 1
  inv := ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩^2 +
    ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩ + 1
  val_inv := Subtype.ext (by push_cast; linear_combination θ_cube)
  inv_val := Subtype.ext (by push_cast; linear_combination θ_cube)

/-- x.nt.units.cube-root-two.solution. For `θ = ∛2` the ring `ℤ[θ]` consists of the integers of
`ℚ(θ)`; every ideal of `ℤ[θ]` is principal; all units are `±ε^k` for one unit `ε`; and `θ - 1` is a
unit different from `1` and `-1`. -/
theorem certificate :
    let θ : ℝ := (2:ℝ)^((1:ℝ)/3)
    (∀ z : ℝ, z ∈ Algebra.adjoin ℤ {θ} ↔ z ∈ ℚ⟮θ⟯ ∧ IsIntegral ℤ z) ∧
    (∀ I : Ideal (Algebra.adjoin ℤ {θ}), I.IsPrincipal) ∧
    (∃ ε : (Algebra.adjoin ℤ {θ})ˣ, ∀ u : (Algebra.adjoin ℤ {θ})ˣ,
      ∃ k : ℤ, u = ε^k ∨ u = -ε^k) ∧
    ∃ u : (Algebra.adjoin ℤ {θ})ˣ,
      ((u : Algebra.adjoin ℤ {θ}) : ℝ) = θ-1 ∧ u ≠ 1 ∧ u ≠ -1 := by
  refine ⟨fun z => ⟨fun hz => ?_, ?_⟩, fun I => ?_, ?_, unit, rfl, fun h => ?_, fun h => ?_⟩
  · have : z ∈ incl.range := by rw [incl_range]; exact hz
    obtain ⟨w, rfl⟩ := this
    exact ⟨(w : K).2, w.isIntegral.map incl⟩
  · rintro ⟨hK, int⟩
    have int' : IsIntegral ℤ (⟨z, hK⟩ : K) := (isIntegral_algHom_iff
      ((algebraMap K ℝ).toIntAlgHom) Subtype.val_injective).mp int
    have : z ∈ incl.range := ⟨⟨_, int'⟩, rfl⟩
    rw [incl_range] at this
    exact this
  · have : IsPrincipalIdealRing (𝓞 K) := ⟨principal⟩
    have := IsPrincipalIdealRing.of_surjective (iso : 𝓞 K →ₐ[ℤ] Z) iso.surjective
    exact this.principal I
  · exact unitsZ
  · have := congrArg (fun u : Zˣ => ((u : Z) : ℝ)) h
    have e : θ-1 = 1 := this
    have c := θ_cube
    rw [show θ = 2 by linarith] at c
    norm_num at c
  · have := congrArg (fun u : Zˣ => ((u : Z) : ℝ)) h
    have e : θ-1 = -1 := this
    have := θ_pos
    linarith

end Arche.Lessons.NumberFieldUnits.CubeRootTwo
