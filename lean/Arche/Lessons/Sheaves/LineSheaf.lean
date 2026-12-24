import Arche.Lessons.Sheaves.Cech
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Connected.Basic

/-! Auxiliary for `x.top.sheaves.projective-line.solution`: the projective line over a field `K` with
the Zariski topology, the cover `U_1 = {z ≠ ∞}`, `U_2 = {z ≠ 0}`, and the sheaf of sections of the
line bundle with the transition function `z^n`, as a sheaf of rational functions. -/

namespace Arche.Lessons.Sheaves.LineSheaf
open TopologicalSpace LaurentPolynomial Polynomial

variable (K : Type) [Field K]

/-! ### Laurent polynomials -/

/-- `K[z] ⊆ K[z, z⁻¹]`. -/
noncomputable def PolyPos : Submodule K K[T;T⁻¹] := Subalgebra.toSubmodule (Algebra.adjoin K {T 1})

/-- `K[z⁻¹] ⊆ K[z, z⁻¹]`. -/
noncomputable def PolyNeg : Submodule K K[T;T⁻¹] := Subalgebra.toSubmodule (Algebra.adjoin K {T (-1)})

variable {K}

lemma expand (f : K[T;T⁻¹]) : f = ∑ k ∈ f.coeff.support, (f.coeff k) • (T k : K[T;T⁻¹]) := by
  ext a
  rw [AddMonoidAlgebra.coeff_sum, sum_apply]
  simp

lemma T_mem_pos {k : ℤ} (hk : 0 ≤ k) : (T k : K[T;T⁻¹]) ∈ PolyPos K := by
  have : (T k : K[T;T⁻¹]) = T 1 ^ k.toNat := by rw [T_pow, mul_one, Int.toNat_of_nonneg hk]
  rw [this]
  exact pow_mem (Algebra.subset_adjoin rfl : (T 1 : K[T;T⁻¹]) ∈ Algebra.adjoin K {T 1}) _

lemma T_mem_neg {k : ℤ} (hk : k ≤ 0) : (T k : K[T;T⁻¹]) ∈ PolyNeg K := by
  have : (T k : K[T;T⁻¹]) = T (-1) ^ (-k).toNat := by
    rw [T_pow, Int.toNat_of_nonneg (by omega)]; simp
  rw [this]
  exact pow_mem (Algebra.subset_adjoin rfl : (T (-1) : K[T;T⁻¹]) ∈ Algebra.adjoin K {T (-1)}) _

/-- `K[z]` consists of the polynomials in `z`. -/
lemma mem_pos_iff_exists {f : K[T;T⁻¹]} : f ∈ PolyPos K ↔ ∃ p : K[X], toLaurent p = f := by
  have h : (aeval (T 1 : K[T;T⁻¹])) = (toLaurentAlg : K[X] →ₐ[K] K[T;T⁻¹]) := by
    ext1; simp
  change f ∈ Algebra.adjoin K {T 1} ↔ _
  rw [Algebra.adjoin_singleton_eq_range_aeval, h]
  rfl

lemma coeff_toLaurent_neg (p : K[X]) {k : ℤ} (hk : k < 0) : (toLaurent p).coeff k = 0 := by
  rw [coeff_toLaurent]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨n, rfl⟩
  exact absurd hk (by simp)

lemma coeff_toLaurent_nat (p : K[X]) (k : ℕ) : (toLaurent p).coeff (k : ℤ) = p.coeff k := by
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ _

/-- `K[z]` is spanned by the `z^k` with `k ≥ 0`. -/
lemma mem_pos {f : K[T;T⁻¹]} : f ∈ PolyPos K ↔ ∀ k < 0, f.coeff k = 0 := by
  constructor
  · intro h k hk
    obtain ⟨p, rfl⟩ := mem_pos_iff_exists.1 h
    exact coeff_toLaurent_neg p hk
  · intro h
    rw [expand f]
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (T_mem_pos ?_)
    by_contra h'
    exact Finsupp.mem_support_iff.1 hk (h k (not_le.1 h'))

/-- `K[z⁻¹]` is spanned by the `z^k` with `k ≤ 0`. -/
lemma mem_neg {f : K[T;T⁻¹]} : f ∈ PolyNeg K ↔ ∀ k > 0, f.coeff k = 0 := by
  constructor
  · intro h k hk
    have h' : invert f ∈ PolyPos K := by
      have : (invert : K[T;T⁻¹] ≃ₐ[K] _).toAlgHom f ∈ (Algebra.adjoin K {T (-1)}).map
          (invert : K[T;T⁻¹] ≃ₐ[K] K[T;T⁻¹]).toAlgHom := Subalgebra.mem_map.2 ⟨f, h, rfl⟩
      rw [AlgHom.map_adjoin, Set.image_singleton] at this
      have h1 : invert f ∈ Algebra.adjoin K {T 1} := by simpa using this
      exact h1
    simpa using mem_pos.1 h' (-k) (by omega)
  · intro h
    rw [expand f]
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (T_mem_neg ?_)
    by_contra h'
    exact Finsupp.mem_support_iff.1 hk (h k (not_le.1 h'))

lemma coeff_T_mul (n k : ℤ) (f : K[T;T⁻¹]) : (T n * f).coeff k = f.coeff (k - n) := by
  have := AddMonoidAlgebra.coeff_single_mul_apply f (1 : K) n k
  rw [one_mul, neg_add_eq_sub] at this
  exact this

/-! ### Laurent polynomials as rational functions -/

/-- The inclusion `K[z, z⁻¹] → K(z)`. -/
noncomputable def incl : K[T;T⁻¹] →+* RatFunc K :=
  eval₂ (algebraMap K (RatFunc K)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

lemma incl_toLaurent (p : K[X]) : incl (toLaurent p) = algebraMap K[X] (RatFunc K) p := by
  rw [incl, eval₂_toLaurent]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, hp, hq, map_add]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rfl

lemma incl_T (N : ℕ) : incl (T N : K[T;T⁻¹]) = algebraMap K[X] (RatFunc K) (X ^ N) := by
  rw [← toLaurent_X_pow, incl_toLaurent]

lemma X_pow_ne (N : ℕ) : algebraMap K[X] (RatFunc K) (X ^ N) ≠ 0 := by
  rw [map_pow, RatFunc.algebraMap_X]; exact pow_ne_zero _ RatFunc.X_ne_zero

lemma exists_form (f : K[T;T⁻¹]) : ∃ (N : ℕ) (p : K[X]), toLaurent p = f * T N ∧
    incl f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) (X ^ N) := by
  obtain ⟨N, p, h⟩ := exists_T_pow f
  exact ⟨N, p, h, by rw [eq_div_iff (X_pow_ne N), ← incl_T, ← map_mul, ← h, incl_toLaurent]⟩

lemma incl_injective : Function.Injective (incl (K := K)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨N, p, h, e⟩ := exists_form f
  rw [hf, eq_comm, div_eq_zero_iff, or_iff_left (X_pow_ne N),
    map_eq_zero_iff _ (RatFunc.algebraMap_injective K)] at e
  rw [e, map_zero] at h
  exact ((isUnit_T (N : ℤ)).mul_left_eq_zero).1 h.symm

/-! ### The projective line -/

/-- The closed points `≠ ∞`: monic irreducible polynomials. -/
abbrev Prime (K : Type) [Field K] := {P : K[X] // P.Monic ∧ Irreducible P}

/-- The closed points of the projective line; `none` is `∞`. The closed sets are the finite sets
and the whole line. -/
abbrev Line (K : Type) [Field K] := CofiniteTopology (Option (Prime K))

lemma not_isUnit {Q : K[X]} (hQ : Q ≠ 0) : ¬ IsUnit (X * Q + 1) := by
  intro h
  have h1 := Polynomial.natDegree_eq_zero_of_isUnit h
  rw [← C_1, Polynomial.natDegree_add_C, Polynomial.natDegree_mul X_ne_zero hQ, natDegree_X] at h1
  omega

/-- There are infinitely many monic irreducible polynomials, by Euclid's argument. -/
lemma exists_other (S : Finset (Prime K)) : ∃ P, P ∉ S := by
  have hN := not_isUnit (Finset.prod_ne_zero_iff.2 fun (P : Prime K) (_ : P ∈ S) => P.2.1.ne_zero)
  obtain ⟨P, hm, hi, hd⟩ := Polynomial.exists_monic_irreducible_factor _ hN
  refine ⟨⟨P, hm, hi⟩, fun h => ?_⟩
  have hPN := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun P : Prime K => P.1) h) X
  exact hi.not_isUnit (isUnit_of_dvd_one ((dvd_add_right hPN).1 hd))

instance infinite_prime : Infinite (Prime K) :=
  ⟨fun h => (exists_other (Set.finite_univ_iff.2 h).toFinset).elim fun P hP => hP (by simp)⟩

/-- The point `0`. -/
noncomputable def zeroPt (K : Type) [Field K] : Prime K := ⟨X, monic_X, irreducible_X⟩

/-- `r` is at the point `x` a section of the bundle, written in the coordinate over `U_1`: at a finite
point `r` has no pole, and at `∞` the function `z^{-n} r` has no pole. -/
def Reg (n : ℤ) (r : RatFunc K) : Option (Prime K) → Prop
  | none => r = 0 ∨ r.intDegree ≤ n
  | some P => ¬ P.1 ∣ r.denom

lemma Reg.zero (n : ℤ) (x) : Reg n (0 : RatFunc K) x := by
  cases x with
  | none => exact .inl rfl
  | some P =>
    change ¬ _ ∣ _
    rw [RatFunc.denom_zero]
    exact fun h => P.2.2.not_isUnit (isUnit_of_dvd_one h)

lemma Reg.add {n : ℤ} {r s : RatFunc K} {x} (hr : Reg n r x) (hs : Reg n s x) :
    Reg n (r + s) x := by
  cases x with
  | none =>
    rcases hr with rfl | hr
    · rwa [zero_add]
    rcases hs with rfl | hs
    · rw [add_zero]; exact .inr hr
    by_cases h : r + s = 0
    · exact .inl h
    by_cases hs0 : s = 0
    · rw [hs0, add_zero]; exact .inr hr
    · exact .inr ((RatFunc.intDegree_add_le h).trans (max_le hr hs))
  | some P =>
    intro h
    exact (P.2.2.prime.dvd_or_dvd (h.trans (RatFunc.denom_add_dvd r s))).elim hr hs

lemma Reg.neg {n : ℤ} {r : RatFunc K} {x} (hr : Reg n r x) : Reg n (-r) x := by
  cases x with
  | none => exact hr.imp (fun h => by rw [h, neg_zero]) fun h => by rwa [RatFunc.intDegree_neg]
  | some P =>
    intro h
    refine hr (h.trans ((RatFunc.denom_dvd r.denom_ne_zero).2 ⟨-r.num, ?_⟩))
    rw [map_neg, neg_div, RatFunc.num_div_denom]

/-- The sections over `V`: rational functions that are regular at all points of `V`. (On the empty set
there is only the section `0`, so they are written as locally constant families.) -/
noncomputable def lineCondition (K : Type) [Field K] (n : ℤ) : LocalCondition (Line K) (RatFunc K) where
  good V :=
    { carrier := {f | IsLocallyConstant f ∧ ∀ x : V, Reg n (f x) (CofiniteTopology.of.symm x.1)}
      zero_mem' := ⟨IsLocallyConstant.const 0, fun _ => Reg.zero n _⟩
      add_mem' := fun h k => ⟨h.1.add k.1, fun x => (h.2 x).add (k.2 x)⟩
      neg_mem' := fun h => ⟨h.1.neg, fun x => (h.2 x).neg⟩ }
  res h _ hf := ⟨(constantCondition _ _).res h hf.1, fun x => hf.2 ⟨x.1, h x.2⟩⟩
  loc {U f} H := by
    refine ⟨(constantCondition _ _).loc fun x hx => ?_, fun x => ?_⟩
    · obtain ⟨V, hV, h, hf⟩ := H x hx
      exact ⟨V, hV, h, hf.1⟩
    · obtain ⟨V, hV, h, hf⟩ := H x.1 x.2
      exact hf.2 ⟨x.1, hV⟩

/-- The sheaf of sections of the line bundle with the transition function `z^n`. -/
noncomputable abbrev lineSheaf (K : Type) [Field K] (n : ℤ) : Presheaf (Line K) := functions (lineCondition K n)

/-- `U_1 = {z ≠ ∞}` and `U_2 = {z ≠ 0}`. -/
noncomputable def cover (K : Type) [Field K] : Fin 2 → Opens (Line K) :=
  ![⟨{CofiniteTopology.of none}ᶜ, isOpen_compl_singleton⟩,
    ⟨{CofiniteTopology.of (some (zeroPt K))}ᶜ, isOpen_compl_singleton⟩]

lemma cover_eq : ⨆ i, cover K i = ⊤ := by
  refine top_le_iff.1 fun x _ => Opens.mem_iSup.2 ?_
  by_cases h : x = CofiniteTopology.of none
  · refine ⟨1, fun h' => ?_⟩
    have := CofiniteTopology.of.injective (h.symm.trans h')
    simp at this
  · exact ⟨0, h⟩

/-- Sections over a nonempty open set are single rational functions, since the line is irreducible. -/
lemma exists_section (n : ℤ) {V : Opens (Line K)} (hV : (V : Set (Line K)).Nonempty)
    {A : Type} [AddCommGroup A] (j : A →+ RatFunc K) (hj : Function.Injective j)
    (hr : ∀ r, (∃ a, j a = r) ↔ ∀ x ∈ V, Reg n r (CofiniteTopology.of.symm x)) :
    ∃ e : A ≃+ (lineSheaf K n).sec V, ∀ a x, (e a).1 x = j a := by
  obtain ⟨x₀, hx₀⟩ := hV
  have hp : IsPreconnected (V : Set (Line K)) :=
    ((PreirreducibleSpace.isPreirreducible_univ (X := Line K)).open_subset V.2
      (Set.subset_univ _)).isPreconnected
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hp
  let φ : A →+ (lineSheaf K n).sec V := AddMonoidHom.mk'
    (fun a => ⟨fun _ => j a, IsLocallyConstant.const _, fun x => (hr _).1 ⟨a, rfl⟩ x.1 x.2⟩)
    fun a b => Subtype.ext (funext fun _ => map_add j a b)
  refine ⟨AddEquiv.ofBijective φ ⟨fun a b h => hj ?_, fun f => ?_⟩, fun a x => rfl⟩
  · exact congrFun (congrArg Subtype.val h) ⟨x₀, hx₀⟩
  · have hc : ∀ x y : V, f.1 x = f.1 y := fun x y => f.2.1.apply_eq_of_preconnectedSpace x y
    obtain ⟨a, ha⟩ := (hr (f.1 ⟨x₀, hx₀⟩)).2 fun x hx => by
      rw [hc ⟨x₀, hx₀⟩ ⟨x, hx⟩]; exact f.2.2 ⟨x, hx⟩
    exact ⟨a, Subtype.ext (funext fun x => ha.trans (hc _ _))⟩

/-! ### Regular functions on `U_1`, `U_2` and `U_1 ∩ U_2` -/

/-- A Laurent polynomial has no pole at a finite point `≠ 0`. -/
lemma incl_reg (n : ℤ) (f : K[T;T⁻¹]) {P : Prime K} (hP : P ≠ zeroPt K) :
    Reg n (incl f) (some P) := by
  obtain ⟨N, p, -, e⟩ := exists_form f
  intro h
  rw [e] at h
  have h1 := P.2.2.prime.dvd_of_dvd_pow (h.trans (RatFunc.denom_div_dvd p (X ^ N)))
  exact hP (Subtype.ext (eq_of_monic_of_associated P.2.1 monic_X
    (P.2.2.associated_of_dvd irreducible_X h1)))

/-- A rational function without poles at the finite points `≠ 0` is a Laurent polynomial. -/
lemma exists_laurent {n : ℤ} {r : RatFunc K} (h : ∀ P, P ≠ zeroPt K → Reg n r (some P)) :
    ∃ f, incl f = r := by
  obtain ⟨q, hq, e⟩ := (Polynomial.finiteMultiplicity_X_sub_C (0 : K)
    r.denom_ne_zero).exists_eq_pow_mul_and_not_dvd
  generalize multiplicity (X - Polynomial.C (0 : K)) r.denom = N at hq
  rw [C_0, sub_zero] at hq e
  have hu : IsUnit q := by
    by_contra hu
    obtain ⟨P, hm, hi, hd⟩ := Polynomial.exists_monic_irreducible_factor q hu
    refine h ⟨P, hm, hi⟩ (fun h' => e ?_) (hd.trans (hq ▸ dvd_mul_left _ _))
    rwa [show P = X from congrArg Subtype.val h'] at hd
  have hd : r.denom ∣ X ^ N := by rw [hq]; exact (hu.mul_right_dvd).2 dvd_rfl
  obtain ⟨p, hp⟩ := (RatFunc.denom_dvd (pow_ne_zero N X_ne_zero)).1 hd
  refine ⟨toLaurent p * T (-N), ?_⟩
  rw [hp, eq_div_iff (X_pow_ne N), ← incl_T, ← map_mul, mul_assoc, ← T_add, neg_add_cancel, T_zero,
    mul_one, incl_toLaurent]

/-- The regular functions on `U_1` are `K[z]`. -/
lemma pos_iff (n : ℤ) (r : RatFunc K) :
    (∃ f ∈ PolyPos K, incl f = r) ↔ ∀ P, Reg n r (some P) := by
  constructor
  · rintro ⟨f, hf, rfl⟩ P h
    obtain ⟨p, rfl⟩ := mem_pos_iff_exists.1 hf
    rw [incl_toLaurent, RatFunc.denom_algebraMap] at h
    exact P.2.2.not_isUnit (isUnit_of_dvd_one h)
  · intro h
    have hu : IsUnit r.denom := by
      by_contra hu
      obtain ⟨P, hm, hi, hd⟩ := Polynomial.exists_monic_irreducible_factor _ hu
      exact h ⟨P, hm, hi⟩ hd
    have h1 : r.denom = 1 := r.monic_denom.eq_one_of_isUnit hu
    refine ⟨toLaurent r.num, mem_pos_iff_exists.2 ⟨_, rfl⟩, ?_⟩
    rw [incl_toLaurent]
    conv_rhs => rw [← r.num_div_denom, h1, map_one, div_one]

/-- The condition at `∞`: no power of `z` above `z^n` occurs. -/
lemma reg_infty (n : ℤ) (f : K[T;T⁻¹]) :
    Reg n (incl f) none ↔ ∀ k > n, f.coeff k = 0 := by
  by_cases hf : f = 0
  · subst hf
    exact ⟨fun _ _ _ => rfl, fun _ => .inl (map_zero _)⟩
  obtain ⟨N, p, h, e⟩ := exists_form f
  have hc : ∀ k : ℤ, f.coeff k = (toLaurent p).coeff (k + N) := fun k => by
    rw [h, ← T_mul, coeff_T_mul, add_sub_cancel_right]
  have h0 : incl f ≠ 0 := fun h' => hf (incl_injective (h'.trans (map_zero _).symm))
  have hp : p ≠ 0 := by
    rintro rfl
    exact h0 (by rw [e, map_zero, zero_div])
  have hd : (incl f).intDegree = p.natDegree - N := by
    rw [e, RatFunc.intDegree_div (by rwa [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)])
      (X_pow_ne N), RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, natDegree_X_pow]
  change _ ∨ _ ↔ _
  rw [or_iff_right h0, hd]
  constructor
  · intro hn k hk
    rw [hc]
    rcases lt_or_ge (k + N) 0 with hk' | hk'
    · exact coeff_toLaurent_neg p hk'
    · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hk'
      rw [hi, coeff_toLaurent_nat]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro hn
    by_contra hlt
    have := hn (p.natDegree - N) (by omega)
    rw [hc, sub_add_cancel, coeff_toLaurent_nat] at this
    exact hp (Polynomial.leadingCoeff_eq_zero.1 this)

lemma mem_cover_zero (x : Option (Prime K)) :
    CofiniteTopology.of x ∈ cover K 0 ↔ x ≠ none :=
  not_congr CofiniteTopology.of.injective.eq_iff

lemma mem_cover_one (x : Option (Prime K)) :
    CofiniteTopology.of x ∈ cover K 1 ↔ x ≠ some (zeroPt K) :=
  not_congr CofiniteTopology.of.injective.eq_iff

/-- `r` has the form `z^n g` with `g ∈ K[z⁻¹]` iff it is regular at all points `≠ 0`. -/
lemma neg_iff (n : ℤ) (r : RatFunc K) : (∃ g ∈ PolyNeg K, incl (T n * g) = r) ↔
    Reg n r none ∧ ∀ P, P ≠ zeroPt K → Reg n r (some P) := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨(reg_infty n (T n * g)).2 fun k hk => ?_, fun P hP => incl_reg n _ hP⟩
    rw [coeff_T_mul]
    exact mem_neg.1 hg _ (by omega)
  · rintro ⟨h0, h⟩
    obtain ⟨f, rfl⟩ := exists_laurent h
    refine ⟨T (-n) * f, mem_neg.2 fun k hk => ?_, ?_⟩
    · rw [coeff_T_mul]; exact (reg_infty n f).1 h0 _ (by omega)
    · rw [← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]

lemma forall_cover_zero (p : Option (Prime K) → Prop) :
    (∀ x ∈ cover K 0, p (CofiniteTopology.of.symm x)) ↔ ∀ P, p (some P) := by
  constructor
  · exact fun h P => h (CofiniteTopology.of (some P)) ((mem_cover_zero _).2 (Option.some_ne_none P))
  · intro h x hx
    obtain ⟨x, rfl⟩ := CofiniteTopology.of.surjective x
    cases x with
    | none => exact ((mem_cover_zero _).1 hx rfl).elim
    | some P => exact h P

lemma forall_cover_one (p : Option (Prime K) → Prop) :
    (∀ x ∈ cover K 1, p (CofiniteTopology.of.symm x)) ↔
      p none ∧ ∀ P, P ≠ zeroPt K → p (some P) := by
  constructor
  · exact fun h => ⟨h (CofiniteTopology.of none) ((mem_cover_one _).2 (Option.some_ne_none _).symm),
      fun P hP => h (CofiniteTopology.of (some P))
        ((mem_cover_one _).2 fun e => hP (Option.some_injective _ e))⟩
  · intro h x hx
    obtain ⟨x, rfl⟩ := CofiniteTopology.of.surjective x
    cases x with
    | none => exact h.1
    | some P => exact h.2 P fun e => (mem_cover_one _).1 hx (congrArg some e)

lemma forall_cover_both (p : Option (Prime K) → Prop) :
    (∀ x ∈ cover K 0 ⊓ cover K 1, p (CofiniteTopology.of.symm x)) ↔
      ∀ P, P ≠ zeroPt K → p (some P) := by
  constructor
  · exact fun h P hP => h (CofiniteTopology.of (some P))
      ⟨(mem_cover_zero _).2 (Option.some_ne_none P),
        (mem_cover_one _).2 fun e => hP (Option.some_injective _ e)⟩
  · rintro h x ⟨h0, h1⟩
    obtain ⟨x, rfl⟩ := CofiniteTopology.of.surjective x
    cases x with
    | none => exact ((mem_cover_zero _).1 h0 rfl).elim
    | some P => exact h P fun e => (mem_cover_one _).1 h1 (congrArg some e)

/-- The groups of the bundle over `U_1`, `U_2` and `U_1 ∩ U_2` are `K[z]`, `K[z⁻¹]` and `K[z, z⁻¹]`,
and the restrictions are `f ↦ f` and `g ↦ z^n g`. -/
theorem trivialisations (K : Type) [Field K] (n : ℤ) :
    ∃ (e₁ : PolyPos K ≃+ (lineSheaf K n).sec (cover K 0)) (e₂ : PolyNeg K ≃+ (lineSheaf K n).sec (cover K 1))
      (e₁₂ : K[T;T⁻¹] ≃+ (lineSheaf K n).sec (cover K 0 ⊓ cover K 1)),
      (∀ f, (lineSheaf K n).res inf_le_left (e₁ f) = e₁₂ f.1) ∧
      ∀ g, (lineSheaf K n).res inf_le_right (e₂ g) = e₁₂ (T n * g.1) := by
  obtain ⟨P, hP⟩ := exists_ne (zeroPt K)
  have hP0 : CofiniteTopology.of (some P) ∈ cover K 0 :=
    (mem_cover_zero _).2 (Option.some_ne_none P)
  have hP1 : CofiniteTopology.of (some P) ∈ cover K 1 :=
    (mem_cover_one _).2 fun e => hP (Option.some_injective _ e)
  let j : K[T;T⁻¹] →+ RatFunc K := incl.toAddMonoidHom
  let t : K[T;T⁻¹] →+ K[T;T⁻¹] := AddMonoidHom.mulLeft (T n)
  have ht : Function.Injective t := (isUnit_T n).mul_right_injective
  obtain ⟨e₁, h₁⟩ := exists_section n (V := cover K 0) ⟨_, hP0⟩ (j.comp (PolyPos K).subtype.toAddMonoidHom)
    (incl_injective.comp Subtype.val_injective) (fun r =>
      (Iff.intro (fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩) (fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩)).trans
        ((pos_iff n r).trans (forall_cover_zero _).symm))
  obtain ⟨e₂, h₂⟩ := exists_section n (V := cover K 1) ⟨_, hP1⟩
    ((j.comp t).comp (PolyNeg K).subtype.toAddMonoidHom)
    ((incl_injective.comp ht).comp Subtype.val_injective) (fun r =>
      (Iff.intro (fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩) (fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩)).trans
        ((neg_iff n r).trans (forall_cover_one _).symm))
  obtain ⟨e₁₂, h₁₂⟩ := exists_section n (V := cover K 0 ⊓ cover K 1) ⟨_, hP0, hP1⟩ j incl_injective
    (fun r => (Iff.intro (fun ⟨f, hf⟩ => hf ▸ fun P hP => incl_reg n f hP)
      exists_laurent).trans (forall_cover_both _).symm)
  refine ⟨e₁, e₂, e₁₂, fun f => Subtype.ext (funext fun x => ?_),
    fun g => Subtype.ext (funext fun x => ?_)⟩
  · have a := h₁ f ⟨x.1, x.2.1⟩
    have b := h₁₂ f.1 x
    exact a.trans b.symm
  · have a := h₂ g ⟨x.1, x.2.2⟩
    have b := h₁₂ (T n * g.1) x
    exact a.trans b.symm

end Arche.Lessons.Sheaves.LineSheaf
