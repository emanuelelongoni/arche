import Arche.Lessons.First.W7Embeddings.SharedCount
import Arche.Lessons.Next.N3Layers.ExactlyM
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerPolynomial

/-!
# A cube root and a square root in characteristic three
-/

open Module Polynomial IntermediateField

namespace Arche.Lessons.Next.N3Layers.CubeRoot

open Arche.Lessons.MissingAlgebra.Descent.Derivations SharedPowers Generators

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- An element with `x^q = c`, `q` prime and `c` not a `q`-th power, has the degree `q`. -/
theorem root_degree {K L : Type*} [Field K] [Field L] [Algebra K L] {q : ℕ} (hq : q.Prime) {c : K}
    (hc : ∀ d : K, d ^ q ≠ c) {x : L} (hx : x ^ q = algebraMap K L c) :
    IsIntegral K x ∧ finrank K K⟮x⟯ = q := by
  have hm : (X ^ q - C c).Monic := monic_X_pow_sub_C _ hq.ne_zero
  have h0 : aeval x (X ^ q - C c) = 0 := by simp [hx]
  have hint : IsIntegral K x := ⟨_, hm, h0⟩
  refine ⟨hint, ?_⟩
  rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic
    (irreducible_X_pow_sub_C_of_prime hq hc) h0 hm, natDegree_X_pow_sub_C]

section One
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharP L 3] {t : K} {i b : L}

/-- The first example over any `K` of characteristic `3` in which `-1` is not a square and `t` is not
a cube. -/
theorem one_root (hsq : ∀ d : K, d ^ 2 ≠ -1) (hcu : ∀ d : K, d ^ 3 ≠ t) (hi : i ^ 2 = -1)
    (hb : b ^ 3 = algebraMap K L t) (ht : adjoin K {i, b} = ⊤) :
    finrank K K⟮i⟯ = 2 ∧ finrank K K⟮b⟯ = 3 ∧ finrank K L = 6 ∧
    (b + i) ^ 3 = algebraMap K L t - i ∧ K⟮b + i⟯ = ⊤ ∧
    layer K L 3 = K⟮i⟯ ∧ finrank K⟮i⟯ L = 3 := by
  have hi' : i ^ 2 = algebraMap K L (-1) := by rw [hi, map_neg, map_one]
  obtain ⟨ii, di⟩ := root_degree Nat.prime_two hsq hi'
  obtain ⟨ib, db⟩ := root_degree Nat.prime_three hcu hb
  have h3 : i ^ 3 = -i := by linear_combination i * hi
  have hmi : i ∈ K⟮i⟯ := mem_adjoin_simple_self K i
  -- `K L³ = K(i)`
  have hle : ∀ z : L, z ^ 3 ∈ K⟮i⟯ := fun z => by
    have : adjoin K {i, b} ≤ root 3 K⟮i⟯ 1 := adjoin_le_iff.2 (by
      rintro y (rfl | rfl)
      · exact pow_mem hmi _
      · change y ^ 3 ^ 1 ∈ K⟮i⟯
        rw [pow_one, hb]
        exact IntermediateField.algebraMap_mem _ t)
    have h : z ^ 3 ^ 1 ∈ K⟮i⟯ := this (ht ▸ mem_top)
    rwa [pow_one] at h
  have hlayer : layer K L 3 = K⟮i⟯ := by
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · rintro _ ⟨z, rfl⟩
      exact hle z
    · have := neg_mem (pow_mem_layer (K := K) 3 i)
      rwa [h3, neg_neg] at this
  -- the degree
  have hpow : Powers K⟮i⟯ L 3 := fun z => ⟨⟨_, hle z⟩, rfl⟩
  have htop : adjoin K⟮i⟯ (Set.range ![b]) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have : adjoin K {i, b} ≤ (adjoin K⟮i⟯ (Set.range ![b])).restrictScalars K :=
      adjoin_le_iff.2 (by
        rintro _ (rfl | rfl)
        · exact (adjoin _ _).algebraMap_mem (AdjoinSimple.gen K _)
        · exact subset_adjoin K⟮i⟯ _ ⟨0, rfl⟩)
    exact this (ht ▸ mem_top)
  obtain ⟨hf1, hf2⟩ := degree_le hpow htop
  have hf0 : FiniteDimensional K K⟮i⟯ := adjoin.finiteDimensional ii
  have hf : FiniteDimensional K L := FiniteDimensional.trans K K⟮i⟯ L
  have hmul := finrank_mul_finrank K K⟮i⟯ L
  have hdvd : 3 ∣ finrank K L := db ▸ ⟨_, (finrank_mul_finrank K K⟮b⟯ L).symm⟩
  have hpos : 0 < finrank K⟮i⟯ L := finrank_pos
  rw [di] at hmul
  have hthree : finrank K⟮i⟯ L = 3 := by omega
  -- the generator
  have hg : (b + i) ^ 3 = algebraMap K L t - i := by rw [add_pow_char, hb, h3]; ring
  refine ⟨di, db, by omega, hg, ?_, hlayer, hthree⟩
  have hγ : b + i ∈ K⟮b + i⟯ := mem_adjoin_simple_self K _
  have him : i ∈ K⟮b + i⟯ := by
    have h := sub_mem (IntermediateField.algebraMap_mem K⟮b + i⟯ t) (pow_mem hγ 3)
    rwa [hg, sub_sub_cancel] at h
  have hbm : b ∈ K⟮b + i⟯ := by simpa using sub_mem hγ him
  rw [← top_le_iff, ← ht]
  exact adjoin_le_iff.2 (by
    rintro _ (rfl | rfl)
    · exact him
    · exact hbm)

end One

/-- `-1` is not a square in `𝔽₃(t)`: compare the leading coefficients in `P² = -Q²`. -/
theorem no_square (d : RatFunc (ZMod 3)) : d ^ 2 ≠ -1 := by
  intro h
  have hq : algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) d.denom ≠ 0 := RatFunc.algebraMap_ne_zero d.denom_ne_zero
  have h1 : algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (d.num ^ 2) =
      algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (-d.denom ^ 2) := by
    rw [← RatFunc.num_div_denom d, div_pow, div_eq_iff (pow_ne_zero 2 hq)] at h
    rw [map_pow, map_neg, map_pow, h]
    ring
  have h2 := congrArg leadingCoeff (RatFunc.algebraMap_injective _ h1)
  rw [leadingCoeff_neg, leadingCoeff_pow, leadingCoeff_pow, (RatFunc.monic_denom d).leadingCoeff] at h2
  revert h2
  generalize d.num.leadingCoeff = c
  revert c
  decide

section Two
variable {K L : Type*} [Field K] [Field L] [Algebra (ZMod 3) K] [Algebra K L] {s t : K} {b c : L}

omit [Algebra (ZMod 3) K] in
/-- The degree of an extension by square roots is not divisible by `3`. -/
theorem square_roots (R : Finset L) (hR : ∀ r ∈ R, ∃ d : K, r ^ 2 = algebraMap K L d) :
    FiniteDimensional K (adjoin K (R : Set L)) ∧ ¬ 3 ∣ finrank K (adjoin K (R : Set L)) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot]
    exact ⟨inferInstance, by norm_num⟩
  | insert r R hr ih =>
    obtain ⟨hf, hd⟩ := ih fun r' h => hR r' (Finset.mem_insert_of_mem h)
    obtain ⟨d, hdr⟩ := hR r (Finset.mem_insert_self _ _)
    let E := adjoin K (R : Set L)
    have hm : (X ^ 2 - C (algebraMap K E d)).Monic := monic_X_pow_sub_C _ two_ne_zero
    have h0 : aeval r (X ^ 2 - C (algebraMap K E d)) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C, hdr]
      exact sub_self _
    have hint : IsIntegral E r := ⟨_, hm, h0⟩
    have h2 : finrank E E⟮r⟯ ≤ 2 := by
      rw [adjoin.finrank hint]
      exact (natDegree_le_of_dvd (minpoly.dvd _ _ h0) hm.ne_zero).trans (natDegree_X_pow_sub_C _).le
    have hfE : FiniteDimensional E E⟮r⟯ := adjoin.finiteDimensional hint
    have h1 : 0 < finrank E E⟮r⟯ := finrank_pos
    have he : adjoin K ((insert r R : Finset L) : Set L) = E⟮r⟯.restrictScalars K := by
      rw [Finset.coe_insert, Set.insert_eq, Set.union_comm]
      exact (adjoin_adjoin_left K (R : Set L) {r}).symm
    rw [he]
    have hfin : FiniteDimensional K E⟮r⟯ := FiniteDimensional.trans K E E⟮r⟯
    refine ⟨hfin, fun h3 => ?_⟩
    have hfree : Module.Free E E⟮r⟯ := Module.Free.of_divisionRing _ _
    have hmul := finrank_mul_finrank K E E⟮r⟯
    change 3 ∣ finrank K E⟮r⟯ at h3
    rw [← hmul] at h3
    rcases (Nat.prime_three.dvd_mul).1 h3 with h | h
    · exact hd h
    · exact absurd (Nat.le_of_dvd h1 h) (by omega)

/-- `K = 𝔽₃(s, t)`, `b³ = s`, `c³ = t`: the field `K(b, c)` in any extension of `K` has the degree
`9`. -/
theorem nine (hi : AlgebraicIndependent (ZMod 3) ![s, t]) (hs : adjoin (ZMod 3) {s, t} = ⊤)
    (hb : b ^ 3 = algebraMap K L s) (hc : c ^ 3 = algebraMap K L t) :
    Powers K (adjoin K {b, c}) 3 ∧ FiniteDimensional K (adjoin K {b, c}) ∧
      finrank K (adjoin K {b, c}) = 9 := by
  let x : Fin 2 → adjoin K {b, c} :=
    ![⟨b, subset_adjoin _ _ (by simp)⟩, ⟨c, subset_adjoin _ _ (by simp)⟩]
  refine SharedRational.roots (p := 3) (m := 2) hi ?_ (x := x) ?_ ?_
  · rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
    exact hs
  · intro i
    fin_cases i
    · exact Subtype.ext hb
    · exact Subtype.ext hc
  · refine Arche.Lessons.First.W7Embeddings.SharedCount.adjoin_top _ ?_
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.image_union,
      Set.image_singleton, Set.image_singleton]
    rfl

/-- With square roots of finitely many elements of `K` in addition: the number is `2`. -/
theorem two_needed (hi : AlgebraicIndependent (ZMod 3) ![s, t]) (hs : adjoin (ZMod 3) {s, t} = ⊤)
    (hb : b ^ 3 = algebraMap K L s) (hc : c ^ 3 = algebraMap K L t) (R : Finset L)
    (hR : ∀ r ∈ R, ∃ d : K, r ^ 2 = algebraMap K L d) (ht : adjoin K ({b, c} ∪ (R : Set L)) = ⊤) :
    FiniteDimensional K L ∧ layer K L 3 = adjoin K (R : Set L) ∧ finrank (layer K L 3) L = 3 ^ 2 ∧
      IsLeast {r | GenBy K L r} 2 := by
  have : CharP K 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) K).injective 3
  have : CharP L 3 := charP_of_injective_algebraMap (algebraMap K L).injective 3
  let E := adjoin K (R : Set L)
  obtain ⟨hfE, h3⟩ := square_roots R hR
  have hRE : ∀ r ∈ R, r ∈ E := fun r hr => subset_adjoin K _ hr
  -- `K L³ = K(R)`
  have hle : ∀ z : L, z ^ 3 ∈ E := fun z => by
    have : adjoin K ({b, c} ∪ (R : Set L)) ≤ root 3 E 1 := adjoin_le_iff.2 (by
      rintro y ((rfl | rfl) | hy)
      · change _ ^ 3 ^ 1 ∈ E
        rw [pow_one, hb]; exact IntermediateField.algebraMap_mem _ _
      · change _ ^ 3 ^ 1 ∈ E
        rw [pow_one, hc]; exact IntermediateField.algebraMap_mem _ _
      · exact pow_mem (hRE y hy) _)
    have h : z ^ 3 ^ 1 ∈ E := this (ht ▸ mem_top)
    rwa [pow_one] at h
  have hlayer : layer K L 3 = E := by
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin_le_iff.2 fun r hr => ?_)
    · rintro _ ⟨z, rfl⟩
      exact hle z
    · obtain ⟨d, hd⟩ := hR r hr
      rcases eq_or_ne r 0 with rfl | h0
      · exact zero_mem _
      · have : r = r ^ 3 / r ^ 2 := by field_simp
        rw [this]
        exact div_mem (pow_mem_layer 3 r) (hd ▸ IntermediateField.algebraMap_mem _ d)
  -- `[L : K(R)] ≤ 9`, and `9` divides `[L : K] = [L : K(R)] [K(R) : K]`
  have hpow : Powers E L 3 := fun z => ⟨⟨_, hle z⟩, rfl⟩
  have htop : adjoin E (Set.range ![b, c]) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have : adjoin K ({b, c} ∪ (R : Set L)) ≤ (adjoin E (Set.range ![b, c])).restrictScalars K :=
      adjoin_le_iff.2 (by
        rintro y ((rfl | rfl) | hy)
        · exact subset_adjoin E _ ⟨0, rfl⟩
        · exact subset_adjoin E _ ⟨1, rfl⟩
        · exact (adjoin E _).algebraMap_mem ⟨y, hRE y hy⟩)
    exact this (ht ▸ mem_top)
  obtain ⟨hf1, hf2⟩ := degree_le hpow htop
  have hf : FiniteDimensional K L := FiniteDimensional.trans K E L
  obtain ⟨-, -, h9⟩ := nine hi hs hb hc
  have hdvd : 3 ^ 2 ∣ finrank K L := ⟨finrank (adjoin K {b, c}) L, by
    rw [← finrank_mul_finrank K (adjoin K {b, c}) L, h9]; norm_num⟩
  have hd2 : 3 ^ 2 ∣ finrank E L := by
    rw [← finrank_mul_finrank K E L] at hdvd
    exact (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)).dvd_of_dvd_mul_left hdvd
  have hd : finrank E L = 3 ^ 2 := le_antisymm hf2 (Nat.le_of_dvd finrank_pos hd2)
  have hd' : finrank (layer K L 3) L = 3 ^ 2 := by rw [hlayer]; exact hd
  have hne : (⊥ : IntermediateField K L) ≠ ⊤ := fun h => by
    have h1 : finrank K L = 1 := by
      rw [← IntermediateField.finrank_top', ← h, IntermediateField.finrank_bot]
    rw [h1] at hdvd
    norm_num at hdvd
  exact ⟨hf, hlayer, hd', of_degree 3 hne hd'⟩

end Two

/-- Roots can be adjoined: for `c, d ∈ K` there is an extension `L = K(x, y)` with `x^m = c` and
`y^n = d`. -/
theorem roots_exist {K : Type} [Field K] {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (c d : K) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (x y : L), x ^ m = algebraMap K L c ∧
      y ^ n = algebraMap K L d ∧ adjoin K {x, y} = ⊤ := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) c) hm
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) d) hn
  refine ⟨adjoin K {x, y}, inferInstance, inferInstance, ⟨x, subset_adjoin _ _ (by simp)⟩,
    ⟨y, subset_adjoin _ _ (by simp)⟩, Subtype.ext hx, Subtype.ext hy, ?_⟩
  refine Arche.Lessons.First.W7Embeddings.SharedCount.adjoin_top _ ?_
  rw [Set.image_pair]

/-- The fields of both examples exist. -/
theorem fields_exist :
    (∃ (L : Type) (_ : Field L) (_ : Algebra (RatFunc (ZMod 3)) L) (i b : L), i ^ 2 = -1 ∧
      b ^ 3 = algebraMap _ L (RatFunc.X : RatFunc (ZMod 3)) ∧
      adjoin (RatFunc (ZMod 3)) {i, b} = ⊤) ∧
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra (ZMod 3) K) (_ : Algebra K L)
      (s t : K) (b c : L), AlgebraicIndependent (ZMod 3) ![s, t] ∧ adjoin (ZMod 3) {s, t} = ⊤ ∧
      b ^ 3 = algebraMap K L s ∧ c ^ 3 = algebraMap K L t ∧ adjoin K {b, c} = ⊤ := by
  constructor
  · obtain ⟨L, h1, h2, i, b, hi, hb, ht⟩ :=
      roots_exist two_pos three_pos (-1 : RatFunc (ZMod 3)) RatFunc.X
    exact ⟨L, h1, h2, i, b, by rw [hi, map_neg, map_one], hb, ht⟩
  · obtain ⟨hi, hs⟩ := ExactlyM.var_generates 3 2
    obtain ⟨L, h1, h2, b, c, hb, hc, ht⟩ :=
      roots_exist three_pos three_pos (ExactlyM.var 3 2 0) (ExactlyM.var 3 2 1)
    have e : ![ExactlyM.var 3 2 0, ExactlyM.var 3 2 1] = ExactlyM.var 3 2 := by
      ext i; fin_cases i <;> rfl
    have e2 : ({ExactlyM.var 3 2 0, ExactlyM.var 3 2 1} : Set _) = Set.range (ExactlyM.var 3 2) := by
      rw [← e, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]; rfl
    exact ⟨_, L, inferInstance, h1, inferInstance, h2, _, _, b, c, e ▸ hi, e2 ▸ hs, hb, hc, ht⟩

/-- `fld.layers.eg-one-cube-root`.
1. `K = 𝔽₃(t)`, `i² = -1`, `b³ = t`, `L = K(i, b)`: the degrees `2`, `3` and `6`, the cube of
   `γ = b + i`, and `L = K(γ)`. Also `K L³ = K(i)` and `[L : K(i)] = 3`.
2. `K = 𝔽₃(s, t)`, `b³ = s`, `c³ = t`, `L = K(b, c)`: `K L³ = K`, `[L : K] = 9`, no single element
   generates `L`, and two is the least number.
3. With square roots of finitely many elements of `K` in addition the least number is still `2`. -/
theorem one_cube_root :
    (∀ (L : Type*) [Field L] [Algebra (RatFunc (ZMod 3)) L] (i b : L), i ^ 2 = -1 →
      b ^ 3 = algebraMap _ L (RatFunc.X : RatFunc (ZMod 3)) → adjoin (RatFunc (ZMod 3)) {i, b} = ⊤ →
        finrank (RatFunc (ZMod 3)) (RatFunc (ZMod 3))⟮i⟯ = 2 ∧
        finrank (RatFunc (ZMod 3)) (RatFunc (ZMod 3))⟮b⟯ = 3 ∧ finrank (RatFunc (ZMod 3)) L = 6 ∧
        (b + i) ^ 3 = algebraMap _ L (RatFunc.X : RatFunc (ZMod 3)) - i ∧ (RatFunc (ZMod 3))⟮b + i⟯ = ⊤ ∧
        layer (RatFunc (ZMod 3)) L 3 = (RatFunc (ZMod 3))⟮i⟯ ∧
        finrank (RatFunc (ZMod 3))⟮i⟯ L = 3) ∧
    ∀ (K L : Type*) [Field K] [Field L] [Algebra (ZMod 3) K] [Algebra K L] (s t : K) (b c : L),
      AlgebraicIndependent (ZMod 3) ![s, t] → adjoin (ZMod 3) {s, t} = ⊤ →
      b ^ 3 = algebraMap K L s → c ^ 3 = algebraMap K L t →
        (adjoin K {b, c} = ⊤ → layer K L 3 = ⊥ ∧ finrank K L = 9 ∧ (¬ ∃ γ : L, K⟮γ⟯ = ⊤) ∧
          IsLeast {r | GenBy K L r} 2) ∧
        ∀ R : Finset L, (∀ r ∈ R, ∃ d : K, r ^ 2 = algebraMap K L d) →
          adjoin K ({b, c} ∪ (R : Set L)) = ⊤ → IsLeast {r | GenBy K L r} 2 := by
  refine ⟨fun L _ _ i b hi hb ht => ?_, fun K L _ _ _ _ s t b c hi hs hb hc => ⟨fun ht => ?_,
    fun R hR ht => (two_needed hi hs hb hc R hR ht).2.2.2⟩⟩
  · have : CharP (RatFunc (ZMod 3)) 3 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 3) (RatFunc (ZMod 3))).injective 3
    have : CharP L 3 :=
      charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod 3)) L).injective 3
    exact one_root no_square (Arche.Lessons.First.W7Embeddings.SharedCount.no_root 3) hi hb ht
  · obtain ⟨-, h1, h2, h3⟩ := two_needed hi hs hb hc ∅ (by simp) (by simpa using ht)
    rw [Finset.coe_empty, adjoin_empty] at h1
    refine ⟨h1, ?_, ?_, h3⟩
    · rw [h1, finrank_bot'] at h2
      exact h2
    · rintro ⟨γ, hγ⟩
      have : 2 ≤ 1 := h3.2 ⟨fun _ => γ, by rwa [Set.range_const]⟩
      omega

end Arche.Lessons.Next.N3Layers.CubeRoot
