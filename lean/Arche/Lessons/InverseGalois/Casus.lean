import Arche.Lessons.Galois.Cubic
namespace Arche.Lessons.InverseGalois.Casus
noncomputable section
open Polynomial IntermediateField Module
open Arche.Lessons.Galois

/-- The field `E(b)` inside the real numbers. -/
def adj (E : Subfield ℝ) (b : ℝ) : Subfield ℝ := Subfield.closure (insert b E)

lemma le_adj (E : Subfield ℝ) (b : ℝ) : E ≤ adj E b :=
  fun _ hx => Subfield.subset_closure (Set.mem_insert_of_mem _ hx)
lemma mem_adj (E : Subfield ℝ) (b : ℝ) : b ∈ adj E b :=
  Subfield.subset_closure (Set.mem_insert _ _)
lemma adj_le {E F : Subfield ℝ} {b : ℝ} : adj E b ≤ F ↔ E ≤ F ∧ b ∈ F := by
  unfold adj
  rw [Subfield.closure_le, Set.insert_subset_iff, and_comm]
  rfl

lemma mem_simple (E : Subfield ℝ) (b x : ℝ) : x ∈ adj E b ↔ x ∈ E⟮b⟯ := by
  have h : (E⟮b⟯).toSubfield = adj E b := by
    rw [adjoin_toSubfield]
    unfold adj
    congr 1
    ext y
    constructor
    · rintro (⟨z, rfl⟩ | h)
      · exact Set.mem_insert_of_mem _ z.property
      · exact h ▸ Set.mem_insert _ _
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl ⟨⟨y, h⟩, rfl⟩
  rw [← h]
  rfl

/-- fld.inverse-galois.casus.proof, step 1. -/
theorem real_root (F : Subfield ℝ) (q : ℕ) (hq : q.Prime) (a : ℝ) (ha : a ∉ F) (c : F)
    (hc : a^q = c) : Irreducible (X^q - C c : F[X]) ∧ finrank F F⟮a⟯ = q := by
  have a0 : a ≠ 0 := by rintro rfl; exact ha F.zero_mem
  have mon : (X^q - C c : F[X]).Monic := monic_X_pow_sub_C c hq.ne_zero
  have dq : (X^q - C c : F[X]).natDegree = q := natDegree_X_pow_sub_C _
  have irr : Irreducible (X^q - C c : F[X]) := by
    apply mon.irreducible_iff_natDegree'.mpr
    refine ⟨fun h => ?_, fun g h mg mh eq bad => ?_⟩
    · rw [h, natDegree_one] at dq
      exact hq.ne_zero dq.symm
    -- a factor whose degree `k` is positive and less than `q`
    rw [dq, Finset.mem_Ioc] at bad
    let k := h.natDegree
    have k0 : 0 < k := bad.1
    have kq : k < q := by have := bad.2; have := hq.two_le; change h.natDegree < q; omega
    let i : F →+* ℂ := Complex.ofRealHom.comp F.subtype
    let H := h.map i
    have mH : H.Monic := mh.map i
    have spl : H.Splits := IsAlgClosed.splits H
    -- all complex roots have the same absolute value
    have size (z : ℂ) (hz : z ∈ H.roots) : ‖z‖ = |a| := by
      have r : (h.map i).eval z = 0 := (mem_roots'.mp hz).2
      have r' : z^q = (a:ℂ)^q := by
        have := congrArg (fun p => (p.map i).eval z) eq
        simp only [Polynomial.map_mul, eval_mul, r, mul_zero] at this
        have e : z^q - i c = 0 := by simpa using this.symm
        rw [sub_eq_zero.mp e]
        change ((c:ℝ):ℂ) = _
        rw [← hc, Complex.ofReal_pow]
      have := congrArg norm r'
      rw [norm_pow, norm_pow, Complex.norm_real] at this
      exact (pow_left_inj₀ (norm_nonneg z) (abs_nonneg a) hq.ne_zero).mp this
    have last : |((h.coeff 0 : F) : ℝ)| = |a|^k := by
      have e := spl.coeff_zero_eq_prod_roots_of_monic mH
      have n := congrArg norm e
      have card : H.roots.card = k := by
        exact (splits_iff_card_roots.mp spl).trans (natDegree_map i)
      have prod : ‖H.roots.prod‖ = |a|^k := by
        rw [← card, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.map_congr rfl size]
        exact map_multiset_prod (normHom : ℂ →*₀ ℝ) H.roots
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, prod, coeff_map] at n
      rw [← n]
      exact (Complex.norm_real _).symm
    have absMem (x : ℝ) (hx : x ∈ F) : |x| ∈ F := by
      rcases abs_choice x with e | e <;> rw [e]
      · exact hx
      · exact neg_mem hx
    have m1 : |a|^k ∈ F := last ▸ absMem _ (h.coeff 0).property
    have m2 : |a|^q ∈ F := by rw [← abs_pow, hc]; exact absMem _ c.property
    -- Bézout
    have cop : Int.gcd (k:ℤ) (q:ℤ) = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr (Nat.not_dvd_of_pos_of_lt k0 kq)).symm
    have abs0 : |a| ≠ 0 := abs_ne_zero.mpr a0
    have bez := Int.gcd_eq_gcd_ab (k:ℤ) (q:ℤ)
    rw [cop] at bez
    have m : |a| ∈ F := by
      have e : |a| = (|a|^k)^(Int.gcdA k q) * (|a|^q)^(Int.gcdB k q) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ abs0, ← bez]
        simp
      rw [e]
      exact mul_mem (zpow_mem m1 _) (zpow_mem m2 _)
    apply ha
    rcases abs_choice a with e | e <;> rw [e] at m
    · exact m
    · exact neg_mem_iff.mp m
  have root : aeval a (X^q - C c : F[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.mpr hc
  refine ⟨irr, ?_⟩
  rw [adjoin.finrank ⟨_, mon, root⟩, ← minpoly.eq_of_irreducible_of_monic irr root mon, dq]

/-- One radical of prime degree. -/
def Step (E E' : Subfield ℝ) : Prop := ∃ q : ℕ, q.Prime ∧ ∃ b : ℝ, b^q ∈ E ∧ E' = adj E b

/-- Step 2: a radical with an arbitrary exponent is a chain of radicals with prime exponents. -/
lemma refine_radical (n : ℕ) : ∀ (E : Subfield ℝ) (a : ℝ), 1 ≤ n → a^n ∈ E →
    Relation.ReflTransGen Step E (adj E a) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E a hn ha
    by_cases h1 : n = 1
    · rw [h1, pow_one] at ha
      rw [show adj E a = E from le_antisymm (adj_le.mpr ⟨le_rfl, ha⟩) (le_adj E a)]
    · obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd h1
      have m0 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have first : Step E (adj E (a^m)) := ⟨q, hq, a^m, by rwa [← pow_mul, mul_comm], rfl⟩
      have rest := ih m (by nlinarith [hq.two_le]) (adj E (a^m)) a m0 (mem_adj _ _)
      have same : adj (adj E (a^m)) a = adj E a := by
        apply le_antisymm
        · exact adj_le.mpr ⟨adj_le.mpr ⟨le_adj _ _, pow_mem (mem_adj _ _) m⟩, mem_adj _ _⟩
        · exact adj_le.mpr ⟨(le_adj _ _).trans (le_adj _ _), mem_adj _ _⟩
      rw [same] at rest
      exact Relation.ReflTransGen.head first rest

/-- The cited theorem on cubics: the discriminant lies in the base, and if it is a square there,
the group has order three. -/
lemma order_three {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L] (g : k[X])
    [IsSplittingField k L g] (irr : Irreducible g) (mon : g.Monic) (deg : g.natDegree = 3)
    (a : Fin 3 → L) (inj : Function.Injective a) (root : ∀ i, aeval (a i) g = 0) :
    ∃ D : k, algebraMap k L D = Cubic.delta a ^ 2 ∧
      (IsSquare D → finrank k L = 3 ∧ IsGalois k L) := by
  classical
  have sep : g.Separable := irr.separable
  let s : Fin 3 → g.rootSet L := fun i => ⟨a i, mem_rootSet.mpr ⟨mon.ne_zero, root i⟩⟩
  have sinj : Function.Injective s := fun i j h => inj (congrArg Subtype.val h)
  have card : Fintype.card (g.rootSet L) = 3 :=
    (card_rootSet_eq_natDegree sep (IsSplittingField.splits L g)).trans deg
  have sbij : Function.Bijective s :=
    (Fintype.bijective_iff_injective_and_card s).mpr ⟨sinj, by rw [card, Fintype.card_fin]⟩
  obtain ⟨D, hD, cyc, -⟩ := Cubic.criterion g irr sep deg mon two_ne_zero (Equiv.ofBijective s sbij)
  have gal : IsGalois k L := IsGalois.of_separable_splitting_field sep
  have fd : FiniteDimensional k L := IsSplittingField.finiteDimensional L g
  exact ⟨D, hD, fun sq => ⟨(IsGalois.card_aut_eq_finrank k L).symm.trans (cyc sq).1, gal⟩⟩

section Cubic
variable (E : Subfield ℝ) (g : E[X]) (mon : g.Monic) (deg : g.natDegree = 3)
  (e : Fin 3 → ℝ) (inj : Function.Injective e) (he : ∀ i, aeval (e i) g = 0)
include mon deg inj he

lemma product : g.map (algebraMap E ℝ) = ∏ i, (X - C (e i)) := by
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (mon.map _)
  · apply Finset.prod_dvd_of_coprime
    · intro i _ j _ h
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (inj.ne h)).isUnit
    · intro i _
      exact dvd_iff_isRoot.mpr (by rw [IsRoot, eval_map_algebraMap]; exact he i)
  · rw [natDegree_map, deg, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp

lemma all_roots (x : ℝ) (hx : aeval x g = 0) : ∃ i, x = e i := by
  rw [← eval_map_algebraMap, product E g mon deg e inj he, eval_prod] at hx
  obtain ⟨i, _, h⟩ := Finset.prod_eq_zero_iff.mp hx
  exact ⟨i, by simpa [sub_eq_zero] using h⟩

omit inj in
lemma degree_root (irr : Irreducible g) (i : Fin 3) : finrank E E⟮e i⟯ = 3 := by
  rw [adjoin.finrank ⟨g, mon, he i⟩, ← minpoly.eq_of_irreducible_of_monic irr (he i) mon, deg]

/-- If the discriminant is a square in the base, each root generates the splitting field. -/
lemma discriminant (irr : Irreducible g) :
    ∃ D : E, (D:ℝ) = Cubic.delta e ^ 2 ∧ (IsSquare D → ∀ i, IsGalois E E⟮e i⟯) := by
  classical
  have spl : (g.map (algebraMap E ℝ)).Splits := by
    rw [product E g mon deg e inj he]
    exact Splits.prod fun i _ => Splits.X_sub_C _
  let L := adjoin E (g.rootSet ℝ)
  have sp : IsSplittingField E L g := adjoin_rootSet_isSplittingField spl
  have mem (i) : e i ∈ L := subset_adjoin _ _ (mem_rootSet.mpr ⟨mon.ne_zero, he i⟩)
  have root (i) : aeval (⟨e i, mem i⟩ : L) g = 0 := by
    apply (algebraMap L ℝ).injective
    rw [← aeval_algebraMap_apply, map_zero]
    exact he i
  obtain ⟨D, hD, cyc⟩ := order_three g irr mon deg (fun i => (⟨e i, mem i⟩ : L))
    (fun i j h => inj (congrArg (fun y : L => (y : ℝ)) h)) root
  refine ⟨D, congrArg (algebraMap L ℝ) hD, fun sq i => ?_⟩
  obtain ⟨three, gal⟩ := cyc sq
  have fd : FiniteDimensional E L := IsSplittingField.finiteDimensional L g
  have eq : E⟮e i⟯ = L := eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr (mem i))
    ((degree_root E g mon deg e he irr i).trans three.symm)
  rw [eq]
  exact gal

/-- Step 3: a radical of prime degree does not produce the first root. -/
lemma first_radical (none : ∀ x ∈ E, aeval x g ≠ 0) (disc : Cubic.delta e ∈ E) (E' : Subfield ℝ)
    (st : Step E E') : ∀ x ∈ E', aeval x g ≠ 0 := by
  obtain ⟨q, hq, b, hb, rfl⟩ := st
  intro x hx zero
  obtain ⟨i, rfl⟩ := all_roots E g mon deg e inj he x zero
  have irr : Irreducible g := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide)
    intro y hy
    apply none y y.property
    rw [show ((y:E):ℝ) = algebraMap E ℝ y from rfl, aeval_algebraMap_apply, ← eval_map_algebraMap]
    simpa [IsRoot] using hy
  have out : b ∉ E := fun h => none _ (adj_le.mpr ⟨le_rfl, h⟩ hx) zero
  let c : E := ⟨b^q, hb⟩
  obtain ⟨irrb, degb⟩ := real_root E q hq b out c rfl
  have fd : FiniteDimensional E E⟮b⟯ := FiniteDimensional.of_finrank_pos (by rw [degb]; exact hq.pos)
  have le : E⟮e i⟯ ≤ E⟮b⟯ := adjoin_simple_le_iff.mpr ((mem_simple E b _).mp hx)
  have degi := degree_root E g mon deg e he irr i
  have dv : 3 ∣ q := by
    rw [← degi, ← degb]
    exact finrank_dvd_of_le_right le
  have q3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp dv).symm
  have same : E⟮e i⟯ = E⟮b⟯ := eq_of_le_of_finrank_eq le (by rw [degi, degb, q3])
  obtain ⟨D, hD, gal⟩ := discriminant E g mon deg e inj he irr
  have gal' : IsGalois E E⟮b⟯ := same ▸ gal ⟨⟨_, disc⟩, Subtype.ext (hD.trans (pow_two _))⟩ i
  -- all roots of the minimal polynomial of `b` lie in the real field
  let β : E⟮b⟯ := AdjoinSimple.gen E b
  have rootb : aeval β (X^q - C c : E[X]) = 0 := by
    apply (algebraMap E⟮b⟯ ℝ).injective
    rw [← aeval_algebraMap_apply, map_zero]
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have minb : minpoly E β = X^q - C c :=
    (minpoly.eq_of_irreducible_of_monic irrb rootb (monic_X_pow_sub_C c hq.ne_zero)).symm
  have spl : ((X^q - C c : E[X]).map (algebraMap E E⟮b⟯)).Splits := minb ▸ gal'.to_normal.splits β
  let j : E⟮b⟯ →+* ℂ := Complex.ofRealHom.comp (algebraMap E⟮b⟯ ℝ)
  let ω := Complex.exp (2 * Real.pi * Complex.I / 3)
  have ω3 : ω^3 = 1 := by
    rw [← Complex.exp_natCast_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; ring
  have ωim : ω.im ≠ 0 := by
    have : ω = Complex.exp (((2*Real.pi/3 : ℝ) : ℂ) * Complex.I) := by
      unfold ω; congr 1; push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_im]
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have b0 : b ≠ 0 := by rintro rfl; exact out E.zero_mem
  have complex_root : (((X^q - C c : E[X]).map (algebraMap E E⟮b⟯)).map j).IsRoot (b*ω) := by
    have hj : j (algebraMap E E⟮b⟯ c) = (b:ℂ)^3 := by
      change (((b^q : ℝ)) : ℂ) = _
      rw [q3, Complex.ofReal_pow]
    rw [Polynomial.map_map, IsRoot, eval_map, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, RingHom.comp_apply,
      hj, q3, mul_pow, ω3, mul_one, sub_self]
  obtain ⟨y, hy⟩ := spl.mem_range_of_isRoot (map_ne_zero (monic_X_pow_sub_C c hq.ne_zero).ne_zero)
    complex_root
  have im := congrArg Complex.im hy
  rw [Complex.im_ofReal_mul] at im
  exact mul_ne_zero b0 ωim (im.symm.trans (Complex.ofReal_im _))

end Cubic

/-- The same polynomial over a larger field. -/
abbrev up {K E : Subfield ℝ} (h : K ≤ E) (g : K[X]) : E[X] := g.map (Subfield.inclusion h)

lemma up_value {K E : Subfield ℝ} (h : K ≤ E) (g : K[X]) (x : ℝ) :
    aeval x (up h g) = aeval x g := by
  rw [aeval_def, aeval_def, eval₂_map]
  rfl

/-- Step 2: a chain of radicals with prime exponents that begins at a field over which the
discriminant is a square and which has no root of the polynomial. -/
theorem better_chain (K : Subfield ℝ) (g : K[X]) (irr : Irreducible g) (mon : g.Monic)
    (deg : g.natDegree = 3) (e : Fin 3 → ℝ) (inj : Function.Injective e)
    (he : ∀ i, aeval (e i) g = 0) (m : ℕ) (F : ℕ → Subfield ℝ) (start : F 0 = K)
    (rad : ∀ i < m, ∃ a : ℝ, ∃ n : ℕ, 1 ≤ n ∧ a^n ∈ F i ∧ F (i+1) = adj (F i) a) :
    ∃ A B : Subfield ℝ, K ≤ A ∧ F m ≤ B ∧ Relation.ReflTransGen Step A B ∧
      Cubic.delta e ∈ A ∧ ∀ x ∈ A, aeval x g ≠ 0 := by
  let δ := Cubic.delta e
  refine ⟨adj K δ, adj (F m) δ, le_adj _ _, le_adj _ _, ?_, mem_adj _ _, ?_⟩
  · -- adjoin `δ` to every field of the chain
    have chain : ∀ i ≤ m, Relation.ReflTransGen Step (adj K δ) (adj (F i) δ) := by
      intro i
      induction i with
      | zero => intro _; rw [start]
      | succ i ih =>
        intro hi
        obtain ⟨a, n, hn, ha, eq⟩ := rad i hi
        have next := refine_radical n (adj (F i) δ) a hn (le_adj _ _ ha)
        have same : adj (adj (F i) δ) a = adj (F (i+1)) δ := by
          rw [eq]
          apply le_antisymm
          · exact adj_le.mpr ⟨adj_le.mpr ⟨(le_adj _ _).trans (le_adj _ _), mem_adj _ _⟩,
              le_adj _ _ (mem_adj _ _)⟩
          · exact adj_le.mpr ⟨adj_le.mpr ⟨(le_adj _ _).trans (le_adj _ _), mem_adj _ _⟩,
              le_adj _ _ (mem_adj _ _)⟩
        rw [same] at next
        exact (ih (by omega)).trans next
    exact chain m le_rfl
  · -- the degree of the first field is at most two, the degree of a root is three
    intro x hx zero
    obtain ⟨i, rfl⟩ := all_roots K g mon deg e inj he x zero
    obtain ⟨D, hD, -⟩ := discriminant K g mon deg e inj he irr
    have root : aeval δ (X^2 - C D) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C]
      exact sub_eq_zero.mpr hD.symm
    have monD := monic_X_pow_sub_C D (two_ne_zero)
    have int : IsIntegral K δ := ⟨_, monD, root⟩
    have small : finrank K K⟮δ⟯ ≤ 2 := by
      rw [adjoin.finrank int]
      exact (natDegree_le_natDegree (minpoly.min K δ monD root)).trans (natDegree_X_pow_sub_C _).le
    have fd : FiniteDimensional K K⟮δ⟯ := adjoin.finiteDimensional int
    have pos : 0 < finrank K K⟮δ⟯ := finrank_pos
    have dv : 3 ∣ finrank K K⟮δ⟯ := by
      rw [← degree_root K g mon deg e he irr i]
      exact finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr ((mem_simple K δ _).mp hx))
    have := Nat.le_of_dvd pos dv
    omega

/-- fld.inverse-galois.casus.proof, step 3, which is the theorem. The chain is
`K = F 0 ⊆ F 1 ⊆ ... ⊆ F m`, and the three real roots are counted with multiplicity. -/
theorem casus (K : Subfield ℝ) (f : K[X]) (irr : Irreducible f) (deg : f.natDegree = 3)
    (real : (f.map (algebraMap K ℝ)).roots.card = 3) (m : ℕ) (F : ℕ → Subfield ℝ)
    (start : F 0 = K)
    (rad : ∀ i < m, ∃ a : ℝ, ∃ n : ℕ, 1 ≤ n ∧ a^n ∈ F i ∧
      F (i+1) = Subfield.closure (insert a (F i : Set ℝ))) :
    ∀ x ∈ F m, aeval x f ≠ 0 := by
  classical
  -- the leading coefficient may be taken to be one
  let g := f * C f.leadingCoeff⁻¹
  have lc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr irr.ne_zero
  have mon : g.Monic := monic_mul_leadingCoeff_inv irr.ne_zero
  have irrg : Irreducible g := (irreducible_mul_isUnit
    (isUnit_C.mpr (inv_ne_zero lc).isUnit)).mpr irr
  have degg : g.natDegree = 3 := by rw [natDegree_mul_C (inv_ne_zero lc), deg]
  have zeros (x : ℝ) (h : aeval x f = 0) : aeval x g = 0 := by simp [g, h]
  -- the three roots are different
  have spl : (f.map (algebraMap K ℝ)).Splits :=
    splits_iff_card_roots.mpr (by rw [real, natDegree_map, deg])
  have card : Fintype.card (f.rootSet ℝ) = 3 :=
    (card_rootSet_eq_natDegree irr.separable spl).trans deg
  let r := (Fintype.equivFinOfCardEq card).symm
  let e : Fin 3 → ℝ := fun i => (r i : ℝ)
  have inj : Function.Injective e := Subtype.val_injective.comp r.injective
  have he (i) : aeval (e i) g = 0 := zeros _ (mem_rootSet.mp (r i).property).2
  obtain ⟨A, B, KA, FB, chain, disc, none⟩ :=
    better_chain K g irrg mon degg e inj he m F start rad
  -- go along the chain
  have last : ∃ h : K ≤ B, Cubic.delta e ∈ B ∧ ∀ x ∈ B, aeval x (up h g) ≠ 0 := by
    clear FB
    induction chain with
    | refl => exact ⟨KA, disc, fun x hx => by rw [up_value]; exact none x hx⟩
    | tail _ st ih =>
      rename_i E E' _
      obtain ⟨h, hd, hn⟩ := ih
      have le : E ≤ E' := by obtain ⟨_, _, b, _, rfl⟩ := st; exact le_adj _ _
      refine ⟨h.trans le, le hd, fun x hx => ?_⟩
      rw [up_value, ← up_value h]
      exact first_radical E (up h g) (mon.map _) ((natDegree_map _).trans degg) e inj
        (fun i => by rw [up_value]; exact he i) hn hd E' st x hx
  obtain ⟨h, -, hn⟩ := last
  intro x hx zero
  exact hn x (FB hx) (by rw [up_value]; exact zeros x zero)

end
end Arche.Lessons.InverseGalois.Casus
