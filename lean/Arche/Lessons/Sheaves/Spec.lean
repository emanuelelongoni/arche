import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic
import Arche.Lessons.Sheaves.Basic

/-! # The sheaf of rings on a spectrum -/

open PrimeSpectrum TopologicalSpace
noncomputable section
namespace Arche.Lessons.Sheaves.Spec

variable {R : Type} [CommRing R]

/-! ## Step 1: restriction -/

/-- If `D(g) ⊆ D(f)`, then `g ^ k = a f` with `k ≥ 1`. -/
lemma power {f g : R} (h : basicOpen g ≤ basicOpen f) : ∃ k : ℕ, 1 ≤ k ∧ ∃ a, g ^ k = a * f := by
  obtain ⟨k, hk⟩ := (basicOpen_le_basicOpen_iff g f).1 h
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hk
  exact ⟨k + 1, by omega, a * g, by rw [pow_succ, ← ha]; ring⟩

lemma unit {f g : R} (h : basicOpen g ≤ basicOpen f) :
    IsUnit (algebraMap R (Localization.Away g) f) := by
  obtain ⟨k, -, a, ha⟩ := power h
  refine isUnit_of_mul_isUnit_right (x := algebraMap R _ a) ?_
  rw [← map_mul, ← ha, map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit g).pow k

/-- The restriction `R_f → R_g` for `D(g) ⊆ D(f)`. -/
def res {f g : R} (h : basicOpen g ≤ basicOpen f) :
    Localization.Away f →ₐ[R] Localization.Away g :=
  IsLocalization.Away.liftAlgHom (f := Algebra.ofId R _) f (unit h)

lemma hom_unique {f : R} {B : Type*} [CommRing B] [Algebra R B]
    (φ ψ : Localization.Away f →ₐ[R] B) : φ = ψ :=
  IsLocalization.algHom_ext (Submonoid.powers f) (Subsingleton.elim _ _)

/-- Part (a). -/
theorem restriction {f g : R} (h : basicOpen g ≤ basicOpen f) :
    ∃! _φ : Localization.Away f →ₐ[R] Localization.Away g, True :=
  ⟨res h, trivial, fun _ _ => hom_unique _ _⟩

/-- `R_f` depends only on the set `D(f)`. -/
theorem depends {f g : R} (h : basicOpen f = basicOpen g) :
    ∃! _φ : Localization.Away f ≃ₐ[R] Localization.Away g, True :=
  ⟨AlgEquiv.ofAlgHom (res h.ge) (res h.le) (hom_unique _ _) (hom_unique _ _), trivial,
    fun φ _ => AlgEquiv.ext fun x => DFunLike.congr_fun
      (hom_unique φ.toAlgHom (AlgEquiv.ofAlgHom (res h.ge) (res h.le)
        (hom_unique _ _) (hom_unique _ _)).toAlgHom) x⟩

@[simp] lemma res_self {f : R} (h : basicOpen f ≤ basicOpen f) (x : Localization.Away f) :
    res h x = x := DFunLike.congr_fun (hom_unique (res h) (AlgHom.id R _)) x

@[simp] lemma res_res {f g k : R} (h : basicOpen g ≤ basicOpen f) (h' : basicOpen k ≤ basicOpen g)
    (x : Localization.Away f) : res h' (res h x) = res (h'.trans h) x :=
  DFunLike.congr_fun (hom_unique ((res h').comp (res h)) (res (h'.trans h))) x

/-! ## Step 2: gluing over a finite cover -/

/-- Step 2 for `f = 1`: the combination `1 = ∑ b_i f_i ^ N` glues fractions. -/
lemma glue {A ι : Type*} [CommRing A] [Fintype ι] (f : ι → A)
    (cover : ∀ N : ℕ, Ideal.span (Set.range fun i => f i ^ N) = ⊤)
    (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    [∀ i, IsLocalization.Away (f i) (B i)]
    (C : ι → ι → Type*) [∀ i j, CommRing (C i j)] [∀ i j, Algebra A (C i j)]
    [∀ i j, IsLocalization.Away (f i * f j) (C i j)]
    (p : ∀ i j, B i →ₐ[A] C i j) (q : ∀ i j, B j →ₐ[A] C i j)
    (s : ∀ i, B i) (agree : ∀ i j, p i j (s i) = q i j (s j)) :
    ∃! a : A, ∀ i, algebraMap A (B i) a = s i := by
  classical
  have one (N : ℕ) : ∃ b : ι → A, ∑ i, b i * f i ^ N = 1 := by
    have : (1 : A) ∈ Ideal.span (Set.range fun i => f i ^ N) := by rw [cover]; trivial
    simpa [Ideal.mem_span_range_iff_exists_fun] using this
  -- Uniqueness: a common power kills an element with the image zero everywhere.
  have uniq (t : A) (ht : ∀ i, algebraMap A (B i) t = 0) : t = 0 := by
    choose N hN using fun i => IsLocalization.Away.exists_of_eq (f i) ((ht i).trans (map_zero _).symm)
    obtain ⟨b, hb⟩ := one (∑ i, N i)
    rw [← one_mul t, ← hb, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum
      (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [hm, pow_add]
    linear_combination b i * f i ^ m * hN i
  -- A common denominator.
  choose n₀ a₀ h₀ using fun i => IsLocalization.Away.surj (f i) (s i)
  let n := ∑ i, n₀ i
  have den (i) : ∃ a, s i * algebraMap A (B i) (f i) ^ n = algebraMap A (B i) a := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum
      (f := n₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    refine ⟨a₀ i * f i ^ m, ?_⟩
    change _ * _ ^ (∑ i, n₀ i) = _
    rw [hm, pow_add, ← mul_assoc, h₀, map_mul, map_pow]
  choose a ha using den
  -- The numerators agree after multiplication by a common power.
  have cross (i j) : ∃ k, (f i * f j) ^ k * (f j ^ n * a i) = (f i * f j) ^ k * (f i ^ n * a j) := by
    apply IsLocalization.Away.exists_of_eq (S := C i j) (f i * f j)
    have hi := congrArg (p i j) (ha i)
    have hj := congrArg (q i j) (ha j)
    simp only [map_mul, map_pow, AlgHom.commutes] at hi hj ⊢
    rw [← hi, ← hj, agree i j]
    ring
  choose k₀ hk₀ using cross
  let k := ∑ i, ∑ j, k₀ i j
  have hk (i j) : (f i * f j) ^ k * (f j ^ n * a i) = (f i * f j) ^ k * (f i ^ n * a j) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((Finset.single_le_sum
      (f := k₀ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun i => ∑ j, k₀ i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
    change (f i * f j) ^ (∑ i, ∑ j, k₀ i j) * _ = (f i * f j) ^ (∑ i, ∑ j, k₀ i j) * _
    rw [hm, pow_add]
    linear_combination (f i * f j) ^ m * hk₀ i j
  let a' := fun i => f i ^ k * a i
  have ha' (i) : s i * algebraMap A (B i) (f i ^ (n + k)) = algebraMap A (B i) (a' i) := by
    simp only [a', map_mul, map_pow, pow_add, ← ha]; ring
  have swap (i j) : f j ^ (n + k) * a' i = f i ^ (n + k) * a' j := by
    have := hk i j
    simp only [a', pow_add, mul_pow] at this ⊢
    linear_combination this
  obtain ⟨b, hb⟩ := one (n + k)
  have image (i) : algebraMap A (B i) (∑ j, b j * a' j) = s i := by
    have key : f i ^ (n + k) * ∑ j, b j * a' j = a' i := by
      rw [Finset.mul_sum]
      calc _ = ∑ j, b j * f j ^ (n + k) * a' i :=
            Finset.sum_congr rfl fun j _ => by linear_combination - b j * swap i j
        _ = a' i := by rw [← Finset.sum_mul, hb, one_mul]
    apply ((IsLocalization.Away.algebraMap_isUnit (S := B i) (f i)).pow (n + k)).mul_left_cancel
    rw [← map_pow, ← map_mul, key, ← ha', mul_comm]
  exact ⟨_, image, fun t ht =>
    sub_eq_zero.1 (uniq _ fun i => by rw [map_sub, ht, image, sub_self])⟩

/-- `R_g` is a ring of fractions of `R_f` if `D(g) ⊆ D(f)`. -/
lemma away_over {f g : R} (h : basicOpen g ≤ basicOpen f) :
    @IsLocalization.Away (Localization.Away f) _ (algebraMap R _ g) (Localization.Away g) _
      (res h).toRingHom.toAlgebra := by
  let := (res h).toRingHom.toAlgebra
  have com (x : R) : algebraMap (Localization.Away f) (Localization.Away g) (algebraMap R _ x) =
    algebraMap R _ x := (res h).commutes x
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · rw [com]; exact IsLocalization.Away.algebraMap_isUnit g
  · intro z
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj g z
    exact ⟨n, algebraMap R _ a, by rw [com, com, h]⟩
  · intro x y hxy
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f (x - y)
    have : algebraMap R (Localization.Away g) a = algebraMap R _ 0 := by
      rw [← com, ← ha, map_mul, map_sub, hxy, sub_self, zero_mul, map_zero]
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq g this
    refine ⟨k, sub_eq_zero.1 ?_⟩
    apply ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).pow n).mul_right_cancel
    have := congrArg (algebraMap R (Localization.Away f)) hk
    rw [mul_zero, map_zero, map_mul, map_pow, ← ha] at this
    linear_combination this

/-- The sets `D(f_i)` cover `D(f)` exactly if the `f_i` generate the unit ideal of `R_f`. -/
lemma cover_top {ι : Type*} {f : R} {F : ι → R} (h : basicOpen f ≤ ⨆ i, basicOpen (F i)) (N : ℕ) :
    Ideal.span (Set.range fun i => algebraMap R (Localization.Away f) (F i) ^ N) = ⊤ := by
  by_contra hne
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ hne
  have := hM.isPrime
  let P : PrimeSpectrum R := ⟨M.comap (algebraMap R _), inferInstance⟩
  have hf : P ∈ basicOpen f := fun hf => hM.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hf (IsLocalization.Away.algebraMap_isUnit f))
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (h hf)
  exact hi (this.mem_of_pow_mem N (le (Ideal.subset_span ⟨i, rfl⟩)))

lemma part_le {ι : Type*} {f : R} {F : ι → R} (h : basicOpen f = ⨆ i, basicOpen (F i)) (i : ι) :
    basicOpen (F i) ≤ basicOpen f := (le_iSup (fun i => basicOpen (F i)) i).trans h.ge

lemma mul_left_le (f g : R) : basicOpen (f * g) ≤ basicOpen f := basicOpen_mul_le_left f g
lemma mul_right_le (f g : R) : basicOpen (f * g) ≤ basicOpen g := basicOpen_mul_le_right f g

/-- Part (b), by replacing `R` by `R_f` in the lemma `glue`. -/
theorem gluing {ι : Type*} [Finite ι] {f : R} {F : ι → R}
    (h : basicOpen f = ⨆ i, basicOpen (F i)) (s : ∀ i, Localization.Away (F i))
    (agree : ∀ i j, res (mul_left_le (F i) (F j)) (s i) = res (mul_right_le (F i) (F j)) (s j)) :
    ∃! t : Localization.Away f, ∀ i, res (part_le h i) t = s i := by
  have := Fintype.ofFinite ι
  have le (i) : basicOpen (F i) ≤ basicOpen f := part_le h i
  let a1 : ∀ i, Algebra (Localization.Away f) (Localization.Away (F i)) := fun i =>
    (res (le i)).toRingHom.toAlgebra
  let a2 : ∀ i j, Algebra (Localization.Away f) (Localization.Away (F i * F j)) := fun i j =>
    (res ((mul_left_le _ _).trans (le i))).toRingHom.toAlgebra
  have _ : ∀ i, IsLocalization.Away (algebraMap R (Localization.Away f) (F i))
    (Localization.Away (F i)) := fun i => away_over (le i)
  have _ : ∀ i j, IsLocalization.Away
      (algebraMap R (Localization.Away f) (F i) * algebraMap R _ (F j))
      (Localization.Away (F i * F j)) := fun i j => by
    rw [← map_mul]; exact away_over ((mul_left_le _ _).trans (le i))
  exact glue (fun i => algebraMap R (Localization.Away f) (F i)) (cover_top h.le)
    (fun i => Localization.Away (F i)) (fun i j => Localization.Away (F i * F j))
    (fun i j => { (res (mul_left_le (F i) (F j))).toRingHom with
      commutes' := fun x => res_res (le i) (mul_left_le (F i) (F j)) x })
    (fun i j => { (res (mul_right_le (F i) (F j))).toRingHom with
      commutes' := fun x => res_res (le j) (mul_right_le (F i) (F j)) x }) s agree

/-! ## Step 3: the sheaf -/

/-- A cover of `D(f)` by sets `D(f_i)` has a finite part that is a cover. -/
lemma finite_part {ι : Type*} {f : R} {F : ι → R} (h : basicOpen f ≤ ⨆ i, basicOpen (F i)) :
    ∃ t : Finset ι, basicOpen f ≤ ⨆ i : t, basicOpen (F i) := by
  have one : (1 : Localization.Away f) ∈
      Ideal.span (Set.range fun i => algebraMap R (Localization.Away f) (F i)) := by
    have := cover_top h 1
    simp only [pow_one] at this
    rw [this]; trivial
  obtain ⟨c, hc⟩ := (Finsupp.mem_ideal_span_range_iff_exists_finsupp).1 one
  refine ⟨c.support, fun P hP => ?_⟩
  by_contra hn
  have all (i) (hi : i ∈ c.support) : F i ∈ P.asIdeal := by
    by_contra hi'
    exact hn (Opens.mem_iSup.2 ⟨⟨i, hi⟩, hi'⟩)
  have dis : Disjoint (Submonoid.powers f : Set R) (P.asIdeal : Set R) := by
    rw [Set.disjoint_left]
    rintro - ⟨n, rfl⟩ hn
    exact hP (P.2.mem_of_pow_mem n hn)
  have prime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f)
    (Localization.Away f) P.asIdeal P.2 dis
  apply prime.ne_top
  rw [Ideal.eq_top_iff_one, ← hc]
  exact Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (all i hi))

/-- Part (b) for a cover with any number of sets. -/
lemma gluing_any {ι : Type*} {f : R} {F : ι → R}
    (h : basicOpen f = ⨆ i, basicOpen (F i)) (s : ∀ i, Localization.Away (F i))
    (agree : ∀ i j, res (mul_left_le (F i) (F j)) (s i) = res (mul_right_le (F i) (F j)) (s j)) :
    ∃! t : Localization.Away f, ∀ i, res (part_le h i) t = s i := by
  have le (i) : basicOpen (F i) ≤ basicOpen f := part_le h i
  obtain ⟨t, ht⟩ := finite_part h.le
  have ht : basicOpen f = ⨆ i : t, basicOpen (F i) := le_antisymm ht (iSup_le fun i => le i)
  obtain ⟨x, hx, ux⟩ := gluing ht (fun i : t => s i) (fun i j => agree i j)
  refine ⟨x, fun i => ?_, fun y hy => ux y fun i => hy i⟩
  -- On `D(f_i)` the two sections agree on the sets `D(f_i f_j)` of a finite cover.
  have hc : basicOpen (F i) = ⨆ j : t, basicOpen (F i * F j) := by
    simp only [basicOpen_mul, ← inf_iSup_eq, ← ht, inf_eq_left.2 (le i)]
  refine (gluing hc (fun j => res (mul_left_le _ _) (s i)) fun j k => ?_).unique
    (fun j => ?_) (fun j => rfl)
  · simp only [res_res]
  · rw [res_res, agree i j, ← hx j, res_res]

/-- All families `(s_D)` with `s_D ∈ R_f`, one member for each `D(f) ⊆ U`. -/
def Family (U : Opens (PrimeSpectrum R)) : Type :=
  ∀ f : {f : R // basicOpen f ≤ U}, Localization.Away f.1

instance (U : Opens (PrimeSpectrum R)) : CommRing (Family U) :=
  Pi.commRing (f := fun f : {f : R // basicOpen f ≤ U} => Localization.Away f.1)

/-- The families `(s_D)`, one member for each `D(f) ⊆ U`, compatible with the restrictions. -/
def sections (U : Opens (PrimeSpectrum R)) : Subring (Family U) where
  carrier := {s | ∀ (f g : {f : R // basicOpen f ≤ U}) (h : basicOpen g.1 ≤ basicOpen f.1), res h (s f) = s g}
  mul_mem' {s t} hs ht f g h := by
    have h₁ : res h (s f) = s g := hs f g h
    have h₂ : res h (t f) = t g := ht f g h
    change res h (s f * t f) = s g * t g
    rw [map_mul, h₁, h₂]
  one_mem' f g h := map_one (res h)
  add_mem' {s t} hs ht f g h := by
    have h₁ : res h (s f) = s g := hs f g h
    have h₂ : res h (t f) = t g := ht f g h
    change res h (s f + t f) = s g + t g
    rw [map_add, h₁, h₂]
  zero_mem' f g h := map_zero (res h)
  neg_mem' {s} hs f g h := by
    have h₁ : res h (s f) = s g := hs f g h
    change res h (- s f) = - s g
    rw [map_neg, h₁]

/-- Restriction of families. -/
def cut {U V : Opens (PrimeSpectrum R)} (h : V ≤ U) : sections U →+* sections V where
  toFun s := ⟨fun f => s.1 ⟨f.1, f.2.trans h⟩, fun f g hfg => s.2 ⟨f.1, _⟩ ⟨g.1, _⟩ hfg⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- For `U = D(f)` the family is determined by its member at `D(f)`. -/
def value (f : R) : sections (basicOpen f) ≃+* Localization.Away f where
  toFun s := s.1 ⟨f, le_rfl⟩
  invFun x := ⟨fun g => res g.2 x, fun g _ h => res_res g.2 h x⟩
  left_inv s := Subtype.ext (funext fun g => s.2 ⟨f, le_rfl⟩ g g.2)
  right_inv x := res_self _ x
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The families can be glued. -/
lemma sections_glue {ι : Type*} (U : ι → Opens (PrimeSpectrum R)) (s : ∀ i, sections (U i))
    (agree : ∀ i j, cut inf_le_left (s i) = cut (V := U i ⊓ U j) inf_le_right (s j)) :
    ∃! t : sections (⨆ i, U i), ∀ i, cut (le_iSup U i) t = s i := by
  -- the value does not depend on the index
  have ind (i j) (g : R) (hi : basicOpen g ≤ U i) (hj : basicOpen g ≤ U j) :
      (s i).1 ⟨g, hi⟩ = (s j).1 ⟨g, hj⟩ :=
    congrFun (congrArg Subtype.val (agree i j)) ⟨g, le_inf hi hj⟩
  let J (f : R) := {g : R // basicOpen g ≤ basicOpen f ∧ ∃ i, basicOpen g ≤ U i}
  have cov (f : R) (hf : basicOpen f ≤ ⨆ i, U i) :
      basicOpen f = ⨆ g : J f, basicOpen g.1 := by
    refine le_antisymm (fun P hP => ?_) (iSup_le fun g => g.2.1)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hf hP)
    obtain ⟨-, ⟨g, rfl⟩, hg, hgU⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show P ∈ ((basicOpen f ⊓ U i : Opens _) : Set _) from ⟨hP, hi⟩) (basicOpen f ⊓ U i).2
    exact Opens.mem_iSup.2 ⟨⟨g, fun x hx => (hgU hx).1, i, fun x hx => (hgU hx).2⟩, hg⟩
  have G (f : R) (hf : basicOpen f ≤ ⨆ i, U i) := gluing_any (cov f hf)
    (fun g => (s g.2.2.choose).1 ⟨g.1, g.2.2.choose_spec⟩) (fun g k => by
      rw [(s _).2 ⟨g.1, _⟩ ⟨g.1 * k.1, (mul_left_le _ _).trans g.2.2.choose_spec⟩,
        (s _).2 ⟨k.1, _⟩ ⟨g.1 * k.1, (mul_right_le _ _).trans k.2.2.choose_spec⟩]
      exact ind _ _ _ _ _)
  choose t ht ut using G
  have ht' (f : R) (hf) (g : R) (hg : basicOpen g ≤ basicOpen f) (i) (hi : basicOpen g ≤ U i) :
      res hg (t f hf) = (s i).1 ⟨g, hi⟩ :=
    (ht f hf ⟨g, hg, i, hi⟩).trans (ind _ _ _ _ _)
  refine ⟨⟨fun f => t f.1 f.2, fun f g h => ut _ _ _ fun k => ?_⟩, fun i => ?_, fun y hy => ?_⟩
  · obtain ⟨i, hi⟩ := k.2.2
    rw [res_res, ht' _ _ _ _ i hi]
    exact ind _ _ _ _ _
  · refine Subtype.ext (funext fun f => ?_)
    exact (res_self le_rfl _).symm.trans (ht' f.1 _ f.1 le_rfl i f.2)
  · refine Subtype.ext (funext fun f => ut _ _ _ fun k => ?_)
    rw [y.2 f ⟨k.1, k.2.1.trans f.2⟩, ← hy]
    rfl

/-! ### Sheaves of rings -/

/-- A presheaf of commutative rings on `X`. -/
structure RingPresheaf (X : Type) [TopologicalSpace X] where
  sec : Opens X → Type
  [ring : ∀ U, CommRing (sec U)]
  res : ∀ {U V : Opens X}, V ≤ U → sec U →+* sec V
  res_self : ∀ {U : Opens X} (h : U ≤ U) (s : sec U), res h s = s
  res_res : ∀ {U V W : Opens X} (h : V ≤ U) (k : W ≤ V) (s : sec U),
    res k (res h s) = res (k.trans h) s

attribute [instance] RingPresheaf.ring

variable {X : Type} [TopologicalSpace X]

/-- The presheaf of abelian groups that lies under a presheaf of rings. -/
def RingPresheaf.toPresheaf (F : RingPresheaf X) : Presheaf X where
  sec := F.sec
  res h := (F.res h).toAddMonoidHom
  res_self := F.res_self
  res_res := F.res_res

/-- A sheaf of rings: the condition for gluing is that of the presheaf of groups. -/
def RingPresheaf.IsSheaf (F : RingPresheaf X) : Prop := F.toPresheaf.IsSheaf

/-- The stalk of a presheaf of rings. -/
abbrev RingPresheaf.Stalk (F : RingPresheaf X) (x : X) : Type := F.toPresheaf.Stalk x

/-- The germ of a section. -/
def RingPresheaf.germ (F : RingPresheaf X) {x : X} {U : Opens X} (hx : x ∈ U) (s : F.sec U) :
    F.Stalk x := F.toPresheaf.germ hx s

lemma RingPresheaf.germ_eq (F : RingPresheaf X) {x : X} {U V : Opens X} (hx : x ∈ U) (hy : x ∈ V)
    (s : F.sec U) (t : F.sec V) : F.germ hx s = F.germ hy t ↔
      ∃ (W : Opens X) (_ : x ∈ W) (h : W ≤ U) (k : W ≤ V), F.res h s = F.res k t :=
  F.toPresheaf.germ_eq_iff hx hy s t

instance (F : RingPresheaf X) (x : X) : Mul (F.Stalk x) :=
  ⟨Quotient.map₂ (sa := F.toPresheaf.nearSetoid x) (sb := F.toPresheaf.nearSetoid x)
    (sc := F.toPresheaf.nearSetoid x)
    (fun a b => ⟨⟨a.1.1 ⊓ b.1.1, a.1.2, b.1.2⟩,
      (F.res inf_le_left a.2 * F.res inf_le_right b.2 : F.sec _)⟩)
    (by
      rintro a a' ⟨W, hx, h, k, e⟩ b b' ⟨W', hx', h', k', e'⟩
      refine ⟨W ⊓ W', ⟨hx, hx'⟩, inf_le_inf h h', inf_le_inf k k', ?_⟩
      have e1 := congrArg (F.toPresheaf.res (inf_le_left : W ⊓ W' ≤ W)) e
      have e2 := congrArg (F.toPresheaf.res (inf_le_right : W ⊓ W' ≤ W')) e'
      rw [F.toPresheaf.res_res, F.toPresheaf.res_res] at e1 e2
      refine (map_mul (F.res _) _ _).trans (Eq.trans ?_ (map_mul (F.res _) _ _).symm)
      exact congrArg₂ (· * ·) ((F.res_res _ _ _).trans (e1.trans (F.res_res _ _ _).symm))
        ((F.res_res _ _ _).trans (e2.trans (F.res_res _ _ _).symm)))⟩

instance (F : RingPresheaf X) (x : X) : One (F.Stalk x) := ⟨F.germ (Opens.mem_top x) 1⟩

lemma RingPresheaf.germ_mul (F : RingPresheaf X) {x : X} {U : Opens X} (hx : x ∈ U)
    (s t : F.sec U) : F.germ hx (s * t) = F.germ hx s * F.germ hx t :=
  (F.germ_eq _ _ _ _).2 ⟨U, hx, le_rfl, le_inf le_rfl le_rfl, by
    change F.res _ _ = F.res _ (F.res _ s * F.res _ t)
    simp [F.res_res]⟩

lemma RingPresheaf.germ_one (F : RingPresheaf X) {x : X} {U : Opens X} (hx : x ∈ U) :
    F.germ hx (1 : F.sec U) = 1 :=
  (F.germ_eq _ _ _ _).2 ⟨U, hx, le_rfl, le_top, by simp⟩

lemma RingPresheaf.germ_add (F : RingPresheaf X) {x : X} {U : Opens X} (hx : x ∈ U)
    (s t : F.sec U) : F.germ hx (s + t) = F.germ hx s + F.germ hx t :=
  map_add (F.toPresheaf.germ hx) (s : F.toPresheaf.sec U) t

lemma RingPresheaf.exists_germ₃ (F : RingPresheaf X) {x : X} (a b c : F.Stalk x) :
    ∃ (U : Opens X) (hx : x ∈ U) (r s t : F.sec U),
      F.germ hx r = a ∧ F.germ hx s = b ∧ F.germ hx t = c := by
  obtain ⟨U, hU, r, s, rfl, rfl⟩ := F.toPresheaf.exists_germFun₂ a b
  obtain ⟨V, hV, t, rfl⟩ := F.toPresheaf.exists_germFun c
  exact ⟨U ⊓ V, ⟨hU, hV⟩, F.res inf_le_left r, F.res inf_le_left s, F.res inf_le_right t,
    F.toPresheaf.germFun_res _ _ _, F.toPresheaf.germFun_res _ _ _,
    F.toPresheaf.germFun_res _ _ _⟩

/-- The stalk is a commutative ring. -/
instance (F : RingPresheaf X) (x : X) : CommRing (F.Stalk x) :=
  { (inferInstance : AddCommGroup (F.toPresheaf.Stalk x)) with
    mul_assoc := fun a b c => by
      obtain ⟨U, hU, r, s, t, rfl, rfl, rfl⟩ := F.exists_germ₃ a b c
      simp only [← F.germ_mul, mul_assoc]
    mul_comm := fun a b => by
      obtain ⟨U, hU, r, s, -, rfl, rfl, -⟩ := F.exists_germ₃ a b b
      simp only [← F.germ_mul, mul_comm]
    one_mul := fun a => by
      obtain ⟨U, hU, r, -, -, rfl, -, -⟩ := F.exists_germ₃ a a a
      rw [← F.germ_one hU, ← F.germ_mul, one_mul]
    mul_one := fun a => by
      obtain ⟨U, hU, r, -, -, rfl, -, -⟩ := F.exists_germ₃ a a a
      rw [← F.germ_one hU, ← F.germ_mul, mul_one]
    left_distrib := fun a b c => by
      obtain ⟨U, hU, r, s, t, rfl, rfl, rfl⟩ := F.exists_germ₃ a b c
      refine (congrArg (F.germ hU r * ·) (F.germ_add hU s t).symm).trans ?_
      exact ((F.germ_mul hU _ _).symm.trans (congrArg _ (mul_add r s t))).trans
        ((F.germ_add hU _ _).trans (congrArg₂ _ (F.germ_mul _ _ _) (F.germ_mul _ _ _)))
    right_distrib := fun a b c => by
      obtain ⟨U, hU, r, s, t, rfl, rfl, rfl⟩ := F.exists_germ₃ a b c
      refine (congrArg (· * F.germ hU t) (F.germ_add hU r s).symm).trans ?_
      exact ((F.germ_mul hU _ _).symm.trans (congrArg _ (add_mul r s t))).trans
        ((F.germ_add hU _ _).trans (congrArg₂ _ (F.germ_mul _ _ _) (F.germ_mul _ _ _)))
    zero_mul := fun a => by
      obtain ⟨U, hU, r, -, -, rfl, -, -⟩ := F.exists_germ₃ a a a
      exact (congrArg (· * _) (map_zero (F.toPresheaf.germ hU)).symm).trans
        ((F.germ_mul hU 0 r).symm.trans ((congrArg _ (zero_mul r)).trans
          (map_zero (F.toPresheaf.germ hU))))
    mul_zero := fun a => by
      obtain ⟨U, hU, r, -, -, rfl, -, -⟩ := F.exists_germ₃ a a a
      exact (congrArg (_ * ·) (map_zero (F.toPresheaf.germ hU)).symm).trans
        ((F.germ_mul hU r 0).symm.trans ((congrArg _ (mul_zero r)).trans
          (map_zero (F.toPresheaf.germ hU)))) }

/-- A sheaf of rings on `Spec R` with the values `R_f` on `D(f)` and the restrictions of (a). -/
structure Model (R : Type) [CommRing R] where
  sheaf : RingPresheaf (PrimeSpectrum R)
  isSheaf : sheaf.IsSheaf
  val : ∀ f : R, sheaf.sec (basicOpen f) ≃+* Localization.Away f
  val_res : ∀ {f g : R} (h : basicOpen g ≤ basicOpen f) (s),
    val g (sheaf.res h s) = res h (val f s)

/-- The sheaf of compatible families. -/
def structureSheaf (R : Type) [CommRing R] : Model R where
  sheaf :=
    { sec := fun U => sections U
      res := fun h => cut h
      res_self := fun _ _ => rfl
      res_res := fun _ _ _ => rfl }
  isSheaf := by
    intro ι W U hW hU s hs
    obtain rfl : U = ⨆ i, W i := le_antisymm hU (iSup_le hW)
    exact sections_glue W s hs
  val := value
  val_res {f g} h s := (s.2 ⟨f, le_rfl⟩ ⟨g, h⟩ h).symm

/-- In every sheaf with the given values the sections over `U` correspond to the families. -/
def Model.family (M : Model R) (U : Opens (PrimeSpectrum R)) : M.sheaf.sec U →+* sections U where
  toFun s := ⟨fun f => M.val f.1 (M.sheaf.res f.2 s), fun f g h => by
    rw [← M.val_res h, M.sheaf.res_res]⟩
  map_one' := Subtype.ext (funext fun f => by simp; rfl)
  map_mul' s t := Subtype.ext (funext fun f => by simp; rfl)
  map_zero' := Subtype.ext (funext fun f => by simp; rfl)
  map_add' s t := Subtype.ext (funext fun f => by simp; rfl)

lemma basic_cover (U : Opens (PrimeSpectrum R)) :
    U ≤ ⨆ f : {f : R // basicOpen f ≤ U}, basicOpen f.1 := by
  intro P hP
  obtain ⟨-, ⟨g, rfl⟩, hg, hgU⟩ :=
    isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP U.2
  exact Opens.mem_iSup.2 ⟨⟨g, hgU⟩, hg⟩

lemma Model.family_bijective (M : Model R) (U : Opens (PrimeSpectrum R)) :
    Function.Bijective (M.family U) := by
  constructor
  · intro s t h
    refine Presheaf.IsSheaf.ext (F := M.sheaf.toPresheaf) M.isSheaf
      (W := fun f : {f : R // basicOpen f ≤ U} => basicOpen f.1) (fun f => f.2) (basic_cover U)
      fun f => (M.val f.1).injective ?_
    exact congrFun (congrArg Subtype.val h) f
  · intro s
    obtain ⟨t, ht⟩ := Presheaf.IsSheaf.glue (F := M.sheaf.toPresheaf) M.isSheaf
      (W := fun f : {f : R // basicOpen f ≤ U} => basicOpen f.1) (fun f => f.2) (basic_cover U)
      (fun f => (M.val f.1).symm (s.1 f)) (fun f g => by
        have e : basicOpen f.1 ⊓ basicOpen g.1 = basicOpen (f.1 * g.1) := (basicOpen_mul _ _).symm
        apply M.sheaf.toPresheaf.res_injective_of_le e.ge e.le
        apply (M.val (f.1 * g.1)).injective
        change M.val _ (M.sheaf.res _ (M.sheaf.res _ _)) = M.val _ (M.sheaf.res _ (M.sheaf.res _ _))
        rw [M.sheaf.res_res, M.sheaf.res_res, M.val_res (mul_left_le _ _),
          M.val_res (mul_right_le _ _), RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
        exact (s.2 f ⟨_, (mul_left_le _ _).trans f.2⟩ _).trans (s.2 g ⟨_, _⟩ _).symm)
    refine ⟨t, Subtype.ext (funext fun f => ?_)⟩
    exact (congrArg (M.val f.1) (ht f)).trans (RingEquiv.apply_symm_apply _ _)

/-! ## Step 4: the stalks -/

/-- For `f ∉ P` the homomorphism `R_f → R_P`. -/
def local_ {f : R} {P : PrimeSpectrum R} (hf : P ∈ basicOpen f) :
    Localization.Away f →ₐ[R] Localization.AtPrime P.asIdeal :=
  IsLocalization.Away.liftAlgHom (f := Algebra.ofId R _) f
    (IsLocalization.map_units (M := P.asIdeal.primeCompl) _ ⟨f, hf⟩)

lemma local_res {f g : R} {P : PrimeSpectrum R} (h : basicOpen g ≤ basicOpen f)
    (hg : P ∈ basicOpen g) (x : Localization.Away f) :
    local_ hg (res h x) = local_ (h hg) x :=
  DFunLike.congr_fun (hom_unique ((local_ hg).comp (res h)) (local_ (h hg))) x

/-- The sets `D(f)` with `f ∉ P` are the small neighbourhoods of `P`. -/
lemma small {P : PrimeSpectrum R} {U : Opens (PrimeSpectrum R)} (hP : P ∈ U) :
    ∃ f : R, P ∈ basicOpen f ∧ basicOpen f ≤ U := by
  obtain ⟨-, ⟨f, rfl⟩, hf, h⟩ :=
    isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP U.2
  exact ⟨f, hf, h⟩

/-- The value of a section in `R_P`. -/
def Model.at_ (M : Model R) {P : PrimeSpectrum R} {U : Opens (PrimeSpectrum R)} (hP : P ∈ U)
    (s : M.sheaf.sec U) : Localization.AtPrime P.asIdeal :=
  local_ (small hP).choose_spec.1 (M.val _ (M.sheaf.res (small hP).choose_spec.2 s))

lemma Model.at_eq (M : Model R) {P : PrimeSpectrum R} {U : Opens (PrimeSpectrum R)} (hP : P ∈ U)
    (s : M.sheaf.sec U) (f : R) (hf : P ∈ basicOpen f) (h : basicOpen f ≤ U) :
    M.at_ hP s = local_ hf (M.val f (M.sheaf.res h s)) := by
  have hm : P ∈ basicOpen ((small hP).choose * f) := by
    rw [basicOpen_mul]; exact ⟨(small hP).choose_spec.1, hf⟩
  rw [Model.at_, ← local_res (mul_left_le _ _) hm, ← local_res (mul_right_le _ f) hm,
    ← M.val_res, ← M.val_res, M.sheaf.res_res, M.sheaf.res_res]

lemma Model.at_res (M : Model R) {P : PrimeSpectrum R} {U V : Opens (PrimeSpectrum R)}
    (h : V ≤ U) (hP : P ∈ V) (s : M.sheaf.sec U) :
    M.at_ hP (M.sheaf.res h s) = M.at_ (h hP) s := by
  obtain ⟨f, hf, hV⟩ := small hP
  rw [M.at_eq hP _ f hf hV, M.at_eq (h hP) _ f hf (hV.trans h), M.sheaf.res_res]

/-- A germ defines an element of `R_P`. -/
def Model.stalkHom (M : Model R) (P : PrimeSpectrum R) :
    M.sheaf.Stalk P →+* Localization.AtPrime P.asIdeal :=
  let φ : M.sheaf.Stalk P → Localization.AtPrime P.asIdeal :=
    Quotient.lift (s := M.sheaf.toPresheaf.nearSetoid P) (fun a => M.at_ a.1.2 a.2) (by
      rintro a b ⟨W, hx, h, k, e⟩
      exact (M.at_res h hx a.2).symm.trans ((congrArg (M.at_ hx) e).trans (M.at_res k hx b.2)))
  have hφ {U : Opens (PrimeSpectrum R)} (hP : P ∈ U) (s : M.sheaf.sec U) :
    φ (M.sheaf.germ hP s) = M.at_ hP s := rfl
  { toFun := φ
    map_one' := by
      rw [← M.sheaf.germ_one (Opens.mem_top P), hφ, Model.at_]; simp only [map_one]
    map_zero' := by
      refine (hφ (Opens.mem_top P) 0).trans ?_
      rw [Model.at_]; simp only [map_zero]
    map_mul' := fun a b => by
      obtain ⟨U, hU, r, s, -, rfl, rfl, -⟩ := M.sheaf.exists_germ₃ a b b
      rw [← M.sheaf.germ_mul, hφ, hφ, hφ, Model.at_]; simp only [map_mul]; rfl
    map_add' := fun a b => by
      obtain ⟨U, hU, r, s, -, rfl, rfl, -⟩ := M.sheaf.exists_germ₃ a b b
      refine (congrArg φ (M.sheaf.germ_add hU r s).symm).trans ?_
      rw [hφ, hφ, hφ, Model.at_]; simp only [map_add]; rfl }

lemma Model.stalkHom_germ (M : Model R) {P : PrimeSpectrum R} {f : R} (hf : P ∈ basicOpen f)
    (s : M.sheaf.sec (basicOpen f)) :
    M.stalkHom P (M.sheaf.germ hf s) = local_ hf (M.val f s) := by
  refine (M.at_eq hf s f hf le_rfl).trans ?_
  rw [M.sheaf.res_self]

lemma Model.exists_basic_germ (M : Model R) {P : PrimeSpectrum R} (g : M.sheaf.Stalk P) :
    ∃ (f : R) (hf : P ∈ basicOpen f) (s : M.sheaf.sec (basicOpen f)), M.sheaf.germ hf s = g := by
  obtain ⟨U, hU, s, rfl⟩ := M.sheaf.toPresheaf.exists_germ g
  obtain ⟨f, hf, h⟩ := small hU
  exact ⟨f, hf, M.sheaf.res h s, M.sheaf.toPresheaf.germ_res h hf s⟩

lemma Model.stalk_bijective (M : Model R) (P : PrimeSpectrum R) :
    Function.Bijective (M.stalkHom P) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro g hg
    obtain ⟨f, hf, s, rfl⟩ := M.exists_basic_germ g
    rw [M.stalkHom_germ] at hg
    -- `a / f ^ n = 0` in `R_P` gives `g a = 0` with `g ∉ P`
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f (M.val f s)
    have h0 : algebraMap R (Localization.AtPrime P.asIdeal) a = algebraMap R _ 0 := by
      rw [← (local_ hf).commutes, ← ha, map_mul, hg, zero_mul, map_zero]
    obtain ⟨⟨g, hgP⟩, hga⟩ := IsLocalization.exists_of_eq (M := P.asIdeal.primeCompl) h0
    have hga : g * a = 0 := by simpa using hga
    have hP : P ∈ basicOpen (f * g) := by rw [basicOpen_mul]; exact ⟨hf, hgP⟩
    -- the section is `0` on `D(f g)`
    have zero : M.sheaf.res (mul_left_le f g) s = 0 := by
      apply (M.val (f * g)).injective
      rw [M.val_res, map_zero]
      have uf : IsUnit (algebraMap R (Localization.Away (f * g)) f) := unit (mul_left_le f g)
      have ug : IsUnit (algebraMap R (Localization.Away (f * g)) g) := unit (mul_right_le f g)
      apply (uf.pow n).mul_right_cancel
      apply ug.mul_left_cancel
      have := congrArg (res (mul_left_le f g)) ha
      rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes] at this
      rw [this, ← map_mul, hga, map_zero, zero_mul, mul_zero]
    refine (M.sheaf.toPresheaf.germ_eq_zero_iff hf s).2 ⟨_, hP, mul_left_le f g, zero⟩
  · intro x
    obtain ⟨⟨a, ⟨f, hf⟩⟩, h⟩ := IsLocalization.surj P.asIdeal.primeCompl x
    have uf := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f
    obtain ⟨b, hb⟩ := uf.exists_left_inv
    refine ⟨M.sheaf.germ (show P ∈ basicOpen f from hf) ((M.val f).symm (algebraMap R _ a * b)), ?_⟩
    rw [M.stalkHom_germ, RingEquiv.apply_symm_apply, map_mul, AlgHom.commutes, ← h, mul_assoc]
    have := congrArg (local_ (show P ∈ basicOpen f from hf)) hb
    rw [map_mul, AlgHom.commutes, map_one] at this
    rw [mul_comm _ (local_ _ b), this, mul_one]

/-- An isomorphism of sheaves of rings that respects the values on the sets `D(f)`. -/
structure Model.Iso (M N : Model R) where
  app : ∀ U, M.sheaf.sec U ≃+* N.sheaf.sec U
  res_app : ∀ {U V : Opens (PrimeSpectrum R)} (h : V ≤ U) (s),
    app V (M.sheaf.res h s) = N.sheaf.res h (app U s)
  val_app : ∀ f s, N.val f (app _ s) = M.val f s

/-- top.sheaves.spec.proof. Parts (a), (b), (c) and the stalks. -/
theorem spec (R : Type) [CommRing R] :
    -- (a)
    (∀ f g : R, basicOpen g ≤ basicOpen f →
      ∃! _φ : Localization.Away f →ₐ[R] Localization.Away g, True) ∧
    (∀ f g : R, basicOpen f = basicOpen g →
      ∃! _φ : Localization.Away f ≃ₐ[R] Localization.Away g, True) ∧
    -- (b)
    (∀ (m : ℕ) (f : R) (F : Fin m → R) (h : basicOpen f = ⨆ i, basicOpen (F i))
      (s : ∀ i, Localization.Away (F i)),
      (∀ i j, res (mul_left_le (F i) (F j)) (s i) = res (mul_right_le (F i) (F j)) (s j)) →
      ∃! t : Localization.Away f, ∀ i, res (part_le h i) t = s i) ∧
    -- (c)
    (∃ M : Model R, ∀ N : Model R, ∃! _e : M.Iso N, True) ∧
    ∀ M : Model R, (∃ e : M.sheaf.sec ⊤ ≃+* R,
        ∀ (f : R) (s), M.val f (M.sheaf.res le_top s) = algebraMap R _ (e s)) ∧
      ∀ P : PrimeSpectrum R, ∃ e : M.sheaf.Stalk P ≃+* Localization.AtPrime P.asIdeal,
        ∀ (f : R) (hf : P ∈ basicOpen f) (s),
          e (M.sheaf.germ hf s) = local_ hf (M.val f s) := by
  refine ⟨fun f g h => restriction h, fun f g h => depends h,
    fun m f F h s agree => gluing h s agree, ⟨structureSheaf R, fun N => ?_⟩, fun M => ⟨?_, ?_⟩⟩
  · let e : (structureSheaf R).Iso N :=
      { app := fun U => (RingEquiv.ofBijective _ (N.family_bijective U)).symm
        res_app := fun {U V} h s => by
          obtain ⟨t, rfl⟩ := (N.family_bijective U).2 s
          have : (structureSheaf R).sheaf.res h (N.family U t) = N.family V (N.sheaf.res h t) :=
            Subtype.ext (funext fun f => congrArg (N.val f.1) (N.sheaf.res_res h f.2 t).symm)
          rw [this]
          exact (RingEquiv.ofBijective _ (N.family_bijective V)).symm_apply_apply _ |>.trans
            (congrArg _ ((RingEquiv.ofBijective _ (N.family_bijective U)).symm_apply_apply t).symm)
        val_app := fun f s => by
          obtain ⟨t, rfl⟩ := (N.family_bijective _).2 s
          refine (congrArg (N.val f) ((RingEquiv.ofBijective _
            (N.family_bijective _)).symm_apply_apply t)).trans ?_
          exact congrArg (N.val f) (N.sheaf.res_self le_rfl t).symm }
    refine ⟨e, trivial, fun e' _ => ?_⟩
    have same (U s) : e'.app U s = e.app U s := by
      refine Presheaf.IsSheaf.ext (F := N.sheaf.toPresheaf) N.isSheaf
        (W := fun f : {f : R // basicOpen f ≤ U} => basicOpen f.1) (fun f => f.2) (basic_cover U)
        fun f => (N.val f.1).injective ?_
      change N.val _ (N.sheaf.res _ _) = N.val _ (N.sheaf.res _ _)
      rw [← e'.res_app, ← e.res_app, e'.val_app, e.val_app]
    cases e'
    congr
    funext U
    exact RingEquiv.ext (same U)
  · have top : (⊤ : Opens (PrimeSpectrum R)) ≤ basicOpen 1 := by rw [basicOpen_one]
    let e : M.sheaf.sec ⊤ ≃+* Localization.Away (1 : R) := RingEquiv.ofBijective
      ((M.val 1).toRingHom.comp (M.sheaf.res le_top))
      ⟨(M.val 1).injective.comp (M.sheaf.toPresheaf.res_injective_of_le _ top), fun x =>
        ⟨M.sheaf.res top ((M.val 1).symm x), by
          change M.val 1 (M.sheaf.res _ (M.sheaf.res _ _)) = x
          rw [M.sheaf.res_res, M.sheaf.res_self, RingEquiv.apply_symm_apply]⟩⟩
    let o := IsLocalization.atOne R (Localization.Away (1 : R))
    refine ⟨e.trans o.symm.toRingEquiv, fun f s => ?_⟩
    have h1 : basicOpen f ≤ basicOpen 1 := le_top.trans top
    have h2 : algebraMap R (Localization.Away (1 : R)) (o.symm (e s)) = e s :=
      (o.commutes _).symm.trans (o.apply_symm_apply (e s))
    change _ = algebraMap R _ (o.symm (e s))
    rw [← (res h1).commutes, h2]
    change _ = res h1 (M.val 1 (M.sheaf.res le_top s))
    rw [← M.val_res, M.sheaf.res_res]
  · exact fun P => ⟨RingEquiv.ofBijective _ (M.stalk_bijective P), fun f hf s =>
      M.stalkHom_germ hf s⟩

end Arche.Lessons.Sheaves.Spec
