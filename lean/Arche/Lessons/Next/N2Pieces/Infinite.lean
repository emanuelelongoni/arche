import Arche.Lessons.Next.N2Pieces.Count

/-!
# The number of infinite cyclic pieces

`grp.pieces.infinite-pieces.proof`, a proof of `grp.pieces.infinite-pieces`. Steps 1 to 3 are in
`Arche.Lessons.Next.N2Pieces.Count`. This file has Step 4, the groups `ℤ^m`, then the remarks and the
main theorem.
-/

namespace Arche.Lessons.Next.N2Pieces.Infinite

open Subgroup Finset
open Arche.Lessons.Next.N2Pieces.Refinement
open Arche.Lessons.Next.N2Pieces.Count

variable {G : Type*} [Group G]

/-! ### Step 4: the groups `ℤ^m` -/

/-- The first isomorphism theorem for one quotient of a series. -/
lemma quot_equiv {n : ℕ} (S : Series G n) (i : ℕ) {R : Type*} [Group R] (g : S.term i →* R)
    (hg : Function.Surjective g) (ker : ∀ x, g x = 1 ↔ (x : G) ∈ S.term (i + 1)) :
    Nonempty (S.Quot i ≃* R) :=
  equiv_of_ker (QuotientGroup.mk' _) g (QuotientGroup.mk'_surjective _) hg fun x =>
    (QuotientGroup.eq_one_iff x).trans (ker x).symm

/-- A series carried over by an isomorphism. -/
def congrSeries {H : Type*} [Group H] (e : G ≃* H) {n : ℕ} (S : Series G n) : Series H n where
  term i := (S.term i).comap e.symm.toMonoidHom
  first := by rw [S.first, comap_top]
  last i hi := by
    rw [S.last i hi]
    exact (MonoidHom.ker_eq_bot_iff _).mpr e.symm.injective
  le i := Subgroup.comap_mono (S.le i)
  normal i := ⟨fun x hx g => by
    have := (S.normal i).conj_mem ⟨e.symm x, x.2⟩ hx ⟨e.symm g, g.2⟩
    change e.symm (g * x * (g : H)⁻¹) ∈ S.term (i + 1)
    rw [map_mul, map_mul, map_inv]
    exact this⟩

lemma congr_quot {H : Type*} [Group H] (e : G ≃* H) {n : ℕ} (S : Series G n) (i : ℕ) :
    Nonempty ((congrSeries e S).Quot i ≃* S.Quot i) := by
  let f : (congrSeries e S).term i →* S.term i :=
    { toFun := fun x => ⟨e.symm x, x.2⟩
      map_one' := Subtype.ext (map_one e.symm)
      map_mul' := fun x y => Subtype.ext (map_mul e.symm x.1 y.1) }
  refine quot_equiv _ i ((QuotientGroup.mk' _).comp f)
    ((QuotientGroup.mk'_surjective _).comp fun x => ⟨⟨e x, ?_⟩, ?_⟩) fun x => ?_
  · change e.symm (e x) ∈ S.term i
    rw [e.symm_apply_apply]
    exact x.2
  · exact Subtype.ext (e.symm_apply_apply x)
  · exact QuotientGroup.eq_one_iff (f x)

/-- Isomorphic groups have the same `h`. -/
lemma h_congr {H : Type*} [Group H] (e : G ≃* H) (hG : Has G) : Has H ∧ h H = h G := by
  obtain ⟨n, S, hS⟩ := hG
  have hT : CyclicQuotients (congrSeries e S) := fun i hi => by
    have := hS i hi
    exact cyclic_of_equiv ((congr_quot e S i).map MulEquiv.symm)
  refine ⟨⟨n, _, hT⟩, ?_⟩
  rw [← count_eq_h hS, ← count_eq_h hT, infiniteCount_eq, infiniteCount_eq]
  exact sum_congr rfl fun i _ => inf_congr (congr_quot e S i)

/-- The series `G ≥ N ≥ 1`. -/
def three (N : Subgroup G) [N.Normal] : Series G 2 where
  term i := if i = 0 then ⊤ else if i = 1 then N else ⊥
  first := rfl
  last i hi := by simp [show i ≠ 0 by omega, show i ≠ 1 by omega]
  le i := by
    rcases i with _ | _ | i <;> simp
  normal i := by
    rcases i with _ | _ | i
    · exact Subgroup.Normal.subgroupOf ‹_› _
    all_goals
      change ((⊥ : Subgroup G).subgroupOf _).Normal
      rw [bot_subgroupOf]
      infer_instance

lemma three_zero (N : Subgroup G) [N.Normal] (i : ℕ) (hi : i = 0) :
    Nonempty ((three N).Quot i ≃* (G ⧸ N)) :=
  quot_equiv (three N) i ((QuotientGroup.mk' N).comp ((three N).term i).subtype)
    ((QuotientGroup.mk'_surjective _).comp fun x => ⟨⟨x, by subst hi; exact mem_top x⟩, rfl⟩)
    fun x => by subst hi; exact QuotientGroup.eq_one_iff (x : G)

lemma three_one (N : Subgroup G) [N.Normal] (i : ℕ) (hi : i = 1) :
    Nonempty ((three N).Quot i ≃* N) :=
  quot_equiv (three N) i (inclusion (by subst hi; exact le_rfl))
    (fun x => ⟨⟨x, by subst hi; exact x.2⟩, rfl⟩)
    fun x => by subst hi; exact Subtype.ext_iff

lemma three_cyclic (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] [IsCyclic N] :
    CyclicQuotients (three N) := fun i hi => by
  rcases (by omega : i = 0 ∨ i = 1) with h | h
  · exact cyclic_of_equiv ((three_zero N i h).map MulEquiv.symm)
  · exact cyclic_of_equiv ((three_one N i h).map MulEquiv.symm)

/-- The series `G ≥ 1`. -/
def two (G : Type*) [Group G] : Series G 1 where
  term i := if i = 0 then ⊤ else ⊥
  first := rfl
  last i hi := by simp [show i ≠ 0 by omega]
  le i := by simp
  normal i := by
    change ((⊥ : Subgroup G).subgroupOf _).Normal
    rw [bot_subgroupOf]
    infer_instance

lemma two_quot (G : Type*) [Group G] (i : ℕ) (hi : i = 0) : Nonempty ((two G).Quot i ≃* G) :=
  quot_equiv (two G) i ((two G).term i).subtype
    (fun x => ⟨⟨x, by subst hi; exact mem_top x⟩, rfl⟩) fun x => by subst hi; exact Iff.rfl

lemma two_cyclic [IsCyclic G] : CyclicQuotients (two G) := fun i hi =>
  cyclic_of_equiv ((two_quot G i (by omega)).map MulEquiv.symm)

/-- A cyclic group has `h = 1` if it is infinite and `h = 0` if it is finite. -/
lemma h_cyclic [IsCyclic G] : h G = inf G := by
  rw [← count_eq_h (two_cyclic (G := G)), infiniteCount_eq]
  exact (sum_congr rfl fun i hi => inf_congr (two_quot G i (by simpa using hi))).trans (by simp)

/-- `h(ℤ) = 1`, by the series `ℤ ≥ 0`. -/
lemma h_int : h (Multiplicative ℤ) = 1 := by rw [h_cyclic, inf_infinite]

/-- The group `ℤ^m`, written multiplicatively. -/
abbrev Z (m : ℕ) := Multiplicative (Fin m → ℤ)

/-- `ℤ^m` has a series with cyclic quotients: the vectors whose first `i` coordinates are `0`. -/
lemma has_Z (m : ℕ) : Has (Z m) := by
  let T : ℕ → Subgroup (Z m) := fun i =>
    { carrier := {v | ∀ j : Fin m, (j : ℕ) < i → v.toAdd j = 0}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun {v w} hv hw j hj => by
        change v.toAdd j + w.toAdd j = 0
        rw [hv j hj, hw j hj, add_zero]
      inv_mem' := fun {v} hv j hj => by
        change -v.toAdd j = 0
        rw [hv j hj, neg_zero] }
  let S : Series (Z m) m :=
    { term := T
      first := (eq_top_iff' _).mpr fun v j hj => absurd hj (Nat.not_lt_zero _)
      last := fun i hi => (Subgroup.eq_bot_iff_forall _).mpr fun v hv =>
        funext fun j => hv j (j.isLt.trans_le hi)
      le := fun i v hv j hj => hv j (by omega)
      normal := fun i => inferInstance }
  refine ⟨m, S, fun i hi => ?_⟩
  -- the coordinate `i` maps the quotient into `ℤ`
  let f : T i →* Multiplicative ℤ :=
    { toFun := fun v => Multiplicative.ofAdd (v.1.toAdd ⟨i, hi⟩)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have ker : ∀ v : T i, f v = 1 ↔ QuotientGroup.mk' ((T (i + 1)).subgroupOf (T i)) v = 1 := by
    intro v
    refine Iff.trans ?_ (QuotientGroup.eq_one_iff v).symm
    constructor
    · intro h0 j hj
      rcases Nat.lt_or_ge j i with h | h
      · exact v.2 j h
      · obtain rfl : j = ⟨i, hi⟩ := Fin.ext (by simp only; omega)
        exact h0
    · intro h0
      exact h0 ⟨i, hi⟩ (Nat.lt_succ_self i)
  exact cyclic_of_equiv (equiv_of_ker f.rangeRestrict (QuotientGroup.mk' _)
    f.rangeRestrict_surjective (QuotientGroup.mk'_surjective _) fun v =>
    Subtype.ext_iff.trans (ker v))

/-- `h(ℤ^m) = m`: the vectors with first coordinate `0` are a copy of `ℤ^(m-1)`, and the quotient is
a copy of `ℤ`. -/
lemma h_Z : ∀ m : ℕ, h (Z m) = m
  | 0 => by
    obtain ⟨n, S, hS⟩ := has_Z 0
    rw [← count_eq_h hS, infiniteCount_eq]
    exact sum_eq_zero fun i _ => by
      have : Finite (S.Quot i) := Quot.finite _
      exact inf_finite _
  | m + 1 => by
    let f : Z (m + 1) →* Multiplicative ℤ :=
      { toFun := fun v => Multiplicative.ofAdd (v.toAdd 0)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have onto : Function.Surjective f := fun z => ⟨Multiplicative.ofAdd fun _ => z.toAdd, rfl⟩
    let e : Z m ≃* f.ker :=
      { toFun := fun v => ⟨Multiplicative.ofAdd (Fin.cons 0 v.toAdd), rfl⟩
        invFun := fun v => Multiplicative.ofAdd (Fin.tail v.1.toAdd)
        left_inv := fun v => rfl
        right_inv := fun v => by
          have h0 : v.1.toAdd 0 = 0 := v.2
          refine Subtype.ext (funext fun j => ?_)
          refine Fin.cases ?_ (fun j => ?_) j
          · exact h0.symm
          · rfl
        map_mul' := fun v w => by
          refine Subtype.ext (funext fun j => ?_)
          refine Fin.cases ?_ (fun j => ?_) j
          · exact (add_zero (0 : ℤ)).symm
          · rfl }
    obtain ⟨-, -, hs⟩ := h_split f.ker (has_Z (m + 1))
    rw [hs, (h_congr e (has_Z m)).2, h_Z m,
      (h_congr (QuotientGroup.quotientKerEquivOfSurjective f onto).symm
        ⟨1, _, two_cyclic⟩).2, h_int]


/-! ### The remarks: finite quotients, and two reflections of a line -/

/-- The series `ℤ > 0` and `ℤ > 4ℤ > 0` have none and one finite quotient other than `1`. -/
lemma finite_quotients : finiteCount (two (Multiplicative ℤ)) = 0 ∧
    finiteCount (three (zpowers (Multiplicative.ofAdd (4 : ℤ)))) = 1 := by
  classical
  set N := zpowers (Multiplicative.ofAdd (4 : ℤ)) with hN
  have hbot : N ≠ ⊥ := by
    rw [hN, Ne, zpowers_eq_bot]
    decide
  have htop : N ≠ ⊤ := fun h => by
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (h ▸ mem_top (Multiplicative.ofAdd (1 : ℤ)) : _ ∈ N)
    have : k * 4 = 1 := by simpa using congrArg Multiplicative.toAdd hk
    omega
  obtain ⟨inN, fiN⟩ := of_ne_bot hbot
  constructor
  · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i hi hf => ?_)
    obtain ⟨e⟩ := two_quot (Multiplicative ℤ) i (by simpa using hi)
    have := hf.1
    exact not_finite_iff_infinite.mpr inferInstance (Finite.of_equiv _ e.toEquiv)
  · refine card_eq_one.mpr ⟨0, ?_⟩
    ext i
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hi, hf, -⟩
      by_contra h0
      obtain ⟨e⟩ := three_one N i (by omega)
      exact not_finite_iff_infinite.mpr inN (Finite.of_equiv _ e.toEquiv)
    · intro h0
      obtain ⟨e⟩ := three_zero N i h0
      have : Nontrivial (Multiplicative ℤ ⧸ N) := QuotientGroup.nontrivial_iff.mpr htop
      exact ⟨by omega, Finite.of_equiv _ e.symm.toEquiv, e.toEquiv.nontrivial⟩

/-- The reflection `x ↦ 2a - x` of the line in the point `a`. -/
def refl (a : ℝ) : Equiv.Perm ℝ := Equiv.subLeft (2 * a)

/-- The group generated by the reflections in `a` and `b`. -/
abbrev D (a b : ℝ) : Subgroup (Equiv.Perm ℝ) := closure {refl a, refl b}

/-- The translations in this group. -/
def translations (a b : ℝ) : Subgroup (D a b) where
  carrier := {g | ∃ c, ∀ x, g.1 x = x + c}
  one_mem' := ⟨0, fun x => (add_zero x).symm⟩
  mul_mem' := by
    rintro g g' ⟨c, hc⟩ ⟨c', hc'⟩
    refine ⟨c' + c, fun x => ?_⟩
    change g.1 (g'.1 x) = _
    rw [hc', hc, add_assoc]
  inv_mem' := by
    rintro g ⟨c, hc⟩
    refine ⟨-c, fun x => ?_⟩
    change g.1.symm x = _
    rw [Equiv.symm_apply_eq, hc, neg_add_cancel_right]

/-- Every element is a translation or a reflection, by multiples of `2 (b - a)`. -/
lemma D_elements {a b : ℝ} {g : Equiv.Perm ℝ} (hg : g ∈ D a b) :
    ∃ k : ℤ, (∀ x, g x = x + k * (2 * (b - a))) ∨ ∀ x, g x = 2 * a - x + k * (2 * (b - a)) := by
  induction hg using closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨0, Or.inr fun x => by simp [refl]⟩
    · exact ⟨1, Or.inr fun x => by simp only [refl, Equiv.subLeft_apply]; push_cast; ring⟩
  | one => exact ⟨0, Or.inl fun x => by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    rcases hk with hk | hk <;> rcases hl with hl | hl
    · exact ⟨k + l, Or.inl fun x => by rw [Equiv.Perm.mul_apply, hl, hk]; push_cast; ring⟩
    · exact ⟨k + l, Or.inr fun x => by rw [Equiv.Perm.mul_apply, hl, hk]; push_cast; ring⟩
    · exact ⟨k - l, Or.inr fun x => by rw [Equiv.Perm.mul_apply, hl, hk]; push_cast; ring⟩
    · exact ⟨k - l, Or.inl fun x => by rw [Equiv.Perm.mul_apply, hl, hk]; push_cast; ring⟩
  | inv x _ hx =>
    obtain ⟨k, hk | hk⟩ := hx
    · exact ⟨-k, Or.inl fun y => by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hk]; push_cast; ring⟩
    · exact ⟨k, Or.inr fun y => by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hk]; ring⟩

/-- The group of two reflections in different points has `h = 1`. Its translations are an infinite
cyclic normal subgroup, and the quotient has two elements. -/
lemma reflections {a b : ℝ} (hab : a ≠ b) :
    Has (D a b) ∧ h (D a b) = 1 ∧ (translations a b).Normal ∧ IsCyclic (translations a b) ∧
      Infinite (translations a b) ∧ Nat.card (D a b ⧸ translations a b) = 2 := by
  have hd : 2 * (b - a) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hab.symm)
  have ha : refl a ∈ D a b := subset_closure (Set.mem_insert _ _)
  have hb : refl b ∈ D a b := subset_closure (Set.mem_insert_of_mem _ rfl)
  -- `r` is the translation by `2 (b - a)`
  let r : D a b := ⟨refl b, hb⟩ * ⟨refl a, ha⟩
  have hr : ∀ x, r.1 x = x + 2 * (b - a) := fun x => by
    change refl b (refl a x) = _
    simp only [refl, Equiv.subLeft_apply]
    ring
  have hrn : ∀ (k : ℕ) x, (r.1 ^ k) x = x + k * (2 * (b - a)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro x; rw [pow_succ, Equiv.Perm.mul_apply, hr, ih]; push_cast; ring
  have hrz : ∀ (k : ℤ) x, ((r ^ k : D a b) : Equiv.Perm ℝ) x = x + k * (2 * (b - a)) := by
    intro k x
    rw [Subgroup.coe_zpow]
    rcases k with k | k
    · rw [Int.ofNat_eq_natCast, zpow_natCast, hrn]; push_cast; ring
    · rw [zpow_negSucc, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hrn]; push_cast; ring
  have index : (translations a b).index = 2 := by
    refine index_eq_two_iff.mpr ⟨⟨refl a, ha⟩, fun g => ?_⟩
    have not_both : ∀ {f : ℝ → ℝ} {c c' : ℝ}, (∀ x, f x = x + c) → (∀ x, f x = c' - x) → False :=
      fun {f c c'} h1 h2 => by linarith [h1 0, h2 0, h1 1, h2 1]
    obtain ⟨k, hk | hk⟩ := D_elements g.2
    · refine Or.inr ⟨⟨_, hk⟩, fun ⟨c, hc⟩ => not_both hc (c' := 2 * a + k * (2 * (b - a))) ?_⟩
      intro x
      change g.1 (refl a x) = _
      rw [hk]
      simp only [refl, Equiv.subLeft_apply]
      ring
    · refine Or.inl ⟨⟨k * (2 * (b - a)), fun x => ?_⟩, fun ⟨c, hc⟩ =>
        not_both hc (c' := 2 * a + k * (2 * (b - a))) fun x => by rw [hk]; ring⟩
      change g.1 (refl a x) = _
      rw [hk]
      simp only [refl, Equiv.subLeft_apply]
      ring
  have nor : (translations a b).Normal := normal_of_index_eq_two index
  have rmem : ∀ k : ℤ, r ^ k ∈ translations a b := fun k => ⟨_, hrz k⟩
  have cyc : IsCyclic (translations a b) := by
    refine ⟨⟨r, by simpa using rmem 1⟩, fun g => ?_⟩
    obtain ⟨c, hc⟩ := g.2
    obtain ⟨k, hk | hk⟩ := D_elements g.1.2
    · refine ⟨k, Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_))⟩
      rw [hk]
      exact hrz k x
    · exfalso
      linarith [hc 0, hk 0, hc 1, hk 1]
  have infin : Infinite (translations a b) := by
    refine Infinite.of_injective (fun k : ℤ => (⟨r ^ k, rmem k⟩ : translations a b)) ?_
    intro k l hkl
    have h1 : r ^ k = r ^ l := congrArg Subtype.val hkl
    have h2 := hrz k 0
    rw [h1, hrz l 0, add_right_inj] at h2
    exact_mod_cast (mul_right_cancel₀ hd h2).symm
  have card : Nat.card (D a b ⧸ translations a b) = 2 := index
  have : IsCyclic (D a b ⧸ translations a b) := isCyclic_of_prime_card (p := 2) card
  have : Finite (D a b ⧸ translations a b) := Nat.finite_of_card_ne_zero (by rw [card]; decide)
  have hD : Has (D a b) := ⟨2, _, three_cyclic (translations a b)⟩
  refine ⟨hD, ?_, nor, cyc, infin, card⟩
  rw [(h_split (translations a b) hD).2.2, h_cyclic, h_cyclic, inf_infinite, inf_finite]

/-- `grp.pieces.infinite-pieces.proof`. Parts (a), (b) and (c), and the remarks after them. -/
theorem infinite_pieces.{u} :
    -- (a)
    (∀ (G : Type u) [Group G] (n n' : ℕ) (S : Series G n) (T : Series G n'), CyclicQuotients S →
      CyclicQuotients T → infiniteCount S = infiniteCount T ∧ infiniteCount S = h G) ∧
    -- (b)
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], Has G →
      Has N ∧ Has (G ⧸ N) ∧ h G = h N + h (G ⧸ N)) ∧
    -- (c)
    (∀ m : ℕ, Has (Multiplicative (Fin m → ℤ)) ∧ h (Multiplicative (Fin m → ℤ)) = m) ∧
    (∀ m n : ℕ, Nonempty ((Fin m → ℤ) ≃+ (Fin n → ℤ)) → m = n) ∧
    -- the series `ℤ > 0` and `ℤ > 4ℤ > 0`
    (∃ (S : Series (Multiplicative ℤ) 1) (T : Series (Multiplicative ℤ) 2), CyclicQuotients S ∧
      CyclicQuotients T ∧ T.term 1 = zpowers (Multiplicative.ofAdd 4) ∧
      finiteCount S = 0 ∧ finiteCount T = 1) ∧
    -- two reflections of a line
    (∀ a b : ℝ, a ≠ b → Has (D a b) ∧ h (D a b) = 1 ∧ (translations a b).Normal ∧
      IsCyclic (translations a b) ∧ Infinite (translations a b) ∧
      Nat.card (D a b ⧸ translations a b) = 2) := by
  refine ⟨fun G _ n n' S T hS hT => ⟨count_unique hS hT, count_eq_h hS⟩,
    fun G _ N _ H => h_split N H, fun m => ⟨has_Z m, h_Z m⟩, ?_, ?_, fun a b => reflections⟩
  · rintro m n ⟨e⟩
    rw [← h_Z m, ← h_Z n, (h_congr (AddEquiv.toMultiplicative e) (has_Z m)).2]
  · have : IsCyclic (Multiplicative ℤ ⧸ zpowers (Multiplicative.ofAdd (4 : ℤ))) :=
      isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
    exact ⟨two _, three (zpowers (Multiplicative.ofAdd (4 : ℤ))), two_cyclic, three_cyclic _, rfl, finite_quotients⟩

end Arche.Lessons.Next.N2Pieces.Infinite
