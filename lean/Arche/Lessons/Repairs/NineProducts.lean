import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! How many of the nine products of representatives can be right? -/

namespace Arche.Lessons.Repairs.NineProducts

open Function

section General

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (z : G)

/-- The situation of the problem: `G` has order 8, `N = {1, z}` with `z ≠ 1` is normal, and every
element of `G/N` has the square 1. -/
structure Frame : Prop where
  card : Nat.card G = 8
  ne : z ≠ 1
  mem : ∀ g, g ∈ N ↔ g = 1 ∨ g = z
  sq : ∀ x : G ⧸ N, x * x = 1

/-- A choice of an element over each `x`, with `1` over `1`. -/
structure Choice (s : G ⧸ N → G) : Prop where
  lies : ∀ x, (s x : G ⧸ N) = x
  one : s 1 = 1

variable {N}

/-- The product `s(x) s(y)` is right. -/
def Right (s : G ⧸ N → G) (x y : G ⧸ N) : Prop := s x * s y = s (x * y)

/-- The number of right products among the nine with `x, y ≠ 1`. -/
noncomputable def number (s : G ⧸ N → G) : ℕ :=
  {q : (G ⧸ N) × (G ⧸ N) | q.1 ≠ 1 ∧ q.2 ≠ 1 ∧ Right s q.1 q.2}.ncard

variable {z} (F : Frame N z)
include F

lemma zz : z * z = 1 := by
  rcases (F.mem _).mp (N.mul_mem ((F.mem z).mpr (.inr rfl)) ((F.mem z).mpr (.inr rfl))) with h | h
  · exact h
  · exact absurd (mul_eq_left.mp h) F.ne

/-- `z` commutes with every element. -/
lemma central (g : G) : g * z = z * g := by
  have hn : g * z * g⁻¹ ∈ N := ‹N.Normal›.conj_mem z ((F.mem z).mpr (.inr rfl)) g
  rcases (F.mem _).mp hn with h | h
  · exact absurd (by simpa using h) F.ne
  · exact mul_inv_eq_iff_eq_mul.mp h

/-- Two elements lie over the same element if and only if they are equal or differ by `z`. -/
lemma same (g h : G) : (g : G ⧸ N) = h ↔ h = g ∨ h = g * z := by
  rw [QuotientGroup.eq, F.mem, inv_mul_eq_one, inv_mul_eq_iff_eq_mul, eq_comm (a := g)]

lemma mul_z_ne (g : G) : g * z ≠ g := fun h => F.ne (mul_eq_left.mp h)

omit F in
lemma choice_exists : ∃ s : G ⧸ N → G, Choice N s := by
  classical
  refine ⟨update Quotient.out 1 1, fun x => ?_, update_self ..⟩
  rcases eq_or_ne x 1 with rfl | h
  · rw [update_self]; rfl
  · rw [update_of_ne h]; exact Quotient.out_eq' x

lemma comm (x y : G ⧸ N) : x * y = y * x := by
  have h := F.sq (x * y)
  have hx : x⁻¹ = x := inv_eq_of_mul_eq_one_left (F.sq x)
  have hy : y⁻¹ = y := inv_eq_of_mul_eq_one_left (F.sq y)
  rw [eq_inv_of_mul_eq_one_left h, mul_inv_rev, hx, hy]

/-- For `x ≠ y`, both not 1, the element `xy` is none of `1`, `x`, `y`. -/
lemma third {x y : G ⧸ N} (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
    x * y ≠ 1 ∧ x * y ≠ x ∧ x * y ≠ y :=
  ⟨fun h => hxy (mul_right_cancel (h.trans (F.sq y).symm)), fun h => hy (mul_eq_left.mp h),
    fun h => hx (mul_eq_right.mp h)⟩

/-! ### Step 1 -/

/-- A product on the diagonal is right if and only if the elements over `x` have the square 1. -/
lemma step1 {s : G ⧸ N → G} (hs : Choice N s) {x : G ⧸ N} {g : G} (hg : (g : G ⧸ N) = x) :
    Right s x x ↔ g * g = 1 := by
  have h : g * g = s x * s x := by
    rcases (same F _ _).mp ((hs.lies x).trans hg.symm) with h | h <;> rw [h]
    rw [mul_assoc, ← mul_assoc z, ← central F, mul_assoc (s x), zz F, mul_one]
  rw [Right, F.sq, hs.one, h]

/-! ### Step 2 -/

/-- Each product of two representatives is `s(xy)` or `s(xy) z`. -/
lemma two_values {s : G ⧸ N → G} (hs : Choice N s) (x y : G ⧸ N) :
    s x * s y = s (x * y) ∨ s x * s y = s (x * y) * z := by
  refine (same F _ _).mp ?_
  rw [hs.lies, QuotientGroup.mk_mul, hs.lies, hs.lies]

/-- Whether the elements over `x` and `y` commute does not depend on the choice. -/
lemma commute_indep {g g' h h' : G} (hg : (g : G ⧸ N) = g') (hh : (h : G ⧸ N) = h') :
    g * h = h * g ↔ g' * h' = h' * g' := by
  have hz (a : G) : Commute z a := (central F a).symm
  have left (a b : G) : a * z * b = b * (a * z) ↔ a * b = b * a := by
    rw [mul_assoc, ← central F b, ← mul_assoc, ← mul_assoc, mul_left_inj]
  have right (a b : G) : a * (b * z) = b * z * a ↔ a * b = b * a := by
    rw [eq_comm, left, eq_comm]
  rcases (same F _ _).mp hg with rfl | rfl <;> rcases (same F _ _).mp hh with rfl | rfl
  · rfl
  · rw [right]
  · rw [left]
  · rw [left, right]

/-- If the elements over `x` and `y` commute, both products are right or both wrong; if not, exactly
one of the two is right. -/
lemma step2 {s : G ⧸ N → G} (hs : Choice N s) {x y : G ⧸ N} {g h : G} (hg : (g : G ⧸ N) = x)
    (hh : (h : G ⧸ N) = y) :
    (g * h = h * g → (Right s x y ↔ Right s y x)) ∧
      (g * h ≠ h * g → (Right s x y ↔ ¬Right s y x)) := by
  have e : g * h = h * g ↔ s x * s y = s y * s x :=
    commute_indep F (hg.trans (hs.lies x).symm) (hh.trans (hs.lies y).symm)
  rw [Ne, e, Right, Right, comm F y x]
  refine ⟨fun h => by rw [h], fun hne => ⟨fun h1 h2 => hne (h1.trans h2.symm), fun h2 => ?_⟩⟩
  have h3 := (two_values F hs y x).resolve_left (by rwa [comm F y x])
  rw [comm F y x] at h3
  exact (two_values F hs x y).resolve_right fun h1 => hne (h1.trans h3.symm)

/-- One product alone can always be made right. -/
lemma make_right {x y : G ⧸ N} (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
    ∃ s, Choice N s ∧ Right s x y := by
  classical
  obtain ⟨s, hs⟩ := choice_exists (N := N)
  obtain ⟨h1, h2, h3⟩ := third F hx hy hxy
  refine ⟨update s (x * y) (s x * s y), ⟨fun t => ?_, ?_⟩, ?_⟩
  · rcases eq_or_ne t (x * y) with rfl | h
    · rw [update_self, QuotientGroup.mk_mul, hs.lies, hs.lies]
    · rw [update_of_ne h, hs.lies]
  · rw [update_of_ne h1.symm, hs.one]
  · rw [Right, update_self, update_of_ne h2.symm, update_of_ne h3.symm]

/-! ### Counting over the three places -/

/-- `Q` has four elements. -/
lemma card_quotient : Nat.card (G ⧸ N) = 4 := by
  have h2 : Nat.card N = 2 := by
    have : (N : Set G) = {1, z} := by ext g; exact F.mem g
    rw [← SetLike.coe_sort_coe, this, Nat.card_coe_set_eq, Set.ncard_pair F.ne.symm]
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup N
  rw [F.card, h2] at h
  omega

/-- The three places are `a`, `b`, `ab` for any two different `a, b ≠ 1`. -/
lemma places {a b : G ⧸ N} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) (x : G ⧸ N) :
    x ≠ 1 ↔ x = a ∨ x = b ∨ x = a * b := by
  classical
  have : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero (by rw [card_quotient F]; norm_num)
  have := Fintype.ofFinite (G ⧸ N)
  obtain ⟨h1, h2, h3⟩ := third F ha hb hab
  have hc : ({1, a, b, a * b} : Finset (G ⧸ N)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [ha.symm, hb.symm, h1.symm]),
      Finset.card_insert_of_notMem (by simp [hab, h2.symm]),
      Finset.card_insert_of_notMem (by simp [h3.symm]), Finset.card_singleton]
  have hu := (Finset.card_eq_iff_eq_univ _).mp
    (hc.trans (by rw [← Nat.card_eq_fintype_card, card_quotient F]))
  constructor
  · intro hx
    have := Finset.mem_univ x
    rw [← hu] at this
    simpa [hx] using this
  · rintro (rfl | rfl | rfl) <;> assumption

open Classical in
/-- The number of pairs of places with a property, as a sum over the nine pairs. -/
lemma nine {a b : G ⧸ N} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) (P : G ⧸ N → G ⧸ N → Prop) :
    {q : (G ⧸ N) × (G ⧸ N) | q.1 ≠ 1 ∧ q.2 ≠ 1 ∧ P q.1 q.2}.ncard =
      (if P a a then 1 else 0) + (if P b b then 1 else 0) + (if P (a * b) (a * b) then 1 else 0) +
      ((if P a b then 1 else 0) + (if P b a then 1 else 0)) +
      ((if P a (a * b) then 1 else 0) + (if P (a * b) a then 1 else 0)) +
      ((if P b (a * b) then 1 else 0) + (if P (a * b) b then 1 else 0)) := by
  obtain ⟨h1, h2, h3⟩ := third F ha hb hab
  have e : {q : (G ⧸ N) × (G ⧸ N) | q.1 ≠ 1 ∧ q.2 ≠ 1 ∧ P q.1 q.2} =
      ((({a, b, a * b} : Finset (G ⧸ N)) ×ˢ ({a, b, a * b} : Finset (G ⧸ N))).filter
        fun q => P q.1 q.2 : Finset _) := by
    ext q
    simp only [Set.mem_ofPred_eq, places F ha hb hab, Finset.coe_filter, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton, and_assoc]
  have sum3 (f : G ⧸ N → ℕ) :
      ∑ x ∈ ({a, b, a * b} : Finset (G ⧸ N)), f x = f a + (f b + f (a * b)) := by
    rw [Finset.sum_insert (by simp [hab, h2.symm]), Finset.sum_insert (by simp [h3.symm]),
      Finset.sum_singleton]
  rw [e, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_product]
  simp only [sum3]
  ring

/-! ### Step 3, for groups that do not commute -/

/-- If elements over two different places commute, `G` is commutative, since they and `z` generate
`G`. -/
lemma not_commute (hG : ∃ u v : G, u * v ≠ v * u) {g h : G} (hg : (g : G ⧸ N) ≠ 1)
    (hh : (h : G ⧸ N) ≠ 1) (hgh : (g : G ⧸ N) ≠ h) : g * h ≠ h * g := by
  intro hc
  have hgen (u : G) : u ∈ Subgroup.closure {g, h, z} := by
    have mg : g ∈ Subgroup.closure {g, h, z} := Subgroup.subset_closure (by simp)
    have mh : h ∈ Subgroup.closure {g, h, z} := Subgroup.subset_closure (by simp)
    have mz : z ∈ Subgroup.closure {g, h, z} := Subgroup.subset_closure (by simp)
    have lift (w : G) (hw : w ∈ Subgroup.closure {g, h, z}) (e : (w : G ⧸ N) = u) :
        u ∈ Subgroup.closure {g, h, z} := by
      rcases (same F _ _).mp e with h | h <;> rw [h]
      · exact hw
      · exact Subgroup.mul_mem _ hw mz
    by_cases hu : (u : G ⧸ N) = 1
    · exact lift 1 (Subgroup.one_mem _) hu.symm
    · rcases (places F hg hh hgh _).mp hu with e | e | e
      · exact lift g mg e.symm
      · exact lift h mh e.symm
      · exact lift (g * h) (Subgroup.mul_mem _ mg mh) e.symm
  have hz := central F
  have hcl : ∀ x ∈ ({g, h, z} : Set G), ∀ y ∈ ({g, h, z} : Set G), x * y = y * x := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;>
      first | rfl | exact hc | exact hc.symm | exact hz _ | exact (hz _).symm
  obtain ⟨u, v, huv⟩ := hG
  have hv (x : G) (hx : x ∈ ({g, h, z} : Set G)) : v ∈ Subgroup.centralizer {x} :=
    (Subgroup.closure_le _).mpr (fun y hy => Subgroup.mem_centralizer_singleton_iff.mpr
      (hcl y hy x hx)) (hgen v)
  have hu : u ∈ Subgroup.centralizer {v} :=
    (Subgroup.closure_le _).mpr (fun x hx => Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_centralizer_singleton_iff.mp (hv x hx)).symm) (hgen u)
  exact huv (Subgroup.mem_centralizer_singleton_iff.mp hu)

open Classical in
/-- In a group that is not commutative three products off the diagonal are right. -/
lemma number_noncomm (hG : ∃ u v : G, u * v ≠ v * u) {s : G ⧸ N → G} (hs : Choice N s) {g h : G}
    (hg : (g : G ⧸ N) ≠ 1) (hh : (h : G ⧸ N) ≠ 1) (hgh : (g : G ⧸ N) ≠ h) :
    number s = (if g * g = 1 then 1 else 0) + (if h * h = 1 then 1 else 0) +
      (if g * h * (g * h) = 1 then 1 else 0) + 3 := by
  obtain ⟨h1, h2, h3⟩ := third F hg hh hgh
  have pair {u v : G} (hu : (u : G ⧸ N) ≠ 1) (hv : (v : G ⧸ N) ≠ 1) (huv : (u : G ⧸ N) ≠ v) :
      (if Right s (u : G ⧸ N) v then 1 else 0) + (if Right s (v : G ⧸ N) u then 1 else 0) = 1 := by
    have := (step2 F hs (x := (u : G ⧸ N)) (y := v) rfl rfl).2 (not_commute F hG hu hv huv)
    by_cases h' : Right s (v : G ⧸ N) u <;> simp [this, h']
  have p2 := pair (v := g * h) hg h1 h2.symm
  have p3 := pair (v := g * h) hh h1 h3.symm
  rw [QuotientGroup.mk_mul] at p2 p3
  rw [number, nine F hg hh hgh (Right s), pair hg hh hgh, p2, p3]
  simp only [step1 F hs (g := g) rfl, step1 F hs (g := h) rfl,
    step1 F hs (g := g * h) (x := (g : G ⧸ N) * h) rfl]

/-! ### Step 4, for commutative groups -/

/-- If one representative is replaced by the other one, each of the three sums changes from right to
wrong or back. -/
lemma flip_right [DecidableEq (G ⧸ N)] (s : G ⧸ N → G)
    {x y t : G ⧸ N} (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) (hs : Choice N s) (ht : t ≠ 1) :
    Right (update s t (s t * z)) x y ↔ ¬Right s x y := by
  obtain ⟨h1, h2, h3⟩ := third F hx hy hxy
  have key (u v : G) (h : u = v ∨ u = v * z) : u * z = v ↔ ¬u = v := by
    rcases h with rfl | rfl
    · simp [mul_z_ne F]
    · simp [mul_z_ne F, mul_assoc, zz F]
  have hv := two_values F hs x y
  rcases (places F hx hy hxy t).mp ht with rfl | rfl | rfl
  · rw [Right, update_self, update_of_ne hxy.symm, update_of_ne h2, mul_assoc, ← central F,
      ← mul_assoc, key _ _ hv, Right]
  · rw [Right, update_self, update_of_ne hxy, update_of_ne h3, ← mul_assoc, key _ _ hv, Right]
  · rw [Right, update_self, update_of_ne h2.symm, update_of_ne h3.symm, eq_comm, key, Right,
      eq_comm]
    rcases hv with h | h
    · exact .inl h.symm
    · right; rw [h, mul_assoc, zz F, mul_one]

lemma flip_choice [DecidableEq (G ⧸ N)] {s : G ⧸ N → G} (hs : Choice N s) {t : G ⧸ N}
    (ht : t ≠ 1) : Choice N (update s t (s t * z)) := by
  refine ⟨fun x => ?_, by rw [update_of_ne ht.symm, hs.one]⟩
  rcases eq_or_ne x t with rfl | h
  · rw [update_self, ← (same F (s x) (s x * z)).mpr (.inr rfl), hs.lies]
  · rw [update_of_ne h, hs.lies]

/-- Every choice arises from a given one by such changes. -/
lemma reach [DecidableEq (G ⧸ N)] {a b : G ⧸ N} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    (P : (G ⧸ N → G) → Prop)
    (hP : ∀ s, Choice N s → ∀ t, t ≠ 1 → P s → P (update s t (s t * z)))
    {s₀ s : G ⧸ N → G} (h₀ : Choice N s₀) (hs : Choice N s) (hp : P s₀) : P s := by
  have one (r : G ⧸ N → G) (hr : Choice N r) (t : G ⧸ N) (ht : t ≠ 1) (h : P r) :
      Choice N (update r t (s t)) ∧ P (update r t (s t)) := by
    rcases (same F _ _).mp ((hr.lies t).trans (hs.lies t).symm) with e | e <;> rw [e]
    · rw [update_eq_self]; exact ⟨hr, h⟩
    · exact ⟨flip_choice F hr ht, hP r hr t ht h⟩
  obtain ⟨c1, p1⟩ := one s₀ h₀ a ha hp
  obtain ⟨c2, p2⟩ := one _ c1 b hb p1
  obtain ⟨-, p3⟩ := one _ c2 (a * b) (third F ha hb hab).1 p2
  convert p3 using 1
  funext x
  by_cases hx : x = 1
  · have h1 := (third F ha hb hab).1
    rw [hx, update_of_ne h1.symm, update_of_ne hb.symm, update_of_ne ha.symm, hs.one, h₀.one]
  · by_cases h3 : x = a * b
    · rw [h3, update_self]
    · by_cases h2 : x = b
      · rw [update_of_ne h3, h2, update_self]
      · have h1 : x = a := by simpa [h2, h3] using (places F ha hb hab x).mp hx
        rw [update_of_ne h3, update_of_ne h2, h1, update_self]

open Classical in
/-- The number of right ones among the three equations `s(x) s(y) = s(xy)`. -/
noncomputable def three (a b : G ⧸ N) (s : G ⧸ N → G) : ℕ :=
  (if Right s a b then 1 else 0) + (if Right s a (a * b) then 1 else 0) +
    (if Right s b (a * b) then 1 else 0)

lemma three_flip [DecidableEq (G ⧸ N)] {a b t : G ⧸ N}
    (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) (ht : t ≠ 1) {s : G ⧸ N → G} (hs : Choice N s) :
    three a b (update s t (s t * z)) + three a b s = 3 := by
  obtain ⟨h1, h2, h3⟩ := third F ha hb hab
  have e1 := flip_right F s ha hb hab hs ht
  have e2 := flip_right F s ha h1 h2.symm hs ht
  have e3 := flip_right F s hb h1 h3.symm hs ht
  by_cases p1 : Right s a b <;> by_cases p2 : Right s a (a * b) <;>
    by_cases p3 : Right s b (a * b) <;> simp [three, e1, e2, e3, p1, p2, p3]

open Classical in
/-- In a commutative group the products off the diagonal are right in pairs. -/
lemma number_comm (hG : ∀ u v : G, u * v = v * u) {s : G ⧸ N → G} (hs : Choice N s) {g h : G}
    (hg : (g : G ⧸ N) ≠ 1) (hh : (h : G ⧸ N) ≠ 1) (hgh : (g : G ⧸ N) ≠ h) :
    number s = (if g * g = 1 then 1 else 0) + (if h * h = 1 then 1 else 0) +
      (if g * h * (g * h) = 1 then 1 else 0) + 2 * three (g : G ⧸ N) h s := by
  have sym (x y : G ⧸ N) : Right s y x ↔ Right s x y :=
    (step2 F hs (hs.lies y) (hs.lies x)).1 (hG _ _)
  rw [number, nine F hg hh hgh (Right s), sym (g : G ⧸ N) h, sym (g : G ⧸ N) (g * h),
    sym (h : G ⧸ N) (g * h)]
  simp only [step1 F hs (g := g) rfl, step1 F hs (g := h) rfl,
    step1 F hs (g := g * h) (x := (g : G ⧸ N) * h) rfl, three]
  ring

end General

/-! ### The three groups -/

/-- The symmetries of a square; `r i` is the turn by `i` quarters, and `r 2` the half turn. -/
abbrev D₄ := DihedralGroup 4
/-- The quaternion group, with `a 1 = i`, `xa 0 = j` and `a 2 = -1`. -/
abbrev Q₈ := QuaternionGroup 2
/-- The group `ℤ/4 × ℤ/2`, with its addition written as a product. -/
abbrev A₈ := Multiplicative (ZMod 4 × ZMod 2)

lemma quotient_sq {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {z : G}
    (hN : ∀ g, g ∈ N ↔ g = 1 ∨ g = z) (h : ∀ g : G, g * g = 1 ∨ g * g = z) (x : G ⧸ N) :
    x * x = 1 := by
  induction x using QuotientGroup.induction_on with
  | H g => exact (QuotientGroup.eq_one_iff _).mpr ((hN _).mpr (h g))

lemma mk_ne_one {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {z g : G}
    (hN : ∀ g, g ∈ N ↔ g = 1 ∨ g = z) (h : g ≠ 1 ∧ g ≠ z) : (g : G ⧸ N) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff, hN]; tauto

lemma mk_ne {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {z g h : G}
    (hN : ∀ g, g ∈ N ↔ g = 1 ∨ g = z) (H : g⁻¹ * h ≠ 1 ∧ g⁻¹ * h ≠ z) :
    (g : G ⧸ N) ≠ h := by
  rw [Ne, QuotientGroup.eq, hN]; tauto

/-- `{1, z}` is a normal subgroup if `z` is central with the square 1. -/
lemma subgroup_exists {G : Type*} [Group G] (z : G) (hz : z * z = 1) (hc : ∀ g, g * z = z * g) :
    ∃ N : Subgroup G, N.Normal ∧ ∀ g, g ∈ N ↔ g = 1 ∨ g = z := by
  let N : Subgroup G :=
    { carrier := {g | g = 1 ∨ g = z}
      one_mem' := .inl rfl
      mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [hz]
      inv_mem' := by rintro _ (rfl | rfl) <;> simp [inv_eq_of_mul_eq_one_left hz] }
  refine ⟨N, ⟨?_⟩, fun g => Iff.rfl⟩
  rintro n (rfl | rfl) g
  · left; simp
  · right; rw [hc, mul_inv_cancel_right]

section Dihedral

open DihedralGroup

variable {N : Subgroup D₄} [N.Normal] (hN : ∀ g, g ∈ N ↔ g = 1 ∨ g = r 2)
include hN

/-- The square of a reflection is 1; the square of a turn is 1 or the half turn. -/
lemma dihedral_frame : Frame N (r 2 : D₄) := by
  refine ⟨by rw [DihedralGroup.nat_card], by decide, hN, quotient_sq hN ?_⟩
  rintro (i | i)
  · rw [r_mul_r]; revert i; decide
  · left; exact sr_mul_self i

lemma dihedral_places : ((r 1 : D₄) : D₄ ⧸ N) ≠ 1 ∧ ((sr 0 : D₄) : D₄ ⧸ N) ≠ 1 ∧
    ((r 1 : D₄) : D₄ ⧸ N) ≠ (sr 0 : D₄) :=
  ⟨mk_ne_one hN (by decide), mk_ne_one hN (by decide), mk_ne hN (by decide)⟩

/-- Part (b) for `D₄`: always five. -/
lemma dihedral_number {s : D₄ ⧸ N → D₄} (hs : Choice N s) : number s = 5 := by
  obtain ⟨h1, h2, h3⟩ := dihedral_places hN
  rw [number_noncomm (dihedral_frame hN) ⟨r 1, sr 0, by decide⟩ hs h1 h2 h3,
    ite_eq_right (by decide), ite_eq_left (sr_mul_self 0), r_mul_sr, ite_eq_left (sr_mul_self _)]

/-- Part (a): each product but `r̄ · r̄` is right for a suitable choice. -/
lemma dihedral_single {x y : D₄ ⧸ N} (hx : x ≠ 1) (hy : y ≠ 1) :
    (∃ s, Choice N s ∧ Right s x y) ↔ ¬(x = (r 1 : D₄) ∧ y = (r 1 : D₄)) := by
  have F := dihedral_frame hN
  obtain ⟨h1, h2, h3⟩ := dihedral_places hN
  constructor
  · rintro ⟨s, hs, h⟩ ⟨rfl, rfl⟩
    exact absurd ((step1 F hs rfl).mp h) (by decide)
  · intro h
    rcases eq_or_ne x y with rfl | hxy
    · obtain ⟨s, hs⟩ := choice_exists (N := N)
      refine ⟨s, hs, ?_⟩
      rcases (places F h1 h2 h3 x).mp hx with e | e | e
      · exact absurd ⟨e, e⟩ h
      · exact (step1 F hs e.symm).mpr (sr_mul_self 0)
      · exact (step1 F hs (g := r 1 * sr 0) e.symm).mpr (by rw [r_mul_sr, sr_mul_self])
    · exact make_right F hx hy hxy

/-- Part (a): the eight products are never all right, since only five are. -/
lemma dihedral_not_all {s : D₄ ⧸ N → D₄} (hs : Choice N s) :
    ¬∀ x y : D₄ ⧸ N, x ≠ 1 → y ≠ 1 → ¬(x = (r 1 : D₄) ∧ y = (r 1 : D₄)) → Right s x y := by
  classical
  intro h
  have F := dihedral_frame hN
  obtain ⟨h1, h2, h3⟩ := dihedral_places hN
  obtain ⟨h4, h5, h6⟩ := third F h1 h2 h3
  have h7 := dihedral_number hN hs
  rw [number, nine F h1 h2 h3 (Right s), ite_eq_left (h _ _ h2 h2 (by tauto)),
    ite_eq_left (h _ _ h4 h4 (by tauto)), ite_eq_left (h _ _ h1 h2 (by tauto)),
    ite_eq_left (h _ _ h2 h1 (by tauto)), ite_eq_left (h _ _ h1 h4 (by tauto)),
    ite_eq_left (h _ _ h4 h1 (by tauto)), ite_eq_left (h _ _ h2 h4 (by tauto)),
    ite_eq_left (h _ _ h4 h2 (by tauto))] at h7
  omega

end Dihedral

section Quaternion

open QuaternionGroup

variable {N : Subgroup Q₈} [N.Normal] (hN : ∀ g, g ∈ N ↔ g = 1 ∨ g = a 2)
include hN

omit hN in
/-- All elements outside `{1, -1}` have the square `-1`. -/
lemma quaternion_sq : ∀ g : Q₈, g ≠ 1 → g ≠ a 2 → g * g = a 2 := by decide

lemma quaternion_frame : Frame N (a 2 : Q₈) := by
  refine ⟨by rw [Nat.card_eq_fintype_card, QuaternionGroup.card], by decide, hN,
    quotient_sq hN fun g => ?_⟩
  by_cases h1 : g = 1
  · left; rw [h1, one_mul]
  · by_cases h2 : g = a 2
    · left; rw [h2]; decide
    · right; exact quaternion_sq g h1 h2

/-- Part (b) for `Q₈`: always three. -/
lemma quaternion_number {s : Q₈ ⧸ N → Q₈} (hs : Choice N s) : number s = 3 := by
  have sq (g : Q₈) (h : g ≠ 1 ∧ g ≠ a 2) : ¬g * g = 1 := by
    rw [quaternion_sq g h.1 h.2]; decide
  rw [number_noncomm (quaternion_frame hN) ⟨a 1, xa 0, by decide⟩ hs (g := a 1) (h := xa 0)
    (mk_ne_one hN (by decide)) (mk_ne_one hN (by decide)) (mk_ne hN (by decide)),
    ite_eq_right (sq _ (by decide)), ite_eq_right (sq _ (by decide)),
    ite_eq_right (sq _ (by decide))]

end Quaternion

section Commutative

/-- The element `(i, j)`. -/
abbrev el (i : ZMod 4) (j : ZMod 2) : A₈ := Multiplicative.ofAdd (i, j)

variable {N : Subgroup A₈} [N.Normal] (hN : ∀ g, g ∈ N ↔ g = 1 ∨ g = el 2 0)
include hN

lemma comm_frame : Frame N (el 2 0) :=
  ⟨by rw [Nat.card_eq_fintype_card]; rfl, by decide, hN, quotient_sq hN (by decide)⟩

lemma comm_places : ((el 1 0 : A₈) : A₈ ⧸ N) ≠ 1 ∧ ((el 0 1 : A₈) : A₈ ⧸ N) ≠ 1 ∧
    ((el 1 0 : A₈) : A₈ ⧸ N) ≠ (el 0 1 : A₈) :=
  ⟨mk_ne_one hN (by decide), mk_ne_one hN (by decide), mk_ne hN (by decide)⟩

/-- One sum on the diagonal is right. -/
lemma comm_number {s : A₈ ⧸ N → A₈} (hs : Choice N s) :
    number s = 1 + 2 * three ((el 1 0 : A₈) : A₈ ⧸ N) (el 0 1 : A₈) s := by
  obtain ⟨h1, h2, h3⟩ := comm_places hN
  rw [number_comm (comm_frame hN) mul_comm hs h1 h2 h3, ite_eq_right (by decide),
    ite_eq_left (by decide), ite_eq_right (by decide)]

/-- The choice `(1,0)`, `(0,1)`, `(1,1)`: two of the three sums are right. -/
lemma comm_base : ∃ s, Choice N s ∧ three ((el 1 0 : A₈) : A₈ ⧸ N) (el 0 1 : A₈) s = 2 := by
  classical
  have F := comm_frame hN
  obtain ⟨h1, h2, h3⟩ := comm_places hN
  obtain ⟨h4, h5, h6⟩ := third F h1 h2 h3
  set x : A₈ ⧸ N := QuotientGroup.mk (el 1 0)
  set y : A₈ ⧸ N := QuotientGroup.mk (el 0 1)
  let s : A₈ ⧸ N → A₈ := fun t =>
    if t = x then el 1 0 else if t = y then el 0 1 else if t = x * y then el 1 1 else 1
  have sx : s x = el 1 0 := ite_eq_left rfl
  have sy : s y = el 0 1 := by simp only [s]; rw [ite_eq_right h3.symm, ite_eq_left trivial]
  have sxy : s (x * y) = el 1 1 := by
    simp only [s]; rw [ite_eq_right h5, ite_eq_right h6, ite_eq_left trivial]
  have s1 : s 1 = 1 := by
    simp only [s]; rw [ite_eq_right h1.symm, ite_eq_right h2.symm, ite_eq_right h4.symm]
  refine ⟨s, ⟨fun t => ?_, s1⟩, ?_⟩
  · by_cases ht : t = 1
    · rw [ht, s1]; rfl
    · rcases (places F h1 h2 h3 t).mp ht with rfl | rfl | rfl
      · rw [sx]
      · rw [sy]
      · rw [sxy]; rfl
  · have e1 : x * (x * y) = y := by rw [← mul_assoc, F.sq, one_mul]
    have e2 : y * (x * y) = x := by rw [comm F x y, ← mul_assoc, F.sq, one_mul]
    rw [three, Right, Right, Right, e1, e2, sx, sy, sxy, ite_eq_left (by decide),
      ite_eq_right (by decide), ite_eq_left (by decide)]

/-- Part (c): the possible numbers are 3 and 5. -/
lemma comm_numbers (n : ℕ) : (∃ s, Choice N s ∧ number s = n) ↔ n = 3 ∨ n = 5 := by
  classical
  have F := comm_frame hN
  obtain ⟨h1, h2, h3⟩ := comm_places hN
  obtain ⟨s₀, h₀, e₀⟩ := comm_base hN
  constructor
  · rintro ⟨s, hs, rfl⟩
    have := reach F h1 h2 h3
      (fun s => three ((el 1 0 : A₈) : A₈ ⧸ N) (el 0 1 : A₈) s = 1 ∨
        three ((el 1 0 : A₈) : A₈ ⧸ N) (el 0 1 : A₈) s = 2)
      (fun s hs t ht h => by
        have := three_flip F h1 h2 h3 ht hs
        omega) h₀ hs (.inr e₀)
    rw [comm_number hN hs]
    omega
  · rintro (rfl | rfl)
    · refine ⟨_, flip_choice F h₀ h1, ?_⟩
      have := three_flip F h1 h2 h3 h1 h₀
      rw [comm_number hN (flip_choice F h₀ h1)]
      omega
    · exact ⟨s₀, h₀, by rw [comm_number hN h₀, e₀]⟩

end Commutative

/-- The subgroup `{1, z}` exists in each of the three groups. -/
lemma subgroups :
    (∃ N : Subgroup D₄, N.Normal ∧ ∀ g, g ∈ N ↔ g = 1 ∨ g = DihedralGroup.r 2) ∧
    (∃ N : Subgroup Q₈, N.Normal ∧ ∀ g, g ∈ N ↔ g = 1 ∨ g = QuaternionGroup.a 2) ∧
    ∃ N : Subgroup A₈, N.Normal ∧ ∀ g, g ∈ N ↔ g = 1 ∨ g = el 2 0 :=
  ⟨subgroup_exists _ (by decide) (by decide), subgroup_exists _ (by decide) (by decide),
    subgroup_exists _ (by decide) (by decide)⟩

/-- `x.grp.repairs.nine-products.solution`: the three parts. In each group `N` is the subgroup
`{1, z}`. -/
theorem solution :
    (∀ (N : Subgroup D₄) [N.Normal], (∀ g, g ∈ N ↔ g = 1 ∨ g = DihedralGroup.r 2) →
      (∀ x y : D₄ ⧸ N, x ≠ 1 → y ≠ 1 → ((∃ s, Choice N s ∧ Right s x y) ↔
        ¬(x = (DihedralGroup.r 1 : D₄) ∧ y = (DihedralGroup.r 1 : D₄)))) ∧
      (¬∃ s, Choice N s ∧ ∀ x y : D₄ ⧸ N, x ≠ 1 → y ≠ 1 →
        ¬(x = (DihedralGroup.r 1 : D₄) ∧ y = (DihedralGroup.r 1 : D₄)) → Right s x y) ∧
      ∀ s, Choice N s → number s = 5) ∧
    (∀ (N : Subgroup Q₈) [N.Normal], (∀ g, g ∈ N ↔ g = 1 ∨ g = QuaternionGroup.a 2) →
      ∀ s, Choice N s → number s = 3) ∧
    ∀ (N : Subgroup A₈) [N.Normal], (∀ g, g ∈ N ↔ g = 1 ∨ g = el 2 0) →
      ∀ n, (∃ s, Choice N s ∧ number s = n) ↔ n = 3 ∨ n = 5 :=
  ⟨fun _ _ hN => ⟨fun _ _ hx hy => dihedral_single hN hx hy,
    fun ⟨_, hs, h⟩ => dihedral_not_all hN hs h, fun _ hs => dihedral_number hN hs⟩,
    fun _ _ hN _ hs => quaternion_number hN hs, fun _ _ hN n => comm_numbers hN n⟩

end Arche.Lessons.Repairs.NineProducts
