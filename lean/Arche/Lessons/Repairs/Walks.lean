import Arche.Lessons.Repairs.Basic
import Arche.Lessons.Heights.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Tactic.TFAE

/-!
# Repairing a choice of representatives

The theorem `grp.repairs.walks` by the seven steps of `grp.repairs.walks.proof`. The group `N` is
normal in `G`; it is abelian only in part (e). Nothing is assumed to be finite, except the order of
the cyclic quotient in the second half of (d).
-/

namespace Arche.Lessons.Repairs.Walks

open Arche.Lessons.Repairs.Basic
open Arche.Lessons.Heights.Basic (IsDiff FromHeights)

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {J : Type*}
variable {s : G ⧸ N → G} {t : J → G ⧸ N} {u : J → G}

/-- The function `c(x) s(x)`. -/
def change (c : G ⧸ N → N) (s : G ⧸ N → G) (x : G ⧸ N) : G := c x * s x

/-- `c` repairs `s`: `c(1) = 1` and all steps of `c(x) s(x)` are `1`. -/
def IsRepair (s : G ⧸ N → G) (t : J → G ⧸ N) (u : J → G) (c : G ⧸ N → N) : Prop :=
  c 1 = 1 ∧ ∀ j x, step (change c s) t u j x = 1

/-- `σ` is a homomorphism with `π(σ(x)) = x` and `σ(t_j) = u_j`. -/
def Splits (t : J → G ⧸ N) (u : J → G) (σ : G ⧸ N →* G) : Prop :=
  (∀ x, (σ x : G ⧸ N) = x) ∧ ∀ j, σ (t j) = u j

/-! ## Step 1: a lifted word is its total times a representative -/

/-- **Step 1**, which is (a), by induction on the number of letters. -/
theorem lifted_word (hs : IsSection s) (w : List (J × Bool)) :
    value u w = total s t u w * s (value t w) := by
  induction w using List.reverseRecOn with
  | nil => simp [hs.one]
  | append_singleton w l ih =>
    rw [value_append, value_append, total_append, ih]
    obtain ⟨j, b⟩ := l
    cases b with
    | true =>
      -- `δ s(x) u_j = δ d_j(x) s(x t_j)`
      have h := mul_lift (s := s) (t := t) (u := u) j (value t w)
      simp only [value_cons, value_nil, mul_one, letter, factor, mul_assoc, h]
    | false =>
      -- the next place `y` has `x = y t_j`, so `s(y) u_j = d_j(y) s(x)`
      have h := mul_lift (s := s) (t := t) (u := u) j (value t w * (t j)⁻¹)
      rw [inv_mul_cancel_right] at h
      have h' : s (value t w) * (u j)⁻¹
          = (step s t u j (value t w * (t j)⁻¹))⁻¹ * s (value t w * (t j)⁻¹) := by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, h, inv_mul_cancel_left]
      simp only [value_cons, value_nil, mul_one, letter, factor, mul_assoc, h']

/-- For a closed word the product of the lifts is the total itself. -/
theorem lifted_closed (hs : IsSection s) {w : List (J × Bool)} (hw : Closed t w) :
    value u w = total s t u w := by
  rw [lifted_word (t := t) hs, show value t w = 1 from hw, hs.one, mul_one]

/-! ## Step 2: other sections -/

/-- `c(x) s(x)` with `c(1) = 1` is a normalised section. -/
theorem change_isSection (hs : IsSection s) {c : G ⧸ N → N} (hc : c 1 = 1) :
    IsSection (change c s) where
  over x := by
    rw [change, QuotientGroup.mk_mul, hs.over, (QuotientGroup.eq_one_iff _).2 (c x).2, one_mul]
  one := by simp [change, hc, hs.one]

/-- **Step 2.** Every normalised section is `c(x) s(x)` for exactly one `c`, and `c(1) = 1`. -/
theorem sections (hs : IsSection s) (s' : G ⧸ N → G) :
    IsSection s' ↔ ∃! c : G ⧸ N → N, c 1 = 1 ∧ s' = change c s := by
  constructor
  · intro hs'
    refine ⟨fun x => ⟨s' x * (s x)⁻¹, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs'.over,
        hs.over, mul_inv_cancel]
    · ext; simp [hs.one, hs'.one]
    · funext x; simp [change]
    · rintro c ⟨-, rfl⟩
      funext x
      ext
      simp [change]
  · rintro ⟨c, ⟨hc, rfl⟩, -⟩
    exact change_isSection hs hc

/-- The steps of `c(x) s(x)` are `c(x) d_j(x) c(x t_j)⁻¹`. -/
theorem step_change (c : G ⧸ N → N) (j : J) (x : G ⧸ N) :
    step (change c s) t u j x = c x * step s t u j x * (c (x * t j) : G)⁻¹ := by
  simp only [step, change, mul_inv_rev, mul_assoc]

/-! ## Step 3: from a repair to a homomorphism -/

/-- If all steps of `s'` are `1`, then `s'(x y) = s'(x) w` for the product `w` of the lifts in a
word with the value `y`. -/
theorem run_word {s' : G ⧸ N → G} (h : ∀ j x, step s' t u j x = 1) (w : List (J × Bool))
    (x : G ⧸ N) : s' (x * value t w) = s' x * value u w := by
  have h1 : ∀ j x, s' (x * t j) = s' x * u j := fun j x => (step_eq_one_iff j x).1 (h j x)
  have h2 : ∀ j x, s' (x * (t j)⁻¹) = s' x * (u j)⁻¹ := fun j x => by
    rw [eq_mul_inv_iff_mul_eq, ← h1, inv_mul_cancel_right]
  induction w generalizing x with
  | nil => simp
  | cons l w ih =>
    obtain ⟨j, b⟩ := l
    cases b
    · rw [value_cons, value_cons, ← mul_assoc, ih, letter, h2, letter, mul_assoc]
    · rw [value_cons, value_cons, ← mul_assoc, ih, letter, h1, letter, mul_assoc]

/-- **Step 3.** A normalised section with all steps `1` is a homomorphism with `s'(t_j) = u_j`. -/
theorem hom_of_steps (ht : Subgroup.closure (Set.range t) = ⊤) {s' : G ⧸ N → G}
    (hs' : IsSection s') (h : ∀ j x, step s' t u j x = 1) :
    ∃ σ : G ⧸ N →* G, Splits t u σ ∧ ∀ x, σ x = s' x := by
  refine ⟨⟨⟨s', hs'.one⟩, fun x y => ?_⟩, ⟨hs'.over, fun j => ?_⟩, fun _ => rfl⟩
  · obtain ⟨w, rfl⟩ := exists_word t ht y
    have h0 := run_word h w 1
    rw [one_mul, hs'.one, one_mul] at h0
    change s' (x * value t w) = s' x * s' (value t w)
    rw [run_word h w x, h0]
  · have h0 := (step_eq_one_iff j 1).1 (h j 1)
    rw [one_mul, hs'.one, one_mul] at h0
    exact h0

/-! ## Step 4: from a homomorphism to closed words -/

/-- **Step 4.** If there is a homomorphism as in 3, every closed word has the total `1`. -/
theorem total_of_hom (hs : IsSection s) {σ : G ⧸ N →* G} (hσ : Splits t u σ)
    (w : List (J × Bool)) (hw : Closed t w) : total s t u w = 1 := by
  rw [← lifted_closed hs hw, ← funext hσ.2, ← map_value, show value t w = 1 from hw, map_one]

/-! ## Step 5: from closed words to a repair -/

/-- A homomorphism is known from its values at the generators. -/
theorem hom_unique (ht : Subgroup.closure (Set.range t) = ⊤) {σ σ' : G ⧸ N →* G}
    (h : Splits t u σ) (h' : Splits t u σ') : σ = σ' := by
  ext x
  obtain ⟨w, hw⟩ := exists_word t ht (x : G ⧸ N)
  change σ (x : G ⧸ N) = σ' (x : G ⧸ N)
  rw [← hw, map_value, map_value, funext h.2, funext h'.2]

/-- If `c` repairs `s` and `σ` is a homomorphism as in 3, then `σ(x) = c(x) s(x)`. -/
theorem hom_eq (ht : Subgroup.closure (Set.range t) = ⊤) (hs : IsSection s) {c : G ⧸ N → N}
    (hc : IsRepair s t u c) {σ : G ⧸ N →* G} (hσ : Splits t u σ) (x : G ⧸ N) :
    σ x = c x * s x := by
  obtain ⟨σ', hσ', h⟩ := hom_of_steps ht (change_isSection hs hc.1) hc.2
  rw [hom_unique ht hσ hσ', h, change]

/-- At most one `c` repairs `s`. -/
theorem repair_unique (ht : Subgroup.closure (Set.range t) = ⊤) (hs : IsSection s)
    {c c' : G ⧸ N → N} (hc : IsRepair s t u c) (hc' : IsRepair s t u c') : c = c' := by
  obtain ⟨σ, hσ, h⟩ := hom_of_steps ht (change_isSection hs hc.1) hc.2
  funext x
  ext
  exact mul_right_cancel ((h x).symm.trans (hom_eq ht hs hc' hσ x))

/-- **Step 5.** If every closed word has the total `1`, there is a repair: the product of the lifts
depends only on the value `x` of the word, and it is the new representative of `x`. -/
theorem repair_of_closed (ht : Subgroup.closure (Set.range t) = ⊤)
    (hu : ∀ j, (u j : G ⧸ N) = t j) (hs : IsSection s)
    (h : ∀ w, Closed t w → total s t u w = 1) : ∃! c, IsRepair s t u c := by
  -- two words with the same value have the same product of lifts
  have same : ∀ v w : List (J × Bool), value t v = value t w → value u v = value u w := by
    intro v w hvw
    have hc : Closed t (v ++ FreeGroup.invRev w) := by
      rw [Closed, value_append, value_invRev, hvw, mul_inv_cancel]
    have h1 := (lifted_closed (u := u) hs hc).trans (h _ hc)
    rwa [value_append, value_invRev, mul_inv_eq_one] at h1
  choose word hword using exists_word t ht
  let σ : G ⧸ N → G := fun x => value u (word x)
  have hσ : IsSection σ := by
    refine ⟨fun x => ?_, ?_⟩
    · change QuotientGroup.mk' N (value u (word x)) = x
      rw [map_value]
      simp only [QuotientGroup.mk'_apply, hu, hword]
    · exact same (word 1) [] (hword 1)
  have hstep : ∀ j x, step σ t u j x = 1 := by
    intro j x
    rw [step_eq_one_iff]
    -- continue the word of `x` by the letter `t_j`
    have := same (word (x * t j)) (word x ++ [(j, true)]) (by simp [hword, letter])
    simpa [letter] using this
  obtain ⟨c, ⟨hc, hcs⟩, -⟩ := (sections hs σ).1 hσ
  have hr : IsRepair s t u c := ⟨hc, by rw [← hcs]; exact hstep⟩
  exact ⟨c, hr, fun c' hc' => repair_unique ht hs hc' hr⟩

/-- The equivalence (c). -/
theorem equivalence (ht : Subgroup.closure (Set.range t) = ⊤) (hu : ∀ j, (u j : G ⧸ N) = t j)
    (hs : IsSection s) :
    [∃ c, IsRepair s t u c, ∀ w, Closed t w → total s t u w = 1, ∃ σ, Splits t u σ].TFAE := by
  tfae_have 1 → 3 := fun ⟨_, hc⟩ =>
    let ⟨σ, hσ, _⟩ := hom_of_steps ht (change_isSection hs hc.1) hc.2
    ⟨σ, hσ⟩
  tfae_have 3 → 2 := fun ⟨_, hσ⟩ => total_of_hom hs hσ
  tfae_have 2 → 1 := fun h => (repair_of_closed ht hu hs h).exists
  tfae_finish

/-! ## Step 6: relators are enough -/

/-- The group `H` is presented by the elements `t_j` and the relators in `R`, a set of words: it is
isomorphic to Mathlib's presented group, with `t_j` for the generator `j`. -/
def IsPresented {H : Type*} [Group H] (t : J → H) (R : Set (List (J × Bool))) : Prop :=
  ∃ e : PresentedGroup (FreeGroup.mk '' R) ≃* H, ∀ j, e (PresentedGroup.of j) = t j

/-- The generators of a presentation generate. -/
theorem IsPresented.closure {H : Type*} [Group H] {t : J → H} {R : Set (List (J × Bool))}
    (h : IsPresented t R) : Subgroup.closure (Set.range t) = ⊤ := by
  obtain ⟨e, he⟩ := h
  have : t = e.toMonoidHom ∘ PresentedGroup.of := funext fun j => (he j).symm
  rw [this, Set.range_comp, ← MonoidHom.map_closure, PresentedGroup.closure_range_of,
    ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
  exact e.surjective

/-- Every relator is a closed word. -/
theorem IsPresented.closed {R : Set (List (J × Bool))} (h : IsPresented t R)
    {r : List (J × Bool)} (hr : r ∈ R) : Closed t r := by
  obtain ⟨e, he⟩ := h
  have h1 : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk r) = 1 :=
    PresentedGroup.one_of_mem ⟨r, hr, rfl⟩
  have h2 : FreeGroup.lift t = e.toMonoidHom.comp (PresentedGroup.mk (FreeGroup.mk '' R)) := by
    ext j
    simp only [FreeGroup.lift_apply_of]
    exact (he j).symm
  rw [Closed, value_eq_lift, h2, MonoidHom.comp_apply, h1, map_one]

/-- **Step 6.** If every relator has the total `1`, there is a homomorphism as in 3, by von Dyck's
theorem. -/
theorem hom_of_relators (hu : ∀ j, (u j : G ⧸ N) = t j) (hs : IsSection s)
    {R : Set (List (J × Bool))} (hR : IsPresented t R) (h : ∀ r ∈ R, total s t u r = 1) :
    ∃ σ, Splits t u σ := by
  have hl : ∀ r ∈ FreeGroup.mk '' R, FreeGroup.lift u r = 1 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [← value_eq_lift, lifted_closed hs (hR.closed hr), h r hr]
  have ht := hR.closure
  obtain ⟨e, he⟩ := hR
  let σ : G ⧸ N →* G := (PresentedGroup.toGroup hl).comp e.symm.toMonoidHom
  have hσ : ∀ j, σ (t j) = u j := fun j => by
    change PresentedGroup.toGroup hl (e.symm (t j)) = u j
    rw [← he, MulEquiv.symm_apply_apply, PresentedGroup.toGroup.of]
  -- `π ∘ σ` and the identity agree at the generators
  have hid : (QuotientGroup.mk' N).comp σ = MonoidHom.id _ :=
    MonoidHom.eq_of_eqOn_dense ht (by
      rintro _ ⟨j, rfl⟩
      simp [hσ, hu])
  exact ⟨σ, fun x => DFunLike.congr_fun hid x, hσ⟩

/-- The first half of (d): it is enough to test the relators. -/
theorem relators (hu : ∀ j, (u j : G ⧸ N) = t j) (hs : IsSection s)
    {R : Set (List (J × Bool))} (hR : IsPresented t R) :
    (∀ w, Closed t w → total s t u w = 1) ↔ ∀ r ∈ R, total s t u r = 1 :=
  ⟨fun h _ hr => h _ (hR.closed hr), fun h =>
    let ⟨_, hσ⟩ := hom_of_relators hu hs hR h
    total_of_hom hs hσ⟩

/-- The word `t^n` with one generator. -/
def power (n : ℕ) : List (Unit × Bool) := List.replicate n ((), true)

theorem value_power {H : Type*} [Group H] (a : H) (n : ℕ) :
    value (fun _ : Unit => a) (power n) = a ^ n := by
  simp [value, power, letter]

/-- A cyclic group of finite order `n` is presented by a generator `a` and the relator `a^n`. -/
theorem cyclic_presented {H : Type*} [Group H] {a : H} (ha : ∀ x, x ∈ Subgroup.zpowers a)
    {n : ℕ} (hn : orderOf a = n) : IsPresented (fun _ : Unit => a) {power n} := by
  have hl : ∀ r ∈ FreeGroup.mk '' {power n}, FreeGroup.lift (fun _ : Unit => a) r = 1 := by
    rintro _ ⟨r, rfl, rfl⟩
    rw [← value_eq_lift, value_power, ← hn, pow_orderOf_eq_one]
  let P := PresentedGroup (FreeGroup.mk '' {power n})
  let g : P := PresentedGroup.of ()
  have hg : g ^ n = 1 := by
    have h1 : PresentedGroup.mk (FreeGroup.mk '' {power n}) (FreeGroup.mk (power n)) = 1 :=
      PresentedGroup.one_of_mem ⟨_, rfl, rfl⟩
    have h2 : (FreeGroup.mk (power n) : FreeGroup Unit) = FreeGroup.of () ^ n := by
      have := value_eq_lift (FreeGroup.of : Unit → FreeGroup Unit) (power n)
      rw [FreeGroup.lift_of_eq_id, MonoidHom.id_apply] at this
      rw [← this]
      exact value_power (FreeGroup.of () : FreeGroup Unit) n
    rw [h2, map_pow] at h1
    exact h1
  have hgen : ∀ y : P, y ∈ Subgroup.zpowers g := by
    intro y
    have h1 := PresentedGroup.closure_range_of (FreeGroup.mk '' {power n})
    have h2 : Set.range (PresentedGroup.of (rels := FreeGroup.mk '' {power n})) = {g} := by
      ext z; exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(), h.symm⟩⟩
    rw [h2, ← Subgroup.zpowers_eq_closure] at h1
    rw [h1]; trivial
  have hf : ∀ k : ℤ, PresentedGroup.toGroup hl (g ^ k) = a ^ k := fun k => by
    rw [map_zpow, PresentedGroup.toGroup.of]
  refine ⟨MulEquiv.ofBijective (PresentedGroup.toGroup hl) ⟨?_, ?_⟩, fun j => ?_⟩
  · rw [injective_iff_map_eq_one]
    intro y hy
    obtain ⟨k, rfl⟩ := hgen y
    change PresentedGroup.toGroup hl (g ^ k) = 1 at hy
    rw [hf, ← orderOf_dvd_iff_zpow_eq_one, hn] at hy
    obtain ⟨m, rfl⟩ := hy
    change g ^ ((n : ℤ) * m) = 1
    rw [zpow_mul, zpow_natCast, hg, one_zpow]
  · intro x
    obtain ⟨k, rfl⟩ := ha x
    exact ⟨g ^ k, hf k⟩
  · exact PresentedGroup.toGroup.of hl

/-- The second half of (d): over a cyclic quotient of finite order `n` with the generator `a`, the
only test for `v` over `a` is `v^n = 1`. -/
theorem cyclic {a : G ⧸ N} (ha : ∀ x, x ∈ Subgroup.zpowers a) {n : ℕ} (hn : orderOf a = n)
    {v : G} (hv : (v : G ⧸ N) = a) (hs : IsSection s) :
    (∀ w, Closed (fun _ : Unit => a) w → total s (fun _ => a) (fun _ => v) w = 1) ↔
      v ^ n = 1 := by
  have hP := cyclic_presented ha hn
  rw [relators (fun _ => hv) hs hP]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [← lifted_closed hs (hP.closed rfl), value_power]

/-! ## Step 7: the graph -/

/-- `x` is joined to `x t_j`. Since `t_j ≠ 1`, no vertex is joined to itself. -/
def graph (t : J → G ⧸ N) (h1 : ∀ j, t j ≠ 1) : SimpleGraph (G ⧸ N) where
  Adj x y := ∃ j, y = x * t j ∨ x = y * t j
  symm := ⟨fun _ _ ⟨j, h⟩ => ⟨j, h.symm⟩⟩
  loopless := ⟨fun x ⟨j, h⟩ => h1 j (by
    rcases h with h | h <;> exact mul_eq_left.1 h.symm)⟩

open scoped IsMulCommutative

/-- The step as an element of `N`, written additively. -/
def stepN (hs : IsSection s) (hu : ∀ j, (u j : G ⧸ N) = t j) (j : J) (x : G ⧸ N) : Additive N :=
  Additive.ofMul ⟨step s t u j x, step_mem hs hu j x⟩

/-- `D` has the value `d_j(x)` for the way from `x` to `x t_j`, and the inverse, which is `-d_j(x)`
in additive notation, for the way back. -/
def HasSteps (hs : IsSection s) (hu : ∀ j, (u j : G ⧸ N) = t j)
    (D : G ⧸ N → G ⧸ N → Additive N) : Prop :=
  ∀ j x, D x (x * t j) = stepN hs hu j x ∧ D (x * t j) x = -stepN hs hu j x

/-- Every ordered pair of neighbours gets exactly one value: a function `D` with these values exists,
and two such functions agree at neighbours. -/
theorem hasSteps_exists (hs : IsSection s) (hu : ∀ j, (u j : G ⧸ N) = t j) (h1 : ∀ j, t j ≠ 1)
    (h2 : ∀ j, t j ^ 2 ≠ 1) (h3 : ∀ i j, i ≠ j → t i ≠ t j ∧ t i ≠ (t j)⁻¹) :
    (∃ D, HasSteps hs hu D) ∧ ∀ D D', HasSteps hs hu D → HasSteps hs hu D' →
      ∀ x y, (graph t h1).Adj x y → D x y = D' x y := by
  classical
  have inj : ∀ (i j : J) (x : G ⧸ N), x * t i = x * t j → i = j := fun i j x h => by
    by_contra hij
    exact (h3 i j hij).1 (mul_left_cancel h)
  have no : ∀ (i j : J) (x : G ⧸ N), x ≠ x * t i * t j := fun i j x h => by
    rw [mul_assoc] at h
    have h0 : t i * t j = 1 := mul_eq_left.1 h.symm
    by_cases hij : i = j
    · subst hij
      exact h2 i (by rw [pow_two, h0])
    · exact (h3 i j hij).2 (eq_inv_of_mul_eq_one_left h0)
  refine ⟨⟨fun x y => if h : ∃ j, y = x * t j then stepN hs hu h.choose x else
    if h : ∃ j, x = y * t j then -stepN hs hu h.choose y else 0, fun j x => ⟨?_, ?_⟩⟩, ?_⟩
  · have h : ∃ i, x * t j = x * t i := ⟨j, rfl⟩
    exact (dite_eq_left h).trans
      (congrArg (stepN hs hu · x) (inj _ _ x h.choose_spec).symm)
  · have h' : ¬ ∃ i, x = x * t j * t i := fun ⟨i, hi⟩ => no j i x hi
    have h : ∃ i, x * t j = x * t i := ⟨j, rfl⟩
    exact (dite_eq_right h').trans ((dite_eq_left h).trans
      (congrArg (-stepN hs hu · x) (inj _ _ x h.choose_spec).symm))
  · rintro D D' hD hD' x y ⟨j, rfl | rfl⟩
    · rw [(hD j x).1, (hD' j x).1]
    · rw [(hD j y).2, (hD' j y).2]

section abelian
variable [IsMulCommutative N]

/-- The values are differences on the graph. -/
theorem hasSteps_isDiff (hs : IsSection s) (hu : ∀ j, (u j : G ⧸ N) = t j) (h1 : ∀ j, t j ≠ 1)
    {D : G ⧸ N → G ⧸ N → Additive N} (hD : HasSteps hs hu D) : IsDiff (graph t h1) D := by
  rintro x y ⟨j, rfl | rfl⟩
  · rw [(hD j x).1, (hD j x).2]
  · rw [(hD j y).1, (hD j y).2, neg_neg]

/-- `c` repairs `s` if and only if `c`, written additively, has the steps as its differences and the
neutral element as its value at `1`. -/
theorem repairs_iff_heights (hs : IsSection s) (hu : ∀ j, (u j : G ⧸ N) = t j)
    (h1 : ∀ j, t j ≠ 1) {D : G ⧸ N → G ⧸ N → Additive N} (hD : HasSteps hs hu D)
    (c : G ⧸ N → N) :
    IsRepair s t u c ↔ Additive.ofMul (c 1) = 0 ∧ ∀ x y, (graph t h1).Adj x y →
      D x y = Additive.ofMul (c y) - Additive.ofMul (c x) := by
  -- `c(x) + d_j(x) - c(x t_j) = 0` says that `d_j(x) = c(x t_j) - c(x)`
  have key : ∀ j x, step (change c s) t u j x = 1 ↔
      stepN hs hu j x = Additive.ofMul (c (x * t j)) - Additive.ofMul (c x) := by
    intro j x
    have e : step (change c s) t u j x = 1 ↔ Additive.ofMul (c x) + stepN hs hu j x
        - Additive.ofMul (c (x * t j)) = 0 := by
      rw [step_change, sub_eq_add_neg]
      exact (OneMemClass.coe_eq_one (x := c x * ⟨step s t u j x, step_mem hs hu j x⟩
        * (c (x * t j))⁻¹))
    rw [e, sub_eq_zero, eq_sub_iff_add_eq, add_comm]
  refine and_congr (by rfl) ⟨fun h => ?_, fun h j x => ?_⟩
  · rintro x y ⟨j, rfl | rfl⟩
    · rw [(hD j x).1, (key j x).1 (h j x)]
    · rw [(hD j y).2, (key j y).1 (h j y), neg_sub]
  · rw [key, ← (hD j x).1]
    exact h _ _ ⟨j, Or.inl rfl⟩

/-- **Step 7.** The steps come from heights if and only if they can all be made `1`: subtract the
value of the heights at the vertex `1`. -/
theorem fromHeights_iff (hs : IsSection s) (hu : ∀ j, (u j : G ⧸ N) = t j) (h1 : ∀ j, t j ≠ 1)
    {D : G ⧸ N → G ⧸ N → Additive N} (hD : HasSteps hs hu D) :
    FromHeights (graph t h1) D ↔ ∃ c, IsRepair s t u c := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨fun x => (h x - h 1).toMul, (repairs_iff_heights hs hu h1 hD _).2 ⟨?_, ?_⟩⟩
    · exact sub_self (h 1)
    · intro x y e
      rw [ofMul_toMul, ofMul_toMul, sub_sub_sub_cancel_right]
      exact hh x y e
  · rintro ⟨c, hc⟩
    exact ⟨fun x => Additive.ofMul (c x), ((repairs_iff_heights hs hu h1 hD c).1 hc).2⟩

end abelian

/-! ## The theorem -/

/-- `grp.repairs.walks.proof` proves `grp.repairs.walks`. For a normal subgroup `N` of `G`, elements
`t_j` that generate `G ⧸ N`, elements `u_j` over `t_j` and a normalised section `s`, the parts (a) to
(e) of the statement, in this order. -/
theorem walks (ht : Subgroup.closure (Set.range t) = ⊤) (hu : ∀ j, (u j : G ⧸ N) = t j)
    (hs : IsSection s) :
    -- (a)
    (∀ w, value u w = total s t u w * s (value t w) ∧
      (Closed t w → value u w = total s t u w)) ∧
    -- (b)
    ((∀ s', IsSection s' ↔ ∃! c : G ⧸ N → N, c 1 = 1 ∧ s' = change c s) ∧
      ∀ (c : G ⧸ N → N) j x,
        step (change c s) t u j x = c x * step s t u j x * (c (x * t j) : G)⁻¹) ∧
    -- (c)
    ([∃ c, IsRepair s t u c, ∀ w, Closed t w → total s t u w = 1, ∃ σ, Splits t u σ].TFAE ∧
      (∀ c c', IsRepair s t u c → IsRepair s t u c' → c = c') ∧
      (∀ σ σ', Splits t u σ → Splits t u σ' → σ = σ') ∧
      ∀ c σ, IsRepair s t u c → Splits t u σ → ∀ x, σ x = c x * s x) ∧
    -- (d)
    ((∀ R, IsPresented t R →
        ((∀ w, Closed t w → total s t u w = 1) ↔ ∀ r ∈ R, total s t u r = 1)) ∧
      ∀ (a : G ⧸ N) (v : G) (n : ℕ), 0 < n → (∀ x, x ∈ Subgroup.zpowers a) → orderOf a = n →
        (v : G ⧸ N) = a →
        ((∀ w, Closed (fun _ : Unit => a) w → total s (fun _ => a) (fun _ => v) w = 1) ↔
          v ^ n = 1)) ∧
    -- (e)
    ∀ (_ : IsMulCommutative N) (h1 : ∀ j, t j ≠ 1), (∀ j, t j ^ 2 ≠ 1) →
      (∀ i j, i ≠ j → t i ≠ t j ∧ t i ≠ (t j)⁻¹) →
      ((∃ D, HasSteps hs hu D) ∧ ∀ D D', HasSteps hs hu D → HasSteps hs hu D' →
        ∀ x y, (graph t h1).Adj x y → D x y = D' x y) ∧
      ∀ D, HasSteps hs hu D → IsDiff (graph t h1) D ∧
        (FromHeights (graph t h1) D ↔ ∃ c, IsRepair s t u c) ∧
        ∀ c : G ⧸ N → N, IsRepair s t u c ↔ Additive.ofMul (c 1) = 0 ∧
          ∀ x y, (graph t h1).Adj x y → D x y = Additive.ofMul (c y) - Additive.ofMul (c x) :=
  ⟨fun w => ⟨lifted_word hs w, lifted_closed hs⟩, ⟨sections hs, step_change⟩,
    ⟨equivalence ht hu hs, fun _ _ => repair_unique ht hs, fun _ _ => hom_unique ht,
      fun _ _ hc hσ => hom_eq ht hs hc hσ⟩,
    ⟨fun _ => relators hu hs, fun _ _ _ _ ha hn hv => cyclic ha hn hv hs⟩,
    fun _ h1 h2 h3 => ⟨hasSteps_exists hs hu h1 h2 h3, fun _ hD =>
      ⟨hasSteps_isDiff hs hu h1 hD, fromHeights_iff hs hu h1 hD,
        repairs_iff_heights hs hu h1 hD⟩⟩⟩

end Arche.Lessons.Repairs.Walks
