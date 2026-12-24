import Arche.Lessons.TreeActions.Structure
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Group.Action.Sigma

/-! grp.trees.kurosh.proof. -/
namespace Arche.Lessons.TreeActions.Kurosh
open MulAction Graphs SGraph Monoid
open scoped Classical Pointwise

universe u v
variable {ι : Type u} {A : ι → Type v} [∀ i, Group (A i)]

/-! ### Step 1: the tree -/
/-- The factor `A_i` in the free product `P`. -/
abbrev fac (i : ι) : Subgroup (CoprodI A) := (CoprodI.of : A i →* CoprodI A).range

/-- The vertices are the elements `x` and the cosets `xA_i`. -/
abbrev Vert (A : ι → Type v) [∀ i, Group (A i)] := CoprodI A ⊕ Σ i, CoprodI A ⧸ fac (A := A) i

/-- `((x, i), false)` leads from `x` to `xA_i`, and `((x, i), true)` is the reverse edge. -/
structure Edge (A : ι → Type v) [∀ i, Group (A i)] where
  x : CoprodI A
  i : ι
  b : Bool

/-- The graph `X`. -/
def X (A : ι → Type v) [∀ i, Group (A i)] : SGraph (Vert A) (Edge A) where
  o e := if e.b then .inr ⟨e.i, e.x⟩ else .inl e.x
  rev e := ⟨e.x, e.i, !e.b⟩
  rev_rev e := by simp
  rev_ne e h := by simpa using congrArg Edge.b h

lemma o_false (x : CoprodI A) (i) : (X A).o ⟨x, i, false⟩ = .inl x := rfl
lemma o_true (x : CoprodI A) (i) : (X A).o ⟨x, i, true⟩ = .inr ⟨i, x⟩ := rfl
lemma t_false (x : CoprodI A) (i) : (X A).t ⟨x, i, false⟩ = .inr ⟨i, x⟩ := rfl
lemma t_true (x : CoprodI A) (i) : (X A).t ⟨x, i, true⟩ = .inl x := rfl

lemma coset_eq {i i' : ι} {x x' : CoprodI A} :
    (.inr ⟨i', x'⟩ : Vert A) = .inr ⟨i, x⟩ ↔ i' = i ∧ ∃ a : A i, x' = x * CoprodI.of a := by
  constructor
  · intro h
    have h := Sum.inr_injective h
    obtain rfl : i' = i := congrArg Sigma.fst h
    have h : (x' : CoprodI A ⧸ fac (A := A) i') = x := by simpa using h
    obtain ⟨a, ha⟩ := QuotientGroup.eq.mp h.symm
    exact ⟨rfl, a, by rw [ha]; group⟩
  · rintro ⟨rfl, a, rfl⟩
    have : ((x * CoprodI.of a : CoprodI A) : CoprodI A ⧸ fac (A := A) i') = x :=
      (QuotientGroup.eq.mpr (MonoidHom.mem_range.mpr ⟨a, by group⟩)).symm
    rw [this]

/-- The graph is connected, because the factors generate `P`. -/
lemma connected (u v : Vert A) : ∃ l, (X A).IsPath u l v := by
  have symm {u v} (h : ∃ l, (X A).IsPath u l v) : ∃ l, (X A).IsPath v l u :=
    h.imp' _ fun l hl => isPath_reverse l u v hl
  have trans {u v w} (h : ∃ l, (X A).IsPath u l v) (h' : ∃ l, (X A).IsPath v l w) :
      ∃ l, (X A).IsPath u l w := by
    obtain ⟨l, hl⟩ := h; obtain ⟨l', hl'⟩ := h'
    exact ⟨l ++ l', isPath_append.mpr ⟨v, hl, hl'⟩⟩
  have elt (y : CoprodI A) : ∀ x, ∃ l, (X A).IsPath (.inl x) l (.inl (x * y)) := by
    induction y using CoprodI.induction_on with
    | one => intro x; exact ⟨[], by rw [mul_one]; rfl⟩
    | of i a =>
      -- `x` and `xa` are joined through `xA_i`
      intro x
      refine ⟨[⟨x, i, false⟩, ⟨x * CoprodI.of a, i, true⟩], rfl, ?_, rfl⟩
      exact coset_eq.mpr ⟨rfl, a, rfl⟩
    | mul y y' h h' => intro x; rw [← mul_assoc]; exact trans (h x) (h' _)
  have all (u : Vert A) : ∃ l, (X A).IsPath (.inl 1) l u := by
    rcases u with x | ⟨i, x⟩
    · simpa using elt x 1
    · induction x using QuotientGroup.induction_on with | _ x => ?_
      exact trans (v := .inl x) (by simpa using elt x 1) ⟨[⟨x, i, false⟩], rfl, rfl⟩
  exact trans (symm (all u)) (all v)

/-- A path without turning back from `x` to `y` gives a reduced sequence with the product `x⁻¹y`. -/
lemma reduced_word (n : ℕ) : ∀ (l : List (Edge A)) (x y : CoprodI A), l.length ≤ n →
    (X A).IsPath (.inl x) l (.inl y) → (X A).Reduced l →
    ∃ w : CoprodI.Word A, x * w.prod = y ∧ w.fstIdx = l.head?.map Edge.i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l x y hn hp hr
    rcases l with _ | ⟨⟨x₁, i, _ | _⟩, _ | ⟨⟨x₂, i₂, _ | _⟩, l⟩⟩
    · obtain rfl : x = y := Sum.inl_injective hp
      exact ⟨CoprodI.Word.empty, by simp, rfl⟩
    · exact absurd hp.2 (by rw [t_false]; exact Sum.inr_ne_inl)
    · exact absurd hp.2.1 (by rw [t_false, o_false]; exact Sum.inl_ne_inr)
    · obtain ⟨h1, h2, hp⟩ := hp
      obtain rfl : x₁ = x := Sum.inl_injective h1
      rw [o_true, t_false] at h2
      obtain ⟨rfl, a, rfl⟩ := coset_eq.mp h2
      obtain ⟨h3, hr⟩ := List.isChain_cons_cons.mp hr
      have ha : a ≠ 1 := by
        rintro rfl; exact h3 (by simp [X])
      simp only [List.length_cons] at hn
      obtain ⟨w, hw, hi⟩ := ih l.length (by omega) l _ y le_rfl hp (List.isChain_cons.mp hr).2
      have hne : w.fstIdx ≠ some i₂ := by
        rw [hi]
        rcases l with _ | ⟨⟨x₃, i₃, b⟩, l⟩
        · simp
        · obtain rfl : b = false := by
            have := hp.1
            cases b
            · rfl
            · exact absurd this Sum.inr_ne_inl
          obtain rfl : x₃ = _ := Sum.inl_injective hp.1
          have := (List.isChain_cons_cons.mp hr).1
          simpa [X, t_true] using this
      exact ⟨CoprodI.Word.cons a w hne ha, by
        rw [CoprodI.Word.prod_cons, ← mul_assoc]; exact hw,
        by simp [CoprodI.Word.fstIdx_cons]⟩
    · exact absurd hp.1 Sum.inr_ne_inl
    · exact absurd hp.1 Sum.inr_ne_inl
    · exact absurd hp.1 Sum.inr_ne_inl

/-- Step 1. `X` is a tree. -/
theorem isTree (A : ι → Type v) [∀ i, Group (A i)] : (X A).IsTree := by
  -- a closed path that begins at an element contradicts the normal form theorem
  have elt (x : CoprodI A) (l) (hp : (X A).IsPath (.inl x) l (.inl x)) (hr : (X A).Reduced l) :
      l = [] := by
    obtain ⟨w, hw, hi⟩ := reduced_word l.length l x x le_rfl hp hr
    have hw : w.prod = 1 := by simpa using hw
    have : w = CoprodI.Word.empty := CoprodI.Word.equiv.symm.injective hw
    rw [this] at hi
    rcases l with _ | ⟨e, l⟩
    · rfl
    · simp [CoprodI.Word.fstIdx, CoprodI.Word.empty] at hi
  refine ⟨⟨.inl 1, trivial⟩, fun u _ v _ => ?_, ?_⟩
  · obtain ⟨l, hl⟩ := connected u v
    exact ⟨l, fun _ _ => trivial, hl⟩
  rintro (x | c) l hl _ hp hr
  · exact hl (elt x l hp hr)
  -- a closed path that begins at a coset is rotated by one edge
  rcases l with _ | ⟨⟨x, i, b⟩, l⟩
  · exact hl rfl
  obtain rfl : b = true := by
    cases b
    · exact absurd hp.1 Sum.inl_ne_inr
    · rfl
  obtain ⟨h1, hp⟩ := hp
  rw [t_true] at hp
  rcases List.eq_nil_or_concat l with rfl | ⟨l', f, rfl⟩
  · exact absurd hp Sum.inl_ne_inr
  rw [List.concat_eq_append] at hp hr
  obtain ⟨h2, h3⟩ := List.isChain_cons.mp hr
  by_cases hf : f = ⟨x, i, false⟩
  · subst hf
    obtain ⟨w, hw, h4, -⟩ := isPath_append.mp hp
    rw [o_false] at h4
    subst h4
    obtain rfl := elt x l' hw (List.isChain_append.mp h3).1
    exact h2 ⟨x, i, false⟩ (by simp) rfl
  · have := elt x (l' ++ [f] ++ [⟨x, i, true⟩])
      (isPath_append.mpr ⟨.inr c, hp, (show (X A).IsPath _ [⟨x, i, true⟩] _ from ⟨h1, rfl⟩)⟩) (List.isChain_append.mpr
        ⟨h3, List.isChain_singleton _, by
          simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
            Option.mem_some_iff, List.head?_cons, forall_eq']
          intro h
          apply hf
          rw [← (X A).rev_rev f, ← h]; rfl⟩)
    simp at this

/-! ### Step 2: the action -/
variable (H : Subgroup (CoprodI A))

instance : MulAction H (Edge A) where
  smul h e := ⟨h * e.x, e.i, e.b⟩
  one_smul e := by change Edge.mk _ _ _ = e; simp
  mul_smul g h e := by
    change Edge.mk (((g * h : H) : CoprodI A) * e.x) _ _ =
      Edge.mk ((g : CoprodI A) * ((h : CoprodI A) * e.x)) _ _
    rw [Subgroup.coe_mul, mul_assoc]; rfl

/-- `H` acts by multiplication from the left, and no edge is reversed. -/
lemma acts : Acts H (X A) where
  o_smul h := by rintro ⟨x, i, _ | _⟩ <;> rfl
  rev_smul h e := rfl
  no_inversion h e he := by
    have : e.b = !e.b := congrArg Edge.b he
    simp at this

lemma stab_elt {x : CoprodI A} {h : H} (hx : h • (.inl x : Vert A) = .inl x) : h = 1 := by
  have : (h : CoprodI A) * x = x := Sum.inl_injective hx
  exact Subtype.ext (by simpa using this)

/-- The group `H ∩ xA_ix⁻¹` as a subgroup of `H`. -/
def conjFac (i : ι) (x : CoprodI A) : Subgroup H :=
  ((fac i).map (MulAut.conj x).toMonoidHom).subgroupOf H

lemma stab_coset (i : ι) (x : CoprodI A) :
    stabilizer H (.inr ⟨i, x⟩ : Vert A) = conjFac H i x := by
  ext h
  have : h • (.inr ⟨i, x⟩ : Vert A) = .inr ⟨i, ((h * x : CoprodI A) : _)⟩ := rfl
  rw [mem_stabilizer_iff, this, coset_eq, conjFac, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · rintro ⟨-, a, ha⟩
    exact ⟨_, ⟨a, rfl⟩, by
      change x * CoprodI.of a * x⁻¹ = h
      rw [← ha]; group⟩
  · rintro ⟨_, ⟨a, rfl⟩, ha⟩
    refine ⟨rfl, a, ?_⟩
    rw [← ha]
    change x * CoprodI.of a * x⁻¹ * x = _
    group

/-- Trivial factors can be left out. -/
lemma leave_out {G I K B : Type*} [Group G] (S : I → Subgroup G) (κ : K → I)
    (hκ : Function.Injective κ) (hS : ∀ i, i ∉ Set.range κ → S i = ⊥) {f : B → G}
    (h : Function.Bijective (Monoid.Coprod.lift (CoprodI.lift fun i => (S i).subtype)
      (FreeGroup.lift f))) :
    Function.Bijective (Monoid.Coprod.lift (CoprodI.lift fun k => (S (κ k)).subtype)
      (FreeGroup.lift f)) := by
  let θ : Monoid.Coprod (CoprodI fun k => S (κ k)) (FreeGroup B) →*
      Monoid.Coprod (CoprodI fun i => S i) (FreeGroup B) :=
    Monoid.Coprod.map (CoprodI.lift fun k => CoprodI.of (M := fun i => S i) (i := κ k)) (.id _)
  let r (i : I) : S i →* CoprodI fun k => S (κ k) := if h : ∃ k, κ k = i then
    (CoprodI.of (M := fun k => S (κ k)) (i := h.choose)).comp
      (Subgroup.inclusion (by rw [h.choose_spec])) else 1
  have hr (k) : r (κ k) = CoprodI.of (M := fun k => S (κ k)) := by
    have h : ∃ k', κ k' = κ k := ⟨k, rfl⟩
    have e : h.choose = k := hκ h.choose_spec
    simp only [r, dite_eq_left h]
    have gen (k') (hk : k' = k) (hle : S (κ k) ≤ S (κ k')) :
        (CoprodI.of (M := fun k => S (κ k)) (i := k')).comp (Subgroup.inclusion hle) =
          CoprodI.of (M := fun k => S (κ k)) := by
      subst hk; rfl
    exact gen _ e _
  have hθ : Function.Bijective θ := by
    constructor
    · refine Function.LeftInverse.injective (g := Monoid.Coprod.map (CoprodI.lift r) (.id _))
        fun x => ?_
      refine DFunLike.congr_fun (f := (Monoid.Coprod.map (CoprodI.lift r) (.id _)).comp θ)
        (g := MonoidHom.id _) ?_ x
      refine Monoid.Coprod.hom_ext (CoprodI.ext_hom _ _ fun k => MonoidHom.ext fun a => ?_)
        (FreeGroup.ext_hom _ _ fun e => ?_)
      · simp [θ, hr]
      · simp [θ]
    · intro x
      change x ∈ MonoidHom.mrange θ
      induction x using Monoid.Coprod.induction_on with
      | inl x =>
        induction x using CoprodI.induction_on with
        | one => rw [map_one]; exact one_mem _
        | of i a =>
          by_cases h : i ∈ Set.range κ
          · obtain ⟨k, rfl⟩ := h
            exact ⟨Monoid.Coprod.inl (CoprodI.of (M := fun k => S (κ k)) a), by simp [θ]⟩
          · obtain rfl : a = 1 := Subtype.ext (by simpa [hS i h] using a.2)
            rw [map_one, map_one]; exact one_mem _
        | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
      | inr x => exact ⟨Monoid.Coprod.inr x, by simp [θ]⟩
      | mul x y hx hy => exact mul_mem hx hy
  have key : Monoid.Coprod.lift (CoprodI.lift fun k => (S (κ k)).subtype) (FreeGroup.lift f) =
      (Monoid.Coprod.lift (CoprodI.lift fun i => (S i).subtype) (FreeGroup.lift f)).comp θ := by
    refine Monoid.Coprod.hom_ext (CoprodI.ext_hom _ _ fun k => MonoidHom.ext fun a => ?_)
        (FreeGroup.ext_hom _ _ fun e => ?_)
    · simp [θ]
    · simp [θ]
  rw [key]
  exact h.comp hθ

/-- Step 2. `H` is the free product of a free group and of groups `H ∩ xA_ix⁻¹`, with one `x` for
each double coset `HxA_i`. -/
theorem decomposition : ∃ (K B : Type (max u v)) (i : K → ι) (x : K → CoprodI A) (f : B → H),
    (∀ i₀ y, ∃! k, i k = i₀ ∧ y ∈ DoubleCoset.doubleCoset (x k) H (fac (A := A) i₀)) ∧
    Function.Bijective (Monoid.Coprod.lift
      (CoprodI.lift fun k => (conjFac H (i k) (x k)).subtype) (FreeGroup.lift f)) := by
  obtain ⟨j, B, f, hj, hb⟩ := Structure.trivialEdges (acts H) (isTree A) (by
    intro e h he
    have : (h : CoprodI A) * e.x = e.x := congrArg Edge.x he
    exact Subtype.ext (by simpa using this))
  -- the vertices over which a coset was chosen
  let K := {v : Orb H (Vert A) // ∃ i x, j v = .inr ⟨i, (x : CoprodI A)⟩}
  choose i x hx using fun k : K => k.2
  refine ⟨K, B, i, x, f, fun i₀ y => ?_, ?_⟩
  · -- one representative for each double coset
    have iff (k : K) : (i k = i₀ ∧ y ∈ DoubleCoset.doubleCoset (x k) H (fac (A := A) i₀)) ↔
        k.1 = orb H (.inr ⟨i₀, y⟩) := by
      rw [← hj k.1, hx, orb_eq, DoubleCoset.mem_doubleCoset]
      constructor
      · rintro ⟨rfl, h, hh, _, ⟨a, rfl⟩, rfl⟩
        refine ⟨⟨h, hh⟩⁻¹, coset_eq.mpr ⟨rfl, a, ?_⟩⟩
        change h⁻¹ * _ = _
        group
      · rintro ⟨h, hh⟩
        obtain ⟨h1, a, ha⟩ := coset_eq.mp hh
        have ha : (h : CoprodI A) * y = x k * CoprodI.of a := ha
        refine ⟨h1.symm, _, (h⁻¹).2, ?_⟩
        subst h1
        refine ⟨_, ⟨a, rfl⟩, ?_⟩
        rw [mul_assoc, ← ha]; simp
    have hv : ∃ i x, j (orb H (.inr ⟨i₀, y⟩)) = .inr ⟨i, (x : CoprodI A)⟩ := by
      obtain ⟨h, hh⟩ := orb_eq.mp (hj (orb H (.inr ⟨i₀, y⟩ : Vert A)))
      exact ⟨i₀, h * y, hh.symm⟩
    exact ⟨⟨_, hv⟩, (iff _).mpr rfl, fun k hk => Subtype.ext ((iff k).mp hk)⟩
  · have := leave_out (fun v => stabilizer H (j v)) (fun k : K => k.1) Subtype.val_injective
      (fun v hv => ?_) hb
    · have e : (fun k => conjFac H (i k) (x k)) = fun k : K => stabilizer H (j k.1) :=
        funext fun k => by rw [hx, stab_coset]
      have gen (S S' : K → Subgroup H) (h : S = S') (hb : Function.Bijective (Monoid.Coprod.lift
          (CoprodI.lift fun k => (S' k).subtype) (FreeGroup.lift f))) : Function.Bijective
          (Monoid.Coprod.lift (CoprodI.lift fun k => (S k).subtype) (FreeGroup.lift f)) := by
        subst h; exact hb
      exact gen _ _ e this
    · -- the stabiliser of an element is trivial
      rcases hjv : j v with y | ⟨i, y⟩
      · exact (Subgroup.eq_bot_iff_forall _).mpr fun h hh => stab_elt H (hh : h • _ = _)
      · induction y using QuotientGroup.induction_on with | _ y => ?_
        exact absurd ⟨⟨v, i, y, hjv⟩, rfl⟩ hv

/-- A subgroup that contains no conjugate of an element different from `1` of a factor is free. -/
theorem free (h : ∀ i x (a : A i), x * CoprodI.of a * x⁻¹ ∈ H → a = 1) : IsFreeGroup H := by
  refine Structure.free (acts H) (isTree A) ?_
  rintro (x | ⟨i, x⟩) g hg
  · exact stab_elt H hg
  · induction x using QuotientGroup.induction_on with | _ x => ?_
    have : g ∈ conjFac H i x := by rw [← stab_coset]; exact hg
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := this
    have ha : x * CoprodI.of a * x⁻¹ = g := ha
    obtain rfl := h i x a (ha ▸ g.2)
    exact Subtype.ext (by rw [← ha]; simp)

/-- The kernel of `A * B → A × B` is free. -/
theorem kernel_free (M N : Type u) [Group M] [Group N] :
    IsFreeGroup (Monoid.Coprod.toProd : Monoid.Coprod M N →* M × N).ker := by
  let C : Bool → Type u := fun b => cond b M N
  let _ : ∀ b, Group (C b) := fun b => by cases b <;> (dsimp only [C, cond]; infer_instance)
  let c : Monoid.Coprod M N →* CoprodI C := Monoid.Coprod.lift
    (CoprodI.of (M := C) (i := true)) (CoprodI.of (M := C) (i := false))
  let d : CoprodI C →* Monoid.Coprod M N := CoprodI.lift fun b => match b with
    | true => (Monoid.Coprod.inl : M →* Monoid.Coprod M N)
    | false => (Monoid.Coprod.inr : N →* Monoid.Coprod M N)
  have hd1 (a : M) : d (CoprodI.of (M := C) (i := true) a) = Monoid.Coprod.inl a :=
    CoprodI.lift_of _ _
  have hd2 (a : N) : d (CoprodI.of (M := C) (i := false) a) = Monoid.Coprod.inr a :=
    CoprodI.lift_of _ _
  have hc : Function.LeftInverse d c := fun x => by
    refine DFunLike.congr_fun (f := d.comp c) (g := MonoidHom.id _) ?_ x
    refine Monoid.Coprod.hom_ext (MonoidHom.ext fun a => ?_) (MonoidHom.ext fun a => ?_)
    · simpa [c] using hd1 a
    · simpa [c] using hd2 a
  set H := (Monoid.Coprod.toProd : Monoid.Coprod M N →* M × N).ker
  have : IsFreeGroup (H.map c) := by
    refine free _ fun b x a ha => ?_
    obtain ⟨y, hy, e⟩ := ha
    have hy : Monoid.Coprod.toProd y = 1 := hy
    rw [← hc y, e] at hy
    simp only [map_mul, map_inv, mul_inv_eq_one, mul_eq_left] at hy
    cases b
    · rw [hd2] at hy; simpa using hy
    · rw [hd1] at hy; simpa using hy
  exact IsFreeGroup.ofMulEquiv (H.equivMapOfInjective c hc.injective).symm

/-- grp.trees.kurosh.proof. Let `H` be a subgroup of the free product `P` of the groups `A_i`. Then
`H` is the free product of a free group and of groups `H ∩ xA_ix⁻¹`, and for each `i` one `x` is
taken from each double coset `HxA_i`. If `H` contains no conjugate of an element different from `1`
of a factor, `H` is free. The kernel of `A * B → A × B` is free. -/
theorem kurosh :
    (∀ H : Subgroup (CoprodI A),
      ∃ (K B : Type (max u v)) (i : K → ι) (x : K → CoprodI A) (f : B → H),
        (∀ i₀ y, ∃! k, i k = i₀ ∧ y ∈ DoubleCoset.doubleCoset (x k) H (fac (A := A) i₀)) ∧
        Function.Bijective (Monoid.Coprod.lift
          (CoprodI.lift fun k => (conjFac H (i k) (x k)).subtype) (FreeGroup.lift f))) ∧
    (∀ H : Subgroup (CoprodI A),
      (∀ i x (a : A i), x * CoprodI.of a * x⁻¹ ∈ H → a = 1) → IsFreeGroup H) ∧
    ∀ (M N : Type u) [Group M] [Group N],
      IsFreeGroup (Monoid.Coprod.toProd : Monoid.Coprod M N →* M × N).ker :=
  ⟨decomposition, free, kernel_free⟩

end Arche.Lessons.TreeActions.Kurosh
