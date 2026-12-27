import Arche.Lessons.Next.N9Corners.Votes
import Arche.Lessons.First.W2Structures.Subdirect
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # With a majority the laws know the small pieces

Atom: `alg.corners.small-pieces.proof`. -/

namespace Arche.Lessons.Next.N9Corners.SmallPieces
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.UniversalAlgebra.Birkhoff
open Arche.Lessons.UniversalAlgebra.Malcev
open Arche.Lessons.First.W2Structures.Basic Arche.Lessons.First.W2Structures.OneClass
open Arche.Lessons.First.W2Structures.Subdirect
open SharedB Votes
universe u v
variable {σ : Signature.{u}}

/-! ## Step 1 -/

/-- The image of a congruence that contains the kernel of a surjective homomorphism. -/
def push {C B : Alg.{u,u} σ} (f : Hom C B) (hf : Function.Surjective f) (φ : Cong C)
    (h : ker f ≤ φ) : Cong B where
  rel b b' := ∃ c c', f c = b ∧ f c' = b' ∧ φ.rel c c'
  equiv := by
    refine ⟨fun b => ?_, ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := hf b
      exact ⟨c, c, rfl, rfl, φ.equiv.refl c⟩
    · rintro _ _ ⟨c, c', rfl, rfl, r⟩
      exact ⟨c', c, rfl, rfl, φ.equiv.symm r⟩
    · rintro _ _ _ ⟨c, c', rfl, rfl, r⟩ ⟨d, d', e, rfl, r'⟩
      exact ⟨c, d', rfl, rfl, φ.equiv.trans r (φ.equiv.trans (h _ _ e.symm) r')⟩
  respects s a b r := by
    choose c c' hc hc' r using r
    exact ⟨C.op s c, C.op s c', by rw [f.map_op]; simp only [hc],
      by rw [f.map_op]; simp only [hc'], φ.respects s c c' r⟩

/-- Step 1. If `θ`, the kernel of `C → B`, is `φ ∩ ψ`, it is `φ` or `ψ`: otherwise both contain the
congruence that belongs to the least one on `B` other than equality. -/
lemma kernel_irreducible {C B : Alg.{u,u} σ} (f : Hom C B) (hf : Function.Surjective f)
    (hB : Irreducible B) (φ ψ : Cong C) (e : ker f = φ ⊓ ψ) : ker f = φ ∨ ker f = ψ := by
  obtain ⟨μ, hμ, least⟩ := (irreducible_iff_least B).mp hB
  have contains (φ : Cong C) (h : ker f ≤ φ) (ne : ker f ≠ φ) :
      ∀ c c', μ.rel (f c) (f c') → φ.rel c c' := by
    intro c c' r
    have ne' : push f hf φ h ≠ eqCong B := by
      intro e
      refine ne (cong_le_antisymm h fun d d' k => ?_)
      exact (eq_eqCong_iff _).mp e _ _ ⟨d, d', rfl, rfl, k⟩
    obtain ⟨d, d', h1, h2, k⟩ := least _ ne' _ _ r
    exact φ.equiv.trans (h _ _ h1.symm) (φ.equiv.trans k (h _ _ h2))
  have le1 : ker f ≤ φ := fun a b r => ((inf_rel φ ψ a b).mp (e ▸ r)).1
  have le2 : ker f ≤ ψ := fun a b r => ((inf_rel φ ψ a b).mp (e ▸ r)).2
  by_contra n
  push Not at n
  refine hμ ((eq_eqCong_iff μ).mpr fun b b' r => ?_)
  obtain ⟨c, rfl⟩ := hf b
  obtain ⟨c', rfl⟩ := hf b'
  have : (φ ⊓ ψ).rel c c' :=
    (inf_rel _ _ _ _).mpr ⟨contains φ le1 n.1 c c' r, contains ψ le2 n.2 c c' r⟩
  rw [← e] at this
  exact this

/-! ## Step 2 -/
section
variable {A : Alg.{u,u} σ} {I : Type u} (C : Subalg (prod fun _ : I => A))

/-- `η_J`: two families agree at all places in `J`. -/
def eta (J : Set I) : Cong C.alg where
  rel c c' := ∀ i ∈ J, c.1 i = c'.1 i
  equiv := ⟨fun _ _ _ => rfl, fun h i hi => (h i hi).symm,
    fun h k i hi => (h i hi).trans (k i hi)⟩
  respects s _ _ h i hi := congrArg (A.op s) (funext fun j => h j i hi)

lemma eta_union (J K : Set I) : eta C J ⊓ eta C K = eta C (J ∪ K) := by
  refine cong_ext fun a b => (inf_rel _ _ a b).trans ?_
  constructor
  · exact fun h i hi => hi.elim (h.1 i) (h.2 i)
  · exact fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩

/-- Step 2. A set `𝒟` of subsets of `I` that contains `I` and all sets larger than a member, and
with `J ∪ K` one of `J` and `K`, contains a filter `U` to which `J` or its complement belongs for
each `J`. -/
lemma exists_filter {I : Type u} (D : Set (Set I)) (univ : Set.univ ∈ D)
    (up : ∀ J K, J ∈ D → J ⊆ K → K ∈ D) (prime : ∀ J K, J ∪ K ∈ D → J ∈ D ∨ K ∈ D) :
    ∃ U : Filter I, U.sets ⊆ D ∧ ∀ J, J ∈ U ∨ Jᶜ ∈ U := by
  -- Zorn's lemma. In Mathlib's order of filters a larger set of sets is a smaller filter.
  obtain ⟨U, hU, max⟩ : ∃ U : Filter I, U.sets ⊆ D ∧ ∀ W : Filter I, W.sets ⊆ D → W ≤ U → U ≤ W := by
    obtain ⟨U, hU⟩ := zorn_le₀ (α := (Filter I)ᵒᵈ) {U | (OrderDual.ofDual U).sets ⊆ D} (by
      intro c hc chain
      rcases c.eq_empty_or_nonempty with rfl | ne
      · refine ⟨OrderDual.toDual ⊤, ?_, by simp⟩
        intro s (hs : s ∈ (⊤ : Filter I))
        rw [Filter.mem_top.mp hs]
        exact univ
      · let F : c → Filter I := fun U => OrderDual.ofDual U.1
        have : Nonempty c := ne.to_subtype
        have dir : Directed (· ≥ ·) F := by
          intro U W
          rcases chain.total U.2 W.2 with h | h
          · exact ⟨W, h, le_refl _⟩
          · exact ⟨U, le_refl _, h⟩
        refine ⟨OrderDual.toDual (⨅ U, F U), ?_, fun U hU => iInf_le F ⟨U, hU⟩⟩
        intro s hs
        obtain ⟨U, hs⟩ := (Filter.mem_iInf_of_directed dir s).mp hs
        exact hc U.2 hs)
    exact ⟨OrderDual.ofDual U, hU.prop, fun W hW h => hU.le_of_ge (y := OrderDual.toDual W) hW h⟩
  refine ⟨U, hU, fun J => ?_⟩
  -- if `J ∉ U`, some `V ∩ J` with `V ∈ U` is not in `𝒟`
  have small (J : Set I) (hJ : J ∉ U) : ∃ V ∈ U, V ∩ J ∉ D := by
    by_contra n
    push Not at n
    refine hJ (max (U ⊓ Filter.principal J) (fun s hs => ?_) inf_le_left
      (Filter.mem_inf_of_right (Filter.mem_principal_self J)))
    have hs : s ∈ U ⊓ Filter.principal J := hs
    rw [Filter.mem_inf_principal] at hs
    exact up _ _ (n _ hs) fun i hi => hi.1 hi.2
  by_contra n
  push Not at n
  obtain ⟨V, hV, h1⟩ := small J n.1
  obtain ⟨W, hW, h2⟩ := small Jᶜ n.2
  have mem : (V ∩ W) ∩ J ∪ (V ∩ W) ∩ Jᶜ ∈ D := by
    rw [Set.inter_union_compl]
    exact hU (Filter.inter_mem hV hW)
  rcases prime _ _ mem with h | h
  · exact h1 (up _ _ h fun i hi => ⟨hi.1.1, hi.2⟩)
  · exact h2 (up _ _ h fun i hi => ⟨hi.1.2, hi.2⟩)

/-! ## Step 3 -/

/-- Step 3. For a filter as in Step 2 without the empty set, exactly one of the finitely many sets
`{i | c_i = a}` belongs to it. -/
lemma vote {I : Type u} {A : Type u} [Finite A] {U : Filter I} (h0 : ∅ ∉ U)
    (hU : ∀ J, J ∈ U ∨ Jᶜ ∈ U) (c : I → A) : ∃! a, {i | c i = a} ∈ U := by
  have disj {a b : A} (ha : {i | c i = a} ∈ U) (hb : {i | c i = b} ∈ U) : a = b := by
    by_contra ne
    refine h0 (Filter.mem_of_superset (Filter.inter_mem ha hb) ?_)
    rintro i ⟨h, k⟩
    exact ne (h.symm.trans k)
  by_cases h : ∃ a, {i | c i = a} ∈ U
  · obtain ⟨a, ha⟩ := h
    exact ⟨a, ha, fun b hb => disj hb ha⟩
  · -- otherwise all complements belong to `U`, and their intersection is empty
    exfalso
    have all (a : A) : {i | c i = a}ᶜ ∈ U := (hU _).resolve_left fun k => h ⟨a, k⟩
    refine h0 (Filter.mem_of_superset (Filter.iInter_mem.mpr all) ?_)
    exact fun i hi => Set.mem_iInter.mp hi (c i) rfl

/-- Steps 2 and 3. An irreducible image of a subalgebra `C` of a power of the finite algebra `A` is
an image of a subalgebra of `A`. -/
lemma image_of_power [Finite A] {m : Term σ Three.{u}} (hm : Majority A m) {B : Alg.{u,u} σ}
    (f : Hom C.alg B) (hf : Function.Surjective f) (hB : Irreducible B) :
    ∃ (S : Subalg A) (g : Hom S.alg B), Function.Surjective g := by
  have hC : Majority C.alg m :=
    ⟨holds_sub C (holds_prod _ fun _ => hm.1), holds_sub C (holds_prod _ fun _ => hm.2.1),
      holds_sub C (holds_prod _ fun _ => hm.2.2)⟩
  let D : Set (Set I) := {J | eta C J ≤ ker f}
  have full : Set.univ ∈ D := fun a b h => by
    obtain rfl : a = b := Subtype.ext (funext fun i => h i trivial)
    exact (ker f).equiv.refl a
  have empty : ∅ ∉ D := by
    intro h
    refine not_irreducible_of_subsingleton B (fun a b => ?_) hB
    obtain ⟨c, rfl⟩ := hf a
    obtain ⟨d, rfl⟩ := hf b
    exact h c d fun _ hi => absurd hi (Set.notMem_empty _)
  obtain ⟨U, hU, ultra⟩ := exists_filter D full (fun J K hJ hJK a b h => hJ a b fun i hi => h i (hJK hi))
    fun J K h => le_or_le hC (kernel_irreducible f hf hB) (by rw [eta_union]; exact h)
  have h0 : ∅ ∉ U := fun h => empty (hU h)
  have ex (c : C.alg) := vote h0 ultra c.1
  choose h hh uniq using ex
  let H : Hom C.alg A := ⟨h, fun s a => (uniq _ _ (by
    -- the finitely many sets on which the entries have their values `h` meet in a member of `U`
    refine Filter.mem_of_superset (Filter.iInter_mem.mpr fun j => hh (a j)) fun i hi => ?_
    exact congrArg (A.op s) (funext fun j => Set.mem_iInter.mp hi j))).symm⟩
  have kernel (c c' : C.alg) (e : h c = h c') : f c = f c' := by
    refine hU (Filter.inter_mem (hh c) (hh c')) c c' ?_
    rintro i ⟨h1, h2⟩
    exact h1.trans (e.trans h2.symm)
  -- `C → B` factors through `S = h(C)`
  refine ⟨H.range, ⟨fun y => f y.2.choose, fun s y => ?_⟩, fun b => ?_⟩
  · rw [← f.map_op]
    refine kernel _ _ ((H.range.alg.op s y).2.choose_spec.trans ?_)
    refine Eq.trans ?_ (H.map_op s _).symm
    exact congrArg (A.op s) (funext fun j => (y j).2.choose_spec.symm)
  · obtain ⟨c, rfl⟩ := hf b
    refine ⟨⟨h c, c, rfl⟩, kernel _ _ ?_⟩
    exact (⟨c, rfl⟩ : ∃ d, H d = h c).choose_spec
end

/-- Part (a), with Step 1: `B` is an image of the free algebra of `{A}` on the set `B`, which is
isomorphic to a subalgebra of a power of `A`. -/
lemma jonsson {A : Alg.{u,u} σ} [Finite A] {m : Term σ Three.{u}} (hm : Majority A m)
    {B : Alg.{u,u} σ} (hB : Irreducible B)
    (laws : ∀ t t' : Term σ ℕ, Holds A t t' → Holds B t t') :
    ∃ (S : Subalg A) (g : Hom S.alg B), Function.Surjective g := by
  let K : Alg.{u,u} σ → Prop := fun C => C = A
  have mod : Models K B B := models_all (K := K) (fun t t' h => laws t t' (h A rfl)) B
  let p : Hom (F K B) B := lift mod id
  have hp : Function.Surjective p := fun b => ⟨cls K (.var b), rfl⟩
  obtain ⟨I, A', hA', C, j, hj⟩ := embeds K B
  obtain rfl : A' = fun _ => A := funext hA'
  obtain ⟨k, hk, -⟩ := exists_inverse j hj
  exact image_of_power C hm (p.comp k) (fun b => (hp b).imp' j fun a e => by
    change p (k (j a)) = b
    rw [hk, e]) hB

lemma card_le {A B : Alg.{u,u} σ} [Finite A] (S : Subalg A) (g : Hom S.alg B)
    (hg : Function.Surjective g) : Finite B ∧ Nat.card B ≤ Nat.card A := by
  have : Finite S.alg := inferInstanceAs (Finite S.set)
  exact ⟨Finite.of_surjective g hg, (Nat.card_le_card_of_surjective g hg).trans
    (Nat.card_le_card_of_injective (Subtype.val : S.set → A) Subtype.val_injective)⟩

/-- If `B` is an image of a subalgebra of the finite algebra `A` and has as many elements, then
the subalgebra is all of `A` and the homomorphism is injective. -/
lemma iso_of_card {A B : Alg.{u,u} σ} [Finite A] (S : Subalg A) (g : Hom S.alg B)
    (hg : Function.Surjective g) (h : Nat.card A ≤ Nat.card B) : Isomorphic A B := by
  have fS : Finite S.alg := inferInstanceAs (Finite S.set)
  have : Finite B := (card_le S g hg).1
  have cS : Nat.card B ≤ Nat.card S.alg := Nat.card_le_card_of_surjective g hg
  have all : S.set = Set.univ := by
    refine Set.eq_univ_of_forall fun a => ?_
    have inj : Function.Injective (Subtype.val : S.set → A) := Subtype.val_injective
    obtain ⟨y, rfl⟩ := (inj.bijective_of_nat_card_le (h.trans cS)).2 a
    exact y.2
  let i : Hom A S.alg := ⟨fun a => ⟨a, all ▸ trivial⟩, fun _ _ => rfl⟩
  have sur : Function.Surjective (g.comp i) := fun b => by
    obtain ⟨y, rfl⟩ := hg b
    exact ⟨y.1, rfl⟩
  exact ⟨g.comp i, sur.bijective_of_nat_card_le h⟩

/-- `alg.corners.small-pieces.proof`. Let `A` be a finite algebra with a majority term. (a) A
subdirectly irreducible algebra `B` in which the identities of `A` hold is an image of a subalgebra
of `A`; so it has at most as many elements. (b) If `B` is finite, both are subdirectly irreducible
and satisfy the same identities, they are isomorphic. -/
theorem small_pieces (A : Alg.{u,u} σ) [Finite A] (m : Term σ Three.{u}) (hm : Majority A m) :
    (∀ B : Alg.{u,u} σ, Irreducible B → (∀ t t' : Term σ ℕ, Holds A t t' → Holds B t t') →
      (∃ (S : Subalg A) (g : Hom S.alg B), Function.Surjective g) ∧
        Finite B ∧ Nat.card B ≤ Nat.card A) ∧
    ∀ B : Alg.{u,u} σ, Finite B → Irreducible A → Irreducible B →
      (∀ t t' : Term σ ℕ, Holds A t t' ↔ Holds B t t') → Isomorphic A B := by
  refine ⟨fun B hB laws => ?_, fun B _ hA hB laws => ?_⟩
  · obtain ⟨S, g, hg⟩ := jonsson hm hB laws
    exact ⟨⟨S, g, hg⟩, card_le S g hg⟩
  · -- Step 4
    have mB : Majority B m := by
      have all := models_all (K := fun C => C = A) (A := B)
        (fun t t' h => (laws t t').mp (h A rfl)) Two
      exact ⟨all _ _ fun _ e => e ▸ hm.1, all _ _ fun _ e => e ▸ hm.2.1,
        all _ _ fun _ e => e ▸ hm.2.2⟩
    obtain ⟨S, g, hg⟩ := jonsson hm hB fun t t' => (laws t t').mp
    obtain ⟨S', g', hg'⟩ := jonsson mB hA fun t t' => (laws t t').mpr
    exact iso_of_card S g hg (card_le S' g' hg').2

end Arche.Lessons.Next.N9Corners.SmallPieces
