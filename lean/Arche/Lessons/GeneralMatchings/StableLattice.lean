import Arche.Lessons.Matchings.Stable
import Mathlib.Tactic

namespace Arche.Lessons.GeneralMatchings.StableLattice
open Arche.Lessons.Matchings.Stable
-- As in the certificate of comb.order.stable, both sides are labelled by one finite type `I`.
-- `p a b` is the rank of the place `b` for the applicant `a`, and larger ranks are better.
variable {I : Type*} (p q : I → I → ℕ)

/-- The place that `a` prefers among `f a` and `g a`. -/
def better (f g : I → I) (a : I) : I := if p a (g a) ≤ p a (f a) then f a else g a

/-- The other one of the two places. -/
def worse (f g : I → I) (a : I) : I := if p a (g a) ≤ p a (f a) then g a else f a

variable {p q}

/-- Step 1. -/
lemma opposite {f g : Equiv.Perm I} (hg : IsStable p q g)
    {a : I} (h : p a (g a) < p a (f a)) : q (f a) a < q (f a) (g.symm (f a)) := by
  have ne : g.symm (f a) ≠ a := fun e => by
    rw [Equiv.symm_apply_eq] at e
    rw [e] at h
    exact lt_irrefl _ h
  exact hg a (f a) h

/-- The definition of a stable bijection is symmetric in the two sides. -/
lemma exchange (hp : ∀ a, Function.Injective (p a))
    {f : Equiv.Perm I} (h : IsStable p q f) : IsStable q p f.symm := by
  intro b a lt
  rw [f.symm_symm]
  by_contra! le
  rcases le.eq_or_lt with e | l
  · have : f a = b := hp a e
    rw [← this, f.symm_apply_apply] at lt
    exact lt_irrefl _ lt
  · exact lt.asymm (h a b l)

lemma better_cases (hp : ∀ a, Function.Injective (p a)) (f g : I → I) (a : I) :
    (better p f g a = f a ∧ worse p f g a = g a ∧ (f a = g a ∨ p a (g a) < p a (f a))) ∨
    (better p f g a = g a ∧ worse p f g a = f a ∧ p a (f a) < p a (g a)) := by
  unfold better worse
  split_ifs with h
  · refine .inl ⟨rfl, rfl, ?_⟩
    rcases h.eq_or_lt with e | l
    · exact .inl (hp a e).symm
    · exact .inr l
  · exact .inr ⟨rfl, rfl, not_le.mp h⟩

variable [Finite I]

/-- Step 2. -/
lemma join_stable (hp : ∀ a, Function.Injective (p a))
    {f g : Equiv.Perm I} (hf : IsStable p q f) (hg : IsStable p q g) :
    ∃ h : Equiv.Perm I, IsStable p q h ∧ ∀ a, h a = better p f g a := by
  -- One value comes from `f` and the other one from `g`.
  have clash (a a' : I) (ne : a ≠ a') (ha : better p f g a = f a)
      (ha' : better p f g a' = g a') (e : f a = g a') : False := by
    have n1 : g a ≠ f a := fun q => ne (g.injective (q.trans e))
    have n2 : f a' ≠ g a' := fun q => ne (f.injective (e.trans q.symm))
    have l1 : p a (g a) < p a (f a) := by
      rcases better_cases hp f g a with ⟨-, -, q | q⟩ | ⟨q, -⟩
      · exact (n1 q.symm).elim
      · exact q
      · exact (n1 (q.symm.trans ha)).elim
    have l2 : p a' (f a') < p a' (g a') := by
      rcases better_cases hp f g a' with ⟨q, -⟩ | ⟨-, -, q⟩
      · exact (n2 (q.symm.trans ha')).elim
      · exact q
    have o1 := opposite hg l1
    have o2 := opposite hf l2
    rw [e, g.symm_apply_apply] at o1
    rw [← e, f.symm_apply_apply, e] at o2
    exact o1.asymm o2
  have inj : Function.Injective (better p f g) := by
    intro a a' e
    by_contra ne
    rcases better_cases hp f g a with ⟨u, -⟩ | ⟨u, -⟩ <;>
      rcases better_cases hp f g a' with ⟨v, -⟩ | ⟨v, -⟩
    · exact ne (f.injective (u.symm.trans (e.trans v)))
    · exact clash a a' ne u v (u.symm.trans (e.trans v))
    · exact clash a' a (Ne.symm ne) v u (v.symm.trans (e.symm.trans u))
    · exact ne (g.injective (u.symm.trans (e.trans v)))
  let h := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  have hh (a) : h a = better p f g a := rfl
  refine ⟨h, ?_, hh⟩
  intro a b lt
  obtain ⟨a', rfl⟩ := h.surjective b
  rw [h.symm_apply_apply]
  have lf : p a (f a) < p a (h a') ∧ p a (g a) < p a (h a') := by
    rcases better_cases hp f g a with ⟨u, -, v | v⟩ | ⟨u, -, v⟩ <;> rw [hh a, u] at lt
    · exact ⟨lt, v ▸ lt⟩
    · exact ⟨lt, v.trans lt⟩
    · exact ⟨v.trans lt, lt⟩
  rcases better_cases hp f g a' with ⟨u, -⟩ | ⟨u, -⟩ <;> rw [← hh a'] at u
  · have := hf a _ lf.1
    rwa [u, f.symm_apply_apply, ← u] at this
  · have := hg a _ lf.2
    rwa [u, g.symm_apply_apply, ← u] at this

/-- Step 3. -/
lemma meet_stable (hp : ∀ a, Function.Injective (p a)) (hq : ∀ b, Function.Injective (q b))
    {f g : Equiv.Perm I} (hf : IsStable p q f) (hg : IsStable p q g) :
    ∃ h : Equiv.Perm I, IsStable p q h ∧ ∀ a, h a = worse p f g a := by
  obtain ⟨k, hk, val⟩ := join_stable hq (exchange hp hf) (exchange hp hg)
  refine ⟨k.symm, by simpa using exchange hq hk, fun a => ?_⟩
  obtain ⟨b, rfl⟩ := k.surjective a
  rw [k.symm_apply_apply]
  rcases better_cases hq f.symm g.symm b with ⟨u, -, v⟩ | ⟨u, -, v⟩ <;> rw [← val b] at u
  · have fa : f (k b) = b := by rw [u, f.apply_symm_apply]
    rcases v with v | v
    · have ga : g (k b) = b := by rw [u, v, g.apply_symm_apply]
      simp [worse, fa, ga]
    · have o := opposite (p := q) (q := p) (exchange hp hg) v
      rw [← u, g.symm_symm] at o
      simp [worse, fa, o.not_ge]
  · have ga : g (k b) = b := by rw [u, g.apply_symm_apply]
    have o := opposite (p := q) (q := p) (exchange hp hf) v
    rw [← u, f.symm_symm] at o
    simp [worse, ga, o.le]

/-- The stable bijections. -/
def Stab (p q : I → I → ℕ) := {f : Equiv.Perm I // IsStable p q f}

/-- `f ≥ g`: no applicant prefers `g a` to `f a`. -/
def Above (f g : Stab p q) : Prop := ∀ a, ¬ p a (f.1 a) < p a (g.1 a)

omit [Finite I] in
lemma ext_rank (hp : ∀ a, Function.Injective (p a)) {f g : Stab p q}
    (h : ∀ a, p a (f.1 a) = p a (g.1 a)) : f = g :=
  Subtype.ext (Equiv.ext fun a => hp a (h a))

omit [Finite I] in
lemma rank_better (f g : I → I) (a : I) : p a (better p f g a) = max (p a (f a)) (p a (g a)) := by
  unfold better
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (not_le.mp h).le).symm

omit [Finite I] in
lemma rank_worse (f g : I → I) (a : I) : p a (worse p f g a) = min (p a (f a)) (p a (g a)) := by
  unfold worse
  split_ifs with h
  · exact (min_eq_right h).symm
  · exact (min_eq_left (not_le.mp h).le).symm

/-- Step 4. The distributive lattice of the stable bijections. -/
@[instance_reducible] noncomputable def lattice (hp : ∀ a, Function.Injective (p a))
    (hq : ∀ b, Function.Injective (q b)) : DistribLattice (Stab p q) :=
  let sup (f g : Stab p q) : Stab p q :=
    ⟨(join_stable hp f.2 g.2).choose, (join_stable hp f.2 g.2).choose_spec.1⟩
  let inf (f g : Stab p q) : Stab p q :=
    ⟨(meet_stable hp hq f.2 g.2).choose, (meet_stable hp hq f.2 g.2).choose_spec.1⟩
  have hsup (f g : Stab p q) (a) : p a ((sup f g).1 a) = max (p a (f.1 a)) (p a (g.1 a)) := by
    rw [← rank_better f.1 g.1 a]
    exact congrArg _ ((join_stable hp f.2 g.2).choose_spec.2 a)
  have hinf (f g : Stab p q) (a) : p a ((inf f g).1 a) = min (p a (f.1 a)) (p a (g.1 a)) := by
    rw [← rank_worse f.1 g.1 a]
    exact congrArg _ ((meet_stable hp hq f.2 g.2).choose_spec.2 a)
  { le := fun g f => Above f g
    le_refl := fun _ _ => lt_irrefl _
    le_trans := fun _ _ _ h k a => not_lt.mpr ((not_lt.mp (h a)).trans (not_lt.mp (k a)))
    le_antisymm := fun _ _ h k =>
      ext_rank hp fun a => le_antisymm (not_lt.mp (h a)) (not_lt.mp (k a))
    sup := sup
    inf := inf
    le_sup_left := fun f g a => by rw [hsup]; exact not_lt.mpr (le_max_left _ _)
    le_sup_right := fun f g a => by rw [hsup]; exact not_lt.mpr (le_max_right _ _)
    sup_le := fun f g h u v a => by
      rw [hsup]; exact not_lt.mpr (max_le (not_lt.mp (u a)) (not_lt.mp (v a)))
    inf_le_left := fun f g a => by rw [hinf]; exact not_lt.mpr (min_le_left _ _)
    inf_le_right := fun f g a => by rw [hinf]; exact not_lt.mpr (min_le_right _ _)
    le_inf := fun f g h u v a => by
      rw [hinf]; exact not_lt.mpr (le_min (not_lt.mp (u a)) (not_lt.mp (v a)))
    le_sup_inf := fun f g h a => by
      change ¬ p a ((sup f (inf g h)).1 a) < p a ((inf (sup f g) (sup f h)).1 a)
      rw [hinf, hsup, hsup, hsup, hinf]; exact not_lt.mpr (max_min_distrib_left _ _ _).ge }

omit [Finite I] in
/-- Step 5, one direction, for either side. -/
lemma opposed (hp : ∀ a, Function.Injective (p a))
    {f g : Equiv.Perm I} (hg : IsStable p q g) (h : ∀ a, ¬ p a (f a) < p a (g a)) (b : I) :
    ¬ q b (g.symm b) < q b (f.symm b) := by
  obtain ⟨a, rfl⟩ := f.surjective b
  rw [f.symm_apply_apply]
  by_cases e : g a = f a
  · rw [← e, g.symm_apply_apply]; exact lt_irrefl _
  · have l : p a (g a) < p a (f a) := lt_of_le_of_ne (not_lt.mp (h a)) fun x => e (hp a x)
    exact (opposite hg l).asymm

/-- comb.matchings.stable.proof. (a) The better and the worse places give stable bijections.
(b) They are the operations of a distributive lattice with the order `≥`. (c) `f ≥ g` holds if and
only if no place prefers its applicant in `f`; there is a stable bijection that is best for all
applicants, and each such one is the worst for all places. -/
theorem stableLattice [Fintype I] [DecidableEq I] (hp : ∀ a, Function.Injective (p a))
    (hq : ∀ b, Function.Injective (q b)) :
    (∀ f g : Stab p q, (∃ h : Stab p q, ∀ a, h.1 a = better p f.1 g.1 a) ∧
      ∃ h : Stab p q, ∀ a, h.1 a = worse p f.1 g.1 a) ∧
    (∃ L : DistribLattice (Stab p q), (∀ f g, L.le g f ↔ Above f g) ∧
      (∀ f g a, (L.sup f g).1 a = better p f.1 g.1 a) ∧
      ∀ f g a, (L.inf f g).1 a = worse p f.1 g.1 a) ∧
    (∀ f g : Stab p q, Above f g ↔ ∀ b, ¬ q b (g.1.symm b) < q b (f.1.symm b)) ∧
    (∃ f : Stab p q, ∀ g, Above f g) ∧
    ∀ f : Stab p q, (∀ g, Above f g) → ∀ (g : Stab p q) b,
      q b (f.1.symm b) ≤ q b (g.1.symm b) := by
  have c (f g : Stab p q) : Above f g ↔ ∀ b, ¬ q b (g.1.symm b) < q b (f.1.symm b) := by
    refine ⟨fun h => opposed hp g.2 h, fun h a => ?_⟩
    have := opposed (f := g.1.symm) (g := f.1.symm) hq (exchange hp f.2) h a
    simpa using this
  refine ⟨fun f g => ⟨?_, ?_⟩, ⟨lattice hp hq, fun f g => Iff.rfl, fun f g a => ?_,
    fun f g a => ?_⟩, c, ?_, fun f h g b => not_lt.mp ((c f g).mp (h g) b)⟩
  · obtain ⟨h, s, v⟩ := join_stable hp f.2 g.2
    exact ⟨⟨h, s⟩, v⟩
  · obtain ⟨h, s, v⟩ := meet_stable hp hq f.2 g.2
    exact ⟨⟨h, s⟩, v⟩
  · exact (join_stable hp f.2 g.2).choose_spec.2 a
  · exact (meet_stable hp hq f.2 g.2).choose_spec.2 a
  · obtain ⟨f, s, best⟩ := optimal p q hp hq
    exact ⟨⟨f, s⟩, fun g a => not_lt.mpr (best g.1 g.2 a)⟩

end Arche.Lessons.GeneralMatchings.StableLattice
