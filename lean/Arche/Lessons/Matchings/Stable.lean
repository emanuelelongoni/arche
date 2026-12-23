import Mathlib

namespace Arche.Lessons.Matchings.Stable
open Finset
-- Label both populations by the same finite index type. Larger ranks are better.
variable {I : Type*} (p q : I → I → ℕ)

def IsStable (g : Equiv.Perm I) : Prop :=
  ∀ a b, p a (g a) < p a b → q b a < q b (g.symm b)

def asks (r : Finset (I × I)) (a b : I) :=
  (a,b) ∉ r ∧ ∀ c, (a,c) ∉ r → p a c ≤ p a b

def Covered (r : Finset (I × I)) :=
  ∀ a b, (a,b) ∈ r → ∃ d, asks p r d b ∧ q b a < q b d

def Safe (r : Finset (I × I)) :=
  ∀ g, IsStable p q g → ∀ a, (a,g a) ∉ r

variable [Fintype I] [DecidableEq I]
variable (hp : ∀ a, Function.Injective (p a)) (hq : ∀ b, Function.Injective (q b))

omit [Fintype I] [DecidableEq I] in
include hp in
lemma uniqueAsk {r : Finset (I × I)} {a b c : I}
    (h : asks p r a b) (k : asks p r a c) : b = c :=
  hp a (le_antisymm (k.2 _ h.1) (h.2 _ k.1))

-- Step 1. Even a partial round cannot leave an applicant without a choice.
include hp in
lemma total {r : Finset (I × I)} (hc : Covered p q r) (a : I) :
    ∃ b, asks p r a b := by
  by_cases h : ∃ b, (a,b) ∉ r
  · obtain ⟨b,hb⟩ := h
    obtain ⟨c,hm,hl⟩ := exists_max_image (univ.filter fun d => (a,d) ∉ r)
      (p a) ⟨b,by simp [hb]⟩
    exact ⟨c,(mem_filter.mp hm).2,fun d hd => hl d (by simp [hd])⟩
  push Not at h
  choose d hd _ using fun b => hc a b (h b)
  have inj : Function.Injective d := by
    intro b c e
    exact uniqueAsk p hp (e ▸ hd b : asks p r (d c) b) (hd c)
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective inj a
  exact ((hd b).1 (hb.symm ▸ h b)).elim

-- Step 3 invariant. A first refusal of a stable partner would block g.
omit [Fintype I] in
lemma firstRefusal {r : Finset (I × I)} (hs : Safe p q r)
    {a b d : I} (hd : asks p r d b) (better : q b a < q b d)
    (inj : Function.Injective (p d)) :
    Safe p q (insert (a,b) r) := by
  intro g hg x hx
  rcases mem_insert.mp hx with e | old
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have ne : g d ≠ g x := fun h => (ne_of_lt better) (congrArg (q _) (g.injective h).symm)
    have pref := lt_of_le_of_ne (hd.2 _ (hs g hg d)) (fun h => ne (inj h))
    have block := hg d _ pref
    rw [g.symm_apply_apply] at block
    exact lt_asymm better block
  exact hs g hg x old

include hp hq in
lemma finish (r : Finset (I × I)) (hc : Covered p q r) (hs : Safe p q r) :
    ∃ s, Covered p q s ∧ Safe p q s ∧ ∃ f : Equiv.Perm I, ∀ a, asks p s a (f a) := by
  choose f hf using total p q hp hc
  by_cases hi : Function.Injective f
  · exact ⟨r,hc,hs,Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,hf⟩
  have clash : ∃ a d b, asks p r a b ∧ asks p r d b ∧ q b a < q b d := by
    unfold Function.Injective at hi
    push Not at hi
    obtain ⟨a,d,e,ne⟩ := hi
    have ha : asks p r a (f d) := e ▸ hf a
    rcases lt_or_gt_of_ne ((hq (f d)).ne ne) with h | h
    · exact ⟨a,d,_,ha,hf d,h⟩
    exact ⟨d,a,_,hf d,ha,h⟩
  obtain ⟨a,d,b,ha,hd,hlt⟩ := clash
  have stays : ∀ x y, asks p r x y → x ≠ a → asks p (insert (a,b) r) x y := by
    intro x y h ne
    exact ⟨by simp [ne,h.1],fun c hc' => h.2 c (fun m => hc' (mem_insert_of_mem m))⟩
  have win := stays d b hd (fun e => (ne_of_lt hlt) (congrArg (q b) e.symm))
  have cov : Covered p q (insert (a,b) r) := by
    intro x y m
    rcases mem_insert.mp m with e | old
    · cases e
      exact ⟨d,win,hlt⟩
    obtain ⟨u,hu,lt⟩ := hc x y old
    by_cases e : u = a
    · subst u
      have := uniqueAsk p hp hu ha
      subst y
      exact ⟨d,win,lt_trans lt hlt⟩
    exact ⟨u,stays u y hu e,lt⟩
  exact finish (insert (a,b) r) cov (firstRefusal p q hs hd hlt (hp d))
termination_by Fintype.card (I × I) - r.card
decreasing_by
  have := card_le_univ (insert (a,b) r)
  rw [card_insert_of_notMem ha.1] at this ⊢
  omega

include hp hq in
/-- comb.order.stable.proof. Deferred acceptance with one refusal at a time. -/
theorem optimal : ∃ f : Equiv.Perm I, IsStable p q f ∧
    ∀ g, IsStable p q g → ∀ a, p a (g a) ≤ p a (f a) := by
  obtain ⟨s,hc,hs,f,hf⟩ := finish p q hp hq ∅ (by simp [Covered]) (by simp [Safe])
  have stable : IsStable p q f := by
    intro a b h
    have refused : (a,b) ∈ s := by
      by_contra hn
      exact h.not_ge ((hf a).2 b hn)
    obtain ⟨d,hd,lt⟩ := hc a b refused
    rw [← uniqueAsk p hp (hf d) hd, f.symm_apply_apply]
    rwa [uniqueAsk p hp (hf d) hd]
  exact ⟨f,stable,fun g hg a => (hf a).2 _ (hs g hg a)⟩


include hp hq in
/-- comb.order.stable.proof. The same outcome is worst for the places. -/
theorem bothSides : ∃ f : Equiv.Perm I, IsStable p q f ∧
    ∀ g, IsStable p q g → (∀ a, p a (g a) ≤ p a (f a)) ∧
      ∀ b, q b (f.symm b) ≤ q b (g.symm b) := by
  obtain ⟨f,hf,best⟩ := optimal p q hp hq
  refine ⟨f,hf,fun g hg => ⟨best g hg,?_⟩⟩
  intro b
  have h := best g hg (f.symm b)
  rw [f.apply_symm_apply] at h
  rcases h.eq_or_lt with e | lt
  · have eq := hp _ e
    rw [← g.symm_apply_apply (f.symm b),eq]
  exact (hg _ _ lt).le

end Arche.Lessons.Matchings.Stable
