import Mathlib
namespace Arche.Lessons.Astra.TopKnotsLTopologyCategories1.Cuts
/-! Euler bookkeeping on finite sets of nonempty faces. -/
variable {V : Type*} [DecidableEq V]
abbrev Faces (V : Type*) := Finset (Finset V)

def euler (F : Faces V) : ℤ := ∑ f ∈ F, (-1 : ℤ)^(f.card - 1)

lemma inclusion (A B : Faces V) :
    euler (A ∪ B) = euler A + euler B - euler (A ∩ B) := by
  apply eq_sub_iff_add_eq.mpr
  exact Finset.sum_union_inter

lemma band (A B L R : Faces V) (meet : A ∩ B = L ∪ R) (sep : Disjoint L R)
    (disc : euler B = 1) (left : euler L = 1) (right : euler R = 1) :
    euler (A ∪ B) = euler A - 1 := by
  rw [inclusion, meet, inclusion, sep.eq_bot, disc, left, right]
  have : euler (⊥ : Faces V) = 0 := by simp [euler]
  omega

inductive Bands : Faces V → ℕ → Faces V → Prop
  | start (A) : Bands A 0 A
  | attach {A F k} (prior : Bands A k F) (B L R : Faces V)
      (meet : F ∩ B = L ∪ R) (sep : Disjoint L R)
      (disc : euler B = 1) (left : euler L = 1) (right : euler R = 1) :
      Bands A (k+1) (F ∪ B)

theorem bandCount {A F : Faces V} {c : ℕ} (h : Bands A c F) :
    euler F = euler A - c := by
  induction h with
  | start => simp
  | attach _ B L R meet sep disc left right ih =>
    rw [band _ B L R meet sep disc left right, ih]; omega

def chi (g : ℕ) : ℤ := 1 - 2 * (g : ℤ)

lemma seifertCount {A F : Faces V} {c s g : ℕ} (h : Bands A c F)
    (initial : euler A = s) (final : euler F = chi g) :
    2*g + s = c+1 ∧ g = (c+1-s)/2 := by
  have := bandCount h
  unfold chi at *
  omega

lemma glue {A B : Faces V} {a b g : ℕ} (path : euler (A ∩ B) = 1)
    (ha : euler A = chi a) (hb : euler B = chi b) (h : euler (A ∪ B) = chi g) :
    g = a + b := by
  rw [inclusion,path,ha,hb] at h
  unfold chi at h
  omega

/-- Each cap meets the cut surface in a circle. -/
lemma capTwo {F B C : Faces V} (b : euler B = 1) (c : euler C = 1)
    (hb : euler (F ∩ B) = 0) (hc : euler ((F ∪ B) ∩ C) = 0) :
    euler (F ∪ B ∪ C) = euler F + 2 := by
  rw [inclusion, hc, inclusion, hb,b,c]; omega

/-- Numerical descent after innermost-circle surgery. The input set
records attainable pairs (genus, number of intersection circles).
A connected result has no discarded component, hence discarded χ=0.
The geometric surgery producing the new pair remains a hypothesis. -/
theorem clearCircles (s : Set (ℕ × ℕ)) (g : ℕ)
    (exists_min : ∃ n, (g,n) ∈ s) (minimal : ∀ i n, (i,n) ∈ s → g ≤ i)
    (surgery : ∀ n, (g,n) ∈ s → 0 < n →
      ∃ i m, (i,m) ∈ s ∧ m < n ∧ ∃ discarded : ℤ, discarded ≤ 2 ∧
        chi i + discarded = chi g + 2) : (g,0) ∈ s := by
  classical
  let n := Nat.find exists_min
  have hn : (g,n) ∈ s := Nat.find_spec exists_min
  by_cases z : n = 0
  · exact z ▸ hn
  obtain ⟨i,m,h,lt,_,bound,cost⟩ := surgery n hn (by omega)
  have ge := minimal i m h
  unfold chi at cost
  have eq : i = g := by omega
  subst i
  exact False.elim ((Nat.not_le_of_gt lt) (Nat.find_min' exists_min h))

variable {K : Type*} (split : K → K → K → Prop) (trivial : K → Prop)

def PrimeK (k : K) := ¬ trivial k ∧ ∀ a b, split k a b → trivial a ∨ trivial b

/-- A parenthesized sum with exactly n prime leaves. -/
inductive SumOf : K → ℕ → Prop
  | leaf {k} (h : PrimeK split trivial k) : SumOf k 1
  | node {k a b m n} (h : split k a b) (l : SumOf a m) (r : SumOf b n) : SumOf k (m+n)

/-- Step 4 for any sum relation satisfying the two genus laws.
No associativity or uniqueness premise. -/
theorem consequences (g : K → ℕ) (zero : ∀ k, g k = 0 ↔ trivial k)
    (add : ∀ k a b, split k a b → g k = g a + g b) :
    (∀ k a b, split k a b → trivial k → trivial a ∧ trivial b) ∧
    (∀ k, g k = 1 → PrimeK split trivial k) ∧
    (∀ k, ¬ trivial k → ∃ n, 1 ≤ n ∧ n ≤ g k ∧ SumOf split trivial k n) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro k a b h ht
    rw [← zero] at ht
    rw [← zero, ← zero]
    have := add k a b h
    omega
  · intro k one
    refine ⟨fun ht => ?_,fun a b h => ?_⟩
    · have := (zero k).mpr ht
      omega
    · have := add k a b h
      rw [← zero, ← zero]
      omega
  · intro k
    induction k using WellFounded.induction (measure g).wf with
    | h k ih =>
      intro ht
      by_cases p : PrimeK split trivial k
      · exact ⟨1, le_rfl, Nat.pos_of_ne_zero (mt (zero k).mp ht), .leaf p⟩
      have h : ¬ ∀ a b, split k a b → trivial a ∨ trivial b := fun h => p ⟨ht,h⟩
      push Not at h
      obtain ⟨a,b,hab,ha,hb⟩ := h
      have eq := add k a b hab
      have pa := mt (zero a).mp ha
      have pb := mt (zero b).mp hb
      obtain ⟨m,pm,bm,l⟩ := ih a (show g a < g k by omega) ha
      obtain ⟨n,pn,bn,r⟩ := ih b (show g b < g k by omega) hb
      exact ⟨m+n, by omega, by omega, .node hab l r⟩
end Arche.Lessons.Astra.TopKnotsLTopologyCategories1.Cuts
