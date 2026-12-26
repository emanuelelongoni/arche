import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Rat.Denumerable
import Mathlib.Tactic

/-! `x.set.choice.streets`: an endless walk over the real numbers by an explicit rule. Each rule
below is a function of the set alone. -/

namespace Arche.Lessons.Next.N8Choice.Streets

open Set

/-- Step 1. The walk `x₀ = 0`, `x_{n+1} = c(S_{x_n})`. -/
def walk (c : Set ℝ → ℝ) (S : ℝ → Set ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => c (S (walk c S n))

/-- Step 1. If `c` chooses from all the sets `S_x`, this walk follows the streets. -/
lemma walk_mem {c : Set ℝ → ℝ} {S : ℝ → Set ℝ} (h : ∀ x, c (S x) ∈ S x) (n : ℕ) :
    walk c S (n + 1) ∈ S (walk c S n) := h _

/-- Step 2. A fixed list of all rational numbers. -/
def ratList (n : ℕ) : ℚ := Denumerable.ofNat ℚ n

lemma ratList_surj (q : ℚ) : ∃ n, ratList n = q := ⟨_, Denumerable.ofNat_encode q⟩

/-- Step 2. The rule for open sets: the first rational number of the list that lies in `S`. -/
noncomputable def cOpen (S : Set ℝ) : ℝ := ratList (sInf {n | (ratList n : ℝ) ∈ S})

lemma cOpen_mem {S : Set ℝ} (hS : IsOpen S) (hne : S.Nonempty) : cOpen S ∈ S := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hS.mem_nhds hs)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (hl.trans hr)
  obtain ⟨n, rfl⟩ := ratList_surj q
  exact Nat.sInf_mem (s := {n | (ratList n : ℝ) ∈ S}) ⟨n, hsub ⟨h1, h2⟩⟩

/-- Step 3. The least whole number `m ≥ 0` for which `S ∩ [-m, m]` is not empty. -/
noncomputable def size (S : Set ℝ) : ℕ := sInf {m : ℕ | (S ∩ Icc (-(m : ℝ)) m).Nonempty}

/-- Step 3. The rule for closed sets: the greatest lower bound of `S ∩ [-m, m]`. -/
noncomputable def cClosed (S : Set ℝ) : ℝ := sInf (S ∩ Icc (-(size S : ℝ)) (size S))

/-- Step 3. A non-empty, closed and bounded set contains its greatest lower bound, which is its
least element. -/
lemma least {K : Set ℝ} (hc : IsClosed K) {a b : ℝ} (hb : K ⊆ Icc a b) (hne : K.Nonempty) :
    IsLeast K (sInf K) :=
  ⟨hc.csInf_mem hne ⟨a, fun _ h => (hb h).1⟩, fun _ h => csInf_le ⟨a, fun _ h => (hb h).1⟩ h⟩

lemma cClosed_mem {S : Set ℝ} (hS : IsClosed S) (hne : S.Nonempty) : cClosed S ∈ S := by
  have h : (S ∩ Icc (-(size S : ℝ)) (size S)).Nonempty := by
    refine Nat.sInf_mem (s := {m : ℕ | (S ∩ Icc (-(m : ℝ)) m).Nonempty}) ?_
    obtain ⟨s, hs⟩ := hne
    obtain ⟨m, hm⟩ := exists_nat_ge |s|
    exact ⟨m, s, hs, abs_le.1 hm⟩
  exact (least (hS.inter isClosed_Icc) inter_subset_right h).1.1

/-- Step 4. A fixed list of all pairs `p < q` of rational numbers. Pairs in the wrong order are
replaced by `(0, 1)`. -/
def pairList (n : ℕ) : ℚ × ℚ :=
  let r := Denumerable.ofNat (ℚ × ℚ) n
  if r.1 < r.2 then r else (0, 1)

lemma pairList_lt (n : ℕ) : (pairList n).1 < (pairList n).2 := by
  unfold pairList
  dsimp only
  split_ifs with h
  · exact h
  · norm_num

lemma pairList_surj {p q : ℚ} (h : p < q) : ∃ n, pairList n = (p, q) :=
  by
  obtain ⟨n, hn⟩ : ∃ n, Denumerable.ofNat (ℚ × ℚ) n = (p, q) := ⟨_, Denumerable.ofNat_encode (p, q)⟩
  refine ⟨n, ?_⟩
  unfold pairList
  rw [hn]
  exact ite_eq_left h

/-- Step 4. The interval `[p, q]` with the number `n` in the list. -/
def interval (n : ℕ) : Set ℝ := Icc ((pairList n).1 : ℝ) (pairList n).2

/-- Step 4. The number of the first interval `J` for which `J ∩ S` is closed and not empty. -/
noncomputable def firstJ (S : Set ℝ) : ℕ :=
  sInf {n | IsClosed (interval n ∩ S) ∧ (interval n ∩ S).Nonempty}

/-- Step 4. The rule for (c): the least element of `J ∩ S`. -/
noncomputable def cBoth (S : Set ℝ) : ℝ := sInf (interval (firstJ S) ∩ S)

/-- Step 4. A point `s ∈ S = U ∩ F` lies in an interval `J ⊆ U` of the list, and
`J ∩ S = J ∩ F`. -/
lemma exists_J {U F : Set ℝ} (hU : IsOpen U) (hF : IsClosed F) (hne : (U ∩ F).Nonempty) :
    ∃ n, IsClosed (interval n ∩ (U ∩ F)) ∧ (interval n ∩ (U ∩ F)).Nonempty := by
  obtain ⟨s, hsU, hsF⟩ := hne
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hU.mem_nhds hsU)
  obtain ⟨p, hp, hp'⟩ := exists_rat_btwn hl
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hr
  obtain ⟨n, hn⟩ := pairList_surj (p := p) (q := q) (by exact_mod_cast hp'.trans hq)
  have hJ : interval n = Icc (p : ℝ) q := by simp [interval, hn]
  have hJU : interval n ⊆ U := by
    rw [hJ]
    exact fun y hy => hsub ⟨hp.trans_le hy.1, hy.2.trans_lt hq'⟩
  have e : interval n ∩ (U ∩ F) = interval n ∩ F := by
    rw [← inter_assoc, inter_eq_left.2 hJU]
  refine ⟨n, ?_, s, ?_, hsU, hsF⟩
  · rw [e]
    exact isClosed_Icc.inter hF
  · rw [hJ]
    exact ⟨hp'.le, hq.le⟩

lemma cBoth_least {U F : Set ℝ} (hU : IsOpen U) (hF : IsClosed F) (hne : (U ∩ F).Nonempty) :
    IsLeast (interval (firstJ (U ∩ F)) ∩ (U ∩ F)) (cBoth (U ∩ F)) := by
  have h := Nat.sInf_mem (s := {n | IsClosed (interval n ∩ (U ∩ F)) ∧
    (interval n ∩ (U ∩ F)).Nonempty}) (exists_J hU hF hne)
  exact least h.1 inter_subset_left h.2

lemma cBoth_mem {U F : Set ℝ} (hU : IsOpen U) (hF : IsClosed F) (hne : (U ∩ F).Nonempty) :
    cBoth (U ∩ F) ∈ U ∩ F := (cBoth_least hU hF hne).1.2

/-- `x.set.choice.streets.solution`. In each case the rule chooses an element of every non-empty
set of the kind, and the walk from `0` by this rule follows the streets. At the end the remark
that (c) contains (a) and (b). -/
theorem streets :
    ((∀ S : Set ℝ, IsOpen S → S.Nonempty → cOpen S ∈ S) ∧
      ∀ S : ℝ → Set ℝ, (∀ x, (S x).Nonempty) → (∀ x, IsOpen (S x)) →
        walk cOpen S 0 = 0 ∧ ∀ n, walk cOpen S (n + 1) ∈ S (walk cOpen S n)) ∧
    ((∀ S : Set ℝ, IsClosed S → S.Nonempty → cClosed S ∈ S) ∧
      ∀ S : ℝ → Set ℝ, (∀ x, (S x).Nonempty) → (∀ x, IsClosed (S x)) →
        walk cClosed S 0 = 0 ∧ ∀ n, walk cClosed S (n + 1) ∈ S (walk cClosed S n)) ∧
    ((∀ S : Set ℝ, (∃ U F, IsOpen U ∧ IsClosed F ∧ S = U ∩ F) → S.Nonempty → cBoth S ∈ S) ∧
      ∀ S : ℝ → Set ℝ, (∀ x, (S x).Nonempty) →
        (∀ x, ∃ U F, IsOpen U ∧ IsClosed F ∧ S x = U ∩ F) →
        walk cBoth S 0 = 0 ∧ ∀ n, walk cBoth S (n + 1) ∈ S (walk cBoth S n)) ∧
    ∀ S : Set ℝ, IsOpen S ∨ IsClosed S → ∃ U F, IsOpen U ∧ IsClosed F ∧ S = U ∩ F := by
  have hc : ∀ S : Set ℝ, (∃ U F, IsOpen U ∧ IsClosed F ∧ S = U ∩ F) → S.Nonempty →
      cBoth S ∈ S := by
    rintro S ⟨U, F, hU, hF, rfl⟩ hne
    exact cBoth_mem hU hF hne
  refine ⟨⟨fun S => cOpen_mem, fun S hne h => ⟨rfl, walk_mem fun x => cOpen_mem (h x) (hne x)⟩⟩,
    ⟨fun S => cClosed_mem, fun S hne h => ⟨rfl, walk_mem fun x => cClosed_mem (h x) (hne x)⟩⟩,
    ⟨hc, fun S hne h => ⟨rfl, walk_mem fun x => hc _ (h x) (hne x)⟩⟩, ?_⟩
  rintro S (h | h)
  · exact ⟨S, univ, h, isClosed_univ, (inter_univ S).symm⟩
  · exact ⟨univ, S, isOpen_univ, h, (univ_inter S).symm⟩

end Arche.Lessons.Next.N8Choice.Streets
