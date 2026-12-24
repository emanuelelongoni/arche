import Mathlib

namespace Arche.Lessons.Ramsey.Hindman
open Filter Set
attribute [local instance] Ultrafilter.addSemigroup
abbrev U := Ultrafilter ℕ+

-- Step 1. Unroll membership twice to compare the two associations.
lemma addition (p q r : U) : (p+q)+r = p+(q+r) ∧ Continuous (· + q : U → U) := by
  constructor
  · apply Ultrafilter.coe_inj.mp
    apply Filter.ext'
    intro P
    simp only [Ultrafilter.eventually_add, add_assoc]
  · exact ultrafilterBasis_is_basis.continuous_iff.2 <| Set.forall_mem_range.mpr fun A =>
      ultrafilter_isOpen_basic {m : ℕ+ | ∀ᶠ n in q, m+n ∈ A}

-- Step 2. Compactness supplies the lower bounds for reverse inclusion.
lemma idempotent : ∃ p : U, p+p=p := by
  let S : Set (Set U) := {T | IsClosed T ∧ T.Nonempty ∧ ∀ x ∈ T, ∀ y ∈ T, x+y ∈ T}
  have minimal : ∃ T, Minimal (· ∈ S) T := by
    refine zorn_superset S fun c sub chain => ?_
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun _ h => (sub h).1, ?_, ?_⟩,
      fun _ h => sInter_subset_of_mem h⟩
    · rcases c.eq_empty_or_nonempty with e | ne
      · rw [e,sInter_empty]
        exact univ_nonempty
      let := ne.coe_sort
      rw [sInter_eq_iInter]
      exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun i : c => i.val) (DirectedOn.directed_val (IsChain.directedOn chain.symm))
        (fun i => (sub i.prop).2.1) (fun i => (sub i.prop).1.isCompact)
        (fun i => (sub i.prop).1)
    · intro x hx y hy
      exact mem_sInter.mpr fun t ht => (sub ht).2.2 x (mem_sInter.mp hx t ht)
        y (mem_sInter.mp hy t ht)
  obtain ⟨T,hT⟩ := minimal
  obtain ⟨closed,⟨p,hp⟩,mul⟩ := hT.prop
  have cont := (addition p p p).2
  have translate : (· + p) '' T = T := by
    apply hT.eq_of_subset
    · refine ⟨(closed.isCompact.image cont).isClosed, ⟨_,p,hp,rfl⟩, ?_⟩
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact ⟨x+p+y,mul _ (mul _ hx _ hp) _ hy,(addition _ _ _).1⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact mul _ hx _ hp
  have fix : T ∩ {q | q+p=p} = T := by
    apply hT.eq_of_subset _ inter_subset_left
    refine ⟨closed.inter (isClosed_eq cont continuous_const), ?_, ?_⟩
    · obtain ⟨x,hx,he⟩ : p ∈ (· + p) '' T := translate.symm ▸ hp
      exact ⟨x,hx,he⟩
    · rintro x ⟨hx,ex : x+p=p⟩ y ⟨hy,ey : y+p=p⟩
      exact ⟨mul _ hx _ hy, show x+y+p=p by rw [(addition _ _ _).1,ey,ex]⟩
  have mem : p ∈ T ∩ {q | q+p=p} := by rw [fix]; exact hp
  exact ⟨p,mem.2⟩

def good (p : U) (B : Set ℕ+) := {m ∈ B | ∀ᶠ n in p, m+n ∈ B}

lemma large {p : U} (e : p+p=p) {B : Set ℕ+} (h : B ∈ p) : good p B ∈ p := by
  have h' : B ∈ p+p := by rw [e]; exact h
  exact inter_mem h h'

lemma shift {p : U} (e : p+p=p) {B : Set ℕ+} {m} (hm : m ∈ good p B) :
    ∀ᶠ n in p, m+n ∈ good p B := by
  have h := large e (B := {n | m+n ∈ B}) hm.2
  exact mem_of_superset h fun n hn => ⟨hn.1, by rw [show (fun t => m+n+t ∈ B) =
    (fun t => m+(n+t) ∈ B) by funext t; rw [add_assoc]]; exact hn.2⟩

lemma infinite {p : U} (e : p+p=p) {B : Set ℕ+} (h : B ∈ p) : B.Infinite := by
  intro fin
  obtain ⟨x,_,rfl⟩ := Ultrafilter.eq_pure_of_finite_mem fin h
  have h2 : ({x+x} : Set ℕ+) ∈ (pure x : U) + pure x := by
    change x+x ∈ ({x+x} : Set ℕ+)
    rfl
  rw [e] at h2
  have bad : x = x+x := h2
  have := congrArg PNat.val bad
  simp at this

structure Stage (A : Set ℕ+) where
  last : ℕ+
  sums : Finset ℕ+
  valid : ∀ s ∈ sums, s ∈ A
  incl : last ∈ sums

/-- comb.ramsey.hindman.proof. Sums are evaluated in naturals and lifted back to positives. -/
theorem hindman {C : Type} [Finite C] (χ : ℕ+ → C) :
    ∃ x : ℕ → ℕ+, StrictMono x ∧ ∃ c, ∀ F : Finset ℕ, F.Nonempty →
      ∃ s : ℕ+, s.val = ∑ i ∈ F, (x i).val ∧ χ s = c := by
  obtain ⟨p,e⟩ := idempotent
  obtain ⟨c,hc⟩ := (Ultrafilter.eventually_exists_iff (f := p)
    (P := fun c x => χ x = c)).mp (Eventually.of_forall fun x => ⟨χ x,rfl⟩)
  let A := good p {x | χ x = c}
  have hA : A ∈ p := large e hc
  obtain ⟨a,ha⟩ := Ultrafilter.nonempty_of_mem hA
  let start : Stage A := ⟨a,{a},by simpa using ha,by simp⟩
  have next (t : Stage A) : ∃ u : Stage A, t.last < u.last ∧ t.sums ⊆ u.sums ∧
      ∀ s ∈ t.sums, s+u.last ∈ u.sums := by
    have H : ∀ᶠ n in p, n ∈ A ∧ ∀ s ∈ t.sums, s+n ∈ A :=
      Eventually.and hA ((eventually_all_finset _).mpr fun s hs => shift e (t.valid s hs))
    obtain ⟨n,⟨hn,hs⟩,lt⟩ := (infinite e H).exists_gt t.last
    let T := insert n (t.sums ∪ t.sums.image (· + n))
    have valid : ∀ s ∈ T, s ∈ A := by
      intro s h
      simp only [T,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at h
      rcases h with rfl | old | ⟨m,hm,rfl⟩
      · exact hn
      · exact t.valid _ old
      · exact hs m hm
    exact ⟨⟨n,T,valid,by simp [T]⟩,lt,fun s h => by change s ∈ T; simp [T,h],
      fun s h => by change s+n ∈ T; simp [T,h]⟩
  choose step hstep using next
  let t : ℕ → Stage A := Nat.rec start (fun _ u => step u)
  refine ⟨fun i => (t i).last, strictMono_nat_of_lt_succ (fun i => (hstep (t i)).1), c, ?_⟩
  have allSums (n : ℕ) (F : Finset ℕ) (ne : F.Nonempty) (b : ∀ i ∈ F, i ≤ n) :
      ∃ s ∈ (t n).sums, s.val = ∑ i ∈ F, (t i).last.val := by
    induction n generalizing F with
    | zero =>
      have eq : F = {0} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨by obtain ⟨i,hi⟩ := ne; rwa [Nat.eq_zero_of_le_zero (b i hi)] at hi,
          fun i hi => Nat.eq_zero_of_le_zero (b i hi)⟩
      exact ⟨_,(t 0).incl,by simp [eq]⟩
    | succ n ih =>
      by_cases h : n+1 ∈ F
      · rw [← Finset.add_sum_erase F _ h]
        rcases (F.erase (n+1)).eq_empty_or_nonempty with z | nz
        · exact ⟨_,(t (n+1)).incl,by simp [z]⟩
        obtain ⟨s,hs,eq⟩ := ih _ nz fun i hi => by
          obtain ⟨neq,mem⟩ := Finset.mem_erase.mp hi
          exact Nat.le_of_lt_succ (lt_of_le_of_ne (b i mem) neq)
        exact ⟨_,(hstep (t n)).2.2 s hs,by rw [PNat.add_coe,eq,add_comm]⟩
      · obtain ⟨s,hs,eq⟩ := ih F ne fun i hi =>
          Nat.le_of_lt_succ (lt_of_le_of_ne (b i hi) (by rintro rfl; contradiction))
        exact ⟨s,(hstep (t n)).2.1 hs,eq⟩
  intro F ne
  obtain ⟨s,hs,eq⟩ := allSums (F.max' ne) F ne (fun i hi => F.le_max' i hi)
  exact ⟨s,eq,((t (F.max' ne)).valid s hs).1⟩

end Arche.Lessons.Ramsey.Hindman
