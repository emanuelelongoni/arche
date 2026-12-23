import Mathlib
open Finset Filter
open scoped Classical Pointwise
namespace Arche.Lessons.Additive.Schnirelmann

noncomputable def seg (A : Set ℕ) (n : ℕ) := (Icc 1 n).filter (· ∈ A)
noncomputable def σ (A : Set ℕ) : ℝ :=
  sInf (Set.range fun n : ℕ => (#(seg A (n+1)) : ℝ) / (n+1))

lemma nonneg (A : Set ℕ) : 0 ≤ σ A := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  positivity

lemma lower (A : Set ℕ) (n : ℕ) : σ A * n ≤ #(seg A n) := by
  cases n with
  | zero => simp
  | succ n =>
    push_cast
    apply (le_div_iff₀ (by positivity : (0:ℝ) < n+1)).mp
    apply csInf_le _ (Set.mem_range_self n)
    exact ⟨0, by rintro _ ⟨i,rfl⟩; positivity⟩

lemma upper (A : Set ℕ) : σ A ≤ 1 := by
  have h := lower A 1
  have c := card_filter_le (Icc 1 1 : Finset ℕ) (· ∈ A)
  change #(seg A 1) ≤ _ at c
  simp at c h
  exact h.trans (by exact_mod_cast c)

lemma joinCount {A : Set ℕ} {a n : ℕ} {s : Finset ℕ}
    (hs : ∀ b ∈ s, a < b ∧ b ≤ n ∧ b ∈ A) (ha : a ≤ n) :
    #(seg A a) + #s ≤ #(seg A n) := by
  rw [← card_union_of_disjoint]
  · apply card_le_card
    simp only [subset_iff,mem_union,seg,mem_filter,mem_Icc]
    grind
  · simp only [disjoint_left,seg,mem_filter,mem_Icc]
    grind

-- Peel off the final element or the entire final gap.
lemma gaps (A B : Set ℕ) (ha : 0 ∈ A) (hb : 0 ∈ B) (n : ℕ) :
    (1-σ B) * #(seg A n) + σ B * n ≤ #(seg (A+B) n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ∈ A
    · cases n with
      | zero => simp [seg]
      | succ n =>
        have e : seg A (n+1) = insert (n+1) (seg A n) := by
          ext x
          simp [seg]
          grind
        rw [e,card_insert_of_notMem (by simp [seg])]
        have j := joinCount (A := A+B) (a := n) (n := n+1) (s := {n+1})
          (by simp; exact ⟨n+1,hn,0,hb,by simp⟩) (by omega)
        rw [card_singleton] at j
        have jr : (#(seg (A+B) n) : ℝ) + 1 ≤ #(seg (A+B) (n+1)) := by exact_mod_cast j
        push_cast
        linarith [ih n (by omega)]
    let t := (Icc 0 n).filter (· ∈ A)
    have ht : t.Nonempty := ⟨0,by simp [t,ha]⟩
    let a := t.max' ht
    obtain ⟨an,aa⟩ : a ≤ n ∧ a ∈ A := by
      have m := mem_filter.mp (show a ∈ t from max'_mem t ht)
      exact ⟨(mem_Icc.mp m.1).2,m.2⟩
    have lt : a < n := lt_of_le_of_ne an (by grind)
    have e : seg A n = seg A a := by
      ext x
      simp only [seg,mem_filter,mem_Icc]
      exact ⟨fun h => ⟨⟨h.1.1,le_max' t x (by simp [t,h.1.2,h.2])⟩,h.2⟩,
        fun h => ⟨⟨h.1.1,h.1.2.trans an⟩,h.2⟩⟩
    have j := joinCount (A := A+B) (s := (seg B (n-a)).image (a+·)) (by
      simp only [mem_image,seg,mem_filter,mem_Icc]
      rintro _ ⟨b,⟨⟨l,u⟩,m⟩,rfl⟩
      exact ⟨by omega,by omega,⟨a,aa,b,m,rfl⟩⟩) an
    rw [card_image_of_injective _ (add_right_injective a)] at j
    have jr : (#(seg (A+B) a) : ℝ) + #(seg B (n-a)) ≤ #(seg (A+B) n) := by exact_mod_cast j
    have g := lower B (n-a)
    rw [Nat.cast_sub an] at g
    rw [e]
    linarith [ih a lt]

/-- nt.additive.schnirelmann.proof (a), summing contributions of the gaps. -/
theorem product (A B : Set ℕ) (ha : 0 ∈ A) (hb : 0 ∈ B) :
    1-σ (A+B) ≤ (1-σ A)*(1-σ B) := by
  suffices (1-σ B)*σ A + σ B ≤ σ (A+B) by linarith
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  apply (le_div_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
  have g := gaps A B ha hb (n+1)
  have l := mul_le_mul_of_nonneg_left (lower A (n+1)) (sub_nonneg.mpr (upper B))
  push_cast at g l
  linarith

/-- nt.additive.schnirelmann.proof (b), intersect A with reflected B. -/
theorem cover (A B : Set ℕ) (ha : 0 ∈ A) (hb : 0 ∈ B) (h : 1 ≤ σ A + σ B) :
    A+B = Set.univ := by
  apply Set.eq_univ_of_forall
  intro n
  by_cases a : n ∈ A
  · exact ⟨n,a,0,hb,by simp⟩
  by_cases b : n ∈ B
  · exact ⟨0,ha,n,b,by simp⟩
  have pos : 0 < n := Nat.pos_of_ne_zero (by grind)
  have cnt : n ≤ #(seg A n) + #(seg B n) := by
    have r : (n:ℝ) ≤ #(seg A n) + (#(seg B n) : ℝ) := by
      nlinarith [lower A n,lower B n,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast r
  by_contra no
  have sub : seg A n ∪ (seg B n).image (n-·) ⊆ Ico 1 n := by
    simp only [subset_iff,mem_union,mem_image,seg,mem_filter,mem_Icc,mem_Ico]
    grind
  have c := card_le_card sub
  rw [card_union_of_disjoint,card_image_of_injOn,Nat.card_Ico] at c
  · omega
  · simp only [Set.InjOn,mem_coe,seg,mem_filter,mem_Icc]
    intros
    omega
  · rw [disjoint_left]
    intro x hx him
    obtain ⟨y,hy,rfl⟩ := mem_image.mp him
    exact no ⟨_,(mem_filter.mp hx).2,y,(mem_filter.mp hy).2,
      Nat.sub_add_cancel (mem_Icc.mp (mem_filter.mp hy).1).2⟩

/-- nt.additive.schnirelmann.proof (c), iterate (a) and double using (b). -/
theorem basis (A : Set ℕ) (ha : 0 ∈ A) (hp : 0 < σ A) :
    ∃ h : ℕ, h • A = Set.univ := by
  have z : ∀ k : ℕ, 0 ∈ k • A := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul]; exact ⟨0,ih,0,ha,rfl⟩
  have est : ∀ k : ℕ, 1-σ (k • A) ≤ (1-σ A)^k := by
    intro k
    induction k with
    | zero => rw [pow_zero]; linarith [nonneg (0 • A)]
    | succ k ih =>
      rw [succ_nsmul,pow_succ]
      exact (product _ _ (z k) ha).trans (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (upper A)))
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (upper A))
    (by linarith)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  refine ⟨k+k,?_⟩
  rw [add_nsmul]
  apply cover _ _ (z k) (z k)
  change (1-σ A)^k < 1/2 at hk
  linarith [est k]


/-- nt.additive.schnirelmann.proof, the density inequality and both basis criteria. -/
theorem schnirelmann :
    (∀ A B : Set ℕ, 0 ∈ A → 0 ∈ B → 1-σ (A+B) ≤ (1-σ A)*(1-σ B)) ∧
    (∀ A B : Set ℕ, 0 ∈ A → 0 ∈ B → 1 ≤ σ A + σ B → A+B = Set.univ) ∧
    (∀ A : Set ℕ, 0 ∈ A → 0 < σ A → ∃ h : ℕ, h • A = Set.univ) :=
  ⟨product, cover, basis⟩
end Arche.Lessons.Additive.Schnirelmann
