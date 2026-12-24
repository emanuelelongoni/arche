import Mathlib
namespace Arche.Lessons.Symmetric.Submodule
open Finset Equiv Equiv.Perm
noncomputable section
open Classical
variable {n : ℕ}
abbrev Row (n : ℕ) := Fin n → ℕ
abbrev G (n : ℕ) := Equiv.Perm (Fin n)

-- Coordinates of each label, with zero-based row and column indices.
structure Numbering (n : ℕ) where
  row : Row n
  col : Row n
  unique : ∀ x y, row x = row y → col x = col y → x = y
  down : ∀ x i j, i ≤ row x → j ≤ col x → ∃ y, row y = i ∧ col y = j

def relabel (p : G n) (r : Row n) : Row n := fun i => r (p⁻¹ i)

lemma mulRow (p q : G n) (r : Row n) :
    relabel (p*q) r = relabel p (relabel q r) := by
  rfl

def C (t : Numbering n) : Finset (G n) :=
  univ.filter fun p => ∀ x, t.col (p x) = t.col x

lemma colMem {t : Numbering n} {p : G n} :
    p ∈ C t ↔ ∀ x, t.col (p x) = t.col x := by simp [C]

variable (K : Type) [Field K]
def ε (p : G n) : K := ((sign p : ℤˣ) : ℤ)
def alt (t : Numbering n) (s : Row n) : Row n →₀ K :=
  ∑ p ∈ C t, Finsupp.single (relabel p s) (ε K p)

lemma swapFix (r : Row n) {i j : Fin n} (e : r i = r j) (x : Fin n) :
    r (swap i j x) = r x := by
  by_cases h : x = i
  · simp [h,e]
  by_cases g : x = j
  · simp [g,e]
  rw [swap_apply_of_ne_of_ne h g]

def Separated (t : Numbering n) (s : Row n) :=
  ∀ i j, s i = s j → t.col i = t.col j → i = j

lemma separated {t : Numbering n} {s : Row n} (h : alt K t s ≠ 0) : Separated t s := by
  intro i j er ec
  by_contra ne
  apply h
  unfold alt
  apply sum_involution (fun p _ => p * swap i j)
  · intro p _
    have same : relabel (swap i j) s = s := by
      funext x
      simpa [relabel] using swapFix s er x
    rw [mulRow,same]
    simp [ε, sign_swap ne]
  · intro p _ _ e
    have eq : swap i j = 1 := mul_left_cancel (e.trans (mul_one p).symm)
    exact ne (by simpa using (congrArg (fun q : G n => q i) eq).symm)
  · intro p hp
    exact colMem.mpr fun x => (colMem.mp hp _).trans (swapFix t.col ec x)
  · intro p _
    simp [mul_assoc]

def topRows (s : Row n) (i : ℕ) := univ.filter fun x => s x < i
def fiber (t : Numbering n) (s : Row n) (i j : ℕ) :=
  (topRows s i).filter fun x => t.col x = j

lemma capacity {t : Numbering n} {s : Row n} (h : Separated t s) (i j : ℕ) :
    #(fiber t s i j) ≤ #(fiber t t.row i j) := by
  by_cases tall : ∃ x, t.col x = j ∧ i ≤ t.row x
  · obtain ⟨x,hx,ht⟩ := tall
    have inj : Set.InjOn s (fiber t s i j) := by
      intro a ha b hb e
      exact h a b e ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    rw [← card_image_of_injOn inj]
    apply le_trans _ (card_image_le (s := fiber t t.row i j) (f := t.row))
    apply card_le_card
    intro k hk
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
    have lt := (mem_filter.mp (mem_filter.mp hy).1).2
    obtain ⟨z,hz,ez⟩ := t.down x (s y) j (le_trans lt.le ht) hx.ge
    exact mem_image.mpr ⟨z, by simp [fiber,topRows,hz,ez,lt], hz⟩
  apply card_le_card
  intro x hx
  have e := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt_of_not_ge
    (fun g => tall ⟨x,e,g⟩)⟩,e⟩

lemma count (t : Numbering n) (s : Row n) (i : ℕ) :
    #(topRows s i) = ∑ j ∈ univ.image t.col, #(fiber t s i j) :=
  card_eq_sum_card_fiberwise (f := t.col) (fun x _ => mem_image_of_mem _ (mem_univ x))

/-- grp.symmetric.submodule.proof, step 1. Count the labels in the first
i rows by their columns in t. -/
theorem dominance (t s : Numbering n) (h : alt K t s.row ≠ 0) (i : ℕ) :
    #(topRows s.row i) ≤ #(topRows t.row i) := by
  rw [count t s.row, count t t.row]
  exact sum_le_sum fun j _ => capacity (separated K h) i j

def Same (t : Numbering n) (s : Row n) := ∀ i, #(topRows s i) = #(topRows t.row i)

lemma fit {t : Numbering n} {s : Row n} (hs : Same t s) (h : Separated t s) (x : Fin n) :
    ∃ y, t.row y = s x ∧ t.col y = t.col x := by
  by_contra miss
  have short (z : Fin n) (e : t.col z = t.col x) : t.row z < s x :=
    lt_of_not_ge fun g => miss (t.down z (s x) (t.col x) g e.ge)
  have strict : fiber t s (s x) (t.col x) ⊂ fiber t t.row (s x) (t.col x) := by
    refine ⟨fun z hz => ?_, fun sub => ?_⟩
    · have e := (mem_filter.mp hz).2
      simp [fiber,topRows,short z e,e]
    · have hx := sub (show x ∈ fiber t t.row (s x) (t.col x) by
        simp [fiber,topRows,short x rfl])
      simp [fiber,topRows] at hx
  have e := hs (s x)
  rw [count t s, count t t.row] at e
  apply ne_of_lt _ e; exact (sum_lt_sum (fun j _ => capacity h (s x) j)
    ⟨t.col x,mem_image_of_mem _ (mem_univ x),card_lt_card strict⟩)

lemma align {t : Numbering n} {s : Row n} (hs : Same t s) (h : Separated t s) :
    ∃ p ∈ C t, s = relabel p t.row := by
  choose q hr hc using fit hs h
  have inj : Function.Injective q := fun x y e => h x y
    ((hr x).symm.trans (e ▸ hr y : t.row (q x) = s y))
    ((hc x).symm.trans (e ▸ hc y : t.col (q x) = t.col y))
  let p := Equiv.ofBijective q (⟨inj,Finite.injective_iff_surjective.mp inj⟩)
  refine ⟨p.symm,colMem.mpr ?_,funext fun x => (hr x).symm⟩
  intro x
  exact (hc (p.symm x)).symm.trans (congrArg t.col (p.apply_symm_apply x))

lemma twist {t : Numbering n} {p : G n} (hp : p ∈ C t) (r : Row n) :
    alt K t (relabel p r) = ε K p • alt K t r := by
  unfold alt
  rw [smul_sum]
  apply sum_bij' (fun q _ => q*p) (fun q _ => q*p⁻¹)
  · exact fun q hq => colMem.mpr fun x => (colMem.mp hq _).trans (colMem.mp hp x)
  · intro q hq
    refine colMem.mpr fun x => (colMem.mp hq _).trans ?_
    simpa using (colMem.mp hp (p⁻¹ x)).symm
  · simp
  · simp
  · intro q _
    rw [mulRow, Finsupp.smul_single]
    rcases Int.units_eq_one_or (sign p) with e|e <;> simp [ε,e]

/-- grp.symmetric.submodule.proof, step 1, equal shapes. -/
theorem alternatives (t : Numbering n) (s : Row n) (hs : Same t s) :
    alt K t s = 0 ∨ alt K t s = alt K t t.row ∨ alt K t s = -alt K t t.row := by
  by_cases h : alt K t s = 0
  · exact Or.inl h
  obtain ⟨p,hp,rfl⟩ := align hs (separated K h)
  rw [twist K hp]
  rcases Int.units_eq_one_or (sign p) with e|e <;> simp [ε,e]

abbrev V (n : ℕ) := Row n →₀ K

def permute (p : G n) : Row n ≃ Row n where
  toFun := relabel p
  invFun := relabel p⁻¹
  left_inv r := by rw [← mulRow,inv_mul_cancel]; rfl
  right_inv r := by rw [← mulRow,mul_inv_cancel]; rfl

def act (p : G n) : V K n ≃ₗ[K] V K n := Finsupp.domLCongr (permute p)

lemma atRow (p : G n) (x : V K n) (r : Row n) :
    act K p x r = x (relabel p⁻¹ r) := rfl

def k (t : Numbering n) : V K n →ₗ[K] V K n :=
  ∑ p ∈ C t, ε K p • (act K p).toLinearMap

lemma expand (t : Numbering n) :
    k K t = Finsupp.linearCombination K (alt K t) := by
  refine Finsupp.lhom_ext' fun r => LinearMap.ext_ring ?_
  simp [k,act,alt,Finsupp.linearCombination_single,permute]

def specht (t : Numbering n) : Submodule K (V K n) :=
  Submodule.span K (Set.range fun p : G n => act K p (alt K t t.row))

lemma invCol {t : Numbering n} {p : G n} (hp : p ∈ C t) : p⁻¹ ∈ C t := by
  apply colMem.mpr
  intro x
  simpa using (colMem.mp hp (p⁻¹ x)).symm

lemma pairing (t : Numbering n) (x : V K n) (q : G n) :
    Finsupp.linearCombination K (fun r => x r) (act K q (alt K t t.row)) =
      k K t (act K q⁻¹ x) t.row := by
  simp only [alt,map_sum,k,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearEquiv.coe_coe,Finset.sum_apply',Finsupp.smul_apply]
  apply sum_bij' (fun p _ => p⁻¹) (fun p _ => p⁻¹) (fun _ hp => invCol hp)
    (fun _ hp => invCol hp) (fun _ _ => inv_inv _) (fun _ _ => inv_inv _)
  intro p _
  rw [atRow,atRow,inv_inv,inv_inv]
  simp [act,Finsupp.linearCombination_single,permute,ε]

/-- grp.symmetric.submodule.proof, step 2. Embed M in the free space on
all row functions by imposing the given row sizes on every support. -/
theorem dichotomy (t : Numbering n) (U : Submodule K (V K n))
    (shape : ∀ x ∈ U, ∀ r ∈ (x : V K n).support, Same t r)
    (stable : ∀ p x, x ∈ U → act K p x ∈ U) :
    specht K t ≤ U ∨ ∀ x ∈ U, ∀ y ∈ specht K t,
      Finsupp.linearCombination K (fun r => (x : V K n) r) y = 0 := by
  have multiple (x : V K n) (hx : x ∈ U) : k K t x ∈ K ∙ alt K t t.row := by
    rw [expand,Finsupp.linearCombination_apply,Finsupp.sum]
    apply Submodule.sum_mem
    intro r hr
    apply Submodule.smul_mem
    have self : alt K t t.row ∈ K ∙ alt K t t.row := Submodule.mem_span_singleton_self _
    rcases alternatives K t r (shape x hx r hr) with e|e|e
    · rw [e]; exact Submodule.zero_mem _
    · rw [e]; exact self
    · rw [e]; exact Submodule.neg_mem _ self
  by_cases zero : ∀ x ∈ U, k K t x = 0
  · right
    intro x hx
    change specht K t ≤ LinearMap.ker (Finsupp.linearCombination K (fun r => x r))
    apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    apply LinearMap.mem_ker.mpr; rw [pairing,zero _ (stable _ _ hx)]
    rfl
  push Not at zero
  obtain ⟨x,hx,hne⟩ := zero
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (multiple x hx)
  have nz : c ≠ 0 := by rintro rfl; simp [← hc] at hne
  have inside : k K t x ∈ U := by
    rw [k,LinearMap.sum_apply]
    exact Submodule.sum_mem U fun p _ => U.smul_mem _ (stable p x hx)
  rw [← hc] at inside
  have gen := U.smul_mem c⁻¹ inside
  rw [inv_smul_smul₀ nz] at gen
  left
  apply Submodule.span_le.mpr
  rintro _ ⟨q,rfl⟩
  exact stable _ _ gen

/-- grp.symmetric.submodule.proof. James's dominance, equal-shape
alternatives and invariant-subspace dichotomy over an arbitrary field. -/
theorem james (t : Numbering n) :
    (∀ s : Numbering n, alt K t s.row ≠ 0 →
      ∀ i, #(topRows s.row i) ≤ #(topRows t.row i)) ∧
    (∀ s : Row n, Same t s →
      alt K t s = 0 ∨ alt K t s = alt K t t.row ∨ alt K t s = -alt K t t.row) ∧
    (∀ U : Submodule K (V K n),
      (∀ x ∈ U, ∀ r ∈ (x : V K n).support, Same t r) →
      (∀ p x, x ∈ U → act K p x ∈ U) →
      specht K t ≤ U ∨ ∀ x ∈ U, ∀ y ∈ specht K t,
        Finsupp.linearCombination K (fun r => (x : V K n) r) y = 0) :=
  ⟨dominance K t, alternatives K t, dichotomy K t⟩

end
end Arche.Lessons.Symmetric.Submodule
