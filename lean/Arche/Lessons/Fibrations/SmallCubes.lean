import Arche.Lessons.Fibrations.CubeRetraction

/-! The division of a cube into equal small cubes, for Step 2 of top.fibrations.bundles.proof:
the faces of the small cubes, ordered by their dimension, and the lifting over one face. -/

namespace Arche.Lessons.Fibrations.SmallCubes
open Set Topology Shared
open scoped unitInterval
noncomputable section

variable {N : Type*} [Fintype N] {m : ℕ} [NeZero m]

/-- The point `x / m` of the unit interval, for `0 ≤ x ≤ m`. -/
def pt (m : ℕ) (x : ℝ) : I := projIcc 0 1 zero_le_one (x / m)

omit [NeZero m] in
lemma pt_continuous : Continuous (pt m) := continuous_projIcc.comp (continuous_id.div_const _)

lemma m_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_neZero m

lemma pt_val {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ m) : (m : ℝ) * (pt m x : ℝ) = x := by
  have := m_pos (m := m)
  rw [pt, projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one this).2 h1⟩]
  field_simp

/-- A coordinate of a vertex of a small cube. -/
def grid (m : ℕ) : Set I := {t | ∃ k : ℕ, (m : ℝ) * (t : ℝ) = k}

/-- The points of `∂I^N` and of the faces of dimension less than `d` of the small cubes. -/
def skeleton (N : Type*) (m d : ℕ) : Set (N → I) :=
  {x | x ∈ Cube.boundary N ∨ ∃ S : Finset N, S.card < d ∧ ∀ i ∉ S, x i ∈ grid m}

/-- A face of a small cube: the coordinates in `S` run through intervals of length `1/m` and the
others are fixed. -/
def face (f : Finset N × (N → Fin m)) : Set (N → I) :=
  {x | (∀ i ∈ f.1, ((f.2 i : ℕ) : ℝ) ≤ m * (x i : ℝ) ∧ m * (x i : ℝ) ≤ (f.2 i : ℕ) + 1) ∧
    ∀ i ∉ f.1, (m : ℝ) * (x i : ℝ) = (f.2 i : ℕ)}

/-- The dimension of the face is `d`, and it is not contained in `∂I^N`. -/
def Inner (d : ℕ) (f : Finset N × (N → Fin m)) : Prop :=
  f.1.card = d ∧ ∀ i ∉ f.1, (f.2 i : ℕ) ≠ 0

/-- The interval number `j` of the time. -/
def slab (m j : ℕ) : Set I := {t | (j : ℝ) ≤ m * (t : ℝ) ∧ m * (t : ℝ) ≤ j + 1}

omit [Fintype N] [NeZero m] in
lemma isClosed_face (f : Finset N × (N → Fin m)) : IsClosed (face f) := by
  simp only [face, ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun _ => ?_)
    (isClosed_iInter fun i => isClosed_iInter fun _ => ?_)
  · exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  · exact isClosed_eq (by fun_prop) (by fun_prop)

omit [NeZero m] in
lemma isClosed_slab (j : ℕ) : IsClosed (slab m j) := by
  simp only [slab, ofPred_and]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_le (by fun_prop) (by fun_prop))

lemma isClosed_grid : IsClosed (grid m) := by
  have : grid m = ⋃ k : Fin (m + 1), {t : I | (m : ℝ) * (t : ℝ) = (k : ℕ)} := by
    ext t
    simp only [grid, mem_ofPred, mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨⟨k, ?_⟩, hk⟩
      have h : (k : ℝ) ≤ m := by
        rw [← hk]
        exact mul_le_of_le_one_right m_pos.le t.2.2
      exact Nat.lt_succ_of_le (by exact_mod_cast h)
    · rintro ⟨k, hk⟩
      exact ⟨k, hk⟩
  rw [this]
  exact isClosed_iUnion_of_finite fun k => isClosed_eq (by fun_prop) (by fun_prop)

lemma isClosed_skeleton (d : ℕ) : IsClosed (skeleton N m d) := by
  have : skeleton N m d = Cube.boundary N ∪
      ⋃ S : {S : Finset N // S.card < d}, ⋂ i : {i // i ∉ S.1}, {x | x i ∈ grid m} := by
    ext x
    simp [skeleton]
  rw [this]
  exact (isClosed_boundary N).union (isClosed_iUnion_of_finite fun S =>
    isClosed_iInter fun i => isClosed_grid.preimage (continuous_apply (A := fun _ : N => I) i.1))

omit [Fintype N] in
/-- An inner face of dimension `d` meets the faces of smaller dimension and `∂I^N` only in its
own border. -/
lemma face_border {d : ℕ} {f : Finset N × (N → Fin m)} (hf : Inner d f) {x : N → I}
    (hx : x ∈ face f) (h : x ∈ skeleton N m d) :
    ∃ i ∈ f.1, (m : ℝ) * (x i : ℝ) = (f.2 i : ℕ) ∨ (m : ℝ) * (x i : ℝ) = (f.2 i : ℕ) + 1 := by
  have mp := m_pos (m := m)
  rcases h with ⟨i, hi⟩ | ⟨S, hS, hg⟩
  · have lt : ((f.2 i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (f.2 i).2
    by_cases hi' : i ∈ f.1
    · refine ⟨i, hi', ?_⟩
      rcases hi with e | e
      · left
        have := (hx.1 i hi').1
        rw [e] at this ⊢
        have n : (0 : ℝ) ≤ (f.2 i : ℕ) := Nat.cast_nonneg _
        simp only [Icc.coe_zero, mul_zero] at this ⊢
        linarith
      · right
        have := (hx.1 i hi').2
        rw [e] at this ⊢
        simp only [Icc.coe_one, mul_one] at this ⊢
        linarith
    · exfalso
      have e' := hx.2 i hi'
      rcases hi with e | e <;> rw [e] at e'
      · exact hf.2 i hi' (by simpa using e'.symm)
      · simp only [Icc.coe_one, mul_one] at e'
        linarith
  · obtain ⟨i, hi, hn⟩ : ∃ i ∈ f.1, i ∉ S := by
      by_contra h
      push Not at h
      have := Finset.card_le_card (show f.1 ⊆ S from h)
      rw [hf.1] at this
      omega
    refine ⟨i, hi, ?_⟩
    obtain ⟨k, hk⟩ := hg i hn
    have b := hx.1 i hi
    rw [hk] at b ⊢
    have h1 : (f.2 i : ℕ) ≤ k := by exact_mod_cast b.1
    have h2 : k ≤ (f.2 i : ℕ) + 1 := by exact_mod_cast b.2
    rcases (show k = (f.2 i : ℕ) ∨ k = (f.2 i : ℕ) + 1 by omega) with rfl | rfl
    · left; rfl
    · right; push_cast; rfl

omit [Fintype N] [NeZero m] in
/-- The border of a face of dimension `d` consists of faces of smaller dimension. -/
lemma border_face [DecidableEq N] {d : ℕ} {f : Finset N × (N → Fin m)} (hf : Inner d f)
    {x : N → I} (hx : x ∈ face f) {i : N} (hi : i ∈ f.1) (hg : x i ∈ grid m) :
    x ∈ skeleton N m d := by
  refine Or.inr ⟨f.1.erase i, ?_, fun l hl => ?_⟩
  · rw [← hf.1]
    exact Finset.card_erase_lt_of_mem hi
  · by_cases e : l = i
    · exact e ▸ hg
    · exact ⟨_, hx.2 l fun h => hl (Finset.mem_erase.2 ⟨e, h⟩)⟩

omit [Fintype N] in
/-- Every point outside of the smaller faces and of `∂I^N` is in an inner face. -/
lemma exists_face {d : ℕ} {x : N → I} (hx : x ∈ skeleton N m (d + 1))
    (h : x ∉ skeleton N m d) : ∃ f : Finset N × (N → Fin m), Inner d f ∧ x ∈ face f := by
  have mp := m_pos (m := m)
  rcases hx with hx | ⟨S, hS, hg⟩
  · exact (h (Or.inl hx)).elim
  have hc : S.card = d := by
    by_contra hc
    exact h (Or.inr ⟨S, by omega, hg⟩)
  have h0 (i) : 0 < (x i : ℝ) := lt_of_le_of_ne (x i).2.1 fun e =>
    h (Or.inl ⟨i, Or.inl (Subtype.ext e.symm)⟩)
  have h1 (i) : (x i : ℝ) < 1 := lt_of_le_of_ne (x i).2.2 fun e =>
    h (Or.inl ⟨i, Or.inr (Subtype.ext e)⟩)
  have np (i) : 0 ≤ (m : ℝ) * x i := (mul_pos mp (h0 i)).le
  let a : N → Fin m := fun i => ⟨⌊(m : ℝ) * x i⌋₊, by
    rw [Nat.floor_lt (np i)]
    exact mul_lt_of_lt_one_right mp (h1 i)⟩
  have ha (i) (hi : i ∉ S) : (m : ℝ) * x i = (a i : ℕ) := by
    obtain ⟨k, hk⟩ := hg i hi
    change _ = ((⌊(m : ℝ) * x i⌋₊ : ℕ) : ℝ)
    rw [hk, Nat.floor_natCast]
  refine ⟨(S, a), ⟨hc, fun i hi e => ?_⟩, fun i _ => ⟨Nat.floor_le (np i), ?_⟩, ha⟩
  · have := ha i hi
    change (a i : ℕ) = 0 at e
    rw [e, Nat.cast_zero] at this
    exact (mul_pos mp (h0 i)).ne' this
  · exact (Nat.lt_floor_add_one _).le

omit [Fintype N] [NeZero m] in
/-- This inner face is unique. -/
lemma face_unique {d : ℕ} {f f' : Finset N × (N → Fin m)} (hf : Inner d f) (hf' : Inner d f')
    {x : N → I} (hx : x ∈ face f) (hx' : x ∈ face f') (h : x ∉ skeleton N m d) : f = f' := by
  classical
  have key {f : Finset N × (N → Fin m)} (hf : Inner d f) (hx : x ∈ face f) (i : N) :
      i ∈ f.1 ↔ x i ∉ grid m :=
    ⟨fun hi hg => h (border_face hf hx hi hg), fun hg => by
      by_contra hi
      exact hg ⟨_, hx.2 i hi⟩⟩
  have e : f.1 = f'.1 := Finset.ext fun i => (key hf hx i).trans (key hf' hx' i).symm
  refine Prod.ext e (funext fun i => Fin.ext ?_)
  by_cases hi : i ∈ f.1
  · have hg := (key hf hx i).1 hi
    have b := hx.1 i hi
    have b' := hx'.1 i (e ▸ hi)
    have s := lt_of_le_of_ne b.2 fun e => hg ⟨(f.2 i : ℕ) + 1, by rw [e]; push_cast; rfl⟩
    have s' := lt_of_le_of_ne b'.2 fun e => hg ⟨(f'.2 i : ℕ) + 1, by rw [e]; push_cast; rfl⟩
    have l : (f.2 i : ℕ) < (f'.2 i : ℕ) + 1 := by exact_mod_cast b.1.trans_lt s'
    have l' : (f'.2 i : ℕ) < (f.2 i : ℕ) + 1 := by exact_mod_cast b'.1.trans_lt s
    omega
  · have := (hx.2 i hi).symm.trans (hx'.2 i (e ▸ hi))
    exact_mod_cast this

open Classical in
/-- The affine map of the unit cube onto a face. -/
def inside (f : Finset N × (N → Fin m)) (y : f.1 → I) : N → I := fun i =>
  if h : i ∈ f.1 then pt m ((f.2 i : ℕ) + (y ⟨i, h⟩ : ℝ)) else pt m (f.2 i : ℕ)

/-- Its inverse, continued to the whole cube. -/
def outside (f : Finset N × (N → Fin m)) (x : N → I) : f.1 → I := fun i =>
  projIcc 0 1 zero_le_one (m * (x i : ℝ) - (f.2 i : ℕ))

omit [NeZero m] [Fintype N] in
lemma inside_continuous (f : Finset N × (N → Fin m)) : Continuous (inside f) := by
  refine continuous_pi fun i => ?_
  unfold inside
  split
  · exact pt_continuous.comp (by fun_prop)
  · exact continuous_const

omit [NeZero m] [Fintype N] in
lemma outside_continuous (f : Finset N × (N → Fin m)) : Continuous (outside f) :=
  continuous_pi fun _ => continuous_projIcc.comp (by fun_prop)

omit [Fintype N] in
lemma inside_mem (f : Finset N × (N → Fin m)) (y : f.1 → I) : inside f y ∈ face f := by
  have lt (i) : ((f.2 i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (f.2 i).2
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have e : (m : ℝ) * (inside f y i : ℝ) = (f.2 i : ℕ) + (y ⟨i, hi⟩ : ℝ) := by
      simp only [inside, hi, dite_true]
      exact pt_val (add_nonneg (Nat.cast_nonneg _) (y _).2.1)
        (by linarith [lt i, (y ⟨i, hi⟩).2.2])
    rw [e]
    constructor <;> linarith [(y ⟨i, hi⟩).2.1, (y ⟨i, hi⟩).2.2]
  · simp only [inside, hi, dite_false]
    exact pt_val (Nat.cast_nonneg _) (by linarith [lt i])

omit [Fintype N] in
lemma inside_outside {f : Finset N × (N → Fin m)} {x : N → I} (hx : x ∈ face f) :
    inside f (outside f x) = x := by
  have mp := m_pos (m := m)
  have back (t : I) {c : ℝ} (hc : c = m * (t : ℝ)) : pt m c = t := by
    rw [pt, hc, mul_div_cancel_left₀ _ mp.ne', projIcc_val]
  funext i
  by_cases hi : i ∈ f.1
  · simp only [inside, hi, dite_true]
    apply back
    have b := hx.1 i hi
    simp only [outside]
    rw [projIcc_of_mem zero_le_one ⟨by linarith [b.1], by linarith [b.2]⟩]
    ring
  · simp only [inside, hi, dite_false]
    exact back _ (hx.2 i hi).symm

omit [Fintype N] in
lemma inside_border {d : ℕ} {f : Finset N × (N → Fin m)} (hf : Inner d f) {y : f.1 → I}
    (hy : y ∈ Cube.boundary f.1) : inside f y ∈ skeleton N m d := by
  classical
  obtain ⟨⟨i, hi⟩, h⟩ := hy
  refine border_face hf (inside_mem f y) hi ?_
  have lt : ((f.2 i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (f.2 i).2
  simp only [inside, hi, dite_true]
  rcases h with h | h <;> rw [h]
  · exact ⟨f.2 i, by rw [pt_val (by simp) (by simp)]; simp⟩
  · exact ⟨(f.2 i : ℕ) + 1, by rw [pt_val (by simp; positivity) (by simpa using lt)]; simp⟩

omit [Fintype N] in
lemma outside_border {d : ℕ} {f : Finset N × (N → Fin m)} (hf : Inner d f) {x : N → I}
    (hx : x ∈ face f) (h : x ∈ skeleton N m d) : outside f x ∈ Cube.boundary f.1 := by
  obtain ⟨i, hi, e | e⟩ := face_border hf hx h
  · exact ⟨⟨i, hi⟩, Or.inl (by simp only [outside, e, sub_self]; exact projIcc_left zero_le_one)⟩
  · refine ⟨⟨i, hi⟩, Or.inr ?_⟩
    simp only [outside, e, add_sub_cancel_left]
    exact projIcc_right zero_le_one

end
end Arche.Lessons.Fibrations.SmallCubes
