import Mathlib.GroupTheory.CoprodI
import Mathlib.Tactic

/-! A test for free subgroups of a free product (the second section of
grp.undecidable.adian-rabin.proof). -/
namespace Arche.Lessons.Undecidable.FreeSubgroups
open Monoid CoprodI
open scoped Classical

section reduced
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- The reduced sequence of an element of a free product. -/
noncomputable def red (x : CoprodI G) : List (Σ i, G i) := (Word.equiv x).toList

abbrev Chain (L : List (Σ i, G i)) : Prop := L.IsChain fun a b => a.1 ≠ b.1

lemma red_ne_one (x : CoprodI G) : ∀ l ∈ red x, l.2 ≠ 1 := (Word.equiv x).ne_one
lemma red_chain (x : CoprodI G) : Chain (red x) := (Word.equiv x).chain_ne

lemma prod_red (x : CoprodI G) : ((red x).map fun l => of l.2).prod = x :=
  Word.equiv.symm_apply_apply x

lemma red_prod (L : List (Σ i, G i)) (h : ∀ l ∈ L, l.2 ≠ 1) (c : Chain L) :
    red (L.map fun l => of l.2).prod = L :=
  congrArg Word.toList (Word.equiv.apply_symm_apply ⟨L, h, c⟩)

@[simp] lemma red_one : red (1 : CoprodI G) = [] := red_prod [] (by simp) List.isChain_nil

lemma red_ne_nil {x : CoprodI G} (h : x ≠ 1) : red x ≠ [] := by
  intro e
  have := prod_red x
  rw [e] at this
  exact h this.symm

lemma red_of {i : ι} {x : G i} (h : x ≠ 1) : red (of x) = [⟨i, x⟩] := by
  simpa using red_prod [⟨i, x⟩] (by simpa using h) (List.isChain_singleton _)

lemma red_two {i j : ι} {x : G i} {y : G j} (hx : x ≠ 1) (hy : y ≠ 1) (h : i ≠ j) :
    red (of x * of y) = [⟨i, x⟩, ⟨j, y⟩] := by
  simpa using red_prod [⟨i, x⟩, ⟨j, y⟩] (by simp [hx, hy]) (by simpa using h)

end reduced

section syllables
variable {J : Type*}

/-- The element of the free group with the given syllables. -/
def val (S : List (J × ℤ)) : FreeGroup J := (S.map fun p => FreeGroup.of p.1 ^ p.2).prod

def Syl (S : List (J × ℤ)) : Prop := (∀ p ∈ S, p.2 ≠ 0) ∧ S.IsChain fun a b => a.1 ≠ b.1

lemma val_cons (p : J × ℤ) (S) : val (p :: S) = FreeGroup.of p.1 ^ p.2 * val S := by simp [val]
lemma val_append (S T : List (J × ℤ)) : val (S ++ T) = val S * val T := by simp [val]

lemma syllables_cons (j : J) (e : ℤ) (he : e ≠ 0) (S) (h : Syl S) :
    ∃ T, Syl T ∧ val T = FreeGroup.of j ^ e * val S := by
  rcases S with _ | ⟨⟨i, k⟩, S⟩
  · exact ⟨[(j, e)], ⟨by simpa using he, List.isChain_singleton _⟩, by simp [val]⟩
  by_cases hij : j = i
  · subst hij
    by_cases hk : e + k = 0
    · refine ⟨S, ⟨fun p hp => h.1 p (List.mem_cons_of_mem _ hp), h.2.tail⟩, ?_⟩
      rw [val_cons, ← mul_assoc, ← zpow_add, hk, zpow_zero, one_mul]
    · refine ⟨(j, e + k) :: S, ⟨?_, ?_⟩, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hk
        · exact h.1 p (List.mem_cons_of_mem _ hp)
      · rw [List.isChain_cons]
        exact List.isChain_cons.mp h.2
      · rw [val_cons, val_cons, ← mul_assoc, ← zpow_add]
  · refine ⟨(j, e) :: (i, k) :: S, ⟨?_, List.isChain_cons_cons.mpr ⟨hij, h.2⟩⟩, val_cons _ _⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact he
    · exact h.1 p hp

lemma syllables (x : FreeGroup J) : ∃ S, Syl S ∧ val S = x := by
  have key (L : List (J × Bool)) : ∃ S, Syl S ∧ val S = FreeGroup.mk L := by
    induction L with
    | nil => exact ⟨[], ⟨by simp, List.isChain_nil⟩, rfl⟩
    | cons l L ih =>
      obtain ⟨S, hS, e⟩ := ih
      rcases l with ⟨j, b⟩
      have : FreeGroup.mk ((j, b) :: L) = FreeGroup.mk [(j, b)] * FreeGroup.mk L := rfl
      rw [this, ← e]
      cases b
      · obtain ⟨T, hT, eT⟩ := syllables_cons j (-1) (by simp) S hS
        exact ⟨T, hT, by rw [eT, zpow_neg_one]; rfl⟩
      · obtain ⟨T, hT, eT⟩ := syllables_cons j 1 (by simp) S hS
        exact ⟨T, hT, by rw [eT, zpow_one]; rfl⟩
  obtain ⟨L, rfl⟩ := Quot.exists_rep x
  exact key L

/-- A conjugate of a nontrivial word is one syllable, or its first and its last syllable belong to
different letters. -/
lemma cyclic (n : ℕ) : ∀ S : List (J × ℤ), S.length ≤ n → Syl S → S ≠ [] →
    ∃ c T, Syl T ∧ c * val S * c⁻¹ = val T ∧
      ((∃ p, T = [p]) ∨ ∃ p M q, T = p :: (M ++ [q]) ∧ q.1 ≠ p.1) := by
  induction n with
  | zero => intro S h _ hn; exact absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp h)) hn
  | succ n ih =>
    intro S hl hS hn
    rcases S with _ | ⟨p, S⟩
    · exact absurd rfl hn
    rcases S.eq_nil_or_concat with rfl | ⟨M, q, rfl⟩
    · exact ⟨1, [p], hS, by simp, Or.inl ⟨p, rfl⟩⟩
    rw [List.concat_eq_append] at *
    by_cases hpq : q.1 = p.1
    swap
    · exact ⟨1, _, hS, by simp, Or.inr ⟨p, M, q, rfl, hpq⟩⟩
    have hM : M ≠ [] := by
      rintro rfl
      exact (List.isChain_cons_cons.mp hS.2).1 hpq.symm
    have hc : (p :: M).IsChain (fun a b : J × ℤ => a.1 ≠ b.1) := by
      have := hS.2
      rw [← List.cons_append] at this
      exact this.left_of_append
    have hMq : (M ++ [q]).IsChain (fun a b : J × ℤ => a.1 ≠ b.1) := hS.2.tail
    have e : FreeGroup.of p.1 ^ q.2 * val (p :: (M ++ [q])) * (FreeGroup.of p.1 ^ q.2)⁻¹ =
        FreeGroup.of p.1 ^ (q.2 + p.2) * val M := by
      rw [val_cons, val_append]
      simp only [val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hpq, zpow_add]
      group
    by_cases hk : q.2 + p.2 = 0
    · obtain ⟨c, T, hT, eT, h⟩ := ih M (by simp at hl; omega)
        ⟨fun r hr => hS.1 r (by simp [hr]), hc.tail⟩ hM
      refine ⟨c * FreeGroup.of p.1 ^ q.2, T, hT, ?_, h⟩
      rw [hk, zpow_zero, one_mul] at e
      rw [← eT, ← e]; group
    · refine ⟨_, (p.1, q.2 + p.2) :: M, ⟨?_, ?_⟩, e.trans (val_cons (p.1, q.2 + p.2) M).symm, Or.inr ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hk
        · exact hS.1 r (by simp [hr])
      · rw [List.isChain_cons]; exact List.isChain_cons.mp hc
      · obtain ⟨M', r, hr⟩ := M.eq_nil_or_concat.resolve_left hM
        rw [List.concat_eq_append] at hr
        refine ⟨_, M', r, by rw [hr], ?_⟩
        rw [hr, List.append_assoc] at hMq
        have := (List.isChain_cons_cons.mp hMq.right_of_append).1
        rwa [hpq] at this
end syllables

section test
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {J : Type*} (z g : J → CoprodI G)

/-- The assumption of the test: for `j ≠ l` and `k, k' ≠ 0` the reduced sequences of the three
factors of `z_j^k (g_j g_l⁻¹) z_l^k'` are not empty and form a reduced sequence together. -/
def Fits : Prop := ∀ j l, j ≠ l → ∀ k k' : ℤ, k ≠ 0 → k' ≠ 0 →
  red (z j ^ k) ≠ [] ∧ red (g j * (g l)⁻¹) ≠ [] ∧ red (z l ^ k') ≠ [] ∧
    Chain (red (z j ^ k) ++ red (g j * (g l)⁻¹) ++ red (z l ^ k'))

variable {z g}

/-- The sequences of all factors of a cyclically reduced word form a reduced sequence. -/
lemma sequence (F : Fits z g) (j₀ : J) (S : List (J × ℤ)) : ∀ (p : J × ℤ), Syl (p :: S) →
    ((p :: S).getLast (by simp)).1 ≠ j₀ →
    ∃ t, let R := red (z p.1 ^ p.2) ++ t
      Chain R ∧ (∀ l ∈ R, l.2 ≠ 1) ∧ (R.map fun l => of l.2).prod =
        g p.1 * FreeGroup.lift (fun j => (g j)⁻¹ * z j * g j) (val (p :: S)) * (g j₀)⁻¹ := by
  have pw (j : J) (k : ℤ) : ((g j)⁻¹ * z j * g j) ^ k = (g j)⁻¹ * z j ^ k * g j := by
    simpa using conj_zpow (i := k) (a := (g j)⁻¹) (b := z j)
  induction S with
  | nil =>
    intro p hS hj
    obtain ⟨-, -, -, hc⟩ := F p.1 j₀ (by simpa using hj) p.2 1 (hS.1 p (by simp)) one_ne_zero
    refine ⟨red (g p.1 * (g j₀)⁻¹), hc.left_of_append, ?_, ?_⟩
    · intro l hl
      rcases List.mem_append.mp hl with hl | hl <;> exact red_ne_one _ _ hl
    · rw [List.map_append, List.prod_append, prod_red, prod_red]
      simp only [val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        map_zpow, FreeGroup.lift_apply_of, pw]
      group
  | cons q S ih =>
    intro p hS hj
    have hpq := (List.isChain_cons_cons.mp hS.2).1
    obtain ⟨t, hc, h1, hp⟩ := ih q ⟨fun r hr => hS.1 r (List.mem_cons_of_mem _ hr), hS.2.tail⟩
      (by simpa using hj)
    obtain ⟨-, -, hn, hc'⟩ := F p.1 q.1 hpq p.2 q.2 (hS.1 p (by simp)) (hS.1 q (by simp))
    refine ⟨red (g p.1 * (g q.1)⁻¹) ++ (red (z q.1 ^ q.2) ++ t), ?_, ?_, ?_⟩
    · have := hc'.append_overlap hc hn
      simpa only [List.append_assoc] using this
    · intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact red_ne_one _ _ hl
      rcases List.mem_append.mp hl with hl | hl
      · exact red_ne_one _ _ hl
      · exact h1 _ hl
    · rw [List.map_append, List.prod_append, prod_red, List.map_append, List.prod_append, prod_red,
        hp, val_cons p, map_mul, map_zpow, FreeGroup.lift_apply_of, pw]
      group

/-- A test for free subgroups: the elements `u_j = g_j⁻¹ z_j g_j` are a basis of a free subgroup. -/
theorem test [Nontrivial J] (F : Fits z g) :
    Function.Injective (FreeGroup.lift fun j => (g j)⁻¹ * z j * g j) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hne
  obtain ⟨S, hS, rfl⟩ := syllables x
  have hn : S ≠ [] := by rintro rfl; exact hne rfl
  obtain ⟨c, T, hT, eT, h⟩ := cyclic S.length S le_rfl hS hn
  have h1 : FreeGroup.lift (fun j => (g j)⁻¹ * z j * g j) (val T) = 1 := by
    rw [← eT]; simp [hx]
  rcases h with ⟨p, rfl⟩ | ⟨p, M, q, rfl, hqp⟩
  · -- the element is conjugate to a power of `z_j`
    obtain ⟨l, hl⟩ := exists_ne p.1
    apply (F p.1 l hl.symm p.2 1 (hT.1 p (by simp)) one_ne_zero).1
    have e : z p.1 ^ p.2 = 1 := by
      have := conj_zpow (i := p.2) (a := (g p.1)⁻¹) (b := z p.1)
      simp only [val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        map_zpow, FreeGroup.lift_apply_of] at h1
      rw [inv_inv] at this
      rw [this] at h1
      simpa [mul_assoc, inv_mul_eq_one] using h1
    rw [e, red_one]
  · obtain ⟨t, hc, hi, e⟩ := sequence F p.1 (M ++ [q]) p hT (by
      rw [List.getLast_cons (by simp), List.getLast_append_singleton]; exact hqp)
    rw [h1, mul_one, mul_inv_cancel] at e
    have := red_prod _ hi hc
    rw [e, red_one] at this
    apply (F p.1 q.1 hqp.symm p.2 1 (hT.1 p (by simp)) one_ne_zero).1
    exact (List.append_eq_nil_iff.mp this.symm).1
end test

end Arche.Lessons.Undecidable.FreeSubgroups
