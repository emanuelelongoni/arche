import Arche.Lessons.Next.LinCanonical.SizeThree

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry2.Decides
open Polynomial Matrix Arche.Lessons.ModulesPid.RationalForm
open Arche.Lessons.Next.LinCanonical.SizeThree
noncomputable section

abbrev Four := Matrix (Fin 4) (Fin 4) ℂ

def Determines (p : ℂ[X]) : Prop :=
  ∀ A B : Four, A.charpoly = p → B.charpoly = p → minpoly ℂ A = minpoly ℂ B → ModulesPid.RationalForm.Similar A B

private lemma not_fourth {p : ℂ[X]} {x y : ℂ} (hx : p.IsRoot x) (hy : p.IsRoot y)
    (hne : x ≠ y) (a : ℂ[X]) (da : a.natDegree = 1) : p ≠ a ^ 4 := by
  rintro rfl
  simp [IsRoot] at hx hy
  exact hne (subsingleton_isRoot_of_natDegree_eq_one da hx hy)

/-- If two linear terms precede the last factor, divisibility forces them equal.
Their product cannot divide the last factor unless the whole product is a fourth power. -/
private lemma shape {m p : ℂ[X]} {l : List ℂ[X]}
    (no : ∀ a : ℂ[X], a.natDegree = 1 → p ≠ a ^ 4)
    (hp : (l ++ [m]).prod = p) (dp : p.natDegree = 4)
    (mem : ∀ a ∈ l ++ [m], a.Monic ∧ 0 < a.natDegree)
    (div : (l ++ [m]).Pairwise (· ∣ ·)) :
    (l = [] ∧ l.prod = 1) ∨
    (l = [l.prod] ∧ 0 < l.prod.natDegree ∧ l.prod ∣ m) ∨
    (∃ a : ℂ[X], l = [a,a] ∧ a.Monic ∧ a.natDegree = 1 ∧ ¬ l.prod ∣ m) := by
  obtain ⟨hm, dm⟩ := mem m (by simp)
  have deg : (l.map natDegree).sum + m.natDegree = 4 := by
    have d := natDegree_multiset_prod_of_monic ((l ++ [m]) : Multiset ℂ[X])
      fun f hf => (mem f hf).1
    simpa [hp, dp] using d.symm
  by_cases one : m.natDegree = 1
  · have eq : ∀ a ∈ l, a = m := by
      intro a ha
      obtain ⟨ma, da⟩ := mem a (by simp [ha])
      exact (eq_of_monic_of_dvd_of_natDegree_le ma hm
        ((List.pairwise_append.mp div).2.2 a ha m (by simp)) (by omega)).symm
    have rep := List.eq_replicate_of_mem eq
    rw [rep] at deg hp
    simp [one] at deg
    exfalso
    apply no m one
    rw [← hp, show l.length = 3 by omega, List.prod_append, List.prod_replicate,
      List.prod_singleton, ← pow_succ]
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · exact .inl ⟨rfl, rfl⟩
  · right; left
    simpa using And.intro (mem a (by simp)).2
      ((List.pairwise_append.mp div).2.2 a (by simp) m (by simp))
  obtain ⟨ma, da⟩ := mem a (by simp)
  obtain ⟨mb, db⟩ := mem b (by simp)
  simp only [List.map_cons, List.sum_cons] at deg
  have empty : l = [] := by
    cases l with
    | nil => rfl
    | cons c t =>
      have := (mem c (by simp)).2
      simp only [List.map_cons, List.sum_cons] at deg
      omega
  subst l
  have ab : a ∣ b := (List.pairwise_cons.mp div).1 b (by simp)
  have beq : b = a := eq_of_monic_of_dvd_of_natDegree_le ma mb ab (by omega)
  subst b
  right; right
  refine ⟨a, rfl, ma, by omega, ?_⟩
  simp only [List.prod_cons, List.prod_nil, mul_one]
  intro dvd
  have meq : m = a * a := eq_of_monic_of_dvd_of_natDegree_le (ma.mul ma) hm dvd
    (by rw [ma.natDegree_mul ma]; omega)
  apply no a (by omega)
  rw [← hp, meq]
  simp only [List.cons_append, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
  ring

private lemma unique {p : ℂ[X]} (no : ∀ a : ℂ[X], a.natDegree = 1 → p ≠ a ^ 4) :
    Determines p := by
  intro A B ha hb hm
  obtain ⟨l, a, _⟩ := list_unique A
  obtain ⟨r, b, _⟩ := list_unique B
  obtain ⟨as, rfl, ca⟩ := list_polys a
  obtain ⟨bs, rfl, cb⟩ := list_polys b
  rw [← hm] at b cb
  have dp : p.natDegree = 4 := by rw [← ha, charpoly_natDegree_eq_dim]; simp
  have sa := shape no (ca.trans ha) dp (list_members a).1 (list_members a).2
  have sb := shape no (cb.trans hb) dp (list_members b).1 (list_members b).2
  have prod : as.prod = bs.prod := by
    have h := (ca.trans ha).trans (cb.trans hb).symm
    rw [List.prod_append, List.prod_append, List.prod_singleton] at h
    exact mul_right_cancel₀ (minpoly.monic A.isIntegral).ne_zero h
  have eq : as = bs := by
    rw [prod] at sa
    rcases sa with ⟨e, h⟩ | ⟨e, d, h⟩ | ⟨f, e, mf, df, h⟩ <;>
      rcases sb with ⟨e', h'⟩ | ⟨e', d', h'⟩ | ⟨g, e', mg, dg, h'⟩
    · rw [e, e']
    · simp [h] at d'
    · simp [h] at h'
    · simp [h'] at d
    · exact e.trans e'.symm
    · exact (h' h).elim
    · simp [h'] at h
    · exact (h h').elim
    · rw [e, e'] at prod ⊢
      simp only [List.prod_cons, List.prod_nil, mul_one] at prod
      have dvd : f ∣ g * g := prod ▸ dvd_mul_right f f
      have fg := (prime_of_natDegree_eq_one df).dvd_or_dvd dvd
      rw [eq_of_monic_of_dvd_of_natDegree_le mf mg (fg.elim id id) (by omega)]
  subst bs
  exact similar_of_list a b

private lemma realize (s : Factors ℂ) (card : ∑ i, s.d i = 4) :
    ∃ A : Four, HasList A (List.ofFn s.f) := by
  let e : Fin 4 ≃ Idx s := Fintype.equivOfCardEq (by simp [Idx, Fintype.card_sigma, card])
  let r := Equiv.refl (Idx s)
  let I := (1 : Mat (Idx s) ℂ)
  refine ⟨(normal s).submatrix e e, s, ?_, rfl⟩
  refine ⟨I.submatrix e r, I.submatrix r e, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, show I * I = I from Matrix.one_mul _, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, show I * I = I from Matrix.one_mul _, submatrix_one_equiv]
  · change _ = I.submatrix e r * (normal s).submatrix r r
    rw [submatrix_mul_equiv, submatrix_mul_equiv, show normal s * I = normal s from Matrix.mul_one _,
      show I * normal s = normal s from Matrix.one_mul _]

private def blocks {k : ℕ} (d : Fin k → ℕ) (pos : ∀ i, 0 < d i) (mono : Monotone d) :
    Factors ℂ where
  k := k
  d := d
  f i := X ^ d i
  deg _ := natDegree_X_pow _
  pos := pos
  monic _ := monic_X_pow _
  chain _ _ h := pow_dvd_pow X (mono h)

private lemma bad : ¬ Determines (X ^ 4) := by
  let s := blocks ![2,2] (by decide) (by intro i j h; fin_cases i <;> fin_cases j <;> decide)
  let t := blocks ![1,1,2] (by decide) (by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | decide | exact absurd h (by decide))
  obtain ⟨A, ha⟩ := realize s (by change ∑ i : Fin 2, ![2,2] i = 4; decide)
  obtain ⟨B, hb⟩ := realize t (by change ∑ i : Fin 3, ![1,1,2] i = 4; decide)
  have a : HasList A [X^2, X^2] := by simpa [s, blocks, List.ofFn_succ] using ha
  have b : HasList B [X, X, X^2] := by simpa [t, blocks, List.ofFn_succ] using hb
  obtain ⟨l, el, ca⟩ := list_polys a
  obtain ⟨r, er, cb⟩ := list_polys b
  rw [← el] at ca
  rw [← er] at cb
  have ma : X^2 = minpoly ℂ A := by simpa using congrArg List.head? (congrArg List.reverse el)
  have mb : X^2 = minpoly ℂ B := by simpa using congrArg List.head? (congrArg List.reverse er)
  intro h
  have sim := h A B (by rw [← ca]; simp; ring) (by rw [← cb]; simp; ring) (ma.symm.trans mb)
  have eq := (list_unique A).unique a (list_of_similar sim b)
  simpa using congrArg List.length eq

theorem when_mu_decides :
    ¬ Determines (X ^ 4) ∧ Determines (X ^ 2 * (X - 1) ^ 2) ∧
      Determines (X ^ 3 * (X - 1)) ∧ Determines (X ^ 4 - 1) := by
  refine ⟨bad, unique ?_, unique ?_, unique ?_⟩
  · exact not_fourth (x := 0) (y := 1) (by simp [IsRoot]) (by simp [IsRoot]) zero_ne_one
  · exact not_fourth (x := 0) (y := 1) (by simp [IsRoot]) (by simp [IsRoot]) zero_ne_one
  · exact not_fourth (x := -1) (y := 1) (by norm_num [IsRoot]) (by simp [IsRoot]) (by norm_num)

end
end Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry2.Decides
