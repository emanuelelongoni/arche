import Arche.Lessons.Next.LinCanonical.SizeThree


namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry2.Classes

open Polynomial Matrix Arche.Lessons.ModulesPid.RationalForm
open Arche.Lessons.Next.LinCanonical.SizeThree
noncomputable section

/-- Count actual similarity classes by their complete invariant. -/
def classes (p q : ℂ[X]) : Set (List ℂ[X]) :=
  {l | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
    (A : Mat ι ℂ), A.charpoly = p ∧ minpoly ℂ A = q ∧ HasList A l}

lemma complete {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Mat ι ℂ}
    {l r : List ℂ[X]} (ha : HasList A l) (hb : HasList B r) :
    Arche.Lessons.ModulesPid.RationalForm.Similar A B ↔ l = r := by
  obtain ⟨_,_,u⟩ := list_unique A
  exact ⟨fun h => (u l ha).trans (u r (list_of_similar h hb)).symm,
    fun h => similar_of_list ha (h.symm ▸ hb)⟩

private lemma first {a b L R : ℂ[X]} (ma : a.Monic) (da : a.natDegree = 1)
    (ml : L.Monic) (dl : L.natDegree = 1) (mr : R.Monic) (dr : R.natDegree = 1)
    (ab : a ∣ b) (e : a * b = L ^ 2 * R) : a = L := by
  have pr := (irreducible_of_natDegree_eq_one da).prime
  suffices a ∣ L from (eq_of_monic_of_dvd_of_natDegree_le ma ml this (by omega)).symm
  rcases pr.dvd_or_dvd (show a ∣ L ^ 2 * R by rw [← e]; exact dvd_mul_right _ _) with h|h
  · exact pr.dvd_of_dvd_pow h
  · have eq := eq_of_monic_of_dvd_of_natDegree_le ma mr h (by omega)
    rw [eq, mul_comm (L ^ 2)] at e
    rw [mul_left_cancel₀ ma.ne_zero e] at ab
    exact pr.dvd_of_dvd_pow ab

lemma choices {l : List ℂ[X]} {L R q : ℂ[X]}
    (ml : L.Monic) (dl : L.natDegree = 1) (mr : R.Monic) (dr : R.natDegree = 1)
    (mq : q.Monic) (nd : ¬ L ^ 2 * R ∣ q)
    (h : l ∈ classes (L ^ 2 * R * q) q) :
    l = [L,L*R,q] ∨ (R = L ∧ l = [L,L,L,q]) := by
  obtain ⟨ι,fi,de,ne,A,cp,mp,hl⟩ := h
  obtain ⟨s,rfl,e⟩ := list_polys hl
  obtain ⟨m,d⟩ := list_members hl
  rw [List.pairwise_append] at d
  rw [List.prod_append,List.prod_singleton,cp,mp] at e
  have prod := mul_right_cancel₀ mq.ne_zero e
  have facts (f) (hf : f ∈ s) : f.Monic ∧ 0 < f.natDegree := m f (by simp [hf])
  have deg : (s.map natDegree).sum = 3 := by
    have H := natDegree_multiset_prod_of_monic (s : Multiset ℂ[X]) fun f hf => (facts f hf).1
    have E : s.prod.natDegree = (s.map natDegree).sum := by simpa using H
    rw [← E, prod, (ml.pow 2).natDegree_mul mr, natDegree_pow, dl,dr]
  rw [mp]
  obtain _|⟨a,_|⟨b,t⟩⟩ := s
  · simp at deg
  · simp at prod
    exact False.elim (nd (prod ▸ mp ▸ d.2.2 a (by simp) _ (by simp)))
  have ab := (List.pairwise_cons.mp d.1).1 b (by simp)
  have ⟨ma,pa⟩ := facts a (by simp)
  have ⟨mb,pb⟩ := facts b (by simp)
  have le := natDegree_le_of_dvd ab mb.ne_zero
  simp only [List.map_cons,List.sum_cons] at deg
  have da : a.natDegree = 1 := by omega
  rw [List.prod_cons,List.prod_cons] at prod
  obtain rfl := first ma da ml dl mr dr (dvd_mul_of_dvd_left ab _) prod
  have rest : b * t.prod = a * R := mul_left_cancel₀ ma.ne_zero (by rw [prod]; ring)
  obtain _|⟨c,u⟩ := t
  · simp at rest
    exact Or.inl (by simp [rest])
  have ⟨mc,pc⟩ := facts c (by simp)
  simp only [List.map_cons,List.sum_cons] at deg
  have empty : u = [] := by
    cases u with
    | nil => rfl
    | cons x xs =>
      have px := (facts x (by simp)).2
      simp only [List.map_cons,List.sum_cons] at deg
      omega
  subst u
  have ac := (List.pairwise_cons.mp d.1).1 c (by simp)
  have eb := eq_of_monic_of_dvd_of_natDegree_le ma mb ab (by omega)
  have ec := eq_of_monic_of_dvd_of_natDegree_le ma mc ac (by omega)
  subst b c
  simp only [List.prod_singleton] at rest
  exact Or.inr ⟨(mul_left_cancel₀ ma.ne_zero rest).symm, rfl⟩

lemma realize {s : List ℂ[X]} {q p : ℂ[X]}
    (facts : ∀ f ∈ s ++ [q], f.Monic ∧ 0 < f.natDegree)
    (chain : (s ++ [q]).Pairwise (· ∣ ·)) (e : (s ++ [q]).prod = p) :
    s ++ [q] ∈ classes p q := by
  let l := s ++ [q]
  let F : Factors ℂ := {
    k := l.length
    d := fun i => (l.get i).natDegree
    f := l.get
    deg := fun _ => rfl
    pos := fun i => (facts _ (List.get_mem l i)).2
    monic := fun i => (facts _ (List.get_mem l i)).1
    chain := by
      intro i j h
      rcases h.eq_or_lt with rfl | lt
      · exact dvd_refl _
      exact List.pairwise_iff_get.mp chain i j lt }
  let j : Fin F.k := ⟨s.length, by simp [F,l]⟩
  have last : ∀ i : Fin F.k, i ≤ j := by
    intro i
    have hi := i.isLt
    simp [F,l] at hi
    exact Fin.le_def.mpr (show i.val ≤ s.length by omega)
  have ofn : List.ofFn F.f = l := by
    change List.ofFn l.get = l
    ext i
    simp
  let : Nonempty (Idx F) := ⟨⟨j,⟨0,F.pos j⟩⟩⟩
  refine ⟨Idx F, inferInstance, inferInstance, inferInstance, normal F, ?_, ?_, F,
    ⟨1,1,by simp,by simp,by simp⟩, ?_⟩
  · rw [characteristic, ← List.prod_ofFn]
    rw [ofn]; exact e
  · rw [minimal F j last]
    simp [F,l,j]
  · exact ofn


set_option maxHeartbeats 600000 in
lemma countClasses {L R q : ℂ[X]}
    (ml : L.Monic) (dl : L.natDegree = 1) (mr : R.Monic) (dr : R.natDegree = 1)
    (mq : q.Monic) (dq : 0 < q.natDegree) (dv : L * R ∣ q)
    (nd : ¬ L ^ 2 * R ∣ q) :
    (R = L → (classes (L ^ 2 * R * q) q).ncard = 2) ∧
    (R ≠ L → (classes (L ^ 2 * R * q) q).ncard = 1) := by
  have a : [L,L*R,q] ∈ classes (L ^ 2 * R * q) q := by
    apply realize (s := [L,L*R])
    · intro f hf
      simp at hf
      rcases hf with rfl|rfl|rfl
      · exact ⟨ml,by omega⟩
      · exact ⟨ml.mul mr,by rw [ml.natDegree_mul mr]; omega⟩
      · exact ⟨mq,dq⟩
    · simp [dv,dvd_mul_right, dvd_trans (dvd_mul_right L R) dv]
    · simp; ring
  constructor
  · intro eqRL
    subst R
    have b : [L,L,L,q] ∈ classes (L ^ 2 * L * q) q := by
      apply realize (s := [L,L,L])
      · intro f hf
        simp at hf
        rcases hf with rfl|rfl
        · exact ⟨ml,by omega⟩
        · exact ⟨mq,dq⟩
      · simp [dvd_trans (dvd_mul_right L L) dv]
      · simp; ring
    have eq : classes (L ^ 2 * L * q) q = {[L,L*L,q],[L,L,L,q]} := by
      ext l
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h => (choices ml dl ml dl mq nd h).imp_right And.right,
        fun h => by rcases h with rfl|rfl <;> assumption⟩
    rw [eq, Set.ncard_pair (by simp)]
  · intro ne
    have eq : classes (L ^ 2 * R * q) q = {[L,L*R,q]} := by
      ext l
      rw [Set.mem_singleton_iff]
      exact ⟨fun h => (choices ml dl mr dr mq nd h).resolve_right (fun k => ne k.1),
        fun h => h.symm ▸ a⟩
    rw [eq, Set.ncard_singleton]

theorem classes_left_open :
    (classes (X ^ 5) (X ^ 2)).ncard = 2 ∧
    (classes ((X-1)^3 * (X+1)^3) ((X-1)^2 * (X+1))).ncard = 1 := by
  constructor
  · rw [show (X : ℂ[X]) ^ 5 = X ^ 2 * X * X ^ 2 by ring]
    apply (countClasses monic_X natDegree_X monic_X natDegree_X (monic_X.pow 2)
      (by simp) (by rw [sq]) ?_).1 rfl
    intro h
    have := natDegree_le_of_dvd h (monic_X.pow 2).ne_zero
    rw [(monic_X.pow 2).natDegree_mul monic_X, natDegree_pow,natDegree_X] at this
    norm_num at this
  · let L := (X + 1 : ℂ[X])
    let R := (X - 1 : ℂ[X])
    have ml : L.Monic := by simpa [L] using monic_X_add_C (1 : ℂ)
    have mr : R.Monic := by simpa [R] using monic_X_sub_C (1 : ℂ)
    have dl : L.natDegree = 1 := by simp [L]
    have dr : R.natDegree = 1 := by simpa [R] using natDegree_X_sub_C (1 : ℂ)
    have ne : R ≠ L := by
      intro he
      have := congrArg (eval 0) he
      norm_num [R,L] at this
    have nq : ¬ L ^ 2 * R ∣ R ^ 2 * L := by
      intro h
      have e := eq_of_monic_of_dvd_of_natDegree_le ((ml.pow 2).mul mr) ((mr.pow 2).mul ml) h
        (by rw [(ml.pow 2).natDegree_mul mr,(mr.pow 2).natDegree_mul ml,
          natDegree_pow,natDegree_pow,dl,dr])
      apply ne
      apply mul_right_cancel₀ (mul_ne_zero ml.ne_zero mr.ne_zero)
      linear_combination e
    rw [show (X-1 : ℂ[X]) ^ 3 * (X+1)^3 = L ^ 2 * R * (R ^ 2 * L) by unfold L R; ring]
    exact (countClasses ml dl mr dr ((mr.pow 2).mul ml)
      (by rw [(mr.pow 2).natDegree_mul ml,natDegree_pow,dl,dr]; decide)
      ⟨R,by ring⟩ nq).2 ne
end

end Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry2.Classes
