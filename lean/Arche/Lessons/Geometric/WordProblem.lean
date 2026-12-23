import Mathlib

namespace Arche.Lessons.Geometric.WordProblem

open PresentedGroup Equiv
variable {k : ℕ}
abbrev Word (k : ℕ) := List (Fin k × Bool)
abbrev F (k : ℕ) := FreeGroup (Fin k)
abbrev ProofCode (k : ℕ) := List (Word k × Word k × Bool)

def factor (p : Word k × Word k × Bool) : F k :=
  let u := FreeGroup.mk p.1
  let r := FreeGroup.mk p.2.1
  let t := u*r*u⁻¹
  if p.2.2 then t else t⁻¹

variable (R : Finset (F k))
def trivialWord (w : Word k) := PresentedGroup.mk (R : Set (F k)) (FreeGroup.mk w) = 1

def positive (w : Word k) := ∃ l : ProofCode k,
  (∀ p ∈ l, FreeGroup.mk p.2.1 ∈ R) ∧
  (l.map factor).prod.toWord = FreeGroup.reduce w

lemma products (w : Word k) : positive R w ↔ trivialWord R w := by
  unfold trivialWord positive
  simp only [← FreeGroup.toWord_mk,FreeGroup.toWord_inj]
  constructor
  · rintro ⟨l,h,e⟩
    rw [← e,map_list_prod]
    apply List.prod_eq_one
    intro g hg
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    have hr := PresentedGroup.one_of_mem (rels := (R : Set (F k))) (h p hp)
    unfold factor
    split <;> simp only [map_inv,map_mul,hr,mul_one,mul_inv_cancel,inv_one]
  · intro h
    have aux {x : F k} (hx : x ∈ Subgroup.normalClosure (R : Set (F k))) :
        ∃ l : ProofCode k, (∀ p ∈ l, FreeGroup.mk p.2.1 ∈ R) ∧ (l.map factor).prod = x := by
      unfold Subgroup.normalClosure at hx
      induction hx using Subgroup.closure_induction_left with
      | one => exact ⟨[],by simp⟩
      | mul_left a ha y _ ih =>
        obtain ⟨r,hr,hc⟩ := Group.mem_conjugatesOfSet_iff.mp ha
        obtain ⟨u,rfl⟩ := isConj_iff.mp hc
        obtain ⟨l,hl,rfl⟩ := ih
        refine ⟨(u.toWord,r.toWord,true)::l,?_,by
          simp only [List.map_cons,List.prod_cons,factor,FreeGroup.mk_toWord,↓reduceIte]⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · simpa only [FreeGroup.mk_toWord] using (show r ∈ R from hr)
        · exact hl p hp
      | inv_mul_cancel a ha y _ ih =>
        obtain ⟨r,hr,hc⟩ := Group.mem_conjugatesOfSet_iff.mp ha
        obtain ⟨u,rfl⟩ := isConj_iff.mp hc
        obtain ⟨l,hl,rfl⟩ := ih
        refine ⟨(u.toWord,r.toWord,false)::l,?_,by
          simp only [List.map_cons,List.prod_cons,factor,FreeGroup.mk_toWord,↓reduceIte,Bool.false_eq_true]⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · simpa only [FreeGroup.mk_toWord] using (show r ∈ R from hr)
        · exact hl p hp
    exact aux (PresentedGroup.mk_eq_one_iff.mp h)

def negative (w : Word k) := ∃ m : ℕ, 1 ≤ m ∧ w.length ≤ m ∧
  ∃ σ : Fin k → Perm (Fin m), (∀ r ∈ R, FreeGroup.lift σ r = 1) ∧
    FreeGroup.lift σ (FreeGroup.mk w) ≠ 1

def RF (G : Type) [Group G] := ∀ g : G, g ≠ 1 →
  ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (p : G →* Q), p g ≠ 1

lemma permutations (h : RF (PresentedGroup (R : Set (F k)))) (w : Word k) :
    negative R w ↔ ¬ trivialWord R w := by
  constructor
  · rintro ⟨m,_,_,σ,hr,hne⟩ he
    let p := PresentedGroup.toGroup (rels := (R : Set (F k))) (f := σ) hr
    apply hne
    exact (congrArg p he).trans (map_one p)
  · intro hn
    obtain ⟨Q,gQ,hQ,p,hp⟩ := h _ hn
    let _ := Fintype.ofFinite Q
    let D := Fin (w.length+1)
    let m := Fintype.card (Q ⊕ D)
    let e := (Fintype.equivFin (Q ⊕ D)).permCongrHom
    let reg := MulAction.toPermHom Q Q
    let j := (Perm.sumCongrHom Q D).comp (reg.prod (1 : Q →* Perm D))
    have hj : Function.Injective j := by
      intro x y he
      have hh := Perm.sumCongrHom_injective he
      have hxy : reg x = reg y := congrArg Prod.fst hh
      have eq : x * (1 : Q) = y * 1 := DFunLike.congr_fun hxy 1
      simpa using eq
    let q := e.toMonoidHom.comp (j.comp p)
    let σ := fun i : Fin k => q (PresentedGroup.of i)
    have lift : FreeGroup.lift σ = q.comp (PresentedGroup.mk (R : Set (F k))) := by
      ext i
      simp [σ,PresentedGroup.of]
    have hm : w.length+1 ≤ m := by simp [m,D]
    refine ⟨m,by omega,by omega,σ,?_,?_⟩
    · intro r hr
      rw [lift,MonoidHom.comp_apply,PresentedGroup.one_of_mem hr,map_one]
    · rw [lift,MonoidHom.comp_apply]
      exact fun he => hp ((e.injective.comp hj) (he.trans (map_one (e.toMonoidHom.comp j)).symm))

/-- Partial result for grp.geometric.word-problem.proof. Post's theorem applied
to the two searches, conditional on their effective enumerability. -/
theorem decision (h : RF (PresentedGroup (R : Set (F k))))
    (yes : REPred (positive R)) (no : REPred (negative R)) :
    ComputablePred (trivialWord R) := by
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  rw [show positive R = trivialWord R from funext fun w => propext (products R w)] at yes
  rw [show negative R = fun w => ¬ trivialWord R w from
    funext fun w => propext (permutations R h w)] at no
  exact ⟨yes,no⟩
end Arche.Lessons.Geometric.WordProblem
