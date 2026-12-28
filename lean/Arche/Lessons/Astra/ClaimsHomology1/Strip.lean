import Arche.Lessons.Astra.ClaimsHomology1.Shared

namespace Arche.Lessons.Astra.ClaimsHomology1

open Set unitInterval Shared
noncomputable section

/-- Two embedded rectangles, sewn on the two vertical sides with one twist. -/
structure Strip where
  f : C(I × I, Space3)
  g : C(I × I, Space3)
  fi : Function.Injective f
  gi : Function.Injective g
  seam : ∀ x y, f x = g y ↔
    (x.1 = 0 ∧ y.1 = 0 ∧ x.2 = unitInterval.symm y.2) ∨
    (x.1 = 1 ∧ y.1 = 1 ∧ x.2 = y.2)

end
end Arche.Lessons.Astra.ClaimsHomology1

namespace Arche.Lessons.Astra.ClaimsHomology1.Strip

open Set unitInterval Shared
noncomputable section
variable (S : Strip)

def p := S.f (0,0)
def q := S.f (0,1)
def r := S.f (1,0)
def s := S.f (1,1)
def U := range S.f
def V := range S.g
def M := S.U ∪ S.V
def K := range (fun t => S.f (0,t))
def L := range (fun t => S.f (1,t))
def A := range (fun t => S.f (t,0)) ∪ range (fun t => S.g (t,0))
def B := range (fun t => S.f (t,1)) ∪ range (fun t => S.g (t,1))
def C := S.A ∪ S.B

lemma ne : S.p ≠ S.q := fun h => zero_ne_one (congrArg Prod.snd (S.fi h))
lemma p_eq : S.p = S.g (0,1) := (S.seam _ _).mpr (.inl ⟨rfl,rfl,symm_one.symm⟩)
lemma q_eq : S.q = S.g (0,0) := (S.seam _ _).mpr (.inl ⟨rfl,rfl,symm_zero.symm⟩)
lemma r_eq : S.r = S.g (1,0) := (S.seam _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)
lemma s_eq : S.s = S.g (1,1) := (S.seam _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)

lemma interUV : S.U ∩ S.V = S.K ∪ S.L := by
  ext x
  constructor
  · rintro ⟨⟨⟨a,b⟩,rfl⟩,⟨y,e⟩⟩
    rcases (S.seam _ _).mp e.symm with ⟨ha,_⟩|⟨ha,_⟩
    · exact .inl ⟨b,by rw [show a = 0 from ha]⟩
    · exact .inr ⟨b,by rw [show a = 1 from ha]⟩
  · rintro (⟨t,rfl⟩|⟨t,rfl⟩)
    · exact ⟨⟨_,rfl⟩,⟨(0,unitInterval.symm t),((S.seam _ _).mpr
        (.inl ⟨rfl,rfl,(symm_symm t).symm⟩)).symm⟩⟩
    · exact ⟨⟨_,rfl⟩,⟨(1,t),((S.seam _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)).symm⟩⟩

lemma disjointKL : Disjoint S.K S.L := by
  rw [Set.disjoint_left]
  rintro _ ⟨t,rfl⟩ ⟨u,h⟩
  exact one_ne_zero (congrArg Prod.fst (S.fi h))

lemma compactU : IsCompact S.U := isCompact_range S.f.continuous
lemma compactV : IsCompact S.V := isCompact_range S.g.continuous
lemma compactM : IsCompact S.M := S.compactU.union S.compactV
lemma compactK : IsCompact S.K := isCompact_range (by fun_prop)
lemma compactL : IsCompact S.L := isCompact_range (by fun_prop)
lemma compactA : IsCompact S.A :=
  (isCompact_range (by fun_prop)).union (isCompact_range (by fun_prop))
lemma compactB : IsCompact S.B :=
  (isCompact_range (by fun_prop)).union (isCompact_range (by fun_prop))
lemma compactC : IsCompact S.C := S.compactA.union S.compactB

lemma interAB : S.A ∩ S.B = {S.p,S.q} := by
  ext x
  constructor
  · rintro ⟨⟨a,rfl⟩|⟨a,rfl⟩,⟨b,e⟩|⟨b,e⟩⟩
    · exact False.elim (one_ne_zero (congrArg Prod.snd (S.fi e)))
    · have h : a = 0 := by
        have := (S.seam _ _).mp e.symm
        simp at this
        exact this.1
      exact .inl (by rw [h]; rfl)
    · have h : a = 0 := by
        have := (S.seam _ _).mp e
        simp at this
        exact this.2
      exact .inr (by rw [h]; exact S.q_eq.symm)
    · exact False.elim (one_ne_zero (congrArg Prod.snd (S.gi e)))
  · rintro (rfl|h)
    · exact ⟨.inl ⟨0,rfl⟩,.inr ⟨0,S.p_eq.symm⟩⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact ⟨.inr ⟨0,S.q_eq.symm⟩,.inl ⟨0,rfl⟩⟩

private lemma splice (a b : C(I,Space3)) (ia : Function.Injective a) (ib : Function.Injective b)
    (endpt : a 1 = b 1) (only : ∀ t u, a t = b u → u = 1) :
    ∃ c : C(I,Space3), Function.Injective c ∧ c 0 = a 0 ∧ c 1 = b 0 ∧
      range c = range a ∪ range b := by
  let l : Path (a 0) (a 1) := ⟨a,rfl,rfl⟩
  let r : Path (b 0) (a 1) := ⟨b,rfl,endpt.symm⟩
  let d := l.trans r.symm
  refine ⟨d.toContinuousMap, ?_, d.source, d.target, ?_⟩
  · intro x y he
    change l.trans r.symm x = l.trans r.symm y at he
    rw [Path.trans_apply,Path.trans_apply] at he
    apply Subtype.ext
    split_ifs at he with hx hy hy
    · have e := congrArg Subtype.val (ia he)
      dsimp at e
      linarith
    · have e := congrArg Subtype.val (only _ _ he)
      simp [unitInterval.symm] at e
      linarith
    · have e := congrArg Subtype.val (only _ _ he.symm)
      simp [unitInterval.symm] at e
      linarith
    · have e := congrArg Subtype.val (symm_involutive.injective (ib he))
      dsimp at e
      linarith
  · change range (l.trans r.symm) = _
    rw [Path.trans_range, Path.symm_range]
    rfl

lemma arcA : ∃ a : C(I,Space3), Function.Injective a ∧ a 0 = S.p ∧ a 1 = S.q ∧ range a = S.A := by
  rw [S.q_eq]
  refine splice ⟨fun t => S.f (t,0),by fun_prop⟩ ⟨fun t => S.g (t,0),by fun_prop⟩
    (fun _ _ h => congrArg Prod.fst (S.fi h)) (fun _ _ h => congrArg Prod.fst (S.gi h))
    S.r_eq ?_
  intro t u e
  have h := (S.seam (t,0) (u,0)).mp e
  simp at h
  exact h.2

lemma arcB : ∃ b : C(I,Space3), Function.Injective b ∧ b 0 = S.p ∧ b 1 = S.q ∧ range b = S.B := by
  rw [S.p_eq, B, Set.union_comm]
  refine splice ⟨fun t => S.g (t,1),by fun_prop⟩ ⟨fun t => S.f (t,1),by fun_prop⟩
    (fun _ _ h => congrArg Prod.fst (S.gi h)) (fun _ _ h => congrArg Prod.fst (S.fi h))
    S.s_eq.symm ?_
  intro t u e
  have h := (S.seam (u,1) (t,1)).mp e.symm
  simp at h
  exact h.1

def reflect : C(Space3,Space3) where
  toFun x := WithLp.toLp 2 (fun i => if i = 2 then -x i else x i)
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (f := fun x : Space3 => fun i => if i = 2 then -x i else x i) ?_
    apply continuous_pi
    intro i
    by_cases h : i = 2 <;> simp [h] <;> fun_prop

lemma reflect_inj : Function.Injective reflect := by
  have hi : Function.Involutive reflect := by
    intro x
    ext i
    by_cases h : i = 2 <;> simp [reflect,h]
  exact hi.injective

def reflected : Strip where
  f := reflect.comp S.f
  g := reflect.comp S.g
  fi := reflect_inj.comp S.fi
  gi := reflect_inj.comp S.gi
  seam x y := reflect_inj.eq_iff.trans (S.seam x y)

lemma boundary : S.C ⊆ S.M := by
  rintro _ ((⟨t,rfl⟩|⟨t,rfl⟩)|(⟨t,rfl⟩|⟨t,rfl⟩))
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩

theorem mirror (h0 : ∀ x ∈ S.C, x 2 = 0) (hpos : ∀ x ∈ S.M \ S.C, 0 < x 2) :
    ∃ T : Strip, S.M ∩ T.M = S.C ∧ T.A = S.A ∧ T.B = S.B ∧ T.p = S.p ∧ T.q = S.q := by
  have fix (x) (hx : x ∈ S.C) : reflect x = x := by
    ext i
    by_cases h : i = 2 <;> simp [reflect,h,h0 x hx]
  have fa (t : I) : S.reflected.f (t,0) = S.f (t,0) := fix _ (.inl (.inl ⟨t,rfl⟩))
  have fb (t : I) : S.reflected.f (t,1) = S.f (t,1) := fix _ (.inr (.inl ⟨t,rfl⟩))
  have ga (t : I) : S.reflected.g (t,0) = S.g (t,0) := fix _ (.inl (.inr ⟨t,rfl⟩))
  have gb (t : I) : S.reflected.g (t,1) = S.g (t,1) := fix _ (.inr (.inr ⟨t,rfl⟩))
  have ea : S.reflected.A = S.A := by simp only [A,fa,ga]
  have eb : S.reflected.B = S.B := by simp only [B,fb,gb]
  refine ⟨S.reflected,?_, ea, eb, fa 0, fb 0⟩
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨y,ym,ey⟩ : ∃ y ∈ S.M, reflect y = x := by
      rcases hy with ⟨t,ht⟩|⟨t,ht⟩
      · exact ⟨_, .inl ⟨t,rfl⟩,ht⟩
      · exact ⟨_, .inr ⟨t,rfl⟩,ht⟩
    by_contra hn
    have low := hpos x ⟨hx,hn⟩
    have high : 0 ≤ y 2 := by
      by_cases h : y ∈ S.C
      · exact (h0 y h).ge
      · exact (hpos y ⟨ym,h⟩).le
    rw [← ey] at low
    change 0 < -y 2 at low
    linarith
  · intro hx
    refine ⟨S.boundary hx,S.reflected.boundary ?_⟩
    simpa only [C,ea,eb] using hx

end
end Arche.Lessons.Astra.ClaimsHomology1.Strip
