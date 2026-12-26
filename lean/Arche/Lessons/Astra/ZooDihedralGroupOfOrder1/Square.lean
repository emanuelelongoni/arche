import Mathlib

namespace Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Square
noncomputable section

abbrev P := ℝ × ℝ
def Q : Set P := {p | |p.1| ≤ 1 ∧ |p.2| ≤ 1}
def C : Set P := {p | |p.1| = 1 ∧ |p.2| = 1}
def d (p q : P) := (p.1-q.1)^2 + (p.2-q.2)^2
def Iso (g : P → P) := ∀ p q, d (g p) (g q) = d p q
def R (p : P) : P := (-p.2,p.1)
def S (p : P) : P := (-p.1,p.2)
abbrev I := Fin 4 × Fin 2
def act (i : I) (p : P) := R^[i.1.val] (S^[i.2.val] p)
def u : P := (1,1)
def v : P := (-1,1)

lemma bounds {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (x-y)^2 ≤ 4 ∧ ((x-y)^2 = 4 → |x| = 1 ∧ y = -x) := by
  rw [abs_le] at hx hy
  constructor
  · nlinarith [show 0 ≤ (2-(x-y))*(2+(x-y)) from
      mul_nonneg (by linarith) (by linarith)]
  intro h
  have e : (x-y-2)*(x-y+2) = 0 := by nlinarith
  rcases mul_eq_zero.mp e with e|e
  · rw [show x = 1 by linarith,abs_one]
    exact ⟨rfl,by linarith⟩
  · rw [show x = -1 by linarith,abs_neg,abs_one]
    exact ⟨rfl,by linarith⟩

lemma opposite {g : P → P} (hg : Iso g) (hq : g '' Q = Q) {p : P} (hp : p ∈ C) :
    g p ∈ C ∧ g (-p) = -g p := by
  have maps : Set.MapsTo g Q Q := Set.mapsTo_iff_image_subset.mpr hq.le
  have a := maps (show p ∈ Q from ⟨hp.1.le,hp.2.le⟩)
  have b := maps (show -p ∈ Q by simpa [Q] using (show p ∈ Q from ⟨hp.1.le,hp.2.le⟩))
  obtain ⟨x,hx⟩ := bounds a.1 b.1
  obtain ⟨y,hy⟩ := bounds a.2 b.2
  have e : d (g p) (g (-p)) = 8 := by
    rw [hg]
    simp only [d,Prod.fst_neg,Prod.snd_neg]
    have ax : p.1^2 = 1 := by rw [← sq_abs,hp.1,one_pow]
    have ay : p.2^2 = 1 := by rw [← sq_abs,hp.2,one_pow]
    nlinarith
  unfold d at e
  specialize hx (by linarith)
  specialize hy (by linarith)
  exact ⟨⟨hx.1,hy.1⟩,Prod.ext hx.2 hy.2⟩

lemma fixes {g : P → P} (hg : Iso g) (hq : g '' Q = Q) : g 0 = 0 := by
  obtain ⟨c,h⟩ := opposite hg hq (show u ∈ C by norm_num [u,C])
  have a := hg 0 u
  have b := hg 0 (-u)
  rw [h] at b
  have x : (g u).1^2 = 1 := by rw [← sq_abs,c.1,one_pow]
  have y : (g u).2^2 = 1 := by rw [← sq_abs,c.2,one_pow]
  generalize g u = w at a b x y
  simp [d,u] at a b
  apply Prod.ext <;> simp <;> nlinarith [sq_nonneg (g 0).1,sq_nonneg (g 0).2]

lemma four {p : P} (h : p ∈ C) : p = u ∨ p = v ∨ p = -u ∨ p = -v := by
  have a := abs_eq (show (0:ℝ) ≤ 1 by norm_num) |>.mp h.1
  have b := abs_eq (show (0:ℝ) ≤ 1 by norm_num) |>.mp h.2
  rcases a with a|a <;> rcases b with b|b <;> simp [Prod.ext_iff,u,v,a,b]

set_option maxHeartbeats 1000000
lemma eight (i : I) : Iso (act i) ∧ act i '' Q = Q := by
  rcases i with ⟨i,j⟩
  have mem (p : P) : act (i,j) p ∈ Q ↔ p ∈ Q := by
    fin_cases i <;> fin_cases j <;> simp [Q,act,Function.iterate_succ_apply,R,S,and_comm]
  refine ⟨?_,Set.Subset.antisymm (Set.image_subset_iff.mpr fun p => (mem p).mpr) ?_⟩
  · intro p q
    fin_cases i <;> fin_cases j <;> simp [act,Function.iterate_succ_apply,R,S,d] <;> ring
  intro p hp
  have sur : Function.Surjective (act (i,j)) := by
    have r : Function.Surjective R := fun q => ⟨(q.2,-q.1),by simp [R]⟩
    have s : Function.Surjective S := fun q => ⟨(-q.1,q.2),by simp [S]⟩
    exact (r.iterate i.val).comp (s.iterate j.val)
  obtain ⟨q,rfl⟩ := sur p
  exact ⟨q,(mem q).mp hp,rfl⟩

lemma adjacent {p q : P} (a : p ∈ C) (b : q ∈ C) (h : d p q = 4) :
    ∃ i, act i u = p ∧ act i v = q := by
  rcases four a with rfl|rfl|rfl|rfl <;> rcases four b with rfl|rfl|rfl|rfl <;>
    norm_num [u,v,d] at h
  · exact ⟨(0,0),by norm_num [u,v,act,Function.iterate_succ_apply,R,S]⟩
  · exact ⟨(3,1),by norm_num [u,v,act,Function.iterate_succ_apply,R,S]⟩
  · exact ⟨(0,1),by norm_num [u,v,act,Function.iterate_succ_apply,R,S]⟩
  · exact ⟨(1,0),by norm_num [u,v,act,Function.iterate_succ_apply,R,S]⟩
  · exact ⟨(1,1),by norm_num [u,v,act,Function.iterate_succ_apply,R,S]⟩
  · exact ⟨(2,0),by norm_num [u,v,act,Function.iterate_succ_apply,R,S]⟩
  · exact ⟨(3,0),by norm_num [u,v,act,Function.iterate_succ_apply,R,S]⟩
  · exact ⟨(2,1),by norm_num [u,v,act,Function.iterate_succ_apply,R,S]⟩

lemma determined {g f : P → P} (hg : Iso g) (hf : Iso f)
    (z : g 0 = f 0) (a : g u = f u) (b : g v = f v) (sur : Function.Surjective f) : g = f := by
  funext p
  obtain ⟨q,h⟩ := sur (g p)
  have e (x : P) (hx : g x = f x) : d q x = d p x := by
    rw [← hf,h,← hx,hg]
  have e₀ := e 0 z
  have e₁ := e u a
  have e₂ := e v b
  simp [d,u,v] at e₀ e₁ e₂
  have : q = p := Prod.ext (by linarith) (by linarith)
  exact h.symm.trans (congrArg f this)


lemma surAct (i : I) : Function.Surjective (act i) := by
  have r : Function.Surjective R := fun q => ⟨(q.2,-q.1),by simp [R]⟩
  have s : Function.Surjective S := fun q => ⟨(-q.1,q.2),by simp [S]⟩
  exact (r.iterate i.1.val).comp (s.iterate i.2.val)

lemma classify {g : P → P} (hg : Iso g) (hq : g '' Q = Q) : ∃ i, g = act i := by
  obtain ⟨i,a,b⟩ := adjacent (opposite hg hq (show u ∈ C by norm_num [C,u])).1
    (opposite hg hq (show v ∈ C by norm_num [C,v])).1 (by rw [hg]; norm_num [d,u,v])
  exact ⟨i,determined hg (eight i).1 (by rw [fixes hg hq, fixes (eight i).1 (eight i).2])
    a.symm b.symm (surAct i)⟩

lemma distinct : Function.Injective act := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have a := congrFun h u
  have b := congrFun h v
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [act,u,v,Function.iterate_succ_apply,R,S] at a <;> norm_num [act,u,v,Function.iterate_succ_apply,R,S] at b <;> rfl

theorem certificate :
    Function.Injective act ∧ (∀ i, Iso (act i)) ∧
    ∀ g : P → P, Iso g →
      (g '' Q = Q ↔ ∃ i, g = act i) ∧
      (g '' Q = Q → g 0 = 0 ∧ Set.BijOn g C C ∧
        ∀ f : P → P, Iso f → f '' Q = Q → Set.EqOn g f C → g = f) := by
  refine ⟨distinct,fun i => (eight i).1,fun g hg =>
    ⟨⟨classify hg,by rintro ⟨i,rfl⟩; exact (eight i).2⟩,fun h => ⟨fixes hg h,?_,?_⟩⟩⟩
  · have fin : C.Finite := ((((Set.finite_singleton (-v)).insert (-u)).insert v).insert u).subset (fun p hp => four hp)
    have inj : Function.Injective g := by
      intro p q e
      have a := hg p q
      rw [e] at a
      simp [d] at a
      apply Prod.ext <;> nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)]
    exact (fin.injOn_iff_bijOn_of_mapsTo (fun _ hp => (opposite hg h hp).1)).mp inj.injOn
  intro f hf hq e
  obtain ⟨i,rfl⟩ := classify hf hq
  exact determined hg hf (by rw [fixes hg h,fixes hf hq]) (e (by norm_num [u,C] : u ∈ C))
    (e (by norm_num [v,C] : v ∈ C)) (surAct i)

end
end Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Square

