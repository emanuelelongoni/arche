import Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisData
open Filter Topology
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisShift
open Set MeasureTheory Shared OneEnd Sturm BasisData
open scoped ComplexConjugate InnerProductSpace
noncomputable section
variable {P : Coeff} {q w : ℝ → ℝ} {l r : BC} {Λ : ℕ → ℝ} {U V : ℕ → ℝ → ℝ}

def pot (q w : ℝ → ℝ) (t : ℝ) := fun x => q x - t*w x

lemma trans {L : ℂ} {u v : F} {t : ℝ} :
    Eigen P (pot q w t) w l r L u v ↔ Eigen P q w l r (L+t) u v := by
  have E (x : ℝ) : cx (pot q w t) x * u x - L * cx w x * u x =
      cx q x * u x - (L+t) * cx w x * u x := by simp [cx,pot]; ring
  simp only [Eigen,Adm,Sol,E]

lemma shift (d : Data P q w l r Λ U V) (t : ℝ) :
    Data P (pot q w t) w l r (fun n => Λ n - t) U V := by
  refine ⟨d.cq.sub (continuousOn_const.mul d.cw),d.cw,d.pw,
    fun i j h => sub_lt_sub_right (d.mono h) _,tendsto_atTop.2 (fun b => (d.lim.eventually (eventually_ge_atTop (b+t))).mono fun _ h => le_sub_iff_add_le.mpr h),
    ?_,?_,d.norm⟩
  · intro L
    simp only [trans,d.all,Complex.ofReal_sub,eq_sub_iff_add_eq]
  · intro n
    rw [trans,Complex.ofReal_sub,sub_add_cancel]
    exact d.eig n

lemma nz (d : Data P q w l r Λ U V) (reg : Green.Regular P q l r) (n : ℕ) : Λ n ≠ 0 := by
  intro e
  have h := d.eig n
  exact h.2 (reg _ _ (by simpa only [e,Complex.ofReal_zero,zero_mul,← Pi.zero_def] using! h.1))

lemma regular (d : Data P q w l r Λ U V) (p : ∀ n, 0 < Λ n) : Green.Regular P q l r := by
  intro u v h
  by_contra e
  obtain ⟨n,hn⟩ := (d.all 0).mp ⟨u,v,⟨by simpa using! h,e⟩⟩
  exact (Complex.ofReal_ne_zero.mpr (p n).ne') hn.symm

lemma simple (d : Data P q w l r Λ U V) {u v : F} {L : ℂ} (h : Eigen P q w l r L u v) :
    ∃ n, ∃ c : ℂ, EqOn u (c • cx (U n)) P.I := by
  obtain ⟨n,rfl⟩ := (d.all L).mp ⟨u,v,h⟩
  obtain ⟨c,e,_⟩ := Identity.multiple ((cc d.cq).sub (continuousOn_const.mul (cc d.cw)))
    (Identity.shift (d.eig n).1.1) (Identity.shift h.1.1) (d.eig n).2 P.left
    (Identity.same (d.eig n).1.2.1 h.1.2.1 P.left)
  exact ⟨n,c,e⟩

structure Inverse (P : Coeff) (q : ℝ → ℝ) (l r : BC) (G : ℝ → ℝ → ℝ) : Prop where
  reg : Green.Regular P q l r
  cont : ContinuousOn G.uncurry (P.I ×ˢ P.I)
  sym : ∀ x s, G x s = G s x
  solve : ∀ f : F, ContinuousOn f P.I →
    ∃ v, Adm P (cx q) l r f (fun x => ∫ s in P.a..P.b, (G x s : ℂ)*f s) v

lemma inverse (cq : ContinuousOn q P.I) (reg : Green.Regular P q l r) :
    ∃ G, Inverse P q l r G := by
  obtain ⟨⟨u,v,h⟩,⟨y,z,k⟩,H,_⟩ := Green.certificate P q l r cq reg
  obtain ⟨_,_,_,_,_,c,s,_⟩ := H u v y z h k
  exact ⟨_,reg,c,s,fun _ hf => Green.solve cq reg h k hf⟩

def root (w : ℝ → ℝ) : F := fun x => Real.sqrt (w x)

lemma cr (cw : ContinuousOn w P.I) : ContinuousOn (root w) P.I :=
  cc cw.sqrt

lemma rsq (pw : ∀ x ∈ P.I, 0 < w x) {x} (hx : x ∈ P.I) :
    root w x * root w x = cx w x := by
  simp [root,cx,← Complex.ofReal_mul,Real.mul_self_sqrt (pw x hx).le]
end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisShift
