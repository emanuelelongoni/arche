import Arche.Lessons.Astra.FreeTietze1.Moves

namespace Arche.Lessons.Astra.FreeTietze1.TrefoilMoves
open Set Shared
noncomputable section

-- x = 0, y = 1, a = 2, b = 3
abbrev I := Fin 4
def X : Set I := {0,1}
def Y : Set I := {2,3}
def β : W I := [(0,true),(1,true),(0,true),(1,false),(0,false),(1,false)]
def τ : W I := [(2,true),(2,true),(3,false),(3,false),(3,false)]
def ρ : W I := [(2,true),(3,false),(3,false),(3,false),(2,true)]
def A : W I := [(0,true),(1,true),(0,true)]
def B : W I := [(0,true),(1,true)]
def U : W I := [(3,false),(2,true)]
def V : W I := [(2,false),(3,true),(3,true)]
def D : Set (W I) := {eqn 3 B,eqn 2 A,β}
def E : Set (W I) := {eqn 0 U,eqn 1 V,ρ,τ}
def J : Set (W I) := {ρ,eqn 1 V,eqn 0 U,τ,eqn 3 B,eqn 2 A,β}

variable {G : Type*} [Group G]
lemma braid (f : I → G) :
    ev f β = 1 ↔ f 0 * f 1 * f 0 = f 1 * f 0 * f 1 := by
  rw [← mul_inv_eq_one (a := _ * _ * _) (b := _ * _ * _)]
  simp [β,mul_assoc]

lemma knot (f : I → G) : ev f τ = 1 ↔ f 2 ^ 2 = f 3 ^ 3 := by
  rw [← mul_inv_eq_one (a := _ ^ 2) (b := _ ^ 3)]
  simp [τ,pow_succ,mul_assoc]

lemma reduced (f : I → G) : ev f ρ = f 2 * (f 3 ^ 3)⁻¹ * f 2 := by
  simp [ρ,pow_succ,mul_assoc]

lemma derive (f : I → G) (h : ∀ r ∈ D, ev f r = 1) :
    ev f τ = 1 ∧ ev f (eqn 0 U) = 1 ∧ ev f (eqn 1 V) = 1 := by
  have a := h (eqn 2 A) (by simp [D])
  have b := h (eqn 3 B) (by simp [D])
  have xy := (braid f).mp (h β (by simp [D]))
  simp [A,B,inv_mul_eq_one] at a b
  rw [← mul_assoc] at a
  rw [knot,a,b]
  refine ⟨?_,?_,?_⟩
  · calc
      _ = (f 0 * f 1 * f 0)*(f 1 * f 0 * f 1) := by rw [← xy,sq]
      _ = _ := by simp [pow_succ,mul_assoc]
  · simp [U,a,b]
    group
  · simp [V,a,b]
    group

lemma conjugate (f : I → G) (h : ev f τ = 1) : ev f ρ = 1 := by
  rw [reduced,← (knot f).mp h]
  group

lemma substitute (f : I → G) (h : ∀ r ∈ E, ev f r = 1) :
    ev f β = 1 ∧ ev f (eqn 2 A) = 1 ∧ ev f (eqn 3 B) = 1 := by
  have x := h (eqn 0 U) (by simp [E])
  have y := h (eqn 1 V) (by simp [E])
  simp [U,V,inv_mul_eq_one] at x y
  have xy : f 0 * f 1 = f 3 := by rw [x,y]; group
  have xyx : f 0 * f 1 * f 0 = f 2 := by rw [xy,x]; group
  refine ⟨?_,by rw [ev_eqn,inv_mul_eq_one]; simp [A,← mul_assoc,xyx],by simp [B,xy]⟩
  rw [← h ρ (by simp [E]),reduced]
  have eq : ev f β = (f 0 * f 1 * f 0) * (f 1 * (f 0 * f 1))⁻¹ := by simp [β,mul_assoc]
  rw [eq,xyx,xy,y]
  simp [pow_succ,mul_assoc]

open Moves
variable {L M : Set I} {R S : Set (W I)} {k : ℕ}

def Up (L : Set I) (R : Set (W I)) (M : Set I) (S : Set (W I)) (k : ℕ) : Prop :=
  Ok M S ∧ L ⊆ M ∧ ∃ e, Chain L R M S k e ∧ ∀ i ∈ L, e (gen L R i) = gen M S i

lemma start (h : Ok L R) : Up L R L R 0 :=
  ⟨h,Subset.rfl,_,.refl _ _,fun _ _ => rfl⟩

lemma Up.name (h : Up L R M S k) {i : I} {w : W I} (hi : i ∉ M) (hw : Uses M w) :
    Up L R (insert i M) (insert (eqn i w) S) (k+1) := by
  obtain ⟨ok,sub,e,ch,fix⟩ := h
  obtain ⟨d,c,m,_⟩ := addGen ok hi hw
  refine ⟨genOk ok hw,sub.trans (subset_insert _ _),_,ch.trans c,fun j hj => ?_⟩
  rw [MulEquiv.trans_apply,fix _ hj,m _ (sub hj)]

lemma Up.rel (h : Up L R univ S k) (w : W I) (hw : val univ S w = 1) :
    Up L R univ (insert w S) (k+1) := by
  obtain ⟨ok,sub,e,ch,fix⟩ := h
  obtain ⟨d,c,m⟩ := addRel ok (fun _ _ => mem_univ _) hw
  refine ⟨fun _ _ _ _ => mem_univ _,sub,_,ch.trans c,fun j hj => ?_⟩
  rw [MulEquiv.trans_apply,fix _ hj,m _ (sub hj)]

lemma inD (h : D ⊆ S) : val univ S τ = 1 ∧ val univ S (eqn 0 U) = 1 ∧
    val univ S (eqn 1 V) = 1 := derive _ (fun _ hr => kill (h hr))

lemma inE (h : E ⊆ S) : val univ S β = 1 ∧ val univ S (eqn 2 A) = 1 ∧
    val univ S (eqn 3 B) = 1 := substitute _ (fun _ hr => kill (h hr))

lemma forward : Up X {β} univ J 6 := by
  have h0 := start (show Ok X {β} by simp [Ok,Uses,β,X]; grind)
  have h1 := h0.name (i := 2) (by simp [X]) (show Uses X A by simp [Uses,A,X])
  have h2 := h1.name (i := 3) (by simp [X]) (show Uses (insert 2 X) B by simp [Uses,B,X])
  rw [show insert 3 (insert 2 X) = (univ : Set I) by ext i; fin_cases i <;> simp [X]] at h2
  change Up X {β} univ D 2 at h2
  have h3 := h2.rel τ (inD Subset.rfl).1
  have h4 := h3.rel (eqn 0 U) (inD (subset_insert _ _)).2.1
  have h5 := h4.rel (eqn 1 V) (inD ((subset_insert _ _).trans (subset_insert _ _))).2.2
  exact h5.rel ρ (conjugate _ (kill (by simp)))

lemma backward : Up Y {τ} univ J 6 := by
  have h0 := start (show Ok Y {τ} by simp [Ok,Uses,τ,Y]; grind)
  have h1 : Up Y {τ} Y {ρ,τ} 1 := by
    obtain ⟨e,c,m⟩ := addRel h0.1 (show Uses Y ρ by simp [Uses,ρ,Y])
      (conjugate _ (kill (Set.mem_singleton τ)))
    exact ⟨by simp [Ok,Uses,ρ,τ,Y]; grind,Subset.rfl,e,c,m⟩
  have h2 := h1.name (i := 1) (by simp [Y]) (show Uses Y V by simp [Uses,V,Y])
  have h3 := h2.name (i := 0) (by simp [Y]) (show Uses (insert 1 Y) U by simp [Uses,U,Y])
  rw [show insert 0 (insert 1 Y) = (univ : Set I) by ext i; fin_cases i <;> simp [Y]] at h3
  change Up Y {τ} univ E 3 at h3
  have h4 := h3.rel β (inE Subset.rfl).1
  have h5 := h4.rel (eqn 2 A) (inE (subset_insert _ _)).2.1
  have h6 := h5.rel (eqn 3 B) (inE ((subset_insert _ _).trans (subset_insert _ _))).2.2
  rwa [show insert (eqn 3 B) (insert (eqn 2 A) (insert β E)) = J by
    ext; simp only [E,J,mem_insert_iff,mem_singleton_iff]; tauto] at h6

def Claim : Prop :=
  ∃ e, Chain X {β} Y {τ} 12 e ∧
    e (gen X {β} 0) = (gen Y {τ} 3)⁻¹ * gen Y {τ} 2 ∧
    e (gen X {β} 1) = (gen Y {τ} 2)⁻¹ * (gen Y {τ} 3)^2 ∧
    e.symm (gen Y {τ} 2) = gen X {β} 0 * gen X {β} 1 * gen X {β} 0 ∧
    e.symm (gen Y {τ} 3) = gen X {β} 0 * gen X {β} 1

theorem certificate : Claim := by
  obtain ⟨f,c,m⟩ := forward.2.2
  obtain ⟨g,d,n⟩ := backward.2.2
  have x := m 0 (by simp [X])
  have y := m 1 (by simp [X])
  have a := n 2 (by simp [Y])
  have b := n 3 (by simp [Y])
  have eq {i w} (h : eqn i w ∈ J) : gen univ J i = ev (gen univ J) w := by
    have r := kill (X := univ) h
    rwa [val,ev_eqn,inv_mul_eq_one] at r
  refine ⟨_,c.trans d.symm,?_,?_,?_,?_⟩
  · apply g.injective
    rw [MulEquiv.trans_apply,g.apply_symm_apply,x,map_mul,map_inv,b,a]
    simpa [U] using eq (show eqn 0 U ∈ J by simp [J])
  · apply g.injective
    rw [MulEquiv.trans_apply,g.apply_symm_apply,y,map_mul,map_inv,map_pow,b,a]
    simpa [V,sq] using eq (show eqn 1 V ∈ J by simp [J])
  · apply f.injective
    rw [MulEquiv.symm_trans_apply,MulEquiv.symm_symm,f.apply_symm_apply,a,map_mul,map_mul,x,y]
    simpa [A,mul_assoc] using eq (show eqn 2 A ∈ J by simp [J])
  · apply f.injective
    rw [MulEquiv.symm_trans_apply,MulEquiv.symm_symm,f.apply_symm_apply,b,map_mul,x,y]
    simpa [B] using eq (show eqn 3 B ∈ J by simp [J])

end
end Arche.Lessons.Astra.FreeTietze1.TrefoilMoves
