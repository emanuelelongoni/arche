import Mathlib

namespace Arche.Lessons.Astra.ClaimsDiophantine1.DegreeFour

open MvPolynomial
noncomputable section

variable {σ : Type*} {α β : Type}

def val (x : σ → ℕ) := eval (fun i => (x i : ℤ))

def atAux (x : σ → ℕ) (u : α → ℕ) := val (Sum.elim x u)

lemma unused (x : σ → ℕ) (u : β → ℕ) (f : α → β) (P : MvPolynomial (σ ⊕ α) ℤ) :
    atAux x u (rename (Sum.map id f) P) = atAux x (u ∘ f) P := by
  unfold atAux val
  rw [eval_rename]
  congr 2
  funext i
  cases i <;> rfl

/-- A linear output L and a nonnegative quartic penalty Q. With suitable
auxiliary naturals the penalty vanishes, and it can vanish only when L is correct. -/
def Circuit (P : MvPolynomial σ ℤ) : Prop :=
  ∃ (α : Type) (_ : Finite α) (L Q : MvPolynomial (σ ⊕ α) ℤ),
    L.totalDegree ≤ 1 ∧ Q.totalDegree ≤ 4 ∧
    ∀ x : σ → ℕ, (∃ u, atAux x u Q = 0) ∧
      ∀ u, 0 ≤ atAux x u Q ∧ (atAux x u Q = 0 → atAux x u L = val x P)

lemma Circuit.plus {P R : MvPolynomial σ ℤ} (p : Circuit P) (r : Circuit R) :
    Circuit (P+R) := by
  obtain ⟨α,fa,L,Q,dl,dq,h⟩ := p
  obtain ⟨β,fb,M,S,dm,ds,g⟩ := r
  let i : α → α ⊕ β := Sum.inl
  let j : β → α ⊕ β := Sum.inr
  let I := Sum.map (id : σ → σ) i
  let J := Sum.map (id : σ → σ) j
  refine ⟨α ⊕ β,inferInstance,rename I L + rename J M,rename I Q + rename J S,
    (totalDegree_add _ _).trans (max_le ((totalDegree_rename_le _ _).trans dl)
      ((totalDegree_rename_le _ _).trans dm)),
    (totalDegree_add _ _).trans (max_le ((totalDegree_rename_le _ _).trans dq)
      ((totalDegree_rename_le _ _).trans ds)),fun x => ?_⟩
  constructor
  · obtain ⟨u,hu⟩ := (h x).1
    obtain ⟨v,hv⟩ := (g x).1
    refine ⟨Sum.elim u v,?_⟩
    rw [map_add,unused,unused]
    exact (congrArg₂ (· + ·) hu hv).trans (zero_add 0)
  · intro w
    obtain ⟨a,b⟩ := (h x).2 (w ∘ i)
    obtain ⟨c,d⟩ := (g x).2 (w ∘ j)
    rw [map_add,unused,unused,map_add,unused,unused,map_add]
    refine ⟨add_nonneg a c, fun e => ?_⟩
    obtain ⟨l,r⟩ := (add_eq_zero_iff_of_nonneg a c).mp e
    exact congrArg₂ (· + ·) (b l) (d r)

lemma Circuit.times {P : MvPolynomial σ ℤ} (p : Circuit P) (s : σ) :
    Circuit (P * X s) := by
  obtain ⟨α,fa,L,Q,dl,dq,h⟩ := p
  let i : α → α ⊕ Bool := Sum.inl
  let I := Sum.map (id : σ → σ) i
  let T : MvPolynomial (σ ⊕ (α ⊕ Bool)) ℤ :=
    X (.inr (.inr true)) - X (.inr (.inr false))
  let U := rename I L * X (.inl s)
  have dt : T.totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
  have du : U.totalDegree ≤ 2 := (totalDegree_mul _ _).trans
    (Nat.add_le_add (d := 1) ((totalDegree_rename_le _ _).trans dl) (by simp))
  have de : (T-U).totalDegree ≤ 2 := (totalDegree_sub _ _).trans (max_le (by omega) du)
  refine ⟨α ⊕ Bool,inferInstance,T,rename I Q + (T-U)^2,dt,
    (totalDegree_add _ _).trans (max_le ((totalDegree_rename_le _ _).trans dq)
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ de))), fun x => ?_⟩
  have eq (w : α ⊕ Bool → ℕ) :
      atAux x w U = atAux x (w ∘ i) L * (x s : ℤ) := by
    unfold U
    rw [map_mul,unused]
    simp [atAux,val]
  constructor
  · obtain ⟨u,hu⟩ := (h x).1
    let z := atAux x u L * (x s : ℤ)
    let v : Bool → ℕ := fun b => if b then z.toNat else (-z).toNat
    refine ⟨Sum.elim u v,?_⟩
    rw [map_add,unused,map_pow,map_sub,eq]
    change atAux x u Q + (atAux x (Sum.elim u v) T - z)^2 = 0
    have hz : atAux x (Sum.elim u v) T = z := by
      simp [T,atAux,val,v]
    simp [hu,hz]
  · intro w
    obtain ⟨a,b⟩ := (h x).2 (w ∘ i)
    rw [map_add,unused,map_pow,map_sub,eq]
    refine ⟨add_nonneg a (sq_nonneg _),fun e => ?_⟩
    obtain ⟨l,r⟩ := (add_eq_zero_iff_of_nonneg a (sq_nonneg _)).mp e
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp r),b l,map_mul]
    simp [val]

theorem circuit (P : MvPolynomial σ ℤ) : Circuit P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨Empty,inferInstance,C a,0,by rw [totalDegree_C]; decide,by simp,
      fun x => ⟨⟨fun _ => 0,by simp⟩,fun u => by simp [val,atAux]⟩⟩
  | add P R p r => exact p.plus r
  | mul_X P s p => exact p.times s

theorem certificate (P : MvPolynomial σ ℤ) :
    ∃ (α : Type) (_ : Finite α) (R : MvPolynomial (σ ⊕ α) ℤ), R.totalDegree ≤ 4 ∧
      ∀ x : σ → ℕ, val x P = 0 ↔ ∃ u : α → ℕ, val (Sum.elim x u) R = 0 := by
  obtain ⟨α,fa,L,Q,dl,dq,h⟩ := circuit P
  refine ⟨α,fa,Q+L^2,(totalDegree_add _ _).trans
    (max_le dq ((totalDegree_pow _ _).trans (by omega))),fun x => ?_⟩
  constructor
  · intro e
    obtain ⟨u,hu⟩ := (h x).1
    refine ⟨u,?_⟩
    change atAux x u _ = 0
    rw [map_add,map_pow,hu,((h x).2 u).2 hu,e]
    norm_num
  · rintro ⟨u,hu⟩
    change atAux x u _ = 0 at hu
    rw [map_add,map_pow] at hu
    obtain ⟨l,r⟩ := (add_eq_zero_iff_of_nonneg ((h x).2 u).1 (sq_nonneg _)).mp hu
    exact (((h x).2 u).2 l).symm.trans (sq_eq_zero_iff.mp r)

end
end Arche.Lessons.Astra.ClaimsDiophantine1.DegreeFour
