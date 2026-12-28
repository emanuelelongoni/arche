import Arche.Lessons.Astra.ChemShapes1.Triangles

namespace Arche.Lessons.Astra.ChemShapes1.TwoForms

open Finset
noncomputable section
abbrev V := Fin 6
abbrev E := EuclideanSpace ℝ (Fin 3)

def Motion (p : V → E) (σ : Equiv.Perm V) : Prop :=
  ∃ f : E → E, Isometry f ∧ ∀ i, f (p i) = p (σ i)

/-- The two colours label the two actual symmetry orbits of unordered pairs. -/
def TwoOrbits (p : V → E) : Prop :=
  ∃ c : V → V → Bool, (∀ b, ∃ i j, i ≠ j ∧ c i j = b) ∧
    ∀ i j k l, i ≠ j → k ≠ l → (c i j = c k l ↔
      ∃ σ, Motion p σ ∧ ((σ i = k ∧ σ j = l) ∨ (σ i = l ∧ σ j = k)))

def Octahedron (p : V → E) : Prop :=
  ∃ (o : E) (q : ℝ) (u : Fin 3 → E), 0 < q ∧
    (∀ i, ‖u i‖ = q) ∧ (Pairwise fun i j => inner ℝ (u i) (u j) = 0) ∧
    Set.range p = Set.range (fun i => o + u i) ∪ Set.range (fun i => o - u i)

structure Network (p : V → E) where
  r : V → V → Prop
  sym : ∀ {i j}, r i j → r j i
  ne : ∀ {i j}, r i j → i ≠ j
  d : ℝ
  c : ℝ
  hd : 0 < d
  edge : ∀ {i j}, r i j → dist (p i) (p j) = d
  missing : ∀ {i j}, i ≠ j → ¬r i j → dist (p i) (p j) = c
  move : ∀ {i j k l}, i ≠ j → ¬r i j → k ≠ l → ¬r k l →
    ∃ σ : Equiv.Perm V, (∀ x y, r x y → r (σ x) (σ y)) ∧
    ((σ i = k ∧ σ j = l) ∨ (σ i = l ∧ σ j = k))

open scoped Classical in
def adj (r : V → V → Prop) (x : V) : Finset V := univ.filter (r x)

@[simp] lemma mem_adj {r : V → V → Prop} {i j : V} : j ∈ adj r i ↔ r i j := by
  simp [adj]

private theorem network {p : V → E} (hp : Function.Injective p)
    (ht : ∀ i j, ∃ σ, Motion p σ ∧ σ i = j) (h : TwoOrbits p) :
    ∃ N : Network p, (∀ i, (adj N.r i).card = 1) ∨ (∀ i, (adj N.r i).card = 2) := by
  classical
  obtain ⟨c, both, orb⟩ := h
  let R := fun b i j => i ≠ j ∧ c i j = b
  have inv (σ) (hs : Motion p σ) (i j) (ne : i ≠ j) : c i j = c (σ i) (σ j) :=
    (orb _ _ _ _ ne (σ.injective.ne ne)).mpr ⟨σ,hs,.inl ⟨rfl,rfl⟩⟩
  have reg (b : Bool) (i j : V) : (adj (R b) i).card = (adj (R b) j).card := by
    obtain ⟨σ,hs,rfl⟩ := ht i j
    have iff (k) : k ∈ adj (R b) i ↔ σ k ∈ adj (R b) (σ i) := by
      simp only [mem_adj, R, ne_eq, σ.injective.eq_iff]
      by_cases hk : i = k
      · simp [hk]
      rw [inv σ hs i k hk]
    refine card_bij (fun x _ => σ x) (fun x hx => (iff x).mp hx)
      (fun _ _ _ _ eq => σ.injective eq) ?_
    intro x hx
    obtain ⟨y,rfl⟩ := σ.surjective x
    exact ⟨y,(iff y).mpr hx,rfl⟩
  have pos (b : Bool) : 0 < (adj (R b) 0).card := by
    obtain ⟨i,j,ne,e⟩ := both b
    rw [reg b 0 i]
    exact card_pos.mpr ⟨j,mem_adj.mpr ⟨ne,e⟩⟩
  have cover : adj (R true) 0 ∪ adj (R false) 0 = univ.erase 0 := by
    ext i
    simp [R, ne_comm, ← and_or_left]
  have dis : Disjoint (adj (R true) 0) (adj (R false) 0) := by
    rw [disjoint_left]
    simp [R]; tauto
  have total := card_union_of_disjoint dis
  rw [cover] at total
  simp [V] at total
  obtain ⟨b,small⟩ : ∃ b, (adj (R b) 0).card = 1 ∨ (adj (R b) 0).card = 2 := by
    have := pos true
    have := pos false
    by_cases h₁ : (adj (R true) 0).card ≤ 2
    · exact ⟨true,by omega⟩
    · exact ⟨false,by omega⟩
  obtain ⟨x,y,nxy,exy⟩ := both b
  obtain ⟨z,w,nzw,ezw⟩ := both (!b)
  have eqd {i j k l} (a : i ≠ j) (b : k ≠ l) (e : c i j = c k l) :
      dist (p i) (p j) = dist (p k) (p l) := by
    obtain ⟨σ,⟨f,hf,hσ⟩,e⟩ := (orb _ _ _ _ a b).mp e
    rw [← hf.dist_eq, hσ, hσ]
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact dist_comm _ _
  have flip {i j} (n : i ≠ j) (e : ¬ R b i j) : c i j = !b := by
    have ne : c i j ≠ b := fun eq => e ⟨n,eq⟩
    exact (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ ne
  have sym {i j} (e : R b i j) : R b j i := by
    refine ⟨e.1.symm, Eq.trans ?_ e.2⟩
    exact (orb _ _ _ _ e.1.symm e.1).mpr
      ⟨1,⟨id,isometry_id,fun _ => rfl⟩,.inr ⟨rfl,rfl⟩⟩
  have move {i j k l} (a : i ≠ j) (a' : ¬R b i j) (d : k ≠ l) (d' : ¬R b k l) :
      ∃ σ : Equiv.Perm V, (∀ x y, R b x y → R b (σ x) (σ y)) ∧
        ((σ i = k ∧ σ j = l) ∨ (σ i = l ∧ σ j = k)) := by
    obtain ⟨σ,hs,e⟩ := (orb _ _ _ _ a d).mp ((flip a a').trans (flip d d').symm)
    exact ⟨σ,fun x y t => ⟨σ.injective.ne t.1,(inv σ hs x y t.1).symm.trans t.2⟩,e⟩
  refine ⟨⟨R b, @sym, fun e => e.1, dist (p x) (p y), dist (p z) (p w),
    dist_pos.mpr (hp.ne nxy), fun e => eqd e.1 nxy (e.2.trans exy.symm),
    fun n e => eqd n nzw ((flip n e).trans ezw.symm), @move⟩, ?_⟩
  exact small.imp (fun t i => (reg b i 0).trans t) (fun t i => (reg b i 0).trans t)

variable {p : V → E}

/-- In a six-cycle some nonedges have a common neighbour and some do not.
More generally at degree ≤ 2 at most two vertices can be at distance two. -/
private lemma close (N : Network p) (deg : ∀ x, (adj N.r x).card ≤ 2)
    {x y z : V} (a : N.r x y) (b : N.r y z) (ne : x ≠ z) : N.r x z := by
  classical
  by_contra miss
  let A := adj N.r x
  have small : A.card ≤ 2 := deg x
  let next := fun v => (adj N.r v).erase x
  have cap (v) (hv : v ∈ A) : (next v).card ≤ 1 := by
    unfold next
    rw [card_erase_of_mem (mem_adj.mpr (N.sym (mem_adj.mp hv)))]
    exact Nat.sub_le_iff_le_add.mpr (deg v)
  have cover : (insert x A)ᶜ ⊆ A.biUnion next := by
    intro v hv
    simp [A] at hv
    obtain ⟨σ,t,eq⟩ := N.move ne miss (Ne.symm hv.1) hv.2
    apply mem_biUnion.mpr
    refine ⟨σ y, ?_⟩
    have a' := t _ _ a
    have b' := t _ _ b
    simp only [A, next, mem_erase, mem_adj]
    rcases eq with ⟨e,f⟩|⟨e,f⟩ <;> rw [e] at a' <;> rw [f] at b'
    · exact ⟨a',hv.1,b'⟩
    · exact ⟨N.sym b',hv.1,N.sym a'⟩
  have u := calc
    (insert x A)ᶜ.card ≤ (A.biUnion next).card := card_le_card cover
    _ ≤ ∑ v ∈ A, (next v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ A, 1 := sum_le_sum cap
    _ ≤ 2 := by simpa
  rw [card_compl, Fintype.card_fin] at u
  have := card_insert_le x A
  omega

private lemma blocks (N : Network p) (m n : ℕ) (size : m*n = 6)
    (deg : ∀ x, (adj N.r x).card + 1 = n) (small : n ≤ 3) :
    ∃ f : (Fin m × Fin n) ≃ V, ∀ i j, f i = f j ∨ N.r (f i) (f j) ↔ i.1 = j.1 := by
  classical
  let B (x : V) := insert x (adj N.r x)
  let T := univ.image B
  have mem (x y) : y ∈ B x ↔ x = y ∨ N.r x y := by simp [B, eq_comm]
  have eq (x y) : B x = B y ↔ x = y ∨ N.r x y := by
    constructor
    · intro e
      apply (mem x y).mp
      rw [e]; exact mem_insert_self ..
    have inc (u v) (a : N.r u v) : B u ⊆ B v := by
      intro z hz
      rw [mem] at hz ⊢
      rcases hz with rfl | h
      · exact Or.inr (N.sym a)
      exact or_iff_not_imp_left.mpr (close N (fun i => by have := deg i; omega) (N.sym a) h)
    rintro (rfl | a)
    · rfl
    · exact Subset.antisymm (inc x y a) (inc y x (N.sym a))
  have sz (t) (ht : t ∈ T) : t.card = n := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    have no : x ∉ adj N.r x := fun h => N.ne (mem_adj.mp h) rfl
    exact (card_insert_of_notMem no).trans (deg x)
  have cnt : T.card = m := by
    have h : (univ : Finset V).card = ∑ _t ∈ T, n := by
      rw [card_eq_sum_card_fiberwise (f := B) (t := T) (fun x _ => mem_image_of_mem B (mem_univ x))]
      apply sum_congr rfl
      intro t ht
      rw [← sz t ht]
      obtain ⟨x,_,rfl⟩ := mem_image.mp ht
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and, mem, eq_comm (a := B y), eq x y]
    simp [V] at h
    apply Nat.eq_of_mul_eq_mul_right (show 0 < n by have := deg 0; omega)
    exact h.symm.trans size.symm
  let group := (Fintype.equivFinOfCardEq (α := ↥T) (by simpa using cnt : Fintype.card ↥T = m)).symm
  let pts (i : Fin m) := (Fintype.equivFinOfCardEq (α := ↥(group i).val)
    (by simpa using sz _ (group i).property : Fintype.card ↥(group i).val = n)).symm
  let f := fun i : Fin m × Fin n => (pts i.1 i.2).val
  have block (i) : B (f i) = (group i.1).val := by
    have e := (pts i.1 i.2).property
    change f i ∈ (group i.1).val at e
    obtain ⟨x,_,hx⟩ := mem_image.mp (group i.1).property
    rw [← hx] at e ⊢
    exact ((eq x _).mpr ((mem x _).mp e)).symm
  have iff (i j) : f i = f j ∨ N.r (f i) (f j) ↔ i.1 = j.1 := by
    rw [← eq, block, block, ← Subtype.ext_iff, group.injective.eq_iff]
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    have ik : i = k := (iff _ _).mp (.inl e)
    subst k
    have : j = l := (pts i).injective (Subtype.ext e)
    rw [this]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp [V,size]⟩), iff⟩

open scoped RealInnerProductSpace

/-- The three perpendicular bisectors meet at all three midpoints.
Their normals span the ambient space, so these midpoints coincide. -/
private lemma axes (N : Network p) (deg : ∀ i, (adj N.r i).card = 1) : Octahedron p := by
  obtain ⟨f,h⟩ := blocks N 3 2 rfl (fun i => by rw [deg]) (by decide)
  let a := fun i => p (f (i,0))
  let b := fun i => p (f (i,1))
  let m := fun i => (1/2:ℝ) • (a i + b i)
  let u := fun i => (1/2:ℝ) • (a i - b i)
  have len (i) : ‖u i‖ = N.d/2 := by
    have e := ((h (i,0) (i,1)).mpr rfl).resolve_left (f.injective.ne (by simp))
    rw [show u i = (1/2:ℝ) • (a i - b i) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num), ← dist_eq_norm]
    unfold a b
    rw [N.edge e]; ring
  have cross {i j : Fin 3} (ij : i ≠ j) (s t : Fin 2) :
      dist (p (f (i,s))) (p (f (j,t))) = N.c := by
    have e := mt (h (i,s) (j,t)).mp ij
    exact N.missing (fun ne => e (.inl ne)) (fun r => e (.inr r))
  have bisect (i : Fin 3) (x : E) (e : dist x (a i) = dist x (b i)) :
      ⟪x,u i⟫ = ⟪m i,u i⟫ := by
    have eq := congrArg (fun t : ℝ => t ^ 2) e
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real] at eq
    simp only [u, m, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (b i) (a i)]
    linarith
  have ea {i j : Fin 3} (ij : i ≠ j) : ⟪a i,u j⟫ = ⟪m j,u j⟫ :=
    bisect j _ ((cross ij 0 0).trans (cross ij 0 1).symm)
  have eb {i j : Fin 3} (ij : i ≠ j) : ⟪b i,u j⟫ = ⟪m j,u j⟫ :=
    bisect j _ ((cross ij 1 0).trans (cross ij 1 1).symm)
  have orth : Pairwise fun i j => ⟪u i,u j⟫ = 0 := by
    intro i j ij
    rw [show u i = (1/2:ℝ) • (a i - b i) from rfl, real_inner_smul_left, inner_sub_left,
      ea ij, eb ij]
    ring
  have on (i j) : ⟪m i,u j⟫ = ⟪m j,u j⟫ := by
    by_cases ij : i = j
    · rw [ij]
    rw [show m i = (1/2:ℝ) • (a i + b i) from rfl, real_inner_smul_left, inner_add_left,
      ea ij, eb ij]
    ring
  have li := linearIndependent_of_ne_zero_of_inner_eq_zero
    (fun i => norm_ne_zero_iff.mp ((len i).trans_ne (half_pos N.hd).ne')) orth
  have span := li.span_eq_top_of_card_eq_finrank (by simp [E])
  have center (i) : m i = m 0 := by
    have eq (x : E) (hx : x ∈ Submodule.span ℝ (Set.range u)) : ⟪m i - m 0,x⟫ = 0 := by
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨j,rfl⟩ := h
        rw [inner_sub_left, on i j, on 0 j, sub_self]
      | zero => simp
      | add x y _ _ a b => rw [inner_add_right,a,b,add_zero]
      | smul r x _ a => rw [real_inner_smul_right,a,mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (eq _ (by rw [span]; trivial)))
  have plus (i) : m 0 + u i = a i := by rw [← center i]; unfold m u; module
  have minus (i) : m 0 - u i = b i := by rw [← center i]; unfold m u; module
  refine ⟨m 0,N.d/2,u,half_pos N.hd,len,orth,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective x
    fin_cases j
    · exact .inl ⟨i,plus i⟩
    · exact .inr ⟨i,minus i⟩
  · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨f (i,0),(plus i).symm⟩
    · exact ⟨f (i,1),(minus i).symm⟩

theorem certificate (p : V → E) (hp : Function.Injective p)
    (ht : ∀ i j, ∃ σ, Motion p σ ∧ σ i = j) (h : TwoOrbits p) : Octahedron p := by
  obtain ⟨N,one|two⟩ := network hp ht h
  · exact axes N one
  obtain ⟨f,block⟩ := blocks N 2 3 rfl (fun i => by rw [two]) (by decide)
  let tri := fun k i => p (f (k,i))
  have side (k) (i j) (ij : i ≠ j) : dist (tri k i) (tri k j) = N.d :=
    N.edge (((block (k,i) (k,j)).mpr rfl).resolve_left (f.injective.ne (by simp [ij])))
  exfalso
  apply Triangles.impossible (tri 0) (tri 1) N.d N.c N.hd (side 0) (side 1)
  intro i j
  have e := mt (block (0,i) (1,j)).mp (show (0 : Fin 2) ≠ 1 by decide)
  exact N.missing (fun a => e (.inl a)) (fun a => e (.inr a))

end
end Arche.Lessons.Astra.ChemShapes1.TwoForms
