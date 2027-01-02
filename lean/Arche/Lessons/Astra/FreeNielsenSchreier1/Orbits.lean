import Mathlib

namespace Arche.Lessons.Astra.FreeNielsenSchreier1.Orbits

open SimpleGraph

variable {V : Type*} {Γ : SimpleGraph V} {G : Type*} [Group G] [MulAction G V]
  {v₀ : V} {D : Set V} {z : V}

def Good (Γ : SimpleGraph V) (G : Type*) [Group G] [MulAction G V] (v₀ : V) (D : Set V) :=
  v₀ ∈ D ∧ (Γ.induce D).Connected ∧ ∀ d ∈ D, ∀ g : G, g • d ∈ D → g • d = d

def Covered (G : Type*) [Group G] [MulAction G V] (D : Set V) (v : V) :=
  ∃ d ∈ D, ∃ g : G, g • d = v

def Eligible (Γ : SimpleGraph V) (G : Type*) [Group G] [MulAction G V] (D : Set V) (z : V) :=
  (∃ d ∈ D, Γ.Adj d z) ∧ ¬ Covered G D z

lemma initial : Good Γ G v₀ {v₀} := by
  refine ⟨rfl, Connected.of_subsingleton, ?_⟩
  rintro d hd g hg
  exact (Set.mem_singleton_iff.mp hg).trans (Set.mem_singleton_iff.mp hd).symm

lemma unions {C : Set (Set V)} (all : ∀ D ∈ C, Good Γ G v₀ D)
    (chain : IsChain (· ⊆ ·) C) (ne : C.Nonempty) : Good Γ G v₀ (⋃₀ C) := by
  obtain ⟨A,hA⟩ := ne
  have base := Set.subset_sUnion_of_mem hA (all A hA).1
  refine ⟨base, (connected_iff_exists_forall_reachable _).mpr ⟨⟨v₀,base⟩, ?_⟩, ?_⟩
  · rintro ⟨x,hx⟩
    obtain ⟨B,hB,hx⟩ := Set.mem_sUnion.mp hx
    exact ((all B hB).2.1 ⟨v₀,(all B hB).1⟩ ⟨x,hx⟩).map
      (Γ.induceHomOfLE (Set.subset_sUnion_of_mem hB)).toHom
  · intro d hd g hg
    obtain ⟨B,hB,hd⟩ := Set.mem_sUnion.mp hd
    obtain ⟨E,hE,hg⟩ := Set.mem_sUnion.mp hg
    obtain ⟨U,hU,b,e⟩ := chain.directedOn B hB E hE
    exact (all U hU).2.2 d (b hd) g (e hg)

lemma extend (h : Good Γ G v₀ D) (hz : Eligible Γ G D z) : Good Γ G v₀ (insert z D) := by
  obtain ⟨⟨d,hd,adj⟩,out⟩ := hz
  have sub := Set.subset_insert z D
  refine ⟨sub h.1, (connected_iff_exists_forall_reachable _).mpr ⟨⟨d,sub hd⟩, ?_⟩, ?_⟩
  · rintro ⟨x,hx⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · apply Adj.reachable; exact adj
    · exact (h.2.1 ⟨d,hd⟩ ⟨x,hx⟩).map (Γ.induceHomOfLE sub).toHom
  · intro x hx g hg
    rcases Set.mem_insert_iff.mp hx with rfl | hx <;>
      rcases Set.mem_insert_iff.mp hg with hg | hg
    · exact hg
    · exact (out ⟨_,hg,g⁻¹,inv_smul_smul g x⟩).elim
    · exact (out ⟨_,hx,g,hg⟩).elim
    · exact h.2.2 x hx g hg

lemma full (ht : Γ.IsTree) (act : ∀ (g : G) {u v : V}, Γ.Adj u v → Γ.Adj (g • u) (g • v))
    (h : Good Γ G v₀ D) (stop : ∀ z, ¬ Eligible Γ G D z) (v : V) :
    ∃! d : V, d ∈ D ∧ v ∈ MulAction.orbit G d := by
  have cover : Covered G D v := by
    have reach := ht.connected v₀ v
    rw [reachable_eq_reflTransGen] at reach
    induction reach with
    | refl => exact ⟨v₀,h.1,1,one_smul _ _⟩
    | @tail x y _ adj ih =>
      obtain ⟨d,hd,g,hg⟩ := ih
      have edge := act g⁻¹ adj
      rw [← hg, inv_smul_smul] at edge
      have cov : Covered G D (g⁻¹ • y) := by
        by_contra hn
        exact stop _ ⟨⟨d,hd,edge⟩,hn⟩
      obtain ⟨a,ha,k,hk⟩ := cov
      exact ⟨a,ha,g*k,by rw [mul_smul,hk,smul_inv_smul]⟩
  obtain ⟨d,hd,g,hg⟩ := cover
  refine ⟨d,⟨hd,MulAction.mem_orbit_iff.mpr ⟨g,hg⟩⟩,?_⟩
  rintro a ⟨ha,hv⟩
  obtain ⟨k,hk⟩ := MulAction.mem_orbit_iff.mp hv
  have e : (k⁻¹ * g) • d = a := by rw [mul_smul,hg,← hk,inv_smul_smul]
  exact e.symm.trans (h.2.2 d hd _ (e.symm ▸ ha))

theorem orbit_subtree (ht : Γ.IsTree) (G : Type*) [Group G] [MulAction G V]
    (act : ∀ (g : G) {u v : V}, Γ.Adj u v → Γ.Adj (g • u) (g • v)) (v₀ : V) :
    ∃ D : Set V, v₀ ∈ D ∧ (Γ.induce D).Connected ∧ ∀ v : V, ∃! d : V, d ∈ D ∧ v ∈ MulAction.orbit G d := by
  let S := {D | Good Γ G v₀ D}
  have bound (C : Set (Set V)) (all : C ⊆ S) (ch : IsChain (· ⊆ ·) C) (ne : C.Nonempty) :
      ∃ U ∈ S, ∀ B ∈ C, B ⊆ U :=
    ⟨⋃₀ C,unions (fun _ h => all h) ch ne,fun _ h => Set.subset_sUnion_of_mem h⟩
  obtain ⟨D,_,hm⟩ := zorn_subset_nonempty S bound {v₀} initial
  have h : Good Γ G v₀ D := hm.prop
  refine ⟨D,h.1,h.2.1,full ht act h ?_⟩
  intro z hz
  have e := hm.eq_of_ge (extend h hz) (Set.subset_insert z D)
  exact hz.2 ⟨z,e.symm ▸ Set.mem_insert z D,1,one_smul _ _⟩


open Classical in
noncomputable def step (Γ : SimpleGraph V) (G : Type*) [Group G] [MulAction G V]
    (list : ℕ → V) (D : Set V) : Set V :=
  if h : ∃ i, Eligible Γ G D (list i) then insert (list (Nat.find h)) D else D

noncomputable def stages (Γ : SimpleGraph V) (G : Type*) [Group G] [MulAction G V]
    (list : ℕ → V) (v₀ : V) (n : ℕ) := (step Γ G list)^[n] {v₀}

theorem countable (ht : Γ.IsTree) (G : Type*) [Group G] [MulAction G V]
    (act : ∀ (g : G) {u v : V}, Γ.Adj u v → Γ.Adj (g • u) (g • v)) (v₀ : V)
    (list : ℕ → V) (onto : Function.Surjective list) :
    let U := ⋃₀ Set.range (stages Γ G list v₀)
    v₀ ∈ U ∧ (Γ.induce U).Connected ∧ ∀ v : V, ∃! d : V, d ∈ U ∧ v ∈ MulAction.orbit G d := by
  classical
  let A := stages Γ G list v₀
  let U := ⋃₀ Set.range A
  have next (n : ℕ) : A (n+1) = step Γ G list (A n) := Function.iterate_succ_apply' _ _ _
  have mono : Monotone A := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [next, step]
    split
    · exact Set.subset_insert _ _
    · exact le_rfl
  have good (n : ℕ) : Good Γ G v₀ (A n) := by
    induction n with
    | zero => exact initial
    | succ n ih =>
      rw [next, step]
      split
      · rename_i h; exact extend ih (Nat.find_spec h)
      · exact ih

  have hu : Good Γ G v₀ U := by
    refine unions ?_ ?_ (Set.range_nonempty A)
    · rintro _ ⟨n,rfl⟩
      exact good n
    · rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ _
      exact (le_total m n).imp (fun h => mono h) (fun h => mono h)
  refine ⟨hu.1,hu.2.1,full ht act hu ?_⟩
  intro z hz
  obtain ⟨j,rfl⟩ := onto z
  obtain ⟨⟨d,hd,adj⟩,out⟩ := hz
  obtain ⟨_,⟨m,rfl⟩,hd⟩ := Set.mem_sUnion.mp hd
  have avail (n : ℕ) : Eligible Γ G (A (m+n)) (list j) := by
    refine ⟨⟨d,mono (by omega : m ≤ m+n) hd,adj⟩,?_⟩
    rintro ⟨a,ha,hg⟩
    exact out ⟨a,Set.mem_sUnion.mpr ⟨_,⟨m+n,rfl⟩,ha⟩,hg⟩
  have ex (n : ℕ) : ∃ i, Eligible Γ G (A (m+n)) (list i) := ⟨j,avail n⟩
  let pick (n : ℕ) : Fin (j+1) := ⟨Nat.find (ex n),Nat.lt_succ_of_le (Nat.find_min' (ex n) (avail n))⟩
  have diff (n k : ℕ) (lt : n < k) : pick n ≠ pick k := by
    intro eq
    have mem : list (pick n) ∈ A (m+n+1) := by
      rw [next, step, dite_eq_left (ex n)]
      exact Set.mem_insert _ _
    rw [eq] at mem
    exact (Nat.find_spec (ex k)).2 ⟨_,mono (by omega : m+n+1 ≤ m+k) mem,1,one_smul _ _⟩
  have inj : Function.Injective pick := by
    intro n k eq
    exact le_antisymm (le_of_not_gt fun h => diff k n h eq.symm) (le_of_not_gt fun h => diff n k h eq)
  haveI := Finite.of_injective pick inj
  exact not_finite ℕ

end Arche.Lessons.Astra.FreeNielsenSchreier1.Orbits
