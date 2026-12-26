import Mathlib
import Arche.Lessons.Astra.PermutationsSecondLaneTwo2.Shared
import Arche.Lessons.Astra.PermutationsSecondLaneTwo2.Size

namespace Arche.Lessons.Astra.PermutationsSecondLaneTwo2.Transpositions

open Equiv Equiv.Perm

variable {n : ℕ}

-- Small degrees and the elementary swap lemmas adapted from AutOfSn.
private theorem smallDegreeIdentity {n : ℕ} (hn : n < 3) (phi : MulAut (Perm (Fin n))) :
    phi = MulAut.conj 1 := by
  apply MulEquiv.ext
  intro g
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  have cases₂ : ∀ x : Perm (Fin 2), x = 1 ∨ x = swap 0 1 := by decide
  rcases cases₂ g with rfl | rfl
  · simp
  rcases cases₂ (phi (swap 0 1)) with h | h
  · exact (swap_eq_one_iff.mp (phi.injective (h.trans (map_one phi).symm)) |>
      (by decide : (0 : Fin 2) ≠ 1)).elim
  · simpa using h

private theorem disjointOrder {α : Type*} [Fintype α] [DecidableEq α] {a b u v : α}
    (ab : a ≠ b) (au : a ≠ u) (av : a ≠ v) (bu : b ≠ u) (bv : b ≠ v) :
    orderOf (swap a b * swap u v) = 2 := by
  have hc : Commute (swap a b) (swap u v) := by
    change swap a b * swap u v = swap u v * swap a b
    rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne au.symm bu.symm,
      swap_apply_of_ne_of_ne av.symm bv.symm]
  apply orderOf_eq_prime
  · rw [hc.mul_pow, sq, sq, swap_mul_self, swap_mul_self, one_mul]
  intro he
  have := congrArg (fun g : Perm α => g a) he
  simp only [Perm.mul_apply, swap_apply_of_ne_of_ne au av, swap_apply_left, one_apply] at this
  exact ab this.symm

private theorem eqOneOfCommutesWithSwaps {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 3 ≤ Fintype.card α) (g : Perm α)
    (hcomm : ∀ i j : α, Commute g (swap i j)) : g = 1 := by
  ext i
  change g i = i
  by_contra hji
  have hex : ∃ k : α, k ∉ ({i, g i} : Finset α) := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hc : Fintype.card α ≤ ({i, g i} : Finset α).card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card fun t _ => h t
    have := Finset.card_le_two (a := i) (b := g i)
    omega
  obtain ⟨k, hk⟩ := hex
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have heq := congrArg (fun p : Perm α => p i) (hcomm i k).eq
  simp only [Perm.mul_apply, swap_apply_left,
    swap_apply_of_ne_of_ne hji (Ne.symm hk.2)] at heq
  exact hk.1 (g.injective heq)


private theorem swapOverlap {α : Type*} [Fintype α] [DecidableEq α] {a b u v : α}
    (ab : a ≠ b) (h : orderOf (swap a b * swap u v) = 3) :
    a = u ∨ a = v ∨ b = u ∨ b = v := by
  by_contra! hn
  have := disjointOrder ab hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
  omega

private theorem commonEndpoint {α : Type*} [Fintype α] [DecidableEq α] {s t : Perm α}
    (hs : s.IsSwap) (ht : t.IsSwap) (h : orderOf (s * t) = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ s = swap a b ∧ t = swap a c := by
  obtain ⟨a, b, hab, rfl⟩ := hs
  obtain ⟨u, v, huv, rfl⟩ := ht
  rcases swapOverlap hab h with rfl | rfl | rfl | rfl
  · exact ⟨a, b, v, hab, huv, rfl, rfl⟩
  · exact ⟨a, b, u, hab, huv.symm, rfl, swap_comm _ _⟩
  · exact ⟨b, a, v, hab.symm, huv, swap_comm _ _, rfl⟩
  · exact ⟨b, a, u, hab.symm, huv.symm, swap_comm _ _, swap_comm _ _⟩

private theorem meet {s t : Perm (Fin n)} (hs : s.IsSwap) (ht : t.IsSwap)
    (ord : orderOf (s*t) = 3) : (s.supportFinset ∩ t.supportFinset).card = 1 := by
  obtain ⟨a,b,c,ab,ac,rfl,rfl⟩ := commonEndpoint hs ht ord
  have bc : b ≠ c := by
    rintro rfl
    simp at ord
  rw [supportFinset_swap ab, supportFinset_swap ac]
  have e : ({a,b} ∩ {a,c} : Finset (Fin n)) = {a} := by
    ext x
    simp
    grind
  rw [e, Finset.card_singleton]

private theorem atPoint {s : Perm (Fin n)} (hs : s.IsSwap) {a : Fin n}
    (ha : a ∈ s.supportFinset) : ∃ b, a ≠ b ∧ s = swap a b := by
  obtain ⟨u,v,huv,rfl⟩ := hs
  rw [supportFinset_swap huv, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨v,huv,rfl⟩
  · exact ⟨u,huv.symm,swap_comm _ _⟩

private theorem overlap {s t : Perm (Fin n)} (hs : s.IsSwap) (ht : t.IsSwap) (ne : s ≠ t) :
    (s.supportFinset ∩ t.supportFinset).card = 1 ↔ orderOf (s*t) = 3 := by
  refine ⟨fun h => ?_, meet hs ht⟩
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h
  have hh := Finset.mem_inter.mp (show a ∈ s.supportFinset ∩ t.supportFinset by simp [ha])
  obtain ⟨b,ab,rfl⟩ := atPoint hs hh.1
  obtain ⟨c,ac,rfl⟩ := atPoint ht hh.2
  exact (isThreeCycle_swap_mul_swap_same ab ac (fun e => ne (by rw [e]))).orderOf

private theorem generates (o : Fin n) :
    Subgroup.closure (Set.range (swap o)) = ⊤ := by
  let H := Subgroup.closure (Set.range (swap o))
  have hs (x : Fin n) : swap o x ∈ H := Subgroup.subset_closure ⟨x,rfl⟩
  apply top_unique
  rw [← closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨x,y,_,rfl⟩
  exact SubmonoidClass.swap_mem_trans H (show swap x o ∈ H by rw [swap_comm]; exact hs x) (hs y)

/-- Every image of a generator is supported in Q, so the entire image is. -/
private theorem tooLarge (hn : 4 ≤ n) (phi : MulAut (Perm (Fin n))) (o : Fin n)
    (Q : Finset (Fin n)) (hQ : Q.card = 3)
    (hall : ∀ i, (phi (swap o i)).supportFinset ⊆ Q) : False := by
  let H : Subgroup (Perm (Fin n)) := {
    carrier := {g | (phi g).supportFinset ⊆ Q}
    one_mem' := by simp
    mul_mem' := by
      intro g h hg hh
      change (phi (g*h)).supportFinset ⊆ Q
      rw [map_mul]
      exact (supportFinset_mul_subset _ _).trans (Finset.union_subset hg hh)
    inv_mem' := by
      intro g hg
      change (phi g⁻¹).supportFinset ⊆ Q
      rwa [map_inv, supportFinset_inv] }
  have le : ⊤ ≤ H := by
    rw [← generates o, Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact hall i
  have bound := Size.bound phi.toMonoidHom phi.injective Q
    (fun g => show g ∈ H from le (Subgroup.mem_top g))
  rw [Fintype.card_perm, Fintype.card_fin, hQ] at bound
  exact (Nat.factorial_lt (by decide : 0 < 3)).mpr hn |>.not_ge bound

private theorem common (hn : 3 ≤ n) (phi : MulAut (Perm (Fin n)))
    (hphi : ∀ τ, τ.IsSwap → (phi τ).IsSwap) :
    ∃ o a : Fin n, ∀ x, x ≠ o → a ∈ (phi (swap o x)).supportFinset := by
  let o : Fin n := ⟨0, by omega⟩
  let I := {x : Fin n // x ≠ o}
  let i : I := ⟨⟨1,by omega⟩, by simp [o]⟩
  let j : I := ⟨⟨2,by omega⟩, by simp [o]⟩
  have ij : i ≠ j := fun e => (by decide : (1 : ℕ) ≠ 2) (congrArg (fun t : I => t.val.val) e)
  let M := fun t : I => (phi (swap o t.val)).supportFinset
  have sw (t : I) := hphi _ ⟨o, t.val, t.property.symm, rfl⟩
  have size (t : I) : (M t).card = 1+1 := card_supportFinset_eq_two.mpr (sw t)
  have pair (t r : I) (ne : t ≠ r) : (M t ∩ M r).card = 1 := by
    have neq : phi (swap o t.val) ≠ phi (swap o r.val) := by
      intro e
      apply ne
      apply Subtype.ext
      simpa using congrArg (fun p : Perm (Fin n) => p o) (phi.injective e)
    apply (overlap (sw t) (sw r) neq).mpr
    rw [← map_mul, phi.orderOf_eq]
    exact (isThreeCycle_swap_mul_swap_same t.property.symm r.property.symm
      (fun he => ne (Subtype.ext he))).orderOf
  have core : ∀ t, M i ∩ M j ⊆ M t := by
    by_cases large : 4 ≤ n
    · rcases Shared.dichotomy M i j ij size pair with h | h
      · exact h
      have hQ : (M i ∪ M j).card = 3 := by
        have := Finset.card_union_add_card_inter (M i) (M j)
        rw [size,size,pair i j ij] at this
        omega
      exfalso
      apply tooLarge large phi o _ hQ
      intro x
      by_cases he : x = o
      · rw [he, swap_eq_one_iff.mpr rfl, map_one]; simp
      exact h ⟨x,he⟩
    intro t
    have e : t = i ∨ t = j := by
      have hto : t.val.val ≠ 0 := fun h => t.property (Fin.ext h)
      have : t.val.val = 1 ∨ t.val.val = 2 := by omega
      exact this.imp (fun h => Subtype.ext (Fin.ext h)) (fun h => Subtype.ext (Fin.ext h))
    rcases e with rfl | rfl
    · exact Finset.inter_subset_left
    · exact Finset.inter_subset_right
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (pair i j ij)
  exact ⟨o,a,fun x hx => core ⟨x,hx⟩ (by simp [ha])⟩

private theorem inner (hn : 3 ≤ n) (phi : MulAut (Perm (Fin n)))
    (hphi : ∀ τ, τ.IsSwap → (phi τ).IsSwap) :
    ∃ σ : Perm (Fin n), ∀ x, phi x = σ * x * σ⁻¹ := by
  obtain ⟨o,a,ha⟩ := common hn phi hphi
  have star (x : Fin n) : ∃ y, phi (swap o x) = swap a y := by
    by_cases he : x = o
    · exact ⟨a, by rw [he, swap_eq_one_iff.mpr rfl, map_one, swap_eq_one_iff.mpr rfl]⟩
    obtain ⟨v,_,e⟩ := atPoint (hphi _ ⟨o,x,Ne.symm he,rfl⟩) (ha x he)
    exact ⟨v,e⟩
  choose f hf using star
  have inj : Function.Injective f := by
    intro x y he
    have h := phi.injective ((hf x).trans ((congrArg (swap a) he).trans (hf y).symm))
    simpa using congrArg (fun p : Perm (Fin n) => p o) h
  let σ : Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have ho : σ o = a := by
    have e := hf o
    rw [swap_eq_one_iff.mpr rfl, map_one] at e
    exact (swap_eq_one_iff.mp e.symm).symm
  refine ⟨σ, fun x => ?_⟩
  have hx : x ∈ Subgroup.closure (Set.range (swap o)) := by rw [generates]; trivial
  apply MonoidHom.eqOn_closure (f := phi.toMonoidHom) (g := (MulAut.conj σ).toMonoidHom) _ hx
  rintro _ ⟨y,rfl⟩
  change phi (swap o y) = σ * swap o y * σ⁻¹
  rw [← swap_apply_apply, ho]
  exact hf y

/-- The images cannot fit on three points. The resulting permutation
relabels every swap, in particular every member of the initial star. -/
theorem transpositions (n : ℕ) (phi : MulAut (Perm (Fin n)))
    (hphi : ∀ τ, τ.IsSwap → (phi τ).IsSwap) :
    ∃ σ : Perm (Fin n), (∀ x, phi x = σ * x * σ⁻¹) ∧
      (∀ a b, phi (swap a b) = swap (σ a) (σ b)) ∧
      (3 ≤ n → ∀ τ : Perm (Fin n), (∀ x, phi x = τ * x * τ⁻¹) → τ = σ) := by
  by_cases hn : n < 3
  · refine ⟨1, ?_, ?_, by omega⟩
    · intro x; rw [smallDegreeIdentity hn phi]; rfl
    · intro a b; rw [smallDegreeIdentity hn phi]; simp
  obtain ⟨σ,hσ⟩ := inner (by omega) phi hphi
  refine ⟨σ,hσ,fun a b => by rw [hσ, ← swap_apply_apply], ?_⟩
  intro large τ hτ
  have h : σ⁻¹ * τ = 1 := by
    apply eqOneOfCommutesWithSwaps (by simpa using large)
    intro i j
    let x := swap i j
    change σ⁻¹ * τ * x = x * (σ⁻¹ * τ)
    symm
    have e := (hσ x).symm.trans (hτ x)
    calc
      x * (σ⁻¹ * τ) = σ⁻¹ * (σ * x * σ⁻¹) * τ := by group
      _ = σ⁻¹ * (τ * x * τ⁻¹) * τ := by rw [e]
      _ = σ⁻¹ * τ * x := by group
  exact (inv_mul_eq_one.mp h).symm

end Arche.Lessons.Astra.PermutationsSecondLaneTwo2.Transpositions
