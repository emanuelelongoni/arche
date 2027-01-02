import Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Shared
import Mathlib
namespace Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Finitary
open Equiv Equiv.Perm Subgroup MulAction

def moved (f : Perm ℤ) : Set ℤ := {x | f x ≠ x}

def F : Subgroup (Perm ℤ) where
  carrier := {f | (moved f).Finite}
  one_mem' := by simp [moved]
  mul_mem' {f g} hf hg := by
    apply (hf.union hg).subset
    intro x h
    by_contra hn
    have hx : f x = x ∧ g x = x := by simpa [moved] using hn
    exact h (by rw [Perm.mul_apply, hx.2, hx.1])
  inv_mem' {f} hf := hf.subset fun _ h he => h (inv_eq_iff_eq.mpr he.symm)

instance : F.Normal where
  conj_mem f hf g := by
    apply ((show (moved f).Finite from hf).image g).subset
    intro x hx
    refine ⟨g⁻¹ x, ?_, g.apply_symm_apply x⟩
    intro h
    exact hx (by rw [Perm.mul_apply, Perm.mul_apply, h]; exact g.apply_symm_apply x)

def t : Perm ℤ := Equiv.addRight 1
def σ := Equiv.swap (0 : ℤ) 1
def G := Subgroup.closure ({t, σ} : Set (Perm ℤ))
def a : G := ⟨t, subset_closure (by simp)⟩
def b : G := ⟨σ, subset_closure (by simp)⟩
abbrev N := F.subgroupOf G

theorem translate (u x : ℤ) : (t ^ u) x = x + u := by
  have pos (n : ℕ) (y : ℤ) : (t ^ n) y = y + n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Perm.mul_apply, ih]; simp [t,add_assoc]
  obtain ⟨n,rfl|rfl⟩ := u.eq_nat_or_neg
  · rw [zpow_natCast, pos]
  · rw [zpow_neg, zpow_natCast, Perm.inv_eq_iff_eq, pos]; omega

lemma adjacent (u : ℤ) : swap u (u+1) ∈ G := by
  have e : t ^ u * σ * (t ^ u)⁻¹ = swap u (u+1) := by
    rw [σ, mul_swap_eq_swap_mul, mul_inv_cancel_right, translate, translate, zero_add, add_comm 1]
  rw [← e]
  exact G.mul_mem (G.mul_mem (G.zpow_mem a.property _) b.property) (G.inv_mem (G.zpow_mem a.property _))

private lemma box {s : Set ℤ} (h : s.Finite) :
    ∃ m : ℤ, 1 ≤ m ∧ s ⊆ Set.Icc (-m) m := by
  obtain ⟨l,hl⟩ := h.bddBelow
  obtain ⟨u,hu⟩ := h.bddAbove
  exact ⟨max 1 (max (-l) u), by omega, fun x hx => by
    have h₁ := hl hx
    have h₂ := hu hx
    exact ⟨by omega, by omega⟩⟩

/-- On a finite interval, consecutive swaps connect every pair. -/
lemma inside : F ≤ G := by
  intro f hf
  obtain ⟨m, _, h⟩ := box (show (moved f).Finite from hf)
  let S := {s : Perm ℤ | ∃ u, -m ≤ u ∧ u < m ∧ s = swap u (u+1)}
  have hs : ∀ s ∈ S, s.IsSwap := by
    rintro _ ⟨u,_,_,rfl⟩
    exact ⟨u,u+1,by omega,rfl⟩
  have line (x : ℤ) (lo : -m ≤ x) (n : ℕ) (hi : x+n ≤ m) :
      swap x (x+n) ∈ Subgroup.closure S := by
    induction n with
    | zero => simp; exact one_mem _
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact SubmonoidClass.swap_mem_trans _ (ih (by omega))
        (subset_closure ⟨x+n,by omega,by omega,rfl⟩)
  have conn (x y : ℤ) (lo : -m ≤ x) (hi : y ≤ m) (le : x ≤ y) :
      swap x y ∈ Subgroup.closure S := by
    have e : x + (↑(y-x).toNat : ℤ) = y := by omega
    simpa only [e] using line x lo (y-x).toNat (by omega)
  have cover : Subgroup.closure S ≤ G := (Subgroup.closure_le _).mpr (by
    rintro _ ⟨u,_,_,rfl⟩
    exact adjacent u)
  apply cover
  refine (mem_closure_isSwap hs).mpr ⟨hf, fun x => ?_⟩
  by_cases hx : f x = x
  · rw [hx]; exact mem_orbit_self _
  have h₁ := h hx
  have h₂ := h (show f x ∈ moved f from fun he => hx (f.injective he))
  have sw : swap x (f x) ∈ Subgroup.closure S := by
    rcases le_total x (f x) with e|e
    · exact conn _ _ h₁.1 h₂.2 e
    · rw [swap_comm]; exact conn _ _ h₂.1 h₁.2 e
  exact ⟨⟨_, sw⟩, swap_apply_left _ _⟩

theorem generators : Subgroup.closure ({a,b} : Set G) = ⊤ := by
  let H := Subgroup.closure ({a,b} : Set G)
  have le : G ≤ H.map G.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro x (rfl|h)
    · exact ⟨a,subset_closure (by simp), rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨b,subset_closure (by simp), rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := le x.property
  exact (show y = x from Subtype.ext he) ▸ hy

lemma finiteSwap (x y : ℤ) : swap x y ∈ F :=
  finite_compl_fixedBy_swap

theorem quotient : Nonempty ((G ⧸ N) ≃* Multiplicative ℤ) := by
  let q := QuotientGroup.mk' N
  let φ := zpowersHom (G ⧸ N) (q a)
  have hinj : Function.Injective φ := by
    apply (injective_iff_map_eq_one φ).mpr
    intro k hk
    change (q a)^k.toAdd = 1 at hk
    rw [← map_zpow] at hk
    have h : a ^ k.toAdd ∈ N := (QuotientGroup.eq_one_iff _).mp hk
    have fin : (moved (t ^ k.toAdd)).Finite := h
    obtain ⟨m,_,hm⟩ := box fin
    have fix : (t ^ k.toAdd) (m+1) = m+1 :=
      by_contra fun ne => (by have := (hm ne).2; omega)
    rw [translate] at fix
    exact Multiplicative.toAdd.injective (show k.toAdd = 0 by omega)
  have hsurj : Function.Surjective φ := by
    have all : (⊤ : Subgroup G) ≤ φ.range.comap q := by
      rw [← generators, Subgroup.closure_le]
      rintro x (rfl|hx)
      · exact ⟨Multiplicative.ofAdd 1, show (q a) ^ (1:ℤ) = q a from zpow_one _⟩
      · obtain rfl := Set.mem_singleton_iff.mp hx
        have hb : q b = 1 := (QuotientGroup.eq_one_iff _).mpr (show b ∈ N from finiteSwap 0 1)
        change q b ∈ φ.range
        rw [hb]
        exact one_mem _
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N y
    exact all (mem_top x)
  exact ⟨(MulEquiv.ofBijective φ ⟨hinj,hsurj⟩).symm⟩

theorem notFg : ¬ Group.FG N := by
  intro fg
  obtain ⟨S,hS,hfin⟩ := Group.fg_iff.mp fg
  have hu : (⋃ s ∈ S, moved s.val.val).Finite := hfin.biUnion fun s _ => s.property
  obtain ⟨m,_,hm⟩ := box hu
  let x := m+1
  let act := G.subtype.comp N.subtype
  have fixes : (⊤ : Subgroup N) ≤ (stabilizer (Perm ℤ) x).comap act := by
    rw [← hS, Subgroup.closure_le]
    intro s hs
    change s.val.val x = x
    by_contra h
    have hle := (hm (Set.mem_iUnion₂.mpr ⟨s,hs,h⟩)).2
    dsimp [x] at hle
    omega
  have hf := finiteSwap x (x+1)
  let τ : N := ⟨⟨_,inside hf⟩,hf⟩
  have h : swap x (x+1) x = x := fixes (mem_top τ)
  rw [swap_apply_left] at h
  omega

theorem exampleGroup : Shared.exampleExists :=
  ⟨G, inferInstance, a, b, N, inferInstance, generators, notFg, quotient⟩

end Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Finitary
